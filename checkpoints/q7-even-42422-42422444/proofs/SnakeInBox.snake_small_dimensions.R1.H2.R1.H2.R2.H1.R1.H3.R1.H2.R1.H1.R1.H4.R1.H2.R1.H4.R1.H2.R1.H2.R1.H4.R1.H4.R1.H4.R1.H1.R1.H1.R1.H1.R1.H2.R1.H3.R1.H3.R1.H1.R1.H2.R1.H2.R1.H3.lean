import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8781397866791225835556) (lf 90117)) (node (lf 55528894341157) (lf 918817891967991832) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 1035944469373550644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941677) (lf 738671711003901972) (lf 1941677) (lf 1941677))) (node (node (lf 84122371432581) (lf 125351036780555) (lf 891817186803892286) (lf 84122371432581)) (node (lf 8707709976289488486540) (lf 94562295316520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1026920777712959542) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 134703328460868) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 123154362794048) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841239) (lf 1026943867054456872) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733439179) (lf 9150566955237920948296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260687) (lf 7305703361494888349704) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 1117012563684425818) (lf 101165338624136) (lf 101165338624136)) (node (lf 97926090784102505085681668) (lf 954857686116761644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 1117009264277127252) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473729) (lf 882782498684698636) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138823) (lf 3219847) (lf 999889283538681892) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 819738703521300504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 125351439925300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407076245678) (lf 1103478675795738646) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1663115) (lf 1026915279751708683) (lf 122052770775128) (lf 1663115)) (node (lf 12819243183) (lf 123151745187880) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 954875276826345536) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007707) (lf 828739306377019400) (lf 1007707) (lf 1007707))) (node (node (lf 5704458261) (lf 1026930672914726923) (lf 5704458261) (lf 5704458261)) (node (lf 12685041819) (lf 94562295382060) (lf 12685041819) (lf 12685041819)) (node (lf 6510321749) (lf 1117002667207360584) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 891787499989942280) (lf 3440925) (lf 3440925))) (node (node (lf 253975) (lf 1035953267681312868) (lf 253975) (lf 253975)) (node (lf 117111747289221) (lf 9150611975841031946284) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 9150612004428334268512) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 8781325800401094754324) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 83571943833624) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 57727649128485) (lf 9150485864056349065240) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 7822320307239519846454) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1103490771363348516) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 116557561364532) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 119852807749672) (lf 11879702701) (lf 11879702701)) (node (lf 14966907031) (lf 119855223881792) (lf 14966907031) (lf 14966907031)) (node (lf 1153055660864929980) (lf 828744803935240200) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10256632915856606773254) (lf 1026932874555457612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893667069982) (lf 819749697295401004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 1008918473831350348) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 7231790286609372577804) (lf 3522857) (lf 3522857))) (node (node (lf 532511) (lf 126453166358630) (lf 532511) (lf 532511)) (node (lf 12027736546106338197510) (lf 100062672109620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720617126) (lf 1117019159881777254) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277145) (lf 7231979442191768993812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 83571944439832) (lf 104465953521726) (lf 1105927)) (node (lf 26941055131685) (lf 9150566928849641881624) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843407) (lf 8412670160794827784246) (lf 1843407) (lf 1843407)) (node (lf 991349) (lf 1103489672657010736) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 9329164340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461588500) (lf 1026932871938015272) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287234073) (lf 8265060189303468556360) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 738665112659066888) (lf 3449251) (lf 3449251))) (node (node (lf 1677910025) (lf 1035944469373550603) (lf 1677910025) (lf 1677910025)) (node (lf 13624713411) (lf 8486403088396713525292) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668572) (lf 9150566961834990714964) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391797) (lf 738667310608580620) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 1026904284635398168) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 1026930672914726964) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1103490769484300296) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 101165136805910) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 828759099465662500) (lf 155659)) (node (lf 125905692565637) (lf 1026904284635496472) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1008926169741606964) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 134702523645972) (lf 1957999) (lf 1957999))) (node (node (lf 7379382255801213173892) (lf 126453166161960) (lf 8191246189211708604484) (lf 7379382255801213173892)) (node (lf 3288719403) (lf 1008900880973791272) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 9150620988537844842550) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 134703462678598) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 126452897726528) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 123153758814248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1008916274808094792) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 891813890416492552) (lf 3211543) (lf 3211543))) (node (node (lf 14698143899) (lf 1026943867054456843) (lf 14698143899) (lf 14698143899)) (node (lf 117111478853827) (lf 8412697176895033917484) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 1008926171754922074) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 891789697939456012) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3441021) (lf 828755801064947750) (lf 1204363)) (node (lf 819750800901554310) (lf 981868287690801176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980237) (lf 126452293746740) (lf 13758980237) (lf 13758980237)) (node (lf 1941681) (lf 134700241584150) (lf 1941681) (lf 1941681))) (node (node (lf 112711552868493) (lf 1035922479140667403) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 8456142888) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 1117004865827602496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 630578720528236552) (lf 893021) (lf 893021))) (node (node (lf 117108257235077) (lf 109960223342664) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819194011) (lf 1008900880973856812) (lf 12819194011) (lf 12819194011)) (node (lf 761941) (lf 8486457149184428113996) (lf 761941) (lf 761941)) (node (lf 3244321) (lf 999873890375893000) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 125353654567012) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 1035922480751755308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214755541699262988326) (lf 1035951068054077536) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440973) (lf 693635712381304852) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630814725) (lf 900803497686532120) (lf 1071947978162110502) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 8265060162915189489688) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1827023) (lf 8486403093894271664182) (lf 1827023) (lf 1827023)) (node (lf 2023669) (lf 1103512761596231716) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 123154631229492) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 136347495432232) (lf 3691421747) (lf 3691421747)) (node (lf 122059885166742) (lf 1117015860944044096) (lf 122059885166742) (lf 122059885166742)) (node (lf 14093884496544902398014) (lf 675614716802023432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985504407) (lf 112159515033676) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 918828887084367916) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 1026932872340865100) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 8191020978444014092300) (lf 3309867) (lf 3309867))) (node (node (lf 794689) (lf 8456585227) (lf 794689) (lf 794689)) (node (lf 15503794375) (lf 112155286831156) (lf 15503794375) (lf 15503794375)) (node (lf 57731273498665) (lf 1103463281693196296) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473755) (lf 8191237155624174780436) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 9060122664) (lf 1071964475802632260) (lf 581639)) (node (lf 11068532859376786292772) (lf 1008889886529028120) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843405) (lf 954863185017077814) (lf 1843405) (lf 1843405)) (node (lf 2040053) (lf 134702926594110) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 1008906381149601846) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 981901273039798312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210304249880) (lf 9150503904843137646664) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178761) (lf 828753600028393480) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 1117009264881107028) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 7822338316140471222316) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1008922871877861460) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 828755799320117260) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 83571339755544) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 109959619084340) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261412394) (lf 1103512759717183496) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359079) (lf 891795195497594902) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 855785095276511268) (lf 548883)) (node (lf 125355399856260) (lf 83571339853848) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1117012562409111604) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 1103492969312894996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 136348770959400) (lf 107759119564868) (lf 1138699)) (node (lf 3154468903) (lf 1116987273641295912) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 1116992771602710582) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 134703731245130) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 136348502523968) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 125352782102568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253801626) (lf 1026930673317609544) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 101164197412872) (lf 3326231) (lf 3326231))) (node (node (lf 221197) (lf 123154631311456) (lf 221197) (lf 221197)) (node (lf 125908377182403) (lf 981879285223211052) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260004) (lf 1026940570264436826) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 909804097522712588) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3359103) (lf 855785095410728998) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1116976278525181976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738445) (lf 900819985864589366) (lf 14832738445) (lf 14832738445)) (node (lf 958547) (lf 134700509888538) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 1116987273641295883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1008906378532012072) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 1035944469373550656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105565) (lf 828743704423596040) (lf 2105565) (lf 2105565))) (node (node (lf 954846693886673028) (lf 109960223506504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466222497946) (lf 1116987273641361452) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853197) (lf 8265123241897275113548) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 125352782102539) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 100059853537332) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 1035953265735155812) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342675) (lf 7305649324896429572116) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221568645) (lf 954846693215076376) (lf 101166479114282) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 8043735262827291246616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 7822338321638029361206) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 134701315194918) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 126450682724363) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 1008916274136809512) (lf 1499315) (lf 1499315)) (node (lf 1108007568218308758) (lf 1117018059967332416) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3187075) (lf 6272586614173472079880) (lf 3187075) (lf 3187075))) (node (node (lf 10671546515) (lf 112159515197516) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 1026915279751872556) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 6272586616372495335436) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 774702701744554008) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 125351036977204) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 747672312786239496) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 909808494495481876) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 109960491499560) (lf 111063023288394) (lf 1630343)) (node (lf 97318390292621) (lf 9150611964845915668504) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101141137) (lf 9150566945342316298294) (lf 15101141137) (lf 15101141137)) (node (lf 8523817079) (lf 16443179096) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 116555346772008) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 8412670170690432434248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 8191102041038283653128) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 1008926172627337306) (lf 101715094462613) (lf 101715094462613)) (node (lf 8338874188302428700867) (lf 8486421102795223040044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 1026937270387376212) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7305703363693911605260) (lf 3522871) (lf 3522871))) (node (node (lf 55528088969251) (lf 7527046284777389129752) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514207752328) (lf 1026932871938015284) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742821) (lf 134702523580428) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 8191120065332397817882) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1071957877390688292) (lf 1138821)) (node (lf 56628540153895) (lf 8043600154838469885976) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 123152416636980) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538181550126) (lf 1103512760522489876) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 614411) (lf 94562295316491) (lf 108858631192646) (lf 614411)) (node (lf 7449468967) (lf 109955995041832) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 1026930672914726976) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 134706147213416) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7748434236364146507923) (lf 8456241163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 136347495776296) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321755) (lf 9150620998433449492552) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7453367386077380771848) (lf 3277083) (lf 3277083))) (node (node (lf 761869) (lf 1117015862219309152) (lf 761869) (lf 761869)) (node (lf 125908377215173) (lf 9150593961442522431532) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 119855224012890) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7010438369321756573716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3473791) (lf 101166210547750) (lf 872488965)) (node (lf 26940786663433) (lf 8265042148516679974936) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1026920777310011446) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1103478676735262756) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 109960223064116) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 1116992771199516712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967005383) (lf 1008926169741606976) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 666607517547266056) (lf 2007229) (lf 2007229))) (node (node (lf 84022336846697872777953286) (lf 981896878281670732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9150566957436944203852) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1117019160485757030) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 981884780365135924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720846534) (lf 125352782151780) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 8191120062033862934548) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 1035911486239457304) (lf 891809489148756016) (lf 11074183301)) (node (lf 11611234467) (lf 954846691000483864) (lf 11611234467) (lf 11611234467)) (node (lf 15101190349) (lf 918834386655871030) (lf 15101190349) (lf 15101190349)) (node (lf 1859763) (lf 134701583630378) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 9329000500) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 1117002666804314152) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 8456585280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 693629116385280008) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 1026937272333533268) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 7527172396562072010796) (lf 5033746499) (lf 5033746499)) (node (lf 6510321753) (lf 8265123246295321624660) (lf 6510321753) (lf 6510321753)) (node (lf 3211569) (lf 693631314334793740) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 918817891967893528) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 8456241204) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 134702523547656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 999880488116797460) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297000) (lf 122058139566174) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 1116976278525526040) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1008906379203444790) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 134702925807678) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187977) (lf 112159514787904) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 1026940568519524392) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 954873080621727816) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 7453250292487068925960) (lf 3244301) (lf 3244301))) (node (node (lf 84122707067016) (lf 1035947770391609434) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412161093) (lf 8043735273822407524396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 9150621005030519259220) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 101164465717260) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 8412490000317058220056) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 112158642372660) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 134699570495500) (lf 7315693613) (lf 7315693613)) (node (lf 3506539) (lf 891797394520850458) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 828755800930730020) (lf 155653)) (node (lf 88253503491431971867082756) (lf 954846689523826712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 116555346772020) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1103473178103300116) (lf 15906676941) (lf 15906676941))) (node (node (lf 110511187370117) (lf 125353654517800) (lf 104460584681534) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 900814488306286632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470404363979179180050) (lf 9150611981338590085174) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023655) (lf 1103503967650562116) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 123151745286155) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1035951066443415592) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 981894678385999944) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 792708307113869320) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 119855828156506) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 9150539918246993887276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 8412724223781565628506) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 8191237151226128269324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3375485) (lf 90166933520420) (lf 1204359)) (node (lf 100617059360931) (lf 900803493190172696) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124504285601103884) (lf 1117018059967332404) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105583) (lf 134702523662358) (lf 2105583) (lf 2105583))) (node (node (lf 5167489029) (lf 1026915282369413164) (lf 130849266532440) (lf 5167489029)) (node (lf 16040468655) (lf 125351036878888) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 1008918473160097856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007725) (lf 7010393326728413020168) (lf 1007725) (lf 1007725))) (node (node (lf 46732801155093) (lf 1026930675532202056) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684976283) (lf 900814488306352172) (lf 12684976283) (lf 12684976283)) (node (lf 6510321741) (lf 8043735291414593568844) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 8781541966586139164680) (lf 3473693) (lf 3473693))) (node (node (lf 516127) (lf 1035953265466703883) (lf 516127) (lf 516127)) (node (lf 125907840311429) (lf 1026915281496997932) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1026943868799320160) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 6272586620770541846548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 83572212269080) (lf 891803991590617126) (lf 4630618117)) (node (lf 57727112224777) (lf 900803496814116888) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 8043681236124437119030) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103492970386636836) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 119852807651339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 123151745286184) (lf 11879686289) (lf 11879686289)) (node (lf 16577716375) (lf 1026943867054456896) (lf 16577716375) (lf 16577716375)) (node (lf 69826438225983) (lf 7231799291609604079624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421443301523) (lf 1035940073541779532) (lf 87421443301523) (lf 87421443301523)) (node (lf 96114251527134608588390430) (lf 9150404810258172526636) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 9150593979034708475980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162411) (lf 7305577262904345001996) (lf 3162411) (lf 3162411))) (node (node (lf 532505) (lf 136347495776263) (lf 532505) (lf 532505)) (node (lf 13490512067) (lf 1116992771199516724) (lf 13490512067) (lf 13490512067)) (node (lf 9076870067985174806694) (lf 136347898544234) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 7453340371076686266388) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 83571339624459) (lf 909834889216999492) (lf 73735)) (node (lf 26941055131661) (lf 981868290106933272) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173961) (lf 8486457137089800208438) (lf 15101173961) (lf 15101173961)) (node (lf 958565) (lf 134701986283568) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 100059853537291) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1035940071326973992) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 8412634141893413404744) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 8781388844198808289288) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 1035944471856726100) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 900814490588217388) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 981901275455766612) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 738667311682322444) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 1035911484024356888) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 1035937872303685684) (lf 57729259970569) (lf 57729259970569)) (node (lf 58830516477995) (lf 1103492968507588616) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 101165136936982) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 7305703376888051138596) (lf 286731)) (node (lf 94569074278532) (lf 1035911484024455192) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 1026940568519524404) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 1103486372243030036) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900799099506311300) (lf 9329000488) (lf 891820485338775620) (lf 900799099506311300)) (node (lf 3288719399) (lf 1026915279751708712) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1035927978309894198) (lf 14295916691) (lf 14295916691)) (node (lf 66528440295513) (lf 134703462809670) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 126453166161984) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1035953265466703912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 9150593976835685220424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 909828288926007304) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 8486484153190006341676) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 8486529214475047567450) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 891789699013197836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3473789) (lf 828759099599880230) (lf 1335435)) (node (lf 1035923583015338118) (lf 1008889885857677336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738501) (lf 136347495776308) (lf 14832738501) (lf 14832738501)) (node (lf 2105521) (lf 1103472078994309146) (lf 2105521) (lf 2105521))) (node (node (lf 112711552835717) (lf 1035922481624170540) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 900819985864507432) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 981901273039798336) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711434936395595868) (lf 630578721601978376) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 83572884127876) (lf 109960491778120) (lf 83572884127876) (lf 83572884127876)) (node (lf 12013887643) (lf 1026915279751774252) (lf 12013887643) (lf 12013887643)) (node (lf 761933) (lf 954875278302806092) (lf 761933) (lf 761933)) (node (lf 3277089) (lf 74773770731528) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 1117018059967332359) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1117015860944126048) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 8781343814799604269076) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 918817895927611416) (lf 792726999885283370) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 8412634115505134338072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1958095) (lf 900819988146356278) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 1103478676869480486) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 125353386082356) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 918844280247222312) (lf 3557187619) (lf 3557187619)) (node (lf 135254830104726) (lf 123153758814272) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105593) (lf 8191029983444245594120) (lf 2105593) (lf 2105593))) (node (node (lf 10671562903) (lf 1117004865827602439) (lf 10671562903) (lf 10671562903)) (node (lf 105015575691422) (lf 954857684640202796) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967070927) (lf 9150611993433217990732) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 666609717644263436) (lf 3326251) (lf 3326251))) (node (node (lf 4362280977) (lf 136348502573176) (lf 4362280977) (lf 4362280977)) (node (lf 15503777987) (lf 116553870213172) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755017) (lf 1103464381204840456) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 8781532965983954173972) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 9328558120) (lf 108864000032838) (lf 1122439)) (node (lf 11068532857727317475340) (lf 9150593950447406153752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101173905) (lf 8265123229802647207990) (lf 15101173905) (lf 15101173905)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269))) (node (node (lf 139273) (lf 1035927979182309430) (lf 139273) (lf 139273)) (node (lf 11437512784544503578646) (lf 1008922871206674472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987383320) (lf 918844283602698312) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 5972893705) (lf 1117009263874179083) (lf 5972893705) (lf 5972893705)) (node (lf 15235342531) (lf 8043699245025388494892) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 9150593983432754987092) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 774702702281457688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 954875276826345524) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288167125515646877738) (lf 1103463281961631756) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457383) (lf 891795196571336726) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 909828290805055524) (lf 548899)) (node (lf 1026915284114751620) (lf 7379517368183718068248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 119855223881780) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291503) (lf 134700107235348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 106507) (lf 8456044555) (lf 1071964470836396100) (lf 106507)) (node (lf 4228243499) (lf 94566456066088) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 918844280247222336) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988130267224) (lf 16442523736) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161207443) (lf 136347495432203) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 126450951569448) (lf 136901614297241) (lf 136901614297241)) (node (lf 990912328639266970) (lf 9150611991234194735176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490073) (lf 1071957875511640072) (lf 3490073) (lf 3490073))) (node (node (lf 1812111373) (lf 1117015860944044039) (lf 1812111373) (lf 1812111373)) (node (lf 117111747322053) (lf 8412724198492798189612) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 9150621008329054142554) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 76972793987084) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3383707) (lf 882806693175001126) (lf 1597603)) (node (lf 26940786663461) (lf 83571339952152) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480269) (lf 918834384642506806) (lf 15906480269) (lf 15906480269)) (node (lf 1007735) (lf 134700510019610) (lf 1007735) (lf 1007735))) (node (node (lf 918828891648401546) (lf 1116987274916986924) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416622121) (lf 1026920777309929512) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 116555346772032) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105533) (lf 7231790284410349322248) (lf 2105533) (lf 2105533))) (node (node (lf 116558232961156) (lf 109959619084299) (lf 116558232961156) (lf 116558232961156)) (node (lf 103366039781530) (lf 94566456131628) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101305045) (lf 8412697194487219961932) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 125353654730852) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 900819985864507444) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 9150621013826612281444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 738671708655091732) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 1008889888475185176) (lf 909820590197129258) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8265096191712208519192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 8043699250522946633782) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 134701315325990) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 126453166161972) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 1026930672914726952) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 125352782102592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7010456377123196321800) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 981901276328181844) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 94565114052652) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051161) (lf 1117004865827848268) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506477) (lf 828747003226963980) (lf 3506477) (lf 3506477))) (node (node (lf 2617548835) (lf 83566373699608) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 126450682822708) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 1103473177297993736) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 8191264177221939052564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 112159514787880) (lf 122058139484248) (lf 1122313)) (node (lf 95119232770189) (lf 1026904286380720152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646737) (lf 981884782781349942) (lf 1646737) (lf 1646737)) (node (lf 8121147495) (lf 16443179112) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 109960223064128) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 1117009263874179112) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 8486457146985404858440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 747672311913824264) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 1026940568519524363) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 918828889097732140) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 9150611997831264501844) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 792710507210866700) (lf 3162431) (lf 3162431))) (node (node (lf 29140078338083) (lf 7822194189957278826520) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1035940071326974004) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1103489670241091596) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 882806692369694746) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 855774095059959844) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8264961083723387158552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285601153092) (lf 1117015860944044084) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110621361574202983892762670) (lf 1103472078725873686) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1155211) (lf 900814492534374444) (lf 1071965570348023878) (lf 1155211)) (node (lf 7449600047) (lf 112155286732840) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 1035937872303685696) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200461496) (lf 5460866824533992112136) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 136351858475160) (lf 8456585256) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869909) (lf 1035937873914544200) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 882780299661443080) (lf 3293467) (lf 3293467))) (node (node (lf 1279072873453092876) (lf 123154363039840) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853765) (lf 1008900882987483180) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 1117012562812010586) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 675621313871790100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 999900283486847014) (lf 1409359877)) (node (lf 57727649128487) (lf 8412616101106624823320) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 100062672191542) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 134702523777060) (lf 1007715) (lf 1007715))) (node (node (lf 647185) (lf 112155286732811) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 100064014286888) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005335) (lf 1026940568519524416) (lf 14967005335) (lf 14967005335)) (node (lf 1941725) (lf 8191020976244990836744) (lf 1941725) (lf 1941725))) (node (node (lf 10256524826167014998022) (lf 1008918473160097803) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956087) (lf 8264961094718503436332) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 981896877409255500) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 1117019159478976523) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1008906378532012084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 1117018060370149476) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 891813891221798932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 83572212711448) (lf 891809490222497840) (lf 13221666949)) (node (lf 11745452195) (lf 9150539907251877609496) (lf 11745452195) (lf 11745452195)) (node (lf 1695949) (lf 9150503894947532996662) (lf 1695949) (lf 1695949)) (node (lf 1728691) (lf 134701583761450) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 136348502523956) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 109959619084328) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972287513) (lf 136347898544192) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 6125057697579801018376) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 1026937269984591883) (lf 1677910037) (lf 1677910037)) (node (lf 5570617411) (lf 7822320301741961707564) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457348696) (lf 8412697198885266473044) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 6272631652368769122316) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 954846689523728408) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 918844280247222324) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757233557544) (lf 1103486371437723656) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3514795) (lf 1071938082557460500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 130854232637544) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 1116976278928293912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 9150593966940080570422) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1103503967247908926) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 116553870213131) (lf 1450129) (lf 1450129)) (node (lf 135802102669479) (lf 119853881704488) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 8412697192288196706376) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 765686709349597192) (lf 3162383) (lf 3162383))) (node (node (lf 101165338640532) (lf 119853881704459) (lf 101165338640532) (lf 101165338640532)) (node (lf 55530505183301) (lf 8265096202707324796972) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971973) (lf 1035944470984310868) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 101164465848332) (lf 3350935) (lf 3350935))) (node (node (lf 29139809902597) (lf 9150359763266782461976) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979639883) (lf 981901273039798324) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 1103464382010146836) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 6494001601647080685604) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 7453250307880231714852) (lf 286725)) (node (lf 88255274378863047984037892) (lf 981868287690702872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 1117009263874179124) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 1103475377126588436) (lf 15906676909) (lf 15906676909))) (node (node (lf 110511187435657) (lf 126452897726504) (lf 7453376426261984362564) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 918828887084204072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1026920779055136822) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 134703328591940) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 125351036977163) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 123152416636968) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 8412724213885960978504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 792708308187611144) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 119856096591962) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926681115941660810297348) (lf 954857687458938924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 1008926170412744794) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 882782499758440460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1071946878650351652) (lf 1335431)) (node (lf 127005875298467) (lf 918817891968090136) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980293) (lf 125352782102580) (lf 13758980293) (lf 13758980293)) (node (lf 17248936113) (lf 1103489670912180246) (lf 17248936113) (lf 17248936113))) (node (node (lf 5167751181) (lf 1035922479140667399) (lf 5167751181) (lf 5167751181)) (node (lf 11745452199) (lf 126450682724392) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 1026932871938015296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007709) (lf 7305541231908302716936) (lf 1007709) (lf 1007709))) (node (node (lf 5704687637) (lf 1035937874518523976) (lf 5704687637) (lf 5704687637)) (node (lf 12819259563) (lf 918828887084269612) (lf 12819259563) (lf 12819259563)) (node (lf 794717) (lf 8265096220299510841420) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 909801897425715208) (lf 3490077) (lf 3490077))) (node (node (lf 778271) (lf 1035953267949748324) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 1035922479409578028) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 1035951066711900256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293515) (lf 828747003763834900) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 83567178874891) (lf 891803992664358950) (lf 2483200005)) (node (lf 57727649128457) (lf 7822338305145354944536) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695947) (lf 8265042165009354391606) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 134701180977188) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 119856096297012) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 125351036977192) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577519767) (lf 1035951066443415616) (lf 16577519767) (lf 16577519767)) (node (lf 14093884496544902529118) (lf 7305586267904576503816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615582834835) (lf 1035940071326973963) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732696719070564040734) (lf 819749698637578284) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321435) (lf 1008918475173527628) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 7453151215494289850380) (lf 3195179) (lf 3195179))) (node (node (lf 794649) (lf 136347495776267) (lf 794649) (lf 794649)) (node (lf 127007083520195) (lf 100064014286900) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 16442679400) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 855765300040679444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 94560953106443) (lf 107764488273988) (lf 188423)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679561) (lf 954863183674900534) (lf 1679561) (lf 1679561)) (node (lf 958549) (lf 1103503966308384816) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 918834388602028086) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 112157300195368) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 8486421118188385828936) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 6272640657369000624136) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 116555346771979) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 9150485875051465343020) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 8412724220483030745172) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 828753600296828940) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 83569997578264) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 109958276907060) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 134699301928968) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 7305766419586253045782) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7453277329477995986980) (lf 548875)) (node (lf 125355869642914) (lf 83569997676568) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 1035947767908483124) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324303) (lf 1103489670777962516) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900803497552822404) (lf 136348502523944) (lf 8781541999571487998020) (lf 900803497552822404)) (node (lf 4228259887) (lf 1035922479140667432) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 1116992771199942710) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466164312) (lf 1103512763877933126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 9060565056) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 125351439925288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867210) (lf 1008916276150272072) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 101164197281800) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 1035951066443415563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 981879283881033772) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1026940568922259546) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 8781541968785162420236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3506557) (lf 7305703377987562766374) (lf 1597579)) (node (lf 1035927981061849222) (lf 1026904284635594776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480325) (lf 8456585268) (lf 15906480325) (lf 15906480325)) (node (lf 140753462198448) (lf 134702523695130) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 774698310208405636) (lf 94565113888779) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 918834384642424872) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1008922871206674496) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105589) (lf 5534689829625983565832) (lf 2105589) (lf 2105589))) (node (node (lf 954846693886673028) (lf 1117002667811340360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466222563498) (lf 1035922479140732972) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305051) (lf 9150539935839179931724) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 1071931485487562760) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1117018059967332363) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 94566456573996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 123153758896224) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 828752501322055700) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 918817896196046872) (lf 882806693443436586) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 8486421091800106762264) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13893198023) (lf 9150485880549023481910) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 134702523793446) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 125351036878859) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 954873077803057192) (lf 3557187603) (lf 3557187603)) (node (lf 135254024700054) (lf 1035953265466703936) (lf 135254024700054) (lf 135254024700054)) (node (lf 17249018081) (lf 675614717875765256) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282175639) (lf 1117004865827602443) (lf 12282175639) (lf 12282175639)) (node (lf 4362592305) (lf 981879282807078956) (lf 4362592305) (lf 4362592305)) (node (lf 14967070879) (lf 1026932873683042380) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 8781316788803793485836) (lf 3375405) (lf 3375405))) (node (node (lf 6510092313) (lf 136347898544139) (lf 6510092313) (lf 6510092313)) (node (lf 15503843527) (lf 119852807749684) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 1103466580228128776) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539291) (lf 891794095985967124) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 4295294987) (lf 1071965575314260038) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1008889887871205400) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1679505) (lf 8412697182392592056374) (lf 1679505) (lf 1679505)) (node (lf 2007253) (lf 134703463465030) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 100064887128118) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 1026937269984591912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 8043735289215570313288) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 10330573011789929414664) (lf 1117009265149542484) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14161633475) (lf 8265060173910305767468) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1008922873220038740) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 8191120057635816423436) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 774702703086764056) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 981896874993221684) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176132714901618730) (lf 1103464381473275916) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3309929) (lf 82470352125974) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 101166076330020) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 7527091320773662916632) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1026943867054456884) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 1103503964429336596) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 9329164328) (lf 909835983359918150) (lf 221195)) (node (lf 7449468971) (lf 100059182432296) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 954873077803057216) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477940) (lf 134706147213400) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013756563) (lf 136348770959424) (lf 12013756563) (lf 12013756563)) (node (lf 12416630936) (lf 1117019159478976552) (lf 12416630936) (lf 12416630936)) (node (lf 999919527894007962) (lf 1026930674659786824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 855758701897170952) (lf 3195163) (lf 3195163))) (node (node (lf 172045) (lf 1117015861950873696) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 8486511174787770613804) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1035947769519194202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 999876090070286348) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 7527172385566955733016) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 954863182198341686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1103473179177041956) (lf 974947) (lf 974947))) (node (node (lf 918828891447050372) (lf 94567329153068) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605737) (lf 1035927976698888232) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1117009263874179136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 7305577260705321746440) (lf 2007277) (lf 2007277))) (node (node (lf 116558434312324) (lf 954875276826345483) (lf 116558434312324) (lf 116558434312324)) (node (lf 104465551409306) (lf 7379517379178834346028) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305037) (lf 8486484170782192386124) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 126450951569419) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 918834384642424884) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 1035953267077333092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 738671709728833556) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 1008889888743620632) (lf 101166881636400) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 8412670144302153367576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 8265060179407863906358) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 1103512761730449446) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 9060565044) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 1035937872303685672) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1117019159478976576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 7305604282303086018568) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 1008922873824018516) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 1116987273641459756) (lf 5033730115) (lf 5033730115)) (node (lf 6510338141) (lf 112158642618444) (lf 6510338141) (lf 6510338141)) (node (lf 3522861) (lf 7305604284502109274124) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 83567179005976) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 7114063924) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 1103475376321282056) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408225) (lf 8781559987581718446100) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 116557292929064) (lf 12348883032) (lf 40134926082057)) (node (lf 103915728511141) (lf 9150620972045170425880) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843345) (lf 8412724203990356328502) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 134706147819630) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 109955995140107) (lf 1187981) (lf 1187981)) (node (lf 105015777091751) (lf 116556688949288) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 954873079279550536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 8781397851398063046664) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 1026940571136852058) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734143692867) (lf 9150503889449974857772) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 1026937271729553492) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 882806691430170636) (lf 3244351) (lf 3244351))) (node (node (lf 55528894275619) (lf 8043555118842196099096) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 112157300195380) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742765) (lf 1103490769752735756) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 101165405372442) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 891802892078989348) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8412535036313332006936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249052438445024641036) (lf 123153758814260) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911055) (lf 1103473178237517846) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 918828887084204043) (lf 1071965570348154950) (lf 1269899)) (node (lf 11879702699) (lf 116553870114856) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076821) (lf 109958276907072) (lf 51133264076821) (lf 51133264076821)) (node (lf 1040507) (lf 5534653800828964536328) (lf 1040507) (lf 1040507))) (node (node (lf 3556941843) (lf 1008916277022687304) (lf 3556941843) (lf 3556941843)) (node (lf 16644513944) (lf 136347898544168) (lf 16644513944) (lf 16644513944)) (node (lf 6241869901) (lf 1117002666804592712) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 882780300735184904) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 123153758814219) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 8486529189186280128556) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 8486529217773582450784) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 8191029990041315360788) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 83571943604235) (lf 101166210678822) (lf 2483101701)) (node (lf 57727112241161) (lf 8486403077401597247512) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 1116992771199598646) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 101166076616740) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 116557292929076) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 109955995140136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14161600663) (lf 119853881704512) (lf 14161600663) (lf 14161600663)) (node (lf 1941693) (lf 5682272789415183171592) (lf 1941693) (lf 1941693))) (node (node (lf 10256632912558071889926) (lf 1008918476045942860) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823350956079) (lf 8412535047308448284716) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 8412724216084984234060) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 828743704692031500) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 1117019160754192486) (lf 14966841503) (lf 14966841503)) (node (lf 12027736542807803314182) (lf 1026920777309929524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071983720075411622) (lf 1117019159479009382) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178841) (lf 101165002588180) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 1116976279532273688) (lf 96764003287088) (lf 13221798021)) (node (lf 783720904639398026) (lf 954846692342661144) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101190345) (lf 8043735279319965663286) (lf 15101190345) (lf 15101190345)) (node (lf 1108019663920054450) (lf 134702523875376) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 136347495333899) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 954875276826345512) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865689) (lf 7822338331533634011208) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326211) (lf 6493992579054663139336) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 1026937272601968724) (lf 13745439023113) (lf 13745439023113)) (node (lf 97322144410151951708749891) (lf 8265042159511796252716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321437) (lf 8486484175180238897236) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 828752500785184780) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 981868287690604568) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 954873077803057204) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 1103489669972656136) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 7305604289999667413014) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869319544422404) (lf 123154631229480) (lf 882809986475393086) (lf 79791760605869319544422404)) (node (lf 8707709976289488486564) (lf 94561490010152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 1008906380545622070) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 134702925938750) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 116557561364544) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 1117012562409111592) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350227) (lf 8486484168583169130568) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211535) (lf 8191120055436793167880) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 119856096428122) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042054213) (lf 8412670155297269645356) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971941) (lf 1117009263874359380) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408193) (lf 7305766414088694906892) (lf 3408193) (lf 3408193))) (node (node (lf 55528894308389) (lf 83567179104280) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 1008922871206674484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 1103466581033435156) (lf 1941733) (lf 1941733)) (node (lf 3162479) (lf 828753601907441700) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 765702103586127908) (lf 548869)) (node (lf 125905692565667) (lf 1008889885857579032) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 116556688949300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 1103478675661520916) (lf 15906480301) (lf 15906480301))) (node (node (lf 684626317392527492) (lf 126450682626059) (lf 891820484265033796) (lf 684626317392527492)) (node (lf 1433647) (lf 954857684640038952) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1035927976967716918) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 1103512763743715396) (lf 2023607) (lf 2023607))) (node (node (lf 10134659219) (lf 125353654517824) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117015860944044072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 8486511190180933402696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 855785093397463048) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 1026943869403299936) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342723) (lf 8265123224305089069100) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678058756990325784612) (lf 9150593986731289870426) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391811) (lf 7453376395475658784780) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1071946878650482724) (lf 1597575)) (node (lf 127005875364007) (lf 954846689523925016) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738507) (lf 1117019159478976564) (lf 14832738507) (lf 14832738507)) (node (lf 1958065) (lf 134700241453078) (lf 1958065) (lf 1958065))) (node (node (lf 81000834017446539126980612) (lf 1035922481355735084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 136347495333928) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 112157300195392) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958557) (lf 7453115184498247565320) (lf 958557) (lf 958557))) (node (node (lf 117108257235091) (lf 1035937872303685643) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259547) (lf 954857684640104492) (lf 12819259547) (lf 12819259547)) (node (lf 6241820749) (lf 8412670172889455689804) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 909801898499457032) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 125351439925259) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 9150620983040286703660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214782563847118798886) (lf 9150621011627589025888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 7453178241490100633620) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 900803497418096664) (lf 91266445148198) (lf 4630683653)) (node (lf 10920688686960707141640) (lf 8043699234030272217112) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1695943) (lf 8412616117599299239990) (lf 1695943) (lf 1695943)) (node (lf 111830139851395718072385586) (lf 134701181108260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187975) (lf 123154362794036) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 126450682822696) (lf 1466419) (lf 1466419)) (node (lf 135254830104774) (lf 123152416636992) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529086) (lf 7453160220494521352200) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893331) (lf 112157300195339) (lf 10268893331) (lf 10268893331)) (node (lf 12819292335) (lf 900814488306450476) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 8486529206778466173004) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 666609716570521612) (lf 3244331) (lf 3244331))) (node (node (lf 532497) (lf 136348770959466) (lf 532497) (lf 532497)) (node (lf 127007486189767) (lf 109955995140148) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 1103458883646619656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 882786896731209748) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 94567328481320) (lf 107764488405060) (lf 319495)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758963857) (lf 9150539923744552026166) (lf 13758963857) (lf 13758963857)) (node (lf 958517) (lf 134701986414640) (lf 958517) (lf 958517))) (node (node (lf 139277) (lf 918834388870463542) (lf 139277) (lf 139277)) (node (lf 11437260579116744491030) (lf 1117004865827602472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900407449987481672) (lf 918844282260521032) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3383707) (lf 6494001586253917896712) (lf 3383707) (lf 3383707))) (node (node (lf 1677893641) (lf 116557561544788) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 900814491930394668) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 8486511196778003169364) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 7305658327697637818380) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 1116976278524985368) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098123517960) (lf 1117002666804314164) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 109412288176133265261609002) (lf 134699302060040) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 7305793441184017317910) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 792723701350400036) (lf 286739)) (node (lf 1026915284114751620) (lf 1116976278525083672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 119853881704500) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324271) (lf 1103490770289606676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900803498022609030) (lf 136347495235595) (lf 999906875724726340) (lf 900803498022609030)) (node (lf 7449485359) (lf 94565113888808) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 100064014712886) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583272) (lf 134703731114058) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 7114063883) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1117018059967332392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867162) (lf 8486529204579442917448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 999900281473581064) (lf 3293463) (lf 3293463))) (node (node (lf 221205) (lf 123152416636939) (lf 221205) (lf 221205)) (node (lf 125907840311491) (lf 9150566939844758159404) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260036) (lf 9150612001129799385178) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342661) (lf 909804096448970764) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3539325) (lf 792724800862027814) (lf 1335443)) (node (lf 1035927981531652230) (lf 83569997774872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931085) (lf 136347898544180) (lf 13758931085) (lf 13758931085)) (node (lf 958563) (lf 1103489671180615706) (lf 958563) (lf 958563))) (node (node (lf 918813498284261508) (lf 94567328989228) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 954863182198259752) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 1026937269984591936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105581) (lf 5682263782215928414216) (lf 2105581) (lf 2105581))) (node (node (lf 116558434312338) (lf 1117002668079775816) (lf 116558434312338) (lf 116558434312338)) (node (lf 104466222563482) (lf 94565113954348) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832853205) (lf 954875279644983372) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 1071931485487693832) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 1117018061242564708) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 1116987274044571692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1117015861346893920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539277) (lf 7231862348601457147924) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 101166478983210) (lf 11074084997)) (node (lf 1400875) (lf 9150503878454858579992) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 900819989488533558) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 1103490771497566246) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 125353654517812) (lf 1302667) (lf 1302667)) (node (lf 3691405331) (lf 981894675969933352) (lf 3691405331) (lf 3691405331)) (node (lf 135254830006422) (lf 125351439925312) (lf 135254830006422) (lf 135254830006422)) (node (lf 2105569) (lf 6125012661583527231496) (lf 2105569) (lf 2105569))) (node (node (lf 100615985488019) (lf 1117004867103031372) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028272) (lf 1008900880973955116) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1035940071595622476) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 7305586270103599759372) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207314849808) (lf 136348771008632) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8486430125394151096454) (lf 123151745286196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 1103472077786349576) (lf 57731273269289) (lf 57731273269289)) (node (lf 3211615) (lf 891794097059708948) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 111063023157322) (lf 1368199)) (node (lf 97318390292645) (lf 8486529178191163850776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 8486484158687564480566) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 134703731900490) (lf 2023543) (lf 2023543))) (node (node (lf 401425) (lf 1116992772206690358) (lf 401425) (lf 401425)) (node (lf 11437512784544503480342) (lf 1035944469373550632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52233044189259) (lf 8265096218100487585864) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260681) (lf 747672310840082440) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 116556688949259) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 8412634126500250615852) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 8486529211176512684116) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 765688909446594572) (lf 3424567) (lf 3424567))) (node (node (lf 29139809902627) (lf 7379472332187444281368) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490495625) (lf 1008918473160097844) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1103472078054785036) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 828753601236353050) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 101166076461092) (lf 1106053)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1035951066443415604) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503584176538449985582) (lf 134700107366420) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 352267) (lf 819749699241558060) (lf 999907975236354118) (lf 352267)) (node (lf 4228243495) (lf 4295393320) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1008916274136809536) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 134705073422430) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 9060728896) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 126452293746728) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 1035937872572366920) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 7305793433487435923464) (lf 3244315) (lf 3244315))) (node (node (lf 761877) (lf 1117015860944044043) (lf 761877) (lf 761877)) (node (lf 112713432342661) (lf 1008900881645305900) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099008066820014244) (lf 1117012562409242714) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260743) (lf 828744804740546580) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3441023) (lf 909828290939273254) (lf 1089541)) (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1008906378532094006) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1103475378200330276) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 4295393291) (lf 253969) (lf 253969)) (node (lf 26941055115281) (lf 100062672109608) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098999269653250196) (lf 116556688949312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 7453151213295266594824) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 954875280517398604) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 7527091331768779194412) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 981896876067078220) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 126453166194790) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 954863182198259764) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 1117018059967381604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 828753600833699860) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 1026904286984699928) (lf 101166881767472) (lf 13221601413)) (node (lf 11745468587) (lf 8486457120597125791768) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 8412634131997808754742) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 134702523826218) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 7113965579) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 109958276907048) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 136347495776320) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 693629115311538184) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 1008922874092453972) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5570601027) (lf 94566456229932) (lf 5570601027) (lf 5570601027)) (node (lf 6510338137) (lf 1117004866230616140) (lf 6510338137) (lf 6510338137)) (node (lf 3178801) (lf 7453178237092054122508) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 900803493189976088) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 136347495432244) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1103478674856214536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 81370840498196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364520) (lf 130854232637528) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 1035911485635477528) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008919579920498832) (lf 8486511180285328752694) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523800679) (lf 1103489673596534846) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 112155286831115) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1008926169741606952) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 9150539933640156676168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 828755799051681800) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 1035947767908483083) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412128323) (lf 918828890439909420) (lf 46734412128323) (lf 46734412128323)) (node (lf 1035953273856082082) (lf 1035944469642133588) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 891813890684928012) (lf 3277119) (lf 3277119))) (node (node (lf 29140078370853) (lf 8264916047727113371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829040083011) (lf 1117004865827602484) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315693645) (lf 134699570364428) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 7305793443383040573466) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 891802893152731172) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 819738702179123224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285601153036) (lf 1035953265466703924) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 1103475377260806166) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 918828891312324652) (lf 111057654448202) (lf 1400971)) (node (lf 11879702695) (lf 119852807651368) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1117002666804314176) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 5682227753418909384712) (lf 1007723) (lf 1007723))) (node (node (lf 3556974613) (lf 1026930675263766600) (lf 3556974613) (lf 3556974613)) (node (lf 12819341467) (lf 819749693805723692) (lf 12819341467) (lf 12819341467)) (node (lf 761947) (lf 109959619362888) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 891787498916200456) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 123154631475296) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 1026915280154820652) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1026943867457142880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 675621314945531924) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 83566373568519) (lf 1071957877524906022) (lf 4630585349)) (node (lf 26940786647049) (lf 900803495471939608) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 7527172402059630149686) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 1103489671851704356) (lf 1007667) (lf 1007667))) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 11215908654132681310224) (lf 116553870213160) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716423) (lf 1117012562409111616) (lf 16577716423) (lf 16577716423)) (node (lf 1810621) (lf 6272568599774962565128) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856673923078) (lf 1026932871938015243) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956063) (lf 8486322023603420708908) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451359) (lf 8486511192379956658252) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457321) (lf 7010429357724455305228) (lf 3457321) (lf 3457321))) (node (node (lf 999903581552459926) (lf 126452293746699) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736546106405347334) (lf 1035927976698888244) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108012517094375590) (lf 126452293779558) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227993) (lf 101165002719252) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7231862348606289805445) (lf 1116976279800709144) (lf 104465953390654) (lf 7231862348606289805445)) (node (lf 1417261) (lf 8412697165899917639704) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 8265096208204882935862) (lf 1695945) (lf 1695945)) (node (lf 2007157) (lf 1103486374122078256) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 136348770959412) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 1008918473160097832) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 8043699260418551283784) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 828752500516749320) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 1035944471588290644) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 8412616112101741101100) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 981901274113589332) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 7453223273088327909388) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 1008889885857480728) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 1008916274136809524) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930564976683) (lf 891787500862357512) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 828753600967917590) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869320014209030) (lf 125353386082344) (lf 891817185730150462) (lf 79791760605869320014209030)) (node (lf 8707655931444491223180) (lf 819749693805658152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 8486529194683838267446) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 1103490773510832196) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 119852807749643) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 119855223881768) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350171) (lf 981894677043822664) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 828759097586614280) (lf 3244303) (lf 3244303))) (node (node (lf 101165338640520) (lf 1117012562409111563) (lf 101165338640520) (lf 101165338640520)) (node (lf 55531042086981) (lf 8486457131592242069548) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 116556689129556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 7305793435686459179020) (lf 3440961) (lf 3440961))) (node (node (lf 29140078338053) (lf 900803493190074392) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291179273090748661770) (lf 1026937269984591924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941709) (lf 1103472078591655956) (lf 1941709) (lf 1941709)) (node (lf 3244399) (lf 747687705076613156) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p38842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd648ec5171a2e2030a8a6c291229947ce07d91eea3e31e4c3d0c8210f4147be04f829d01c1102e050840a8df7018c06186fb103e1ba403d8005042947b616180e08f2b030c37d86ff103e203c374879500f2001c1dc51eb81f647a2207c0a1081d47a6037829f01c1472e15691caa3cf0b9439c51e585ca45d28f1c039014d1c0e06187030fa6200c30c51d581da10e48ea51e181da10fc2cf91d48e0b1c1406151df8d860d1209dc06302c204ea8eec1070265476e06480db058947662f08400a3af0b8c11451d5848a0f7436ac0630da91b6e36d83bea3a71bec0614215842a0872405c8271016191a8e8c063046a00f403b51cf8dda1d6a8e6c16101d608e41458738a39716d431051c980c600fc1f18078a38f0d3415f51578d86186239cc06323021f4c39c821b001e00148ab518180c61bc43879180a2e345c410f51c580c6058409f477790021dda8e1d17d0e2d1bf600a80c30dfa1b4a3a4c7d30e911e36407878ca383076c14051bf820e46523cdc77b0f351bd637a80c2a37b015413991bb83b6082a8dcc6ed0df1451e03791469b17362c1fc8d4684a3025c12851a98cc246a28dbc4470b7146d602c812aa36703cc13b82c4a2b3026c079827722b146c68d88a0d0242300a8d8c11f024a296236cc749002a1f4c36c51af853e08a28d6c68f23571aac409882710491cfe403873e8d23198423d84dd0a361a42371c6e30f71451e14f9146a35319c434747c5904e1f128d3c6750d1e0ba411d834ea34b45f43a351a385624686304862c902b205c40a519f8e06030a3dac8270f6920c641988312265467622580e0a337115c2a746df81e21b7a8ccc1d90415465e03580f9010d465603681b905ee055a3a2c25301861bf43a24743903e1d0a8c9c0f1010d46460eb85a304411cd640787348ddb203c376518580ce08e48c2518f80ca04ea8bac06522e9463633382db22621a3a3acc7450eb20aea8c2c03b00ed1bde41086f6a297452c15d50bb8c8e1aac85d88088d931b9c36451798cc21b9c899517390421d128b8d1790e691cc603391848deb1bec40f86f48dbf026c8b846db8f36030c36f87048da31cc439c86d10db61ba43cc9172a3171bfc06146d581861bec37f86d10daa1ba43ca9173a2e601ea8c4c80f0f29461e39c87d30f3146160eb821ca3070d641e0518180ee000c09c475990421d628bfc0a1088a03828bdd17b018545de8bb80c2a2fb203c385517b8e1645e640786fea2ef1c048758138a2eb030c37f86d50e1605023aec6db0eb945ce00383ba965b182c5964707903e1c1a8b8c04b01594576032915ca2df019401e80eb02c245b603b914981864524374516b855601bc17a82288e33200438c516987d20eaa8a9d1530e61459e0d38138a2cb0aac1865163903e1cc28b0c06b010d1c5641087148f23207c3c8515f81861c5437ec8210df94576081915b81861bfc36a870b0275456602a80ac8e1b1c344008736a2af04e403b91558e0e454e40f86e8a1c3028487051518db61ce28a7c8350fe7209c3f942158e72030c36d8702841b083400e8214a29b075c10d514b81861d5c8a4c81f0df5451e0ec8228811b01ac046514580de0aac0ec822aa28719c436390b10d19450600f913f8066082a867c051219d44f633b913b8d8e1b9e41886e71047208c35550b38ce242ca3b8c66d072614dc25746e58dca1dc289cc1e303ca1972348c4a50f721a44371c6e3103544de0a6830ca26b19cc2e5868ca26719c4890513190261d8641387608dc32054370877f069d44be158834ea25b2e84895c6870d2b19a43658694a253438c01a5127972607245a851258cf21b223b5c8330ed5448e2ad87b5104e1f52890c69d0d91447e41888330ebd439616e87638d5643943b1511d8cc21a42406c80d0c8d1ede40b87b68e271b8c38947c390661f0a88dc6690d291dbe370876f05d54466197833105ae097288bc8170ec5445601780310aed444e0f482a904b94446152825ca21f156c40a88170fad443633c833b05d1442e00d8031075144260ee81db0665441e1978333220b027c0ed82a704b9440e26084b90231440603580f7010d435e1b390d6a1ff02842268367081d43f6083812aa1f72b7469685d31a4d1a6e366869aa1f304ac0178210a1ef0aec398881f0ead43d619b8332a1e70324066854ea1e319fc34c4773903e1dca877c0710d060f3a876c79721d7200438650e981a6036401a50e78d561f84872c8171051438e0ee81df0cb9132634184c900e211341e750e1889e103a86fc67f0d29437622b80e0a1b7194432b84caa1b301ac07b808aa1af02842268406899f133c32984c8a1ab157c2ae86c0a1a7132c264868321a1431e0508361218d4346223807107d20d7c1e750cf80d603e41f7808aa19b11242a750cb80d6111c1f683cea19301ac07c83ef0111431e2128445080d4316355834f104a209c3be50c38cea138c34850c1897605ea85fc51d0d420fe42f984f3217b1aac3e190bb9066208a85cc6610d1e161485bc8130fbf209c3ef426984d21d463558751100e20aa85ac5350d8113ee350853d09f610f436244718d4214741fc84f888bb117423880e0a1671a3c36390b1902242be4198830a15b045c0c650ab8cae194c2df85b9055a08a2854c6610cea1a42853c489091600d2852c1e1054a08c2346c6610d19) (ReplayFast.packedGroup 6 0x4a9e1dd92a5a3ea01ea415c065105643b40a052a3851a0d341a052a18cd6084294fc03f01da09141f1807aa53b03a420a8043014d4a6e01f83d707764a668fa8078a52f012c0575295804606322a5c54b2527123428645078a0e42b2948c1ad05ca04e2947c48d0a5a1514286528d8302055a3acc2610eb116c62d585b10cb94a2e2bb865c86d30dac1b4865ca2a7454c10e5289a3fa0ea2943c447079d10ce24284ae84f309e421952858d2a0c728d2d1a504a94a0e23d84f2a3a3074c8e8915304354a063b182dea4ff01b40dc80e0a4fb0a84162518780b2461a93dc1bb02ad49e60ca8f56a48b03dc922527782e6465400d9160a48b01349225275a2fa04fa939c173220118a631586290d8149c62b28588a4df0a548c5526d81be11da935c5370d8149a61a582d10665499e15081bd23ad49960de90dca4c712143b8526186a60ee292fc05d075148760dc806d243949768fe83aca4b70a2c2ce8614a1bb0abc86e52598a6e12c292bc2db0ec21df41a75255a1d61b5a929c44708ed46163749184a4a303d421880aea49f0d7c1d4524d85c60d2a925c213249300cc1d550f78516167487b821ca48f1cec3cd83bca48b05d48b05243804a082a920c75d057d48fe8718212a47b454c8a6523b834e474a91cc6470ebd10ce21980b0a46f06e491ac10702ad48ce0d38103231d48c62b290b8a45f0abc13fc45501c109ee13f86bd04f548b61f69200a45743ac8c75229a1ce1622913d14d0e1a459a912c0f5085e02c2907c35f07591d6614481d50eb2094a8fec36506c619728f1c07723c345548b351d9855e0d2a8eac07723a71ba4383918e8e5f1dac3af420384061cbc3a351cd809a45828e3c8090fb2156a8c8c73721d605028c3c10702e204aa8c1c16122cd45e607a80aca2e31a1c188516f8d0e0c22187d17d02810c1e1838655061d455e8c383baa287040c0a046ff80de1bfa892c44322ad1bd604986f4842b019c10a50f980ce45c2364c69d0d9143c604c91d4a1bf0a2c8f046d180d21b42859c1a122dd132626484ca90670a348e3482f81324762416c069232120ae21d918290531a748bc48278d3a42ca412c66921e1208602c90f8903f0684907481780e247f209dc1a10275203e0d091cc901b024c8f1480780b2082a402c69d2285200e34e912480f7018c03d407780c601da03ec06300f901e6031807880ff018c03f45ed8d3e17b22f4c69f0bd117ae34f85ea8bcf1a7c2f345e58d3e179227bc6a109ed13ce35084f28b0f198c2c345898cc6162210dc0670435029e04980a684a7025c1294185812a06121dec06907790eee03483ba87ff02641ff43b980d20ee21e0c06907810efe03483be8443019c110421d80ce087210fc067043d05060328140827b019409e413f80ca04fa09cc06502710ff604c83fc85bf199c16f42dd8cce0b72170c66705c112a633284a8894f199425344a58cca129216dc66705b5095604b825488030264200468f8cc21a3a362c69d0d8913e635084f889eb1a8427a46938cc21a4a251c66509451b1e34e86c68b17198c2c545838cc6160a2c2c6630b091ff633490de810f01b404347f7902e20323f0c8170fc11ec641387b086bb209c1ae47a7904e1e9a3a7c8270e9d1c7e413871e8f7f203c3df472f901e1cba3edc81f23a51e7e40f87fc8f0b207c3cf47838f0a1e0a3b4c7850ed11d563c287548e831e143a047278f0a1c9a3ecc7db0fb11f2e3ed87ca8f731f6c3dc47ad8fb61eb2392c7db0e491fc640387f68fd7201c3f547ab900e1eaa3cec8070f391f8e40387e28c8f20cc32347e990661fc23bdc8330fd1120e3bd848290031dec40247ef8ef61fba3c7c77b0f1d1f4e3e988028fdb1f4c3f647d190021f423e0c8010f811cae400872a8da72084369478b90421e2a396c8210e591aae41786aa901320b435547b1904a1aaa3c3c82b0d551b7641486aa8c8f202432344838f62120a1aec78706b9005636e80148daf1b5c00a46d38da60052911c1a905260d028a6c0672299459e081806522cd4886078804b22c146be03791aea227027c8895111813e444234dc6690d35101e0508406816b026c05a40b1813602c22c8c66b0b2108a6037822888130284204440d81421032118c06f046108b6037822c845701bc115422f80de08ba12ec09f04b912c633684b0879f01c41e7415780da055a044c06b0111023e035808e815f026c05740ad813602b2059c09b0165163e335858e8b2f19ac2cb45938cd6164a2cac66b0b2912de33684b6896719b425944af8cda12ba25ac66d0969022e035808a8d3319a434c46978cd21a5a856c09d2159063604e818ca37f05c48df521f8cfa1a5286cc04f21b1429603790a4a43b0abc8ce518581da461290dc60704f948660c8818f1e89485e14680ef069a0ae28c9c04b00da464a90ac54f242712342895211a3021de63e98778a203013c8804087809a021a907c0ff02b604e2906c031075d482e04e81b723ad48261f684cca40f00cc1d7520582961332380c3c90999030e061870110021f442a051cb88aa472a864c0512191480e1548620a40301ac027808aa3ff1c04061519382e6464a8fec0fb23f7111c07051d781f61c2e22480e08deb1bd4053408782de021a37fc0630186018c37f880f0e16475c09c51f987f22b3a8fbc09722e947d63c886e8a3b3)) (q (ReplayFast.packedGroup 6 0x4ebe2b38582a75b1a1c265537b8c6e18e49bd53ab8ce21a329d4c56d0b1d26362c8858f00ba26329d3c5fb014a4e963c387ab08454e8e34384c689e7146429d84f2a7430e2c1ce8034a41b006c906539f8bf207e415a826c816b015c05a539d8ada0f242df5153a2a601ea9cdc66109be149495f53998cf615a485d5397805608a29cac7b9094525262fd89489f4b3e940c88f3ca7270b743b4881d22394e462f988aea71f14ac28f8938a71b026c00c809f00560844141538b8b0a4e263f18764a70f0b2408f82dca70b0b2416e47018d061c02381c43d0e054e0e3e9919e937f26fc3555381a70207dc1008882a70321ac0fc88cea6ff159c2c24f519ea206447a8809b013e063c79c52dd8a42198426a88090dba1ee496e49498bea25229bcc47b09492306050809d0a5e4de2428c8c11086049442848c18242047c460537d87f217aa9bdc4a505ba1eee3b487baa6f3121c289537780324dd6015820aa6e700e403b5371a5420a0a7d1c7870fc6160a7a8c09b013e02747a881951f454dbe3f885e6a55310e4954536d8ada19729b5c28326d300649b3c02b04214d9696785e68edf1dbc41b53578ed24d5a9b1c029003204ca9b0c53b09e94d7e050809d24254d7601c807923722032371c6e309494d6e3fb8836a5c74b8c36e535991a2128a9abc81d0d1d4d5615281e104554d4e1f182430afe2b4a9a8d1c922aa04e29a7c29f268d4d365768add06f62b3289ec69d0bea182c89e41e783ce07a432e534b8cba07a41995349812e0a248cf534783b208aa9a2c43906b20f048f88400a68710f41ac85a307814d062d183bea67f1024207853125ad4cf6122903ca6770a5c0d8918aa673059409f48319062204299bc5cb2146411c2d19098a16f42dc3475335891e12fc1b5865ca6670f0c01a52a580da4a92998c5670b114cbe99080e1013a0cca996d29907714cae7a381651e614ca618a8696a54b01c426742efa54a0efa173c2e70c720bba993c05902614c962da8230a64717841ff46178bc2185a990c09f054e038298fd0c71e894c761558228a6370f8498cc49f09d14c5e07f81031e65456e032915aa62b017401a531383aa099412853118ae61a1432e52cd8882166c1dd517b889a4b323ebc1a122f604fa3eac5210ab61f543eb87b5102a12a425283d50c6e1a32987c24f06594c3607980b08eff445c3bf530b815e0a02984c5650b0920ee3ec883aa60f14cc36053058a6612ba09ac6810d3104be09a801b025d4bee32b858ea5d7121c3b849bb854e0d2a4b0c487095d107620e89bb0d962582966c367079d26fe393819a936b1f843fa43b18bfa1b021d3c3a7003e0ec24d1c6cb0d8126361b083a892ef446c328859092c310743fe89ba928b0b243b482da91a31ee440447238a5e121c258441d91a2204c4df91a9083a1c8c4d148d1883a268c3f989b5115317c4961471f8f6a1f7c2c1864109451c76293837f0841107620e898d0d9e234440987c5083a263496685fd0cd61b0438e88d110261f1420e898d0e3e25144b089bf0cc21a7419b87b1115217d44da4961a59a147c294897725f6258295ec48709691c7e29588d1102a26fc330869d0dba17cc4da441d91a2204c3e2871d0f4e10744b0871f0a42025404992bd033510764df80950132024c98292eb25da25dc29784b506e60e7c20e8944a60b145c28c852312ee251497dc487124f0e7c25a48d1a5f6249c4df867111a2263426f911ca60717d42f4c8230fd217a2980c14d25ff1a1c26852fd8d0e0c2a97dc8d1131a1c744df8671223a13544b092f987324bbe24284b291a311bc46842eb85920cec17548d1937e19c449388d122394b163c387f10bd50d8e32b85910b1e01741b183a891a31c7426c8961110f14cc3a6c48509611c863f4874c8e3b1c74390852912c11c8e2e988868e431c844bb84870e3a145c4df86710a562514391868f095e1dc41cf89270ba2268a391c71d0a56251433685170d520264049809710261d3c3f992c50e461b0419b88a904d607b44da92c30bd6268c2b18725873e1652391c71d0a4a1b3c4c647218a3e1c7608d80950126066c39189770236025404c87210e3a1f0c88b84f90c8a2342391c723023626fc330869d10121c9497752f7a5d21292391c5ef0e46263429692f9134619ac36792f70d814be62f889b4a5ef0cdc45484690bf62512970c339065d1c8e08d872310261c7c9774723937e1c8c4b084d525bd1c8e242811b012a0264049819b0e421c8c38e88150f561f0c97084df0aae249c27b877112ee2514297841d25eb0dcc25752f38d0e053426552f18ae200d2977c0950126066a976c53b09ed4bae04a809908f2121c27c8976a5d31ee440d911ca5cf11ec972c7c725c71edc25252e1937e4b7e338911ca5bb205425286372239234616e88d0a5b715c42b78034a5b3121c28652d7891a143a8f6c2c123d94b5619b86c0a56f146c95b52d3902a42a2968c12503354b3e3f88786a59b025404c85170a5a14cc4bb92b712c14b2e355863322394b268d5868ca58f076c12e52c58c0626d44d192c38132025c95c52c1902a1fd295fd1ab22394af609288d0a577112423a80e0a573159c2f552b788f613e295ac0670f3246248a8918b00160872959c099087a1f6a958c01b04154abe2988512a55b015c05752ab80b20842954c35907ba) (q (ReplayFast.packedGroup 6 0x1ba48b18627213616749ec473185221cc2472c275100d225e00883e507c209242e0842b0aba1b3c1e880c700e201b400b8feb21163a2c07581610342250ca0986c112ee02bc7c58897281a420244bc06d00e23fac0d0816101d601bc822829705ca479c472880f046a416c052901f04ea225a4bbc06d00e23fac0379045281a420414b91e7046a3c9c80f494380da01c47f5816101d601bc82282e3101e416c17180711d1601bc82280d7018e0b14313862904ea427480f8299114f08d48e8442b8d9e0f44038909707c242242158560911b20c48d4455f804e005c25685350751004612485c1254a0f44038806f00d6009c00b8eb31df600441ec83df1bc23bac78b915d0756504c75290d50abe189c2de8f230b3a250c0528337114d157e03580711bc243540378eeb0abe3ad411d888d004a0cdc403488d8b2225dc446856d0b962212008c01100d64574755401180de01ac7798efb00e201ac78e8f21012601b403580611d9a058c0d080e71d76189c79782990882168c0084ebb80d6039c0368ecd02c603540118f050a8a06348638eba9e3b01c40358f2107a63c72008d15b0faa00441e04efb80e201ac78f8efb27c73c6c1ea8f2aa6f310541fe4efb80d60f448ae8ea9004e005c1d58f2b0aba157c9bc83370aba157c9bc80d7018e3bec1628eb49df701bc0358eef00e23c7c2cf93e304c63bec1918ed783223b5a9f1d41d114d4de60358de500e23c7c1e886c11e56504c1ea8f1aa2bb031c00b80ae9f9f08cc9f14fcd890a4c12793c023002e0094955839f02653ad6038806b1d693b662a2818c9d7701bc036806b07b23b347798f271db20a2c0d080990872457275acf051e020f647814eb388d20922757d357270926e601380170cda19ac1d6442b804e005c21584ad075121fe28d9378849326e412493f9132a3e244c585cb10fd26e6a0f85c0934323a434393ec930f14dc21948cb8c720b7243fc24927f226549fb88c713361a1c8d488e910261d849c245c190fe01ac03885c11d6921fea1193f900d63aec12488cb10fd236ea0e8986919701b4035817890ff01ac43f83d31d66232c42984e51329232e03583d1004e005c2a28887075210bc94a8eae90ff01ac75c47d58f2e4624875918b0012463a124c7d50aa2232c038806b04923c7a3eac55127f2232c038806f00d6137c2698fcd12d226e49fb868711de092477582191119092646593f910fe1f5426f83d909a63f344b489b927ee236c34388ef111a0b8410c87650e7e09224afd18907811f5646583d127f20364063806f00d63ca4777941508ee0f542cf84111e3610947928fcf13721f544d0839f12bd50564659414a66f159c2f8858490ff232c1e893f900de01ac9f793370c4e21fc7798f050466223426f8f2a90ff07b41ec9427046e506444685d110fe50a62b68590a84f01bc0358eeea833167ca0c5337a7f24cda4d0c5cb0ba22682a12c6570ca2133299bd33721413b7676e8ef2a66f01bc03885bd00d6137c99b8f2b1dde506611b8884a82f4acc374509f852e479a7e6c4df09a625a47c4c68327ed232e7e6909f282e03ac1f183e507a20364063807100de01b47f49043210e058411e8477082210bc7c4803900ee1bac37b880d0046005c099825f00e2005c012839f0426232c80e5417a7f2505c26f90a18392244284fc3d707ba0f6c84883db07a20f7406c80c708ee10bc7c980e5084a427c21c809900de411c850806d1fda01840b0941921064fcc343940c9f9b3f34a11c3dd07b63f5aa08c76105c13f3e1ac843901b203542cc854f09da50441e04fcd80e217067e783e51f9916f62e086510b79508629b874ca83f008c00b81329eab06540c78f54876319ac1d84927890a14dc493541d8d064fa2a0dc6710d89506617282970fad505e0389098a82b01ac7955413804e005c2ff85fd075550468f883fca81f0d641fe529581aa4a52a06c0d701aa0d2aa05c81328131d8416d4eaf9d3606447574e9f832a063c74f54078bfe1022953c013000a4a9aa02c5fd0b1d500e01f807928030e0c3c586eaa7ff146436453fd8dd21e441dc52578592495a94dc353253548e691c82daa7f74e2416d53f381b20354038806d27e6153a9fcc67f0d294fde038806d27eb121426653f3891a1332760cf0d02c63b029f8c15b1d813e5e0b081671f2d46468c88220a7df036406385ff08ed3b761198f04917b08ec76e4841917a21029f6c2d10621448e89184a2a7d708e411a9008a7d301c403793e78ada16fa9b8c6b926e14a8e0d192a2a7cb1a1c1b453e385160852368c6d104394f8612e93df85a24f7619b832ea7b70d4c1e983b8a7b3074c9ebc2990439022602580f101114f563c687a2a7a711541e753d1a27208a23d2c3ff0c2a1f4c3d253cf89e206128efc1b10536477a8a1c1a722854f36247836f0cb94f2e00e812aa793142486b53c7852208829e2c1ad02814e0e29884030a951d2e078808a856f02642f081d7056e08749c1873a856f0adc129874b2707200430a42b7856e4e0c30a53c3874a01642ca53c188a20dbc20453bf8f0e1fc42f247c98fe21f229ded3bd023e049452a53bd941204845ff53bb88d20eaa420c84f024a210245ec121023e22f2465d3bb10fe07dc46553bb840207e443453b990261f7c2c153b78ce61a329dac48527671a1c32e53b186fa) (ReplayFast.packedGroup 6 0x24c04c86010bfa22ec432820d1ebd21962fe860110c91d4e3a980b30126025c45d86010bfa08344328f5aa387007400f889d84ba037c2044753917618047f287530e4210448e180df055210241b3889ca3873f94390841104ba00cc2048451089a227634f85ef0132025c2de841d113a15a42f551858b461b42059c8bb01ea02ca8aec64109f102ce39084110c0202ca888c50f0cb60cca432c86503fa07dc45047538e421aec2f780990126025c88885fd134e080413587530f5a10841b9837f08662592898c0cb019a09740198408a227115c15480e090cb22041008864a223180445649618caa0cb246bc11b05c123360ec8228913b199c96747218bfa1c842ff893e8e4317fc30085ef0126025c44e8201128e09ac39092c2917f0b4418448bb8d7617bc04a8099012617fc2fe88d71176233496187f90f5a1f2c888842106e60dfc45f8961118613e423c84ae92c31aec2f788d70bfa233496187f90f5a026404985ff11764444210837f117e0dcc4b051118bfe14ac45d50dd8b9207e42fc9308a1770a7c11750a3805e006c10847958f2a0004006932ca13f0cbc19a8337222542760ec822ca13719642df509782c2427a84ac0ed0da1424632d830ca11b0d4c1de508b81ea02ca844c261242d1b4695386d0a10f115c0de854ea10b075c9e3508380b204ca840d07120f61784828507f86fe4cc27e3c53309613e067e381951f014166342856d0b71410e5f0812519e1410634384c10619408e1bf837d1595407603580f121b9402e0789296825b0134083816f02593fe65c9837f16f53fde0ed820e9fd7121c2874fe98cba47f47f3c57500693f960f091109fbb113c284854e9f9f18041624f8d803e04aa7bfc6830b713df60dc834a9ee3470c0c24f678bee160a76cc6730aca4ee43474df5859242ea030c5a327ad004603680111bea018476c83db07ba3fb276cc06d00d63b241e98ec31db2065474e4f5988f2128a793c51b08f6128a792c6c52162447278ec1d31f9d3c0e08d88869ddf1b843494e9f8a120632434c64909a120f60d0883c90a7082c2ca43b790ea04944344249831e13d20afc195031e3d62030cdf500c20f6c00883dd04923b640ca8f9281b301b403884cf01b20354391854e80c300440308df502be046c038806d00d605e426788530a8a0edc76c92951d3d214e42993f909be217274fc06b1d3d0ede1ec8f1c80c300446fa811b07a201b40358f6702f201841db843910b23c947c48f27109e3c6c1bc884b032a10a475440619ece01ac008811b00da05e40378eef1bea018417182e5281a3c5241ec0ef22b5018641e81a100d603fc0308f0322ee039c7548ed927c53c0e037806b1dde0a2c14c8f030c4e3cb27b3c15b00213d560d080ff231d3d3e0d7918e9e4f009c00b8425218e1c8c1d44f1f88ee221c1d44ed9818e005c762c42f015d3aee1f18e7e9beb01c40368df50342067c0d18fdd1fca0c7c6fa81a11d8a0044793806d00e20f4406c80c708ee3fac1f18fe7085e06547a74df59d8a00441e880d901aa031c03880231d7611dc9f78ed91ece3c7c6fa8f710a6206347aa4f7182ce03ac01d807100c21b0431486231efa0f8c11e80770dd206547b88f8d1efe0a2c21292b31f0d3df60ca8f8a9beb01c40ca8df49e3f036406383d127de11dc038842f085210c478f8e7f07c63a2a78fc16701d600ec03880610d8218a43118f1f05323df41f1823d210a505c03b4f7d8532059c075807100c2425482d92b323093d9e06c80c707a211dc7628071002201bc0ca8f67085e41041f190449db33b64008807100de3df40ca8f669efb3b6476280111efa01c411c8235047a3fa482d8275203d3fa60388ff71fd2402a7bec16701d600ec038806d00ee1ba438381951e9e03fc09d4f1fa11a0f8c84e4ebb818e005c78f8ebb1d8a00440b380eb00761ca43768077032a3df27fbc01724853fa606b80c705893df6038806f1ece08f47c54f1f8aa23b14008816701d6035c0638071039e065478f8f551e4e0cdc18f8f7d069a0b147b84f2780e200447628f1f032a0f4479394131efe0f8c7c54f2780e237d486a92a49e3f063c06a80c70046005c057842f08523c7c791d28f03193c7e0388ff707c23fe276cc0c7002e0cdc0564ec5802201c40358f1f1e46134c035807100da3b140af811b01aa008c0bc818f10a63b5476c84ce9e4701ac038811b01aa008c791818f031a3b52791c07100da1c8c267854527f2255426f89689e2f195c25a4f058a6e12da77dc07100de1a0c2df4ecd85c604fa75dc469015d3ad6172880e9d671a0c2684eab84ce029a4a1c8190d2523963b482e0912f195426840118022170629c92a48abf1a3c215d13105b909261eb83dd07b64242008c5c104920044215894307a20f5c1ed855f112e0f74367909128261b04037806d004a239481190471fda00f411a80eb02c201dc37491630c4e428c2d193d88abf157c2ae908e92ef075c10a4943802210ac1ed83dd00de01b48238fed20ba03ac0b081a1101e08e414591e705c65034841458b8bf2080417093890b15225e4dc8e8088571704124801108561b3c1e880d500e201bc036855d112e3fa48218e8901d605840d0909907c608f484394130d82250c82c828b101e479c171907f23b218b24a1c071004a239480e803d00e201bc821823d00ee)))) (q (q (ReplayFast.packedGroup 6 0x4dc48ae93ed1a5635fc2fb94cf28be35f2a67c6670d3a1ec440986710d1e171426386831aed45763338d271ae2516c8ae8d6ea6e31234a62866704ae093c21394c107e64dc49f694cf098e133c9d186550c9219fc7be93dd0a064b5436794350d3a53441bf85f7276f1aac40487690f724edaa69d3b5094d53466a984d51a81533ea2f93ed299e0dfc2fb81250cce12a43dc88090d3a51946e154cfa99a354a9b8c48d298a095c127842729820fcc9b884c7099e4e8c32a86490cfe1a0c7be93dd0a064b5436794cf29a236dc26a8d9ea9a3199c34f945b0be604946d992dd1b39533e6a584d51a794dc6a2f94cf26e253346db53718cce1a7c2f992c5101219043dc9370a99f352ca66c12528c9532e33392bea8b717cca2d5465a6f65192a62c42729820cdca6289a30a02517aa62c42729825314367852d25aa532632694c78c92131aa62c3f3084e093c43493ef0cca4cc4a6094c3183230846168bf509aa19c42fb92bea98717a4a5f93b10c12158c2b48f7f183d51a61689310a5ff51a461645e9a5fe17a2a60c367089a1022a5fd2ff258952d6287865b27b94dc609284a4a5ff17cc9f68bf090d3308c9f68c2a884f109c97f866b10d252d2934c18d24d1225e44b9370a97b317419d8d62a977060c27b54b997f62ffc5e58bb717fa30146018c070a7617c419d8828a96f18249df544f85a20d2419652ffa5fe513c06e840f06da0cdc43490ff296e225e0da81b9112e0ccaa5bc33701ba103c1b690ff26e30cb4198865526e1513e19b886925fe513c198833305ae0b441a580df0582103ca23827ca89f0cdc43492ff21fe063401882d9081e0cb406f944ea96b0cdca5b52ff90d214c419b91110312142ca5a806d00e2035ca5c832d25fe0d2aa5cc3370a624444038806d0a16225aa5bc4290c520a02a5ac0a110d2100c298833722220624a59d1ed08520a02a58c69f0ace17c4a57d0e70b09502e164940aa77f1a7c2b385f1277d52b62b694ab8d061972a54c5d70b962c2aa4ec537090a5272a53c1c91a095296a2c911ca91f14dca4754a388b6103aa50c0dd0695526e050949b095d527e29b949d884a12baa4dc361006a042425854998cc2198c61154978392335aa4acd0503923262a49ccd103923682a48c1c91b55523e1cf84aea91b004449648f3802223caa45c0111251522607c808aa90f1a7c33392b90bd6360c31a9466a90b0ce417454838cd21b343605481898e195c7bf52b98be24ae2a3fc5d3163551f618e8e3aa8f719e419d86c6a2bb1a0c26347c98d06170a318c7b90fc918be8ae862f0c6217ac3e484f8a2bb208c96287c322b951e6207947786de0d842c741e983d2076c2c853e3853a4f8aa17d42f106d51d62488034a8e70534267547189aa1364684546f8cae1944263546d872a4ea2a35c1b3021e0632a34c33b1781519e26a92bea8cb44749dcc8130ec21ed49dc54238d3a508aa31c8130d1d4b96a2b847b09aa4b92a30c8130d25232e3d886dd1026445c465868ea5cf134c973945691a3234425350bda17a515a67fd45719fd517e33f84c6a8bb19f42dc545b8ad24b12434c45b10d15166a088812a8af11ec2795455806a0b64a29c4910cb9514632b84d0a76f514432293b6a8a30494253544f869612440a992fea897124408c541980ba0842434d419289e512c213840f01420b0c1b6833704ae43fc314864f27ba49fc434544fa832103c018836d066e43fc0c681b32896109c4348628a89b07246b4544ba832103c1b0836f04b20cdc21482850b1e511c2075449998e333c66c8cb3197a3274092853b06fa3f224d1c66913451a460908690a88f007c108544583923592a21c6490d8151065e881c9182950fe5ea943d83923062a1dc4d509515066298941925ad20c6418911ca87315a430585eca5ef19c497b54378ed20b72a1acdc31b5a323c26a842b8592049421590a8a8670e8ca18c2090b2950be40a91a8a85b445c16e542b8fee1fd2a13c6610cca3012a11c7b1102646a2a0fc69f0cce4ec436e92c51aca445c32193b7824a0b723ebc0650fad4b1634f92c4a7571a743d88813275522e600888b8a5834b049db541d89a6135468954198a16100c20280a108ca11b49e3806d0991505633890b8a827204c346540d824a0b823ddc4a90f760b829f7cbff18064fb633193b0a7c70aa431653d7821204ca9e7c1db04214f1e12b818901c14ec634f85f127614ee625293b58c8a0b729d8c567258926fe3328125137d4e9e34e8671257d46ae8d58692a7232f542f88bd08bd31a7c2f45371836613429a0c3171ce14cee26984d517cd4cc634e869f18594cb626a84d7141d1e9621e87a4a64b14ac9d3528d83764a32984c451267d3b662e28ed8a5db1ad49b852cf891a4bca87bc067267520ae0d7882aa13f08ec87b507f8cb2427a80ec5f120fd3aae04d901c8083010475552c383564f3a953c5f127614a5e33693b4a52b11049a052518a324bb2921c29304a120ce0778832905f10e4417482d852a20b2413c661104d3f760db8fdca42f06dc74f40d9910e03628ecc5f1266147461569324a1870cec4014f5b837a476245dc0f5015d09e607a8278903f019440f480d81ca2032432c66121851d4e2fd93908e97012c3a54507836e141a390c05324a102ce05988bb0a561c82058d131238602c2059c0b30ea6) (q (ReplayFast.packedGroup 6 0x60c28745038a062584332869f0bd220243d6812507e607a4332869f0bd21e1c3f886ab0ed20fcca6e94bf2a3e54866a5921f1a8d537634f85e90d561da4a9049618cca1a7c2f487870fe20fcca6e896117462e84a5f921f173925863328960a9bb1a7c2f487870fe253041f98b6f16ee2dd49df94bf0c122dc47fcd4f128b9140e332869f0bd220243d686ab0ed204941f993851ff21afc281833305a25374a8f81e918ad53762f4866529b93fe62f483f31ff2199434f86ab0ed220243d683f32a4a19c4a6880a529bf537c4df54d18cca1aac3b4812529a2532c17084d9040211bc6715525824a07a4a905523912e368aa90cd4d2a3f080417054d1824a225c17082011a793fe67fc94d0a9bb2cf44b08b369ff319c434f86650bd21ec440988090f721aac3b481251ff25374a8ac66510121ee4355876929960b7426c8645094e11bc1bf8b5ea9bb2dbc8d482e105ba15fca7e4ff98bd23fe444b8b6c9ff3199434f88090f721aac3b48125112e0b747fc94fca9ab2db40e48b488bd317c42f454d18cca2e8c5bb85f112c1080e35394c30405531e0e48c1aa9875364429c033003e214aa5fc5690c161792a5ac1c91651510e2fa85f3164925861bf869f113b20243d6841a8407080c35389610d3e53041f9889d12c21a7c3328809277e1eb4304944306fe106aa21cbf917ee53d436585bd227b18b414f895581f60b12101c0b129821a9c1f989550d7e140c19883330672195432c8961227a52cc3328203276144f634f8665184a2cac33887b1227a20d460f94430d8d25563538954a96719945fc94f5277e510e30485b892ab0fcc4aa89610d3e2274a21820386fe159c34f866510121b749df87ad0fc20a54210901d1ece029405181d52626174c10154438d3e258444e83f3298219940508bf9179253d49df8609288616f4316844501f610248f4836d0312143aa21c6cf03922fba44ec66507e622729f7c0a52607202495cc7ad083d25564b0869f0cca4ec444ec80917e22cac3d681e9814a107a058c6a707e6093c44e81e90162510c4aa86a90a563494a8b8b6917d6349c6968567257208043fa87e10b0a1744a8849558a5202c605886a7113a07a412793ef0cce25543338fe5049e53041f99302a7df0fcc353824f113a07a405893ee92ab2e046bf8d2b1ae2470c1008954a6071a7c9f68d2716fa516c9818d6f0c1216f24a2c9450d554a0634e82c925014dc622880e0a387470c2fc85f716e5470e5cf85fb1a9117a62fa85f316dd02c63539443113a07a412783f3016217a46548cd717ae33445aa85f30ace0dfc95c8201136a16222f4c6a70162510c44e866503d2093ca6083f30bd24dc48e154438d961114204803327c74f8c12e51c39756370c6a991c31b6d4dc612783f303924dc429694b2a6e3093c1f9937113460c8c96b53718cca4ec46d088698d9e15822f4c665266221a4a1593b10bd252fc9b886090ac651728e1c2010bf6255634e80a50a031d4413540b187e61a9ca60824f113a07a44aa8689238604cc0589443024a5194a5a86bf0a5a140428194b3172e53442638d9f0402029432a91071e6952d612794c107e64b5c2858323296a131c32486830d821b3c6a08d9f1b4a2e5c2fc94d4a96b52cc36794c70d8152cea7d941ea8870fcca60824f12aa19947f2933128564ec460a852d25ae0c8ca21542b8cca50aaa21d3b10bd252fc60a93710c12158c36794430b85227601780311139255644b93310cca2554a15cb2f18422fd42fd837f278f029440487ad084107a68e181e90066214e1b7836110a507a620481e921d1255644b86652985225e26a94cc8d4f537420188970a2e0cdc3539111031211a42948525066e02844aa94b28d4f225c292951529ba225c28b86a7066e268c2348d6a8d4f5454a6e88970a2e11b435286a708d2096412b824f08061014a6d80a107e635b44aa8bfd1ad219c40708035278e52d4287834908f2195c62f9433059235942b3942b257154562948896aa2714a4692c5250a563492a6ec337112e145c4d195150a52546ca8c83370a2e268c292852b1a4a34bca6e864f0cd60cb419c9513103a1e0c1a782b104fa0a0423a951d80aa02baa8ac89707e6093c19b8517134614a4a8b95152a3714ac69655198a563282a8bc52b1a55545619b8517134614942958d251a5e53743358d2725721fd440a9513a1f646a2a88c46f19b953ae16494eaaa1f468c862550da7120b7aa83c7e50fce1da43dc94fd05bd457626a946492c317cc2f88bf0912f0cdc213915d2a1a5304a8383372746225c263834b12c1543606580df05821024140801f015d542e13e82812a13015445d55078cb6142c87a5505895212941b9864505be07b42cb55038c162f4aa80c60b28f553fe40494cf05ba1ee4a7ec645094d53ee2f985f11a7953e62f985f11a9553de34284d1060a16f2a7acbf117e653ce30593bea9e30dbca6c54ef8ed60ba2a76c12526f65292a75c1ed05b553a60e48daca9cf329c0e48d40a2bb45742139476a9cb30cc0e48c549f573eac0c88f4ca9c719c4a3354e1995207246a154df83064b5aa3bc44528ee1022a6ec6cf0a5a4b52a6dc4950316143aa6cc4450811535e2e2868ea9ab0dfc76c54cf8ece1da43dc86ab0c7a129aa62c5f71db14dc65f88c2128b6307a8aec24f084e53041f994c5091a) (ReplayFast.packedGroup 6 0x14a4463866501620fcc2fa87870fe250d4a5f84650cca14a436e88150cd61a9c59f8c1725a615b4a14868505a2502a59fc6710cca2cfa9b6c48d27461a1c9b6917aa86b072460e540ba20e142c32e53598d4e52d297fc68726d94b3e3329358a5030804700d40b2151128688e88130fbe1d848ec84a105c12d163328bc5183a19d459fc52128cd231e05886a7118e2cfc09285290cca2d1470092cf199e2d4c10085f918764a0466c52cfa59e4bfc10085f908d2049417085290cca1da4355869d29d14bfe0e48469172d4b3e0e484691b3d380609285290cca4b3c6678b53040217e470095291b854b3e23481250a52199463f912d040217e4a488e01841a0b843b486ab1c7a3804189812ea25b07245cb4c7f8392367a5a2cb4518fe11a429488970d120494332943518f22e5c34e93850bf21d8a63fc1250a52225ca3284dd08d24b3c5344b45824a14a4a3284d908ca344259fc69f0d4e02c446381250a5219941f992ff225a31fc2f886dd0f0e445c3db87f12a3e049429494d7270a17c45a294bf243e2cfa63fd12d0d3e0494294866507e6543c2fa86dd0f0e445c3f8938519063214a5f921f18fd543e5a881c908d22e4a896c69f024a14a433283f3225a17c436e91170fc2543ca8f846515022d1c2ea92a6aa1f1a7c33285290be21b743db911705a20494a1f94e388ca0b8416e81fd0c8a2a0c1be84a6a9af11945b2837d0952134c2348b98a25b1a7c09285290cca44b45a885f50dba445c56281f705c144b616883f3225a50fe34f86650a5217d435587270dba445c09282e105ba190c962824f04ca098496890c503060ce419a52ff8d3e1a9c05888c7024a14a433292ff25ba17c436e91170fc24e14a98951f08ca2cd296ec46925b94bfe35380b1118e1a7c09285290cca4bfc9c8c5f10dba445c40a87b705c20b743228639094e15fc34752ff8d4e02c4463846912c14b7634f81250a521994a3284d518ea2e4c9c285f50ec52f062fa92dc92c30494294889728ca13749678a64918f14a43329331118e2cbc6168c210bf21ec441a896117824e4461586cb17aa4bfca87947aa7234e446164a0d8d9e50fa4b0cc210bf225849c88c2b0d022f5434b8313038628329c8c529272211945f253918cca13642e893aa92c3199429486cf0d963064a718c2a918f4cc41f988c712c24e44a9685f10a5219941f9953d277e1b743f094d72a07487c5eb54d788ca540ca6b553d8a5217c433286dd0fc21194a988bc6aa5b0fcc5e89391a72214a433293bf08d254b2a9bc65b066954b633285290be2182431682b12a6e4312a6bcc2917d2171c95352d397be4b4c5dd539188d25102969c4d92151258699885290cca1b3c365896117624e445e78bd70dba135496949618a5219941f994d70be24ec49df86dd049e20544b0850b2a5a531aa9bc1c917760cec60e552daa5a07245dd90a909b22f7ca97c6830792131aa96c1c92a5d231e9988529118e54b4a9b8bd0aa77540c5ec55378be2199436e87e108ca54dc5e385d5152d54c62e892a6aa5b0fcca9695310be214a433293bf0dba1f84596868508d2531c34b83130392070c503553788ca1994a5892a72a6e07e454c553788ca2c8a596cb2d2a6e182c2328be3254e17545525537985243745544b2d965a2ccaa98c5f10a5219949df86dd0fc254c434281c908d254dc2e8846517bd54de9538bdf079212342635531839211a4a97cc1d0c16305aa96c5290cca0fcc6128b2b0bea1e1c3f894bf183e1a14a968c230d2e0c4c0e18a08aa5b1a24234952c918f4cc429486650d9e1b2c4638bd927222f5ca718bce918f1b2c36785290cca100c1f9952d27621acc168824f065a0d1ca2786cf0392231c236932eaa5b14a4a6bc665184a308c5958c150ce217d4a3354c3814a54b29f7d385167943ee33994d681631a9ca6180b10d4e14a42958d2f17d62da4a8b94c121f64fbc69650fb9a4e08042b386a90d1219c487d90b8a7df111420481e986da517a058c6a7016207a45c08d2b014a35fc60183f30bf61a747fcc667260507a635394c301621a9c1f993ef2a6e199ca98866707e617a434f87870fe252fca9d87b1106a20243d6952f277e18240f494c11a523fe4696552fa98235cc6b78caf0cd21114204836d06de51a4a2e952f18c154eea6083f316fa2e0c5bf93bf0cfa1824a78d4f10b7154de2f4869f164e2fac5ff80a50cc64c0a9f7c6610bd24fbca9895372a731a7c33088090f5a07a434486611a4e080487d94b0aa6f17a434f86610f62204c5be95358ce21a3ca99c5d3150d54c634f85e910121eb469781e917094fbe33085e90d3e2c9c9f78beaaa5f1824a3d552b8402549e16482da84070dfc2f9866510121b749d887ad0fc21084132901c81631a9ca6186a70162080ca9394c107e654aaa96c66504020dfca67842105be1eac31f8786aa57470c092866516e654ac052952d0d3a1aac40489bf0ed21eb40c1938508420dfc64082d106661afc96b552d824a19946dc820106fe533c170552ba38635246aa82012a531a74472c8e50d552dce8e181250cca2dcc5cf8bad06fe1a74a678809270a1ee45a084a708f24e8aa93c3f32662530ca1542038d4e530c10155258f0e1fc4a5f49618d621acc888450383da50a2101c20301621a9c28147af824a10843d487af0f6e1c9c25392d108f2))) (q (ReplayFast.packedGroup 6 0x14aca9c447f816218042ff80a30bfa17bc1f9933117fe198c5938beb016702942959302814702c42ff94c107e6028c2ff85fd0c021aec2f785290cca02cc101812508fe080428595291aa9142e0928529298511fe2948b72840714a4998942a816714a46a48db918422e7c052869d29bd028e05980a3016217bc101447d8fda1e62101c0a50a4e1a7c33283f3260502ce10180a3016217fc2fe85ef016611f410081250a521a7c33288e488fb14a434f866507e61e1c3f894bf2a4219c4a6840b38bfe17f430080b285cf0494294950723b102ce09285290cca5372051c0a3016602c410185ef024a0dfc293869f0cca53fa059c0b10c0217fc35d86af0ac25352051c0b10c0217fc10180a30d3e17f42f78ba316de02cc90f8ba08167049433285270dba445c9f789610ce25452051c0b307e60b9c285837f0a4e180435d85ef07e604943d780a317e60dfc293869f0cca4efc3c393b11012183c30587e30f72229480e84a703ea4c4c23e847f0db12fce30085ef0a4e1a7c33287870fc6407444ec1fd1525142e33285ff0c022dc45bb860b0a524efa173c69f0cca17fc2fe86010bde2dbc5d193891739080e34f80b10bfe53042fe85ef07e622745f990dd26da080a167c01d235d080e1f982030a5217fc5fc869f0cca02cc35e86bb0bde0fcc5e493bf10464ec436e87b10c12183c306876b049e20543be91110b7a142c10b82cf28be2fda167c33b215244341a782e709ba0b3c41e50dd97e202945f8852721b9080e9cd82030cca17fc2fe8bf90a5253d29cdc69f0cca17fc2fe85ef17e2309460f93898a4e54925f9c89d0d3e02c42ff85fd07e62fcc9c48bb526da2ef29c4c89d0d3e02c41f9938926da4e6a101c5270d3e080a9cdc6850bfe53042fe83f30a5252cc9e09358a71317fc2fe8bf1014a17fc2fe8bf10a4e17bc1f990dda7361eac20f4bf397e6227605886010bfe17f42f783f311392c962de8575235d22765958b2506fe149c34f866511392fce34f80b10bfe17f41f98bf307e602c49c4869f0bfe17f42f785690bca1fd43f887e1273643749b68a9aa73719945f885270f0d4e262ff85fd0d3e4e243058bf397e64db460f53898d3e2fe4612936d8a4e080a9acc6850bfe5304a78477b8ef62042978c2c90cf6191a89ac5f10bea2caa5a2c4d5182d06662fa939a816306640588465084a163c32b86510ada2d125e0c7550ed22dfa59fc5970b220e8c97846a78a4a359a252c5f50ce24e6a0ccc0b108d2129405886a707e6283434e8b3f0d9606645e58cb3195e2d2c65686670bf2080429286ab277e1d543b486090c5a0ac45bfc26d032a0b820cccbc103324b4a3eecb7d29e62dfa0ccc6a90a4a35a46b28b7b0402159c2328cef033244d42c241998d521b2c3ee87e70fd21d542f286090c5a0ac40cc826ca5a751343338cc5288a0804a588465039233bc89ac5d515d533160e48b7a9783300c5ff8bfd0cc614949df860b243e300259fc3f30d4e02c42528a0d1782331459f8cd98a4a32b259fc66707e62cfc65a8cb30cce32bc10094b10ba2119464a4b3f96fa2e045c18b3f0be254cc9d54cc587e61a9c05884a5141a2f2c5e0cbc1198a1aa42928d691aca35ac5bd82010ace19c466c90b89eb34e241704cc5a89a199c6628b3f0d3a17d43c387e31eb235cc10094b123b20f7c2328cf69eb3199c34e85f50dba2054338868f19b307246b285d315d52cfe5be8b8117062dec9df84df0c162d6c59f8b7e998b33142928d651ad62dec1008671223a204c3b0819705c1331634e8cd91eb235c46be85f919893d6666c85f51eb207246b54f598d3a331266cc69d16fa2e045c185f1198b19c4a654bc183922ff259fc48d2a5d28366b681c9196d129605884690949231e16886850619129635385290cca0fcc5068bc119b21a742528b4f198e33242fa87870fe252fc90f8cc4894b02c44638465141a2cfc0928bc119b214a41f98f5927f21a743328cd7193e17d426986ab10121e1c3b487b90fe21294a5f864519aa140c16f4f598d4e4fe45aa4cd9a7f2336a5e0cb3f024a1a9c0588a0d118e1194294866507e62f040e48cd927f23d62897d12f0c593d6634e8dab0bea1aac3b493851eb231ea66cd3f917312f0609285290cca07246d68b9b0d3e17d43558769270a31f4168943e967f1a9c50685290cca0fcc9988b3f17b22c845ea8bd70bea1e1c3f894bf243e2f4a59fd3310d4e2834294866507e650d459f81c9183630642fa87870fe252fc5abd21f182d2d168bd84c6967f4fe45984a0d8d4e02c446384650a522cfc0928a0d168a2d5c8ae8cc7192e17d426c869d0cca1aac40487690f7254125abd15d169d2d1666c8b5719961a7c5e04a0d967e049435380b10a62231c23285290cd60fcc50688970d82519426c947116ba50fc19092d6967f1a9c05888c708ca14a43328b3f168a52d40e48c1917be17d426c93ab0bae2a827acc2d10cd64db25a2d3310cd619945998c1d185a2fa42fa84d510121b745a287b9102a0b4489a8c290ada1a142c7865d06e63d6259fc5290cca0fcc9988bd916422f545e785f509aa1e1c9d587f1297e2f4ca368bc70bae2a5a506c529118e199405886a707e62834092889728ca136459f869d08ca51c45ae85f5287e1aac1639436967f36b45cd8d0d287e0e5432c858e941b1acc9ac8a0d2662) (q (ReplayFast.packedGroup 6 0x3fe60f493849ab314942958ca2906f14ac69e47dd8d0a3fa23e3c5250a5635123d7c5250a562fba2a9c52b17e113ce2978487084f017402c84b483d3046c25840a38146154c0f4436f8a761f1c41b9251040744cc0c192e083d31ebc2ff81e909e6300c0518d5f1ae2080c28f8427170208042fc86671abe1a84222840f06da0dbc6ac87dc840707a42798d711ff2300c6be87af014635fc5c085f91abe1a8492b8519040635a292bc6710cce1b7440a868f0ba2119467a48538bfa214a888c66712891f764a28c648a170cec86244f381461ebc2ff8ff90a1644447fc87af09e607a405190ff088a103c019836d06de35643ee867d28ba16fc30f8228a29f17d45c2c2b521891f7623286670d3e0fcc5c284690dc21f742fa88230fd252fc9698cb0970b199c6b18d75170a35ec67c82010a3e171ca584ff99ff21eba888c1e909e6028c5fd851f17fe198c87f83f3088a103c1b79111296e5172888c1e901462fec28f8bff1802198c1f994f3180d35766ae851d1a5143766b1851d1a5d42de2f985f11a4d356633482d10d02197252ac6550b7d1fb62fa87b08dc3147c2928d588bcb1b8434744f3814613cc2a9c5fd088a51e2279c0a3040607a43f680a307e629542f8856709e632ac65b8cb5195a14ec86e8cb10bca18242a945e58bca453ca0d4553814643fc85b44f38ace17c4333869f21fe0fcc2a98d611b0235ac29d851921ba4b149df8809104635e412786090f9642bc92884f32186060c23c8c6729ee20a616883348aa720a41f990ff0aa6147c888512d8676495a888c667277e182485bc683290120a62f8869f1ab2358c292882895d317c485b93ae905319c433386dd102a1a3c2e98ae88aa717c4333869f0aa644b46bd8d670ce214ec28c94cb1052138c19d8a5728e6318a2a9c5f11ab2358c6ae91110c1643742a993be94ab028c0f487ed016617fc34f90ff1ab635d46b98caf1aca14ec28c92690ce2199ca6586c909c60cec52a947318c149a62fa842716f944b62f8869f0ce6171434788130fe61ec4a5f85191ad91fb605182030fd944462f894bf0b8a4b023f6c0a3222217f405984270fd944460f48bfd01462fec603853b180a19c428c94270d3e0fcc5ff85f10d924ec4a5c88090672093c16887cb29760cd286ed4bf229e2e5285ec37d275e1f969ca87e4950308040fe8a809ff317fc2134fb1a1ce4eba7d7c51b0a4e2fb2692c7d30f3107a605181e90d7a18042ff8d248b8708a42e14d258816037c06e840d006200cc12e80b096731da459c4cff906a2e5260cc51b0a4e34ea5f9c05d07592f062fa8808972b182c33b86c4971f11ec9674b8b83f242e259cc63905b52cb6091946483d3028c596850b03d1080e2228469081507a60f4852907e6028c59686650406049459c869d088a103c20580330062007c1b08213026611a42328b8b289244b42fc820110463ebc3e1837d19fe34225c5cc7f199d2ce63328d991b722eb435082010bf22392101c5290cca0fcc6079331185a308459782030bf2208c3e1945708d23062596c0a3084e02ca36cc19308410b9e26a8c7483d31ebc21380a30fda2cb43d784270db2028c0f48469024a1a7c294866507e62ce417385f1277e1b74304860b222e1edca8f90ff07e6535c2228465081e0dbca2e8b61172a4b9c5c542e787e61ff41734b39824a1a7c29486650d661b2c17385f127621b74411824f222e1f0c59c820105be0b1c1998183256e361c0e48cbe96732e3ca2b8b9885cf1a7c3328da11742363c2fa90bc83d32cb43d784270db2028c0f481250d3e14a433290ff07e617c49df86dd222e1edc22d840f006600c400f836d0266084c59c8465178208041738dff05be3ec41be82c70592166c62793111a352f06092852929c52ce6332869f0be21b743f094b1254e08042328b6683d343fc6dd844503d2103a596c0a30a521b6409287af084e2ce43f68b2c96731a7c3329390965b049434f85290cca0fcc222846925ba103c4528b2d00620db42fa882316721fa412794bf17821ae4a3488971b392f061688333289e06325b9c5f516a12ce6294869f0cca208c3f48125283e4b94a434b2d97124b945c948a58a52548a3d7c0a301651b6605188a50166109c34f85290cca43fc1f986d90dba208c3f087c30fda1ebc9df8609088a11a4207836f165a5174a639502914b1a7c2948665014622942f880b30dba1f84a988b3908ca2f1a59cc1c908ca11a45ef49618caa19642dc40b1831a02c2452c69f0a52199405183f30166109c36c88230f861ebc3f6c85329451ebe6058c2528ae11a460a46d9a26a142e429847f888a103a059c445081502c693483308147028c05885ff0c0217bc1f9847f016635fc69595170d3a2e040528ff88167142c23f869f0cce02c430085ff014617f42f783f30db21ebc05985ff1942159c34f85ff15ba080433385ff0bde0ad45e087e70d56161469285d52a211ebe34f86670bfe53042fe86010d7a17bc1f98b8516d22e0c29587b127624efc3ee876d049e1824a2e85bd26b2196410b8b39065a0b2433c94848db32df434f86670166349a285c47f014602c434f86670bfe17f430085ef07e61b64059850b07e634bc33882010ace42e42e88cdd2a7211bc69246d98bde18042fe85ff0a161a7c3338b8516d214ac3d888132a69142e1f98d2716fa) (ReplayFast.packedGroup 6 0x130c0bc55cf847e08cc77455cd862e41d2ae5cf112b93415c11c903cab8b1a1c24882d50cb9570e2e58a98aa3f5714ae1951eab8f053497984cf091e0f3a8b8d0870a9e06ec8b85511829205e289bc687226d53fea888c66992f325c64f8cb509a6332264bd4ff09b2135464b55c59a4236042698daeab87136426a8d0cab8319dc6444effa0564fac77f479580d21e52adfc10b021a1972a17d42f205608f477f55bd891e0dc2addc87b0b9a262a88fd11f28f556e610c910cab6f2c1c10c8da6ab6b136460355b38a92055426855058d1e46a4a82542f8476091477450dda85e506a60ccc1921b9009e00b802700d601c41d783f0ab6356c426c84dd13dd56c65ad84e513e556bead784d909ba28faad7ccf509ca29623b2c6750ec956b61be8fb0ab5711ec28d955cab531a0c2dd55a7899a49ec263549184025242ad2cbf90a3a304aad1ca610a3a293a80cc0cb01920d2a809c31d0619400e80190190bc2404a997c46108ea4cbaad0c2a10695567e34285baab3b1a7434f8d7eab370cec1a7559786e63b62235c37f08d55576aae882288d70df4674445988d611640704cff8f6233faa86c2c92b2d4766100950d23b1565eacb84b0ab3317445e354c78d3e1474a63559782364392a43d4870b095656341865d1fcf15cc7f355898be21a7c33182010dba445c3f09588ab2713744ef558b871a12d2925c05d24954bd62fc9592a473198cac544f588f6080e40988110f8a42bc10184f49717159c2f88b8a906319c44184943928616123b2c2010bf2198c91c847904020b2416d87650fc64bd42c455938cc6080436e95858fc2445c17082db0236190cac284b49717174c5c5559186960abc15585bcab1f0b2433c87f6ab1b123495754618bf217c45d54b8f89aa148433195310f622e3c2bf9460ab170804a9849438fc6250a287c5d3155d12862e285d31605126e250849b093a143aac4d1d9093e0b8291cc2c924712276100889cab0f0b64a05489d913a2ccaac2c3730b11560e861911fa23e549aac0c5ff134555fe2b385e6aafb199c364863921c94d2e9a5940aaaf70c4c34b4fb18d3e3ec2abcc1f913a54fee269837d1e4d2e36350869f17194dfe9fd937eaaef1a8434f8d8ca6df1e1c2b3936eaaeb08642d3427f80e209fa318c4a70c624ebaab9d52703ee2c32ab8c3f9083555be0fb8ad2a38707dc57050bd89a642f22f4c5e9238552c633194b0a03b1a7c33290e7203955b626584cd08a6153aab5c053026155a615693d0aacf163c02e820a97831a7c5e05565a23a42c4363556389c233daab0c0dd08ed4e9e33093a6aabf123c32e555d8f8613d269bc6a10d3e34daaadc1f715fd55669d0858eaaaf0c4c34c513f80ba44fc1d449bb866626ec197555584ca1082aa9c5230a422faaaa8c7b1106a1b12aa7c69d0d3e370aaa6c69f0f6155062b69540aa973dfcaa4c2ad0451551e16490e4a9a3076ca68554589ba2cb2aa1c56d0b2555061e48f7eaa7f17f4a14553d83da538e2fe85908a0717f4281510fa21e44725b4cb690bf617cc5c04b699a5617d45b45443a886538c5975539829a45c2a9ac01d00660ea2a99c6a10d3e361297fc66b25fd527e34f949eaa634b2c3b482db0c7e18e495f536188f64d825b6d5310be617d45b655319a8217ec5cb5529aa52172c2e68accaa435484a7a552d89aa136426e8a38aa5333cc2eb8aeeaa471a8434f8d5eaa43135c26d8d0aaa3f35b426f8cf8aa2b35b42718a5caa2331ec2698c4caa1f0b2433a82e8a9ff53fc65655058ce630a2a81c2b5069d4cee99d8be71836134c602533baa064cec26f8bdcaa072f7c26c8bfca9ff137c64a54f798be136462254f594d629042698a5a908f0044423543b8a4250eaa79d4d70659322e33886750ce6322aa78c6a10d3e303aa74c6612355538e2fd8bf4a9bf0cbc198809f29ad537604e809f0661535e16b82d90069439633390e4a9ab1a8434f8cbca597207496554a3a94610d2a68c29d04b9531e41187c308e1530e1b08408975b19ac16b85710cb92dde5d685f30bea2dda5d6cbad0bf63552a5dd4bb0be617d45ba54bb975617ec6a954b98ca6446aa5bc1f705b54c3e168930ea9670ab42df546d8c0651b2a50d0e30415527e34e86a11b3152760fb9526971f1a845c74fe9806a0b5c7f4549b8ce219d46475303a60618cc31f9392a92346a4a04d0b91026190ca0454878c724feaa42c3390bc9520608d874ca8f3180496a54678bfa165aa22c5f92889517e10081fd1511517614f862ca89f513c28e85191a85513e6c385231a7151266388cbf0676366aa22c201222150fe34285750cb950b629b84aea85708040fe8a9099b736bc0e48cdaa83f149428f8d86a8170ccc19793ef854e09729e0c0df29414efe292851f18114c0e3309302a7630b249c9539b8cc24afa058c33701614e562e88abca5a71a141a540a381464b4c05952c98cc24b229c8c2d1252d4e260e48ccca6db016c1d5535982364e12981d4cb0dba18e4a1652e7890e14bc25752e58bfa4ea2970c571040e164296ec1f71601143e7ac91d88147028c96e850e96e717c45b952dd890e527a287c0a3090e14bc2878445081200cc013801f29354b4ea4e80a2a5830b441a3832ca4d314ac2928d428ab303bc78e45558ab20cec85488110aaa42bc40148378a4a20da92bc11b0e45))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac644385332d5f016c25756ad8c06165a7a9c1951ea55aae14b821ea30b11048c25401807e0d5420a94012d53039403d56a7ad4a405c82b823320795a96b528241046e40aab52d00904763ff2b51c37b1ecd5a8633285290f615a7e2cf85a31fb55a7600f808a9f533d1c0c88fa8ad373d0479b8f430882074c1a983d32c893d4e0c78f52ad332c3c553820115215a5e0fb81f918452c7e58f8bbd03ee2cf258fc1fd03f22c7ab4ac04f29414e5e9cb80e0ad0b00f4b425693848a01fab48c03d00f13b06760816b02c23f82b47c22f04560bec89c568d805e04aab45c02d07555a26276818ca39f473c15c568785ca04fab42c23f00ed5a0e37787c109d15a061ac8439077559fe01c8078a9871114a61567d814a27eab3cc01b2cf159ee3ae8832aafb1a74abe565f8b1a597ab3cc031075559de14482beaceb013c108820b2ce718142c750cd83764332b38c1e1054a08a2b37c8cd009e032c8b050fd809a43f2b36c04d026159ae6ce8d6f09aa36cab34c0fb2ccf0fb40455665a56a0eec92ac00d00260852519d2551996071451952558392070c5364d259a4a1852176c06500ce0bb2174c2ed05d2019492a5663855a08baa43c14d02fd5026a048635290d5026a04868ea46319cc9185661824a14a4a324b7196e22a12b2fc05d04252dc69fc8b750b9a174c2eb8b7116de2d648ccc3c90d0615b4972953f073a46642df46cd8d9a1ff2b2ec573079616fab2dc6730c161b12174c2e905da06b48c7535ba6b64482b2bc65b0caa132a4fbd65713ee13544f9565997062e6426b89faacaf138c26e8b7aacab1fac41c565389221332b28c6610a56508ab27c05d2bf54dbe331936eab9301cca1795c8ac9b01b4a6f810f00691cbe33c872ea12b168c2ce906a90070a2c84a476f8cf21dbc40154f9a9f236dc2fb8d52ac970d5402486d6ab7744e411650a1813e026c13d8866a0bf10fc9ed4feb813e0a9407049cb88720d641dc4917821e485a488c1af0281243607a8445085202bc00f8406921314bc7f548ef81da01ea43dc6ef00f11706290915c81b356ec18840d78cfe21ec06b85c109c6135401180170d0e23bc09580d9109d23be036806b062e05fa2e0d0a110f5035e2e0890927f2035c06a868711de272c1a5833b062e417a484c67f122117062e0866f223a204485786832c96242448b8b951219592e0e4887aab770ce441849a1824a4e1242bd4c510ad266e164899589c64e4a4c5c3992809240629484a891d31964328830c91b714bc286487b90f6236c9fc89948dc71b8c34648db91b6262c33995bb00de01b44cd868f102242bc9528539111a0ce448090c31341236e47485d311b523a6038806f0b7a18244cd88270672592c474833b1201592e038806f00da1a148108659062159262fe8399275155fe2da95d49eab056c7aa54338be255fa370c5290dc14ebe30394329d5717c49d747258c061c92074c1bd1d5501060748040a7e314b49f852e18c0a4b82a4cc6672931591e34086cd2af537d63338df4a7331a7c9cc5125853644928d3c661234d1c0e04c8702a2ef01948bb47d580ca1f52b22c5a322ae0182b21c469081120ee2ad883b2241590628e86dcac7f016c1d45393823e4e4ab1ec54528e351c467a84df1ad13ece7d981951ec158ee028808cac73026c0508434ac6f02740508512ac6b054ca12563382a613347f684caac63054c186562fabb25782b16c65b25f958ae1e696298c3a3dfab13c2ad0c59589632986550231326e2b783910b1d24762cb85910ade0ea242acc9b0c163272424c85509be138c424485590aa139448e56238b661972a7fc47b094d409629c8560a0431a142df4c4d989a53fa80dd01b20424092936c0cb24d958862b894e2ac3f051c08c561d85a244dab0dd5610a9d557e343955e98132ff47938c08a8a7173464d53f18a8a4b5a7cbd0171ef609948284eb19f2e4fc4758508f8bf617d4653500d8d06514a802c09d013e0cca7afcf5f201a098c802507da11e41f2afdc0a12bf558660de832eac2f1acc31650218d864082b0acf271799584e06280d10589424e204856f1319423e84786c32125584618495390639583e2eb85cb162d5836aec93b3891a4ecab05d2150a2158264298408aac30324ab05607ab9e576ab02c05d0b1d580ea9484d509b2580668395ff8b9a2b42ab3c65903ba559aafec1b3021e055a958c02f256157ee1b08034a75719849d555f980121f6aa7bc36d080d3136a7b84df1899570689088032b8157de0dd8178a84f199ca1355f5a7e64a92af9c14d226e4bf482ec2ab0455411e15786209fdb114c1e74f2b9e5641747f6880f208d0bae33c82eaabe31984ad785f5284557be82f95eda0e61b0c83b472faa4e1cbc17555eb8caa4fa4a6b4c4d9882311426a8c4cabb7576c31655e98d0e26eaaf3c6852bb21972af2cbe91c02313a9f5cd1b0b9a2b6a77fceff1dbe4fac7fe55e3837a133aaf0c68728a5577e5ae84d516b54afe3308c8b257d576616995d8a44b015c91255dd96ca2e642698b82ab9f032c06686209dff573c77f55db889611daaecc2d50069575e2248476abab0ab41155565aaca28dc2718ceeaacb137426a8a38aac719c4ab242b785320ada792c6711e4954862e68b1aa02b40e480a82351e1953d6a9094f52ac635aaae9c5f3194554eea9d8bd4aba3) (q (ReplayFast.packedGroup 6 0x33c04d809d0696242c19d8ea303223b4a200c0d101a61884068802b04620284776809f08023bd42cd89b689cf0d2c19a44019dca178477a42ff81a2033c78392d305fe1e8c200813728a216fc7838ed50d320bfc3d189af139e260444885d5125e11bc4cc853b1e1d0bfe050809d2e0e3c1c27380d301a2033c01080c50142027490a96f50d7e13f434182ff0f27196480242ff81a200ac2df82ff0cb9139e050809d0a5a144c32986570b7e3b5423786cf0d2e26bc44885d5125d10062cc8ea50802139c3d188c109da028476383590872026c74e802d0032027424683c1255e1e4c1d787a126f23b0a3d1c4e701a6033c2a797150d064fd42348ebc89cf3c1c75280d3019e026c0168019013a12ec3d1854f2e2a15444c0895f08d23af424b84af0e9a0eac8df83d109ce3b5c75444e78142139c3de879113963c2a75ec96d135e3a940168019075e253c1f8837f125e0f6478d495f8a6a14cc78c89c68f47034c06280a1005a006404e88c127e24abc1d783f108ed100678380a1013e02742008ed11df23afc77e84f112bd10062008f07019e1e8cac880a105ee3c2a3d1cf071d4a1e8c4afc0cf2b22028404e868505ee0c1481086570a2a1a644c047a386b210e42cc80d1019e02741e0879922a20d2c1718305210a3b3c2788ef088033a9476580a11d8e0d6404e8ebd087e13c404d8e9d0b321e8c20083fd0822105490f970b1d851e8e21f895f0f453c1e90f8f06ae2b034c06786cd0a9d3c1e7839713813a027c4144f07862e273c04f809d105223c448a833b1e0d5c4604f809d066e0cc278cc96d135e02840168019129e0ebc1bf83f91e313b5606880cf05ea0d2a752c09d1daa026c0c88ea4ae1f26bcb86c5c911215c2e0168019129e0ebc1fc970991822602b83c48d0a292cfe3018b3ea8b3174c0fe945923515c1630089a29e2f14dc1cf8f170e4950de34f85f30a561ec23f3ceab15d21f9c31c9436ae071aa4b5fc5d32d7d5c062928d88adff00d40c594dea86318141d2943081e70a0c07980aeadfb15c41038724823b0b3408e82dcadf714943d856f984e21b7a8dcd1b910195bde265845309995bd635b9215013a0382b79c1d92afd50262fb9408ade347a42dd56ef8cea4d5ca9356ed862e39cab75cc23154e07e4598545f954230540fc8b28a5bb517c96e8b92add305340bc4a038c860b6a101c2030236280c0bc81810cd2053418b5683ad0601e2b73c3eb0999280e1018027140605cc7394a03804e192432684cd07da1d2c5015413832a37c26f6c1951bd94cb6335804f0422076c10686b90d6a1d2c86c8280a4631e443de502f8c9219342664a03832a37e2101c16904052146335866d1aca2bac0fe8bfc8407080c334866d0933296c0928a0e8407009c32786b90cd219b44288a03265a281c24f8499093a13644ff8a11282614e42a28a05040646a2428c0272dce049433689db03fa1adcb7483732462295c4288a3709be0dec8178469148948c633692310be22962b74c66d14ba19c45748a58adcf19ac33693bca827192432696e1098d47d68fa89ca890717e4a09435786ae00562418014adcb0fc4b71c0f5085e4ab2b70c3e91d0925a6335866912d15b7e35b86ad2dbb15242b056db814614327d8c5f11f6157760928d6aa83b19a4336933b0cd657741008da19ae650746d056d589b25b52b6cc66b0cd219b4b6bcd05283a33c2b6ac4df1ac95b4e028920eada319ac336920ead9f359c2718a56ad9b135426e8a66ad97052c0bc476f85920cec3b749598c9e1ae480248758c3e16ea013c875004e256426c88750cd65b2c0928aa310a2171455256cb824a2a62a59c3ed0e95256601388750cd20494553402790ea25642e485d30baa5b2c01394b310a3192432583c90b7219342638457099a06ec2df861f08e62142a59c66914ea048c613402790ea17242e985d52d9619ac334866d08be11cc23280272966049461354b38c96192432683c9099a16e42df814d029652cab65c669024a2f9ab64c61f0c5952ce30f939692b321d4335866912b213644b4495990ea19ac334895912d3049461149598b9a2564a5983c912d152ce335866d20852566335866d2086193432484c7099a06ec325847308922564a5989698cd619a4336846f2cd52566036866b0c96192442880e10b7e2692428c06d0cda03849cb814d10a121d6335864b0c9219a4336864d10ea25a44ae8d7312b217342eb8d6f19e25b24b6549698c961924334866d0c9a17242e985d51af225a44b696cd19ed21d6335864b0c9219a4336864d10ea2bb443b8af30ba217145668aef2d9b0f24b65c4cd0b72131c0dd84570c3e11cc07056c98cd619b467883c91add5b1e1e684ceaaeb19ecaba56c58212485ab17c52921c9141615593d086db0db4282840ea8270804a04502fa05e1364b17471f8e3e504ab61c25921e952cea5985b8a493007492442ff85fe08a2b57d6af0e995b061e485b8ad7f07f4a0456bd8c0a1642b17c4af14a55866b178034a05f13642428a529fff06dcb0c4ee18a62143276ecfff1dba3b827ffcfff047208d48074fff9ffe08fc81742cb85960b72779c24104663bca955c1d92555473eb42823f239d524633885f929215aee24296b98d0e053426656b78cda14bc36053d58a76506a1ffc35507fe4f541c156b5890a4bcab59c67115d1) (ReplayFast.packedGroup 6 0x494a7e90e4804300ac00c80c501a2008434484010bfa057c433825f058a21ac444822b1216082c18b96a490d7219c200825f03270064015819290cf219c06880cf0e7e0d2cb884867803200ac10588aa8fd317cca63415f80421734445815f0b9621c4232887307f217cc45186a10cc2208c3f494bf1129217e24294aa8803008443b85d310d6008443b85d3013e222c06280d110f20b140158019041e219c2e8840102be028404d82011ebe0fe4232885e914713b44a048838cc2431243cc6010136006404f802b04221b9a43bc09f13520084441815f0d4213b4330809d120e21dc39f88291146250419c914e90ef008444180190056084434480d1018a026c04f8229062e5a9c1628fcf0dcf0cdc141415f805200640af81330042230443c88c102be046c46286e712722504010866112fa1a7c2f9887703da239243bc5fd11820084a9f859712f20e6443b46e78042248c23289750ba2246a0afc6e70042057c43cc9750ba621e20afc6e7118a0084467815f110e4be44b884df1235057e04d809d02bd233e010866112fa2504495895290ef172c48d46e78042230449b88cf10ee23647a8892f0bbe1784470869f0cc21b9c4af492b824a24f243bc92b0042027446089370cc221dc0928897127a4fc44c84877804221dc2e689629257008446086890cc20064015953f03da24ac105809b013a24dc49e8f530e7e0c5a495c021118224dc4b3889729da264426c846f1255233e460802112a2233c092895c919f233c010495f8ce21b1c19c89ae919f257c4674951933224bc7a888c1126e00842ef85e112a225764ae85d310ed254634f866101420274b508809106a1ee49af848d27e214c428a8539283625444d9899f06fe50ea4d7c0a1013e027419883350d7e196c28949a5824a58ba491c6031245266601089a90ba6222a4b6c3f927d9257e2e9886a82bf057c7d449378a5214ac292893708d2255a4a0c5250a3e4e3c2348970925f028404d809d243249e4497493d925e3d4406980d10136027434f85e10bbe3eac36e911705c207b4a9f8620925f028404d809d24323e9a491c537073e58e248ac915127a146449c49158a3a148c4b848ab8042219c2e985cd114654fc455485f804225042e988728803008449185d310e1064e105953e81630c741854021a7f2008442f80b1038a2662010d3f9080200841e489bd07d2064c35f86bb200a19642c7970e8803100405888bd81a6031423b41938802064c05888bd004123c61cc8432917b031492983e90865100605881931182034c067854f032602c49fc89991182260428c89cf0a761214b5a948f11e2271c4d794990cf217c4364833b1229064e9fc80b10042028404e8193080214e4b834401a7f2271c01080b10326178c29884008bc7034c06780a1013a582a200c999139e1a744b685210cca253c2f98401079233fc4de4401818a494a0c9c9c71332273c4b6866501a6033c4c0854f0a7611ec0c990bf129d064e4b6847b0a7617fc20081930d3a25b433280a10052006404f809d128a0cc419988df026623c419c82c7024a19e49ad85e31fa5064e04d80290032027c04e8ff11eda064c0998fb8880311ec29086650d7e42fc4a7963907d20dcc49784d3224502c63668469129e02c4293851d080102c605888b308d2253c4e3809d27e226041fc85f311be199c05292b9178102c604e93f101a2033c014809f01611e0611485ba8d3300e42ed96a90fde1bca010d3f900411896358911a89cf08f412282431ff5084e04d8019013e00ac13d88bd0421008610988910486091411e80d1018a006404f802b013a0084414873f058a082c7fd82f520110086109889101a603440678021018a4e5c18b95c90d320b12109c21309ce18943c085fd1215251616890049217034c04f809d10520b44823961706651cfe04f809d0e7d1e0627380d1018a027c04e82c50e7f0b4487a4625842654fc0f684e70ada408448582b1042e027c04e862511222454123873f0f020d3c19c88288c4b4164312856d20421a1434b82f129724bfa485d53f117a4dda273c4e72c261a6634c971091d7433cb3a48d38ec2549a45ec09b013e18143de44e789ce1a66068867d819e0d2a273c21309ce19f446980d1013e027419886990d7a22f2469c213138e1a7c47880d1013e00ac04e89bd0462234c19a83312e22237c32d86590d7a1afc45996370b2217d44c081ed0a3e2512469cddf0b3e374233ec21301a6034433e86210d9617f4316467d81a217f42b6867d0b7e22f6466942889cf4fe4448866b0042033c06980c501a24e5c04f809d066a5c4418b865b0caa5a54b5342138426139a3dec3370501139e9fc89af2e1a26f406980d1019e0084062809f013a4e5c27387a38caa426a34cc5bd013e027419a907f14a90bfe79a857f1e81084e10982ff0d02031400c955722c10bfe17f821288035c244b642ff935e198c06280190116271c2f89713122a0ce444889cf0d3a027c04e82d121ea22cc2378465056a49a4862421388020bfc75280d10032027c015809d05a243d410986990b3e1e8c451938104563b6a3d1cea50b3e0064015821305fe1724068802b045621ac43382011db51a6600c802b013e027416890f50426034406289a511a622ac100822b11120b1427ec8bd1db5100617f8ea50802167c4e088eb01a2))) (q (ReplayFast.packedGroup 6 0x16ec2dc806f088e105c37d83c500be38fc8d981d9254237cc02c81951c19017e0ce8063007e017c13882771c6e3924722829512be05ac721941700f1017e01f80730cd2017c0ec914725420164a88831d2826263202fc19d019e01bc03986b90cda3914141816b03c259c403c803505c61ba402f8707025e052409f8e1a8df7067437d91b303b2451c95082e302aa00dc02c87a500f21ba438387bb027e1d1471247bb9bf2065470b47a582d61eea3a2d1c90dd21c1c09f8ded1bf51bee0ce8e471c7e1becb3882e302aa386c0b0813f22aa472237dce490cd61ae433682831c6e0a544af8e4306aa17846888cf506fe1e92012c0270c4e018c335866905820094037934f04564d547238e490066074471b86fb250e39042cd89788df7189c7248295012e097c232845f29b2105c721819d0bc210f43a240258286009c31382c10df646cc137895312ba203401280172541257694389211d0a257474c8e531cb63a2c1718353088220b42d19156924319ac334892112f3346456a85d31a1d2036313802702861bec137864f0d72117c48384168df719ac3368e471c9238d471f859d047a2c2c56a8aef08ca0dfc5714143804e189c335864b0c9219b41608143074e0fa42dc86fb045650647238e491c8238d414c823d23091bee335866d003a481a37cc299047a1bea20bc66b0d720b0c30091ed23de026c9b54143804e180412f841108ca10bc4bc826f1c8e37bc01c880d0df21bb420b41398cd619a4161801b01fa428c0a18139020e04244c8831d062e0564171899f1c3638ac0d3916701d643ac37780271c8e59fc9a88def1d8a38fa4cfc66d0cd6267c906801b006226e623283ac933f050c01e866913220c5c1718139063a0564084810701d626e44cf82431d0926e63348991062e0b8c18e815902720424083814301fa19ac33689d507c25a443748707137211bc09e8e29048615fc5768b0f09aa2c024dcc66b26a626e24eac66913220c5c171831d02b204e40848107028638c40138e2723c25a424dcc3e12d221ba43838e29230638ca4d9cacd09aa2b424cfce2f23c638924c8c1390cda26440ac812e9323050c09c81070cd6428c71d81091c5a03ac71180fd2476267a09cc66902720c744c88e70935307f45f3499f804e5a4209cc1591322050c039866b214603f4722803d13320b8c0a2817d1c4e267c09c90eb0dde009c03e82431d25267e17180bd016e06b44538e7905ea39424ccc669268126460a18073004600a4324864d04062634b6581472dee47b24c6c669063a382236bc9d3024a276a20cc2031c11050e161801b0dae1064160814292a3080c70141438036022c01180290c9219341f6845f01c2050c2664921924216742cf8e8c924339542cd8e4e8daf0b0c00d841902b219ac85180fd005e0b046e7897d05c605146e586271bce37a40d081390e1e454436b89210456374c2ce823727b1248632586492d811b5e07e82c3003610644be81451b9605641718027034204e48758de700ca19ac8518dcf006219b41d68ddd009215fc5f08cf115a624840f786d72c960ddc6f18ce3085225446e3497d8cd20c5c6ec47818286046220cd16112cd105e334807900f60564121947c804f105c01384191d0a39fc1ec8e808833009c20b841907a219ac334866d058618044dc83a7219e116c2178781063a25e48f78149205d25e633586b90cda0a0c4a98bf292e34d549a782828f0339b473983dd1bb11066334831712ba39b473583dd219e3762013c41707a2192c32486690582189c01383171cd65b44868801d0f01009e16089710042205c013841707a210646ee89672da2016cb654419858225c4010881712e20f940ce82e3082e05543dd8e27083204fa4bac31d25f925c6013841707a219ac33682c104be3a146f3895d074e5b44497862700c610442128019006e37e474c8e91102e039421e819d0dea0d2414d8e7c882f105c1f0896987c63a4a4b1c4432165105e20b80271bcd105e3348417062e009c6ec441787be0f5474482e300420b040138627102e258c4b38149082d259e334831d1bb1258e6f4866b0cd209c413b8dd51b9e15fc4af8de30bc22c342eb8db692bf10a4a60495d8cd25bb24a9c033003e4bb23ddc66902b20c74738441987a2097c1f284191bee24bc740441987ca43ac37787090dee19ac334866d01ca00e440680770a5617542eb8243184635cc4b487ba882f05640ce8027083204fc20b8df907c6371a20ccdcb07c638a220bc043004e0f4433586690cda197c12f87090dee254449e8419082e0de41bd8d73269a175c6e28de707c246aa4a8c7090dee097c208893d81ce029a013c3d10586022c0268051127a254470680271d0125461e882c30116013449e83df011601343a589419bee0654709493d9c2e24e61018e92925f015cb68492b82b204bc18e81671c11185e14a86169237246c80b903d046a3c4248dc91b047a08dc76f491b9ffa090c774490b99e604945f14907a1ea06d419648e1a85e572a467d5670419231607a84312bad22ae11b823d1dc5222e44581c503862b0a445c9df0392275227ec54f0bc60382273cedd1116139c27e48a38afe33c244aca9715022b12445cedd0482090c11b8ee690f3199c99248778bee2d62439c6812af521c607b886b80a2022a433c0f7011d10064c683a682bf) (q (ReplayFast.packedGroup 6 0x1e648759151231e003c10e4e1187a20fb41f78f431e820d4c220890b2c8a1e5c007922a9c1301ac79881a113ee433c7a08e1107da3d2c7a184cf0476242c79d879724ce3822708c0f924023cd411b8f4a9c1343acb438f3e9c0b01ac07b80e09c07068c14687da9bfb025c149918a9bf70a2c1488f3b23e63ce26fcd1fd262937ce79e82f91e6137c62cf8f4a9bdf07840ec827b003a59a26f6c0f9003a599a6f4cf391e6a3cec13d826104822a2a6f1d3db219e3d026efc2f91e7911f62cd8f4105fe0f54966847d0bb10b3e167808a9bab233479a4dcd8146113e227836c964f59c44cfc2f51e7925de04b89768fff03e43ff83d124011ffe0778f4b053211042d18dd11b9a1ffc30c875b01f201acb3282bf033a0cfc79f899f1e9211249908b269ba308ec7a54dcd8b4611048c487350776004c0304dc59e8233fe21294c2964f3ce414881d70b46087439d8b271e9526660778998964f1e6c94a83d91e8d2b0e03580f914ab49944fbc0211e95275628490fe92e306844b8499f888626660d2859d0476085404b80951e7225e61948f32842b0a2c0338215229607440eb825f27de3ce237cc59d12f21be24c8c44d00e2167411d93211e72075c398909f22c609843748f35298210947a0929f245a3a6a4becf3109823d224bcc0010016454a4b8c4c11e61259e798932b23cd257e1938f3c92bb3d1c1ec8f4a92a73cf4416c1731d3614161ed8f46864f067c0d281a31e663d2479f84bb098637ac19385051e6d0c9e26083291e723d0cafe81731d363d1c1ed8159064e3d6c7a64327864e4a540039298864f11042d181d7012e0a6403680671bd659141dd82350f3246243cd8f3522a21bcc41682e301d6462c4a98159253601e47a08037033e06940d18f331e923cfc04e810f098612ec871832723fa00d24a9d5fd12a3067c799492b9e9608dc79a92731e7924860b98f3c9217168c1a98441078107560ea890784c209423bfd5030efe52da428d4f52aca54b427284df14a5207e7a98fa4901b12e425f91388f77193426547a5891a132a37dc337120d1b4e01291da8cbf32d40928bd684e327dcb2c4253abb24bf209cc1552759009e013811f02422c9a013c9f3024a27aa012c025027219b401382e312fa09c412943b786a64b32129c669004e0b8c18b8e0904062662013c139004e094c1db866d2cda1bea1dbc02704a60b0c1db80870833106473843c7878e58a21dbc02704a604e4336817b04e301340994253804a259c3d2817e804f0edc09c86690cda0c7418b82f9004e05e49b182530cda050a129c6270c96192435c82c10c0225c42dc88170c92193c35c864d1ffe132a013c669062e0edc32586490d720b04300924504a6384c31390cf004e385c706802104e225c42dc822507da205cb3a96df1bfe15fcb6c42718cd20c5c17c86490c9a012cb3484cc84a7491433483b7062e0bd417c825f0406389c4a08e7900ca03fc40f827104ee1d2c3848e591c8a45cc04b81d50526094c02286d306a2189c23294d91d2a178474743b7804a0edc6e98e511c9a49144a843b7876e197c3d2c0250e8b259c0a6897c8cbf0edc16180870df605cc70483b70586021c37d81730cbd1bee334831d0df50ede81783b7004a192432786690cda1d1418e831706221e946e381951b924d8c038864d24ce4bca3d2c6490c960b0c313844707da16ec045801f079d1d1601286490c9e0b0c186897d1be20654704872d809a599a1dbc0250c92193c81783b7061a52cc4be43b78c9e09dc138809b004a192433482c1063a0c5c0ac8311076e205c0da94b31b9637546f38dcd046e489a1dbcdcf248a081672282031bfd009607582050cd20c5c39682f705ea0b8c18e8159076e09c40128139004e5a44374870722c61d1445380bd046a453409f8e1e8e8b19b470e881f0286380a396c669040a0c5c18e83b704e2009403981390cda1cb43a2814302f11d16171815902e20be47028e0b1c0603ac14988a68e5b19a41028317063a01cc08d96e8840b0edc09c866d040a55ac37dc98d0cbf080c7384205804a08141218e72840b05640758025076e09c472b81d5007a0b0c12f80770dd61cb410286fb0cbe10bc73546fba55a39ac32fc57f1ce515f60d0813e876f19a4336892b0cd219b41db831d282604bc4c643b7804e180435c802503da0a0c09c866d05860b0412f83b7023604cc00b805b0df603949ae967f0a561ba432f8329032238bc2be8e328cbf14ac072809300c6189c32f84150afa3a4474c8e7d088a064414d81a323de38cc3ed81b708863a5a2bec66b0cd219b4121857f26a62c3c5768aa308de45742be465f812639dc74381a3053606443ed8e2f0886482c741457d8cd6197c4288b0915422c0434e857f0afa4eda37dc66b0cd219b46f98df9048615fc9a98aed161e2a8c2378529112e2c021dbc0270c021ae401281ed0506018c09c83b71bd6189c072967f1c321ba404981911bfa0ca470581a305361f6c95984431c22485c70a43b780e619a4a0983172a22189c01386010d7200940f68283013e192c324866d05860b0440b85b912e21bec22f91ef076e090c11a8e528df7192c32485b90cda24844858e991d16168c729441781ca4d72012c0eb00490f1602d81328287014c099405f882a1bd2012c143004e189c09c864b0c920b0430080250b32) (ReplayFast.packedGroup 6 0x37b41158e2b0d0a16bc79d8f3d1e9a0a3c171822f033a37ac17a82f11e7e19741a688330eae1dcc1a186c309723d220f0c1e305c60db47a68f3103c238ac79d80ef0faa37be4cf8f3e83c3032400e81e09bc73cc4117819d1d3616cc0758f47267243ac377807f11d70f947a5436d845e23ac1b689919e62258e0b18f4691d7032400e88eb03c307848b048eb9d363cc40b08990877f4c5c8c741e182b23cc40f182e3045e06740bd82f51e7e07846f6836d1e9a38ac14d8f3b01de0d3415f92750eb507860bd84cf03c60bc417a80db036e23ac0f093e083c7036c114967103c60efc0de88eb836e0cd21dfc0db0452032400e91611bda052c267422f8192036c1178f3111d60efc4b18229003a2486490916092c708bc6f948eb845e3cc406480db02b223ac74d9161003a377c11448eb845e3cc406d8f3d12c60be4466422f845e23ac74d85b3077d08be06480db045200740ec822f02b245844b18e9a845f036c114801d01920efc04583ed01b608a40ec8f35045e3d2c1208e30845f036c11481e51efe08ba475cde3044a04dc7a58e2b1e76090479a804f042215b44754de38192036c9a3822b045e3cd400e82e322c205647a582411e760b147a38def1e8615f4388879b1bc6189c2208f4c877f3d2c74d80db04863cd479e88cd05f20bd4708436d81b608ac7a5957f1e8608a41718599033a3d1c1ec836d02923cc409f871121d61e6c37783bd211a001c7a0807d219e3a6a1b6d57f1e86036c1158f4b1e8e0f6411482e30b32032471983bf1e9206ec798836d0afa458438880510f3642347a043bfaafe3d0c06d8229087e0efc0aa8f309c6706e4af149919d3606740ec8f35007a258c4c88f3f037206d4798931701d647524c8c1e11e720a4c19c8e9b03b2258c04b8f35007a018c0ce80eb22da26447a48f4b037638461b68f30932310fc8e58f4292c73cd41218f4a877f067406d822b045255fc2cc82e31e863d2c09f83d90e221e6c1df45b382d63d1a2c9c60905c6032406d82292ce208bc0ec8f391e6a025c14a85b312c6164c74d45b385c6036c11481e5045e18242d98ded1efd1f560ce829b08821f543eb80970dff003479c83c10b324d522d9cf4b06db3a6c0758f3f033a036c06a80cf1bd61bfc7a6899106da090c79a8f3d03b223349a78e3505f60bc417185990b5a3d0c32e83dd1c663d240db8f33262e460c9a8871121d63d043cd86ef1bf201e424a8007077610e498f436d93221bfc7a68e9b01d63cfc0ce80dd01b6018c6f58e1105c6451c79a803d2cc608a4b3880770b3216cc2da8f390dda44e47a18dfd255210fc7a2836d1e91384674d80eb033a38dc79a803d1c2201da71bc6ff1e9a3a6c0758f3f1c6a3d0c1ee8e3300fe3d2437481b70e0e460c79949919d3603ac79f819d01b63cec146834d048a224c17192412301224e74d8f3f069a0a3407588cd1e6a473c12f82611e72078412e46ff9d3603ac79f819d01b6264437f8f33036e3d2436188931e76091471b883305c61d6c46686ed2d0a3cd2449ce9b01d61bfc79981b71e92110c4c88f3f033a036c06a80cf00c637ac44982431e6a3cf40ec88cd1c664d3c17182fb05e23d0c2d7865d022e37e47a091c926a257e437448939e92110c44982e3228e3cd48599671012e3ce2449cf3f1e921b0c22180eb033a46043e991250b324d3c44990b31e6938de075834d048a48441a14e3581b616d49a34e3381d606741ee843f0f2a0a6c1468f4d1c63189c79d46ff9322067474d80951c623d0c2cd844107ba1b5437f824303b23cd2718c137030606fc6f5880d0206264406d8e9b0dfe10f47a28e3106ce067406d80d500423a6c6f588cd05c64d447a0805d21a257ecaec85af2bc11bfe0818095033a036c37f499181b63a6c05c829505360a3c79c8f3f1e7607840dc81b51e623ccc0b089911c633cd401e824323c638be171822893230d248a3422180e200840709321050e0aac1508f391e6e3cec0eb8221043a03b439d880124b617844c88f4492c706f44b18f488b2707840ec82ab0aea00740458e2f1e860fac7a5859305fe37bc1628de89c5f15d41d98f7e9c5b117c8f44b27804238b479f8e2f164e3ce2716c28d053638b2717c289052a38b679d8f4d01f6112c8f44e2b9e620a7c1158e2b01ee022c1e8916102b23d2c17190cf2cd2189c7a08f431e9a0d4c2be90ed259938ae798829f00de3cf417a82f100a23d042cc80f71e960b8c7a383df02c638ac04783ed1e8615f4876908c9c573d2c0288f411e8e0f7c79f804f2a860bfc07b8083058a189c7a68d150d863d2490593dc88fb3d041a9847c9c530fb4b4e90ca9c3f0f441f183cf06be3d02110c0210b3e16747a1922f1e99002e0d6806505ca00248c591750e6a003c11040098012002c8c846db8b320f441e48f4300d21b6a70ecf4d0882110c21e8f431e923d147a383c9298243fca108545243e547c306963d09a734746d584d31af90ade21e82b69c3306840d18e159e620c1479f42bb8512098415d4e11a2aa4712483c289120d075614c80f91c2238547a1844703aa386470dc59d1e95075603587330e6e45cc875813f231e0b9498b8f3f013a48040da93211e6a038479c82a103aa3cea70cd3d924023cd270ace1101f20a642d184411c2a4d0c48583c11e8a3d041a88445084a014478f4e158f2e)))) (q (q (ReplayFast.packedGroup 6 0x113422a91ff233e3d247a28f4d0eee1f4c2f091df0d860b8c30d8599046106160308f31035a025c03285b305ca061421b845308aa47fc7a48f4d0eee477a0c2c0611e620b940eb81131e7606b404b80650b6603f4014830f0e8e1dd48c58255068a18347a682a3077e3a6c7a581611c221ce2089c1131e66045c08a802f1bd6061479b88ef0e36018479880fd278a09463878779254506160308f31035a16cc07e81d705ca0c3c3a3877504a20d0415a914d0e6e43ac9e2411380c23cc40d680fd022606142768ac301fa018479881ad022606142d9809709da185479b82e503ae45d48a183fb2349185604b85b300c23cc40d6806503061c5c8ff90eb26921f4c01787151e9a1dcc2cc90ff1e8a178430a477380c23cc40d687498b6603f401791750e370b8c1164715855a16d438a471780c200bc38b91d105aa512a38bcf4d087a2b0a089c0611e6206b404b80650b6600c438b87190dda45f48ff81131e6e1c6c3a490d121963d0474d929f1e951d261568e1c8e37018479880fd01821f5409d8e9a8e2b08c4171914282271c6c3bc87490e2e1cd40eb82e52486086c15a922280c316cc07e8031021e3ccc04a8def12a201847a682a3055a3cec79b80ef00ce044c7a184c11e924c247a292c30876457a089cdef00c23d341568f3702260aa479c81d70b66006c06582a31e761c546f8821c8e2b08e44908e9a822737bc0308f4d055a3cdc033810f1e660a8c79d80ef12a2037c04a85b301fa00c439987350e2a38ac8c5411181d63a6a030cdef00c23cec08782a1053a044419a4061822604440178deb00c23cdc3b98f4311de054c116477380c23cdc0778e091d36386c79e810f1e66044408985b3005e0be43b9822c9c3709147a54e099bde032c00d892080c337444a88def021e3ccc04a85b300c23d242218e1b00ce03bc8cf875d12ee3ce41538e089c6b3d2c6f1c3e51e8d01866f1806701de25446f7810f1e6602542d9919f0eba45440308e0990663cfa030c2a71e72075c0308e0892a3043c4a84def818237bc79f8153069538ae0c2843909da103c7a24e11818208ec11e8f3b1c0a3a6a704c4c11e8537ee01180290182038c8ce4def821e0ce4088802f12bf257c19a4de38222043c22184411e92440c7a14ac3a1fe3d124afd3dd04b923be2d785b70cb91dce6f587731e9a11042cc80951e960f744af86d48fab008c01480f923f516ce2d98287005e08a42d987d51e9a0a6c6f747d580520a1c01185b30062006c0178deb29ae124411587738b5a588a2ecd3dd1fca0cd22d9cf3700460a647a680c1089637ea193c1b1064e0bdc79f4593888210f47a18f450142205a23ec23911dd0efe22a80c1054627dc702436d855e03041a543438546467215fc0eb02d601e2117cf4701f211240e98f4300d603047a5802107b203841178f3b01de0afc56182ad05523cfc79b8f39069a07842cf87310e6a1d6cb3b42bf9e763d2c07c8f431e9a433c9008f35048211f2117c06b089203e40608f4b004203847a191e905463cdcb4f85bd03c22b520e9c1d301f25a720e9c4531fda074c1178f3683c70304143828f03c508be7a5802100d6030407c90cf24023fac8f4954305fe37a20f1ce051e75078611b823b1e6a436479d41d388a6130479881a11fda166403580c101f2074c7a68ac31e963cfc01082e501c204fc154870f1e7207568a8908483a73cc40d08e0903a9035611e8f4a8183035479b80c903c63a6c7a580c11e76074c11b8f3d1e6a48049398f47057e3cc43cb90eb03c1074e7a3836d0e22074c79881e182c6035479b857d03c208ba0e9c0c11e76078c74d8f3d077e3d2c06a8f37019206e493981731e7e3cd48b0829703a6007c1a1821c877f3d1c39d836d8f360afc7a581e31d36035479b80c9219e022c1b6801f06850db60f18e9b01823cec3cd82bf21b21fbc7a58f4105fe0f7c2ec42bf9e96078c74d80d51e6e0f441f683ef1e863d042cf908c81833d2c0f18e9b01aa3cdc0ce823b051603bc15f83d107da0fbc7a18f410b3e0d4cb32924701810d0e2cc859f21963d0a15fc0d51e6e3d2c11d81e31d36032486792011e820bfca338ad307be3d1a0f1cf4b01d6078c06a8f37047a067415f8f430b3e0f74b3282971e7e0d0c0f0915500fd0afe2d982be868706e499542bf86863d1404c81e31e8e035479b823d057e3d241f2807f0dd21bb438390f703c23cfa1a1c36701aa3cdc11e82bf01ba43fc0c4933e83c7035479b823d01ba02ec15f8f49087e10ec7a18f4506ce078c1e883e31e821094b21956083c702ec15f8f49087e3d0c0f186e90b6601fa15fc0d51e6e06740dd81bd1e62425c79f40c18182035479b859f087e087c7a481bb037a3cc4117c2e51e7d078e38380bb01aa3cdc0ce822f1e7e078c7a481bb212e3cc2117c1b9036a3cc498b813a83c702ec06080d51e6e067406e853908763d141b3896703664cfa0f0c19d037206d41df8f30829f0a3c15f40d583c2035474d8ddf03c503562d980d503c203ac03181bb1e9206e479f822f033a036c03b86f10dda1d740a782292ce2076479c8f35211237f479d84430c4e3d320a7cddf03c103560f080db01aa033c6f5803d007e3cd47a081d9045608a43428303029e37e20f0c22f1e620db47a681e11d36378c2d9859283c30d0c7a1899103c10d0e0f1836d01b6) (q (ReplayFast.packedGroup 6 0x45e79881ad12cd0456039811082270004060815709820b8c8ef8f4881ab1e444e540b7818201bc7f58f390de21d74374879f00c6008407091e9055a0aac79d8f4d1e7e03bc122843d2566053c19f861680c3155c1a681ce801b03ec1a140099d3600240068e30801327dc06080090546475a006c06f00c23cda004ce9b1e76002406080611e6e003406a92bb05c63a6c00480bf086e03042a780b709da4c5c7998f712389035674d800902c2224a05bcdeb01a9003674d80611e6e00246f580b7001a03567ee8f4508723d0c2da880d0455003698b800d1e6502de06092ba80c3203c75a82e31eb63cfa006c0bf210e13b47b8813a80130ab41578f371d6a3cfa000c0c10052008c01880611e6200047a181131e66002421b8441087e10e47a68f491e8a14242038fdd08b2118c7a382ad05460abc0b18f371e763cfc1178eb51d35002600680d51e6e00047a180611e6216cc08a8009022e3d342d1800b1e7e0a841538f3b1e723744398873b0f364d0c4858f45218e3d02004c0df01aa3cdc0048f4900023d0c0308f3101fa02dc0778f3b030a0a8c14e81411e9a3ce438785a303a9045e06a8f3700c23cc42d980fd055e0aa479f8f39035a0b948fb411581aa3cdc0048f4902263ccc0308f310b6603f42848f450132045408b8f4d055e3cfc0d691e4822f04540898f3300123d242848f4509da035479b80011e86018479885b30b46002c9a28f3f0bc20a9c79c411581be00247a480611e6203f405b80ef1e760614151829d02823d3479c87090f42045206ac00d01aa0a9479c80970b660a7c79d80ef00c23cc403282ab1e7e06b48c5917d01fa006c8ad813b02b23a6c36d808c822b044c79980011e8613b4284882f1e890356006829f1e7603bc0308f3105563cfc0d682a51e72025c3a4400d80123d2400680611e62008c01480c1089203840d080f91d3605840048f4902263ccc0008f4300c23cc42d980fd22b61e5404c83d71e8a3d0428490c6801b008c01480c101c61c2a004c02f00123cdc00682ab1c5e002479b800d0556018479881af02263ccc2d980fd01aa45d404b83291e71035601780d4801b002479b802f042a00340778f3b053e035606a85990455003679f811700023d0c07e80611e62085448887110f3645f40048f37035e044c799811500ca16cc01791751bfa003479c83c1054a166497e8230822f00047a180fd00c23cc410a89110e221e6c8be80091e6e06bc03285b3022e45d46fe86fe822f044c79981171bd603bc79d829f2d1e166406a421580123cdc1718061000214e40898f33022e00bc759822c80130184798800905ca0db479f400984a23cec0008f43042a3d342d1830f00c23cc40d785b301fa0354004917486db094479d80011e8608547a685a3061e0304926430f80c23cc407e829d05423ce479f82e5061e244210ac36d02263ccc0188099042a3d121b6c2511e760a8c6fd80611e6206bc2d980fd22ea0b8c172836d1e7d09460308f31035e16cc07e80ef04a2258c8ad4251812e094479c413d8b46374409e425182263ccc0308f3101fa0ca479f82e504a224422c9cdf102790856228818b081d04f695a92550781044e03081832c4a0004b2940d580023d0c0308f3101fa008c01480c101c6038422484451e9220ac7a240bb8556267c114400180c23cc40d081131e6e00a40308f31027a0b9479f85b30002166405d80d51d36164c0608215102e3cea10ac5b301de02ec000859901aa3a6c11c89771e720184798813d05ca3cfc10a809512f1164e15082a71e763ce4077823912ed044e09e82e3005e46bcb3882291e763ce415580ef02263cfa06ac0010792035403080310036074c04580cd21de124426540bb8b2602ec79f4593800204f40308f3105ca3cdc2da8e1c817702ec74d84370002008c01480c101f203841578e1c81ab01844c840bb80c2035499580ba81ab10dc09e82e3005200bc06080d501963d2c122823d1e7647a479b40d58452035205dc593017638d403f4593817e018479880fd23a506160308f31004600a406085928003018479880fd0062111c1e783ed1d364cac00080bf0176463c8aa8614800300c422383cf07da3a6c1f48f41007e01849958f4b07a23cc407e8023005203040c28f49035e463c00090eb01c603b437780e11e7601f414f823d1e6d0616223813d00c23cc401180290182061479d8593a4ce03ec79f91e905ca3cda0c2c031088e0f3c1f68e9b00c23cc407781a10001035606a8f36800300c422383cf07a2018479885b301fa06148c7915b21d6000443d418580c24caa09ec4470036164c09e94891d3504f60c28f3b01de01847a3932b027a43ac3778f4b07ca5a4a30dc16303a5164e03083d10b2643ac37783ed1d36061479d932b01de5a4c7a5461587d24cac7a591c91e81001611c847d000a086a2c9c0611e6206842c9413d80c23cc407e932b0279164e0308f3101fa05020c2c0611e6203f4018818505460a7c150829d1e9a3cdc79f8f390b263d2c2ce908522a20fb43878e9b26564a422c9c3cf0b324f14187c70d2109061601480c1102d044e04b80611e6216cc07e8029005e03040d681131e76061479b829f061e381474d81610c2a45dc2c98f4d0b6a08aa30ac29f005e38ba187c1131e76061479b829f00c23cc40d6809700ca16cc017843708a6) (ReplayFast.packedGroup 6 0x4342003c0bf00063d0c05d8e9b001a00f479b80ef02b213047a38f4908863d347a589f707ca48740028f3f0e520182001c007017e000a003c0bb1d360034077803d1e6e0a2c11c8df103ae3d2a001c00300da002421c80071e890026006803d1e6e0a2c05d8e9b047203bc2c9400781763a6c060917f0a0a003401e8f37051602ec74d823901de46147a68f4b0552167c79c87310e76458c3cd86e9077a001c23e40038766003401e8f37051602ec74d823901de3cc40048599016e3d347a5802107ba075c21f8f4900063cfc93294251df5000e11c82e52d561cdc8b190eb0dd24f14001847c816f003401e8f37051603bc05b4009801a00f479b828b01de00247a680b7888204f2004cf31001a00f479b80bb1d3608e47a5859f07ba107440190df00123d2201ec03d001a02ec74d80b71c360a9479c82ab1e7e044c08a87571065045604b80ef01763a6c0318e0282270ab47a682ab1e7e02ec74d84411e860fa40898f4a816f00f41528f39055a3d3400680ef01763a6c7a58245016e3cd43ac82bb0bc21d6c7a286ed19fe4a7c7a040b7801a00f47a580bb1d3609141558f3f00de00040ec80b72c9e044e7a08111a53e0356b3d86f0816f076400680bb1d36091401e82a51e720ab47a6828701be034403780011e8a178405b929f1e82017401a835f1e860f7456b403d80de03048bf8f4501aa00f47a140d580de030422380d4807b01bc060803d1e92112406ac9f701c100f60378f4b001a03bc05d8e9b01820084070844b1e9a166c14790f1007a3cf2006cf3b001a3d2a01ec327035e3cc2006c0bb1d36008400685990396044479b8185269e074479a803d088e3d0c2cd83dd1e9a01ec22886e901aa3d12088c00d004203042ce859f1e9a3d0c151827e801b02ec74d800d00de3cdc11e8885001a01c403786270b79003601080bb1d3600040608deb001a08f41218f371e6a3cf48f4914703b20bec21b82f1022a37e47a084471e86058494d400d801a3d3401080bb1d3603040f181d51e6e16f410a91ef01c23ce408882a10e623cfc39b91630eee1ba408980bb1bc63a6a0eac1e3004202ec74d80c123d210dc1e68f43088a11245938f451e9207548a38f35022a08ba0eac0bb1d3602641ee81d501d61b520f1c0210182087c79b8185053e4d3c79a81d1045e078a118d139045508be05d8e9b07ba00f421b82ee843f00347a6802101763a6c0608299042a47bc0708f3902220a843988f3f0e6e458c3bb86e9043e3d0c22081d6843f02ec74d8e1f01763a6c089c07f02b2044c99542158532008405d8e9b0182037c21b81d103ae078e40b8f4283af0f7436841d181760442006c021018200320e5c0bb1d3608f41218f37269e3cd205dc0f91e96075c05d8f4d004201ac06081cb001a3cea0e5cf3701763d347a5802100d603048ce8f4b0476072c7a1859f01763d3415482af1e723cfc0e8873083c301448b041d781763d347a5802100d6030415680f92339072e07c80bb1e9a0efc79d84551e96008403580c101c20a1c15682a9055e3cdc79c8f3f0476075c0e58599043a074639a875b106502ee7a580bb0b32166c7a181cb81f238a205dcf4b0176433c7a381d11e6e072c79a82372d35072e05d8f4308823d2c8678f4107aa0d4c1dd879922a2072c0e88f370532078c07c802100d603043ff8f3b03c23ce4398892b1e620b9479f82a108be03820f1c0f91e9601ac060821f210a08ec79c8f3b03c3117c8f741d183a210740e580bb1e8611047a590cf1e820f541a983bb0f3603e4034802101824d5479c829503c2386438280ef1c5a3cea0f0d3551e723d2c85d909d1e7609ec79a824104c22a320e8c0bb1e961824010806b000216f40e8804f03b200d42b98f7e83a3182405d85bd0396433c07c806b0182550c0e8845f1fd5074e147918a83a33d2c86782ff039603e401080c11c5a37a20e5cf4b01763d0c8678f4107aa3d1c220835307761e5c3e880f9011e05641178f49034a155c2a186c31e7e3cf493b84ce8177111c7a5802100d6000405d81cb1e7608ec1208f371e6a013c0ec803506be0dacb3a41cb81763d2c01080c101ee47a479b83ed03c102ee7a580210182072c79b80bb1e7603dc8f440bb83963cdc6f680bb1e9203e41f6808f02b208ba05dcf4b0042078c0e880bb1e7d074622186c3106618643cf875683973d2c01081e303963d240d281d31e7e085479d80ef03a220ca10ac1cb1e92074c79f86c308863d2c01081e300d6030407b91ef1e721cc439d88010c31074e2218f4b004203044cc8f3b054238120e5c9711e9600840f181cb1e7603bc0e882151e623d1c1f6861a83a3019c7a5802100d600043ad87570e6a4acc10e93d91e8a074479a8367009e00d20e5cf4b0042078c03580c101ee47bc7028f3905421cc479f87370eee072c1728f3d1e6205cc08941cb8e621cdc3bb8341068a1cc4399917303ae095430685e112ee3d140e594c108ca074a10ac00110663cfc79e8173232907560d781b11c29061606091ea82c305846f9414181964d1c79a86f10eba1ba43a181411e7e075479882f903090756374874302823cfc06593471e6a1bc43ae8707035a3b340c2d0a521123ce20a0c0cb268e3cd417a8231214a07444838f38827700f415f400584720a2c077800101821bb439a807f000a056499582e302ad))) (q (ReplayFast.packedGroup 6 0x5a8a385c6cd18551c0e381846f17ca14cc29a852d18062fd460784d906f23c9c3dc881b25be30b211bc66d046d1c0e43485490e061514607470391b2118446a871523da11a45fa846f17ca1c2c60183790e1a1b3461587030a721b3c79387b3215e30b48d0941a8e2b11a45fa870b180611bc3668b2f17ca0de4615866126624c92385c66d0aba151424284af06e61b34615846917ea53c42ae86610d9e1c2a386c46f17ca11a45fa855d0d9a30ac33086cf09b2300c2a284850cda53c425783730e174c94a3c8b2e8e0b0e7c9724703a66217f461086630c022cbc2ff8bf508de2f941bd93248dff049448046f98d06133236dc5f10bf22d4a36ac5690c16169a136c0a50a561d4413646d18cc61994678463b866e0a1230dc5fb2df518661ca94048c2f33fc9474615a562420a2d9c4cd020e569a2c9c6812aad08c6185830d055608c22c2c66525c515ce33a85438cc246b22a0c1fd0a0b199c3c386ab0fc61da4280ca030b0911f605b85ba88ab121cac24451841a084430091c0886f1ff418b43c19f6a06547b143bf802252344138930877b196416a82d3274250121ddc1d10aee44549e5436d8be256b21b5c3952d590d9e2e2867323190d4e9d693a302a64cca002c43d00090c9e193834315c10d1601780332a6a2cfc1d64343a69a0c9c1bc8ad28683016c92e4327a0464d32187c30f02420494505430f94ae047c60042ff887e155c1dc923109d10bee21d85570a810bde0c1853909e2145450242ef8dba18ec2c142bba406411c19642ad8bee17cc6dc429980a622ea143c053015d09fe56d85d31a2909962fd85f71711098626a92c884ab013c04642518bfe1b3c85a42378d9e4c1a11ac5f126dd08be33390c4844308848249027046a3cba110c8ab1dea090c800421f8c7642e210ec1fd15fd085635986bf2db9078e2b983cb0b71075e3388d8903ab19c43398d951b32075ca9f92e500ba15b433589850cea31cc4c1866f03aa11bc0f1965d2bb24e44234928883c70bc411281e283ab19c457f86731b2a36640eb953f25ca01742b6866b130a19d463989830cde07542eb8d0307920e2c9f395e72bb208942488df883ab19c43398d951b32075ca9f92e500ba15b433589850cea31cc4c1866f03aa089416881e3abc237e20eac671130a19cc6ca867518e6260c33793e72cba57640ea41d78ce2304c6c8867115fe17c431c85d303fa4dfa0eac6710ce636541e48d030cea31cc89b8a6309ca41d20e9c63329d107460188f8c8397048408f8bfa8363028403782ad26e106b6b6696ce8017002c7b98f6304c23dba0c2cf291e5a1b0c78a400780de001a0b0c29112ed055e1649392829f1214a4741418bf64f1a09ec5fb014a14ac280413b87263c1208bc6050b2904563b1949c822753aca9f40c78a5214946b540c18d621abc8bc843481771a8433295aa816f1964328830880c3035cafa403d82120632006c0ef03a5002e005904b04ca403a005c26704c6401a002c3552645000e4288fbc8003000c7a58005000202ec74d8f47265605e41f2847313ad001605d8e9b000a386c79d400985ca086a003c1d91bf1001607d80028003000c07d8f4701763a6c47580bb1d363cec0038f37000a1ca40008f4309823d247a38f3b01763a6c00180e302d606942ab81cf1e7a0d3479f82f72031000679d80071e6e0a2c05d8e9b04720004374879122c625746f8821d00260ef2000c0bb1d363cec0038f370472000c0718001018200240ab815912a601fa004c0bb1d363cec0038f370472000c07180c7018a00046f5868700123d2425d8f4707b604ec03d807f1e6a00fc03090e31bf23d02004c28b01763a6c11c843f034a000c0718592800f000406080071bbe055a003c003019637ac0a680071e8612f426293d0800f05340ac8f3b0006038c06580bb1d36001c37496851ba9001e0a681591e76000c07180cb01763a6c3c88f3d105a23344e58f351e8a08fcb4281410b3242346e24003800e000c7a18071001a00f479b828b01763a6c11c80ef00c6030422380091e96008407082a91e72025c005918b12ee1bb42cc929f21a23d02005c00900063d0c038844701823d2c01080e1055e002a004cf4b00123d1404c8f4d00063d0c2238007001a00f479b828b01763a6c11c80ef00c603042ce82211e7e002c38192b321f20cec3ab814e80173cfc0d681b112f900267a6800700063d0c006803d1e6e0a2c05d8e9b047203bc0048f3f001645ec1e88f4b022e1be426081b11e91002e2cc803d00063d0c0068f4d00123cfc0038f37051602ec74d823901de002c79884c11e8e3d240d88f4b07ca1be2030c001018205640ab82f31e7900260018f43088e001c05d8e9b001a00f479b8239018208847a5400780063d0c038800d007a3cdc14580bb1d3608e407780c1086e001c08b932b1e7e4c8479c800900c23d348688f41007e01dc3748f4b22c6167439840619c3a00260048f49001a00f479b828b01de02ec74d8239000e045c79f80031e8601c452a4009801a00f479b828b01de02ec74d8239000e045c79f80031e8601c4060844308763d347a282af22fd001e0018f4300e202ec74d800d007a3cdc11c8001018237ac003815705c612f42608f471e92110c21d8f4d1e8a3d2c4fb836722fe0f941548f39229a458c374847d253e00dc7a095d90fba) (q (ReplayFast.packedGroup 6 0x3f547e584c9882a24f21e0cb2f1f423e747cc86c319b1092e000809309923f147ed8f9f08860a6c07387d6848f4bbc28b954329320f04a4f824704961cf43a0881d135246a461049a98fbe1ec41568ceb1a9a35549538d2e848f52644ea873d048e26a42eb85d319f63444717c7e919c526a6a4c8e2f0baa26a2717cdb71a961fa46c749d5a9321f144ea8c21a9f21ec24eac5d70ba633ec688847119c50f0628b94990a6a527c1e089d51f66091c99d873d0ec21ec417084d30bae174c82149d593aa3084a49857f1f01308661085d70ba6529a4ead33b03fa36842eb96d687833a8c1e0824b2676547c0fe87411b4220748d445b78b6a1ac435d85b6915f16d435886bb04be16de162862c889b11347f286af0e9639f4315828489ff06547c244c99f2a06547ec444d8c9a51e47f242cf9f0606547e4427b84f61134167967105e223ba226c5b70d661132167c27b0b6e0b3c357844d91de446c1788316859f522400c8173059e113487f84c90a9a275471742cf8e9609eca44801d22d6020400d81730b6e023447784cb05e208a406d8331031a13fc2a284352bad09eea44801d22d61ae4327832d0e963f9435c86b51cfa0094142408d9cfa01441f5835f04f6022c04680cd02ea3aa41e7427b87d60d7c9438ead07d63a9416780511cfa01ac1af86030b6e16d4b6884851d52049c89c80352bf6027c04d802104f6002c84088ae9d5b0facb1d4ea98c061d34a1086bb28520eaa301c3ad0752180ca144ea580a20fac045835f07d60144b68806b018a0334aec83cf044a16bc73f4e7d809e39f4a444ea39f2606547eb4e9d812602647ab4e9b866e0cb274cc687099a509432d8e7e9d2b198c3328d729d23025c04980991ed53a3e29984b69cff557cb0c4e7da19e076473e8e8f1cfe0764027806b213a08ac0a2821101a24b6cb3a4e8fa19e07641f694252ce93a3649084b2870b127c0238384892b1974249c49509253a1e380848f28e9124e24980349cff013c108856d2ce939f6027916101964d1c86781d91cfa16b4b3a4e7d9cfe59bc0279161019639f49a34e7f809e45840659347219e07642d796749cfb076482c82109cb73dec0ca8fbe9cb304348414e5580aa0842727c6670a5204944724e498d6644f2721d0db2b51390604f91129c7f19b49354e37a15242c4a3d488581462212601cc0321b538d6a8f933b189a38c634e91109c5f01ac04080e105560cc244ec89d155207e40fe8b329c5b14ac671470d8d3a1c32715c5292a3538a6a6b89ba9c3f025c144918a9c3b2ac455c84d5155d231646291f113952f963028be525c24e8270dc6550cb216ea70cce191a9617ec5d04e198bf217dc5ba4e15a8c22e842fa8db69c23523c32b87249c13198c7d84dfb890a37ea702c6750abd37ee25796bb1bf65ad2465c661119537ee1af8fec9be712143a696bb12420d7c2574a5794ae281a6f8c1c503862f3a6f7c4d510fd37566ea8be30bae2a926f6c0192d1537ae08f8a229bd319cc2e6868e9bc715a4aba4ddf862e05ea6eac5cd2b8518eeb71863a9ba3152409c4dc5844e187cad44cd995ea2c7426c8ada82c7058c7564be597ca163a616c0f908de4802615c031003e04ca5c4c017004601ac5c44c0f981e30862e985d71931303e9ca8ac498073fb4a124bf58d7254fc2b683912b7e1dca5f2d2db0412165a5ead2e12ab12e3e344831684a70344aec8252971304cc0be44f1812a13c421d80c2965f2cbc0b881751d912cbe7cd81731d712c9e88583c484a71a1c8b28252940b03949b941cb839629440928a04893310f48ba41218932048408f8c0495875a845fe4a638a4a35b24ccc6b30d7a266252bc1c913f929560e48a52947f19641184a2f8a523362269cda10be2134a4fbd3f9063926fe51d85f1147d267e6b285f11ad126668f6862c914b229461249919962182c65949859b4e36ac5ca8dae93073284b308bc892fb072463a4979815604aa14bc1c91a790a4e14b8293205125de0e48a4892e30c74118496781ae4fda4b1d2ad04f51d263a48cc7038629a24aec6550999254e868942492a317cc38144fd92a213f2452c8a51ae9254606b93f292571e7c6b84921824e04a401a4911a9ba4462485c5330ac11b5633b86d480130a5c004457d82c615f242fc66d10bd241e11f8ef28fab1a743ea49018a524b42475c2392679231621c940e83c71a0c0f142cf81ee0b3a2aec55d1189236e29b958a91b305bc87e41df83be597a46ac0e52cfd22ae01c96a891271a0cb2e48858a5e4b6243dc4852d6118be350862e90d344ccae0482f8d964ca2416c45722e120ae3339530901f148485e46318be218c2406c6a1171d200e2fb901c9003198496547ff8cca533a3eec529137d1f56333958e856f019c15b47d38d0e56ca3e8c51b26c11ece169943e8f3f14a444b47998ba252a23cac6610cce30423bbc3e924a51dd624288db03191dce02c91288ec706d4990475b8a1243823acc2a9258d0ede1ea83b68eaf194c848475186be45a23a4c1c5039228ba3a3c373023612ca38fc52306fe135438f473995e2174c6b8470397aa1c0ca1e47378a4a1b7239ad3f9062d1cce094839b09651cc69aa832c83d708940f5472984b20cca38dc56d0e491c5e1e48683090a131a38ac66128451c2e30392d48e071c0c385470d8cc6171c2b285f721ce) (ReplayFast.packedGroup 6 0x1d5a42cc0211135092e70d9538842b00841a3889a837f26fc2348685029a3b240f186cf00424bcc72184cf2d8e11e42488227010211d407082150ac2521ca88824b0d76145c17a92ab02860b140df82830306093c42c49bf8bae174426c8aec90b3216468885d315ad216633089bf0ba621649f649bf9c5e33ea117c689063a00845288227045e213e2a4889a845f1a2418e8a51044e1b3c342802108d211d4230808f01c205546e88ec9099e58b4a4f83392b5e092c76082b11446213c11790b709b226fa528c1e3004256a42de95af0cae02dc1e68dd12c8611a41d38475011e038445c847d285e0c9c82690630bc241a2427c84f14a21474522484f89b2213a799c6710a3214ec8874a2d8d761ac43164a23945a17445114f318a4e5512797c87b07563f3206cc53909820362796c657097a40822d8c5b127453ca63b984b49e3f15242a6882c9e3756645e84f1994b250dc5224f1597be174460a4f0f97ba17445ff4f0b97d217446124d0d9b4617446864f0799f217446ba4efd94e617445214efb837a038277cc52b29953bd60a98df888bb053401087010792195ca3990210a92089c22e426d8bf609b2779c389124111f634282a1054611f2778c22520412cb62908b2c9ddb148c2908d269dcf0e6c2194ee58d3a44ea771c69d0d3e36e276ec3c92d7535be6b7879f183d3b6e2958c929daf14ac61f4ed58a4a2f7a769c48f17113b462958b5899bb14a42958cdc9a1707246854ecfa04a1b22766c53912153b2e1b98fcc99df14a42928cee9d9315143d24ec78a764ffa762c1250abd3b0e62084dd142533b6294851f19d93afe14090e31ca9176616881bb036e17641884ebd85a2180419b8e9b27ba5adc9aa8eb9a8d60c4275ac52f2a193ace38f8be3288a2d821b3c2c906cd3ab629285429d530dcc752c11b25dd3a8e2e68d0e8ecb159c3b24e99976648e459a4e8d86e6046c25b4e87890a2e2266fc51f0a56337a73fc52518893926295852519c1216642c8aca9c83438ca0c4e298b624f4a702c48d2db500460088e409bf3004474c449580221252249c011092537ce0088e7e9b9b00447464db380223a1a167c011059d33660088df28ee700443b9499980222662490c01112412fd60088bf497cb00445f242538022094a610c0111c512f560088bd48ec700443b143bd80220ef21a2c01106892e3e0088fe697130044aca435380220d4a59fc01122fd2cbe0088df893ef0044af349d580225bfa4d4c01125b5259e008945492c30044a79495d802257ea49ec0112c191166008845892630044997492d80225762494c01129ad249600894de923f00447f4490780222cfa479c0112741234600891ee9173004499048af802247b244dc011257521de008926490df004493340e18022038222ec01108b900d6008803490c30044853485d802242aa42bc5f910ad21668fc8ad690af0804727484f8a36149c66f484b8bf221da423c5f70be2339a420c1cd14751ffe967863727351f9640987611341035e293837f01ae18d431b87e51ecd1f5e2fc85f116c51de64398a3a8e83174c2e28ad48e3f1a7434f8d1e8dc70e949e184b488d733dc2358d128b4f0e8425745a385ea59c227fc38d28590efe112959e82c306940b040718c6618f4371406f8bfe38fa036c65b12b901ae08f855e80c314ac2a140178a5e4af2008c017002227da011c5f30a850046008846f00c1004600b802306260044a46886f117201c400881fd123e07dc44d860503da13fc037806d00d6241cb5e94290cb2194449283110b9a19cca424071802e008c45c8313291a00444378071124a17346f48673102620643b087eb05b6190c16389310b4616941df85a68b47182c49443bf8022249403785a3077e0ce4a9c407180221a149f4891f2916174cb8194b080470044038802327f224b2387c6a12c811c261b992e68b6f0b2470241318c0e0a1206bc5f70e3d01c600b83170d2a11bc06b4023971e005e2db88250e12005c011885d109e01c429992631f9a3e24478884b06e6215c42c40718e12005c0118967109d008e035806d02fd005e036806b002e046c0be84971081005e4128709092e01b400b8b8910b9005e952853900e201b4a128497171201c40378023002e04c44308fbb1f6e3bec42c85a30b3e4372384c06d00d63b022dbc06d00d605fc760884689ff018423788f28993132427f8db30baa346227fc5cf0b92344a264cad9161e171c58a444d8cb2195432d85bf2ad225821e0c7ff05ba18fc32288d0859f19ac5d6945484f718b49368954848f15c40ec8590810303e4040808d809a022a040c0f9079a16d4046874b0116006404084c1029647a412580a3048d092e31686bb0bfe158492942478d5e1ac4367843508ed0206040817a833b4b74a2f413f832a3dea040c081243e0c5a040c27b0cb6522400e916b0b6a020409f832c810316d4040813f8d7a0cdc72440818626089c171827b08f2522400e916b010200dc00c874b02e605d40ac85b51cfa0234aa1821700e6113435d88af0b6e0a14158881725de123425c819d037e060c123813f15da2b3457985d11d46092c27f84df064e14d4575413f862604fc54c8aa3154e174426c8ea2827f0c4c1718159024a00046e683c1027e1c2438786f70ef21d0416791df1f8213247e142cf80020b3c2648fd28e83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39649008178980715bc6014d1fabe6091c89b4d0d853e5a3a666c46d08b60382581c5d70b962c0a60cd60f27d52cb6123905c93671a2405892e52a7e01742b685fd165a4e444d94b2da5ca54fc02e8021071e24b459680078ada1a14335802125fe57140038f2d20252cb601092e52a7e01741c7892d029a0e7c86792ff1cb205e24d9c6850cd60ea41b1889303c60f2c4d984c6962f17cc1fc952494df39f41f84a519b1636c2463c1250b09213e3918ef325cd145624985148e630b44398480d8a5a1b02398c7312a7102c640680b108de16ba423c5f327352036058880d0b62211c2e69388908f07245624799901a1e640e285b0901b2034250473989aa1ce4b3548418b8a174c25084d515dd20b666685cd158920362e285d303922b1a3d1c52b1a4d1ce62e68aec8b6b16d439c45b18b622c023ccc9e10b9a29ba3abcb2b16fa1e7c5c947419a2a172c6da4739962217346da46f99a8e173457045b58b8a174c58b45b18b9a36722d7c7990e821e647518ad28b5705ec0bf804d291115ee2ff862c88bb18748db427b8be22a3a06cc66d090e1972058c0b101b21a2413d42c38cda21844fb427b9dba121418e952f04f611bc463427b890a54bc1e486f904f611bc161434188be0d02058c0d9044a02c2181c30902e60c4217ac2ad1a99089634280210792053422e94730e025094248848d064e40848cd82251b66020ca8883c507e102c606c845f0af603641e480b10cb60c0c37c40b181b215ec11382f50d0a1a24010847301c205540de80b08af70bd406c8021079216f43d1861f1e3e0d0223ec6bd2c2d0f1e1a3834901c10bd606c83c905ea51bc1e342f585ea036411383c90042133c0aa834188e6038217ac0d9079251bc810427f952e174c5e8424b8a6e08bc25884af071a2482117c5370912218449083a1096d06fe41688471a21058613e8e550501036606c81610c1206fc0d78f250a721a24b5a831d0eae08ba0b0c0d90d12078c0b0827f04965ad213fc0d903c608bc0b0c87b27763f3206cc1610a7206fc06c86091e4a06ba06cc2d102c21a14193827f029a0bd406c43278cae12e42dc42f58df20f342d782f50cb909fe193822e81b305840df86850b7a386c06c81ae845f303c44585d30bae2104682416185a205820d7c1af04fd05860b08609064e06fc11785b5274611e4246834125be204485788130f6a527c33086e10f6211f425194cd0af63c549ea8c0a88fb1ce44cf85f127aa356a1a0cd0d1e163c1c0d78d031a3e34542f8880c835f175c0d7422f82c2182419381bf0d0a1a241a083110672558c1174341829a3cb418e8e710b610bd601086b50d5a18b436991ea835f17445884185a26a1c0a0b0c161030a0c0cb2b418582c2078c0d7814d099e02040c282f5290d06160d792f30c9a05840a681e3099e020419381bf0d0a06140bc422f9a1a3c2c3cf8f06830b0d0408d92ab030a343478585c11e0d06be0b08225064e06fc607868900420c7411790771ce241cc221847d25be57bcaf6881d060a1e0c86d8fe11be606bc01b85ab14a2213c21480931ef1294601b906f0132213e7f080650c5611b482a808f051e3c3412280ed1d8245b22d5c5ff225d11f66868f0b1dfa2cb47834161837e1a1434480210b7a390c70d83cd029a055418e822f20ee41cc184844302c211b40704161a0721664065847d054e023ca179055209e03bc0b0432788d20c9c30f81bf045e053442784cf0b6a16aa427c021109d16ae0a686090d9e595ca9c85610672145cab185ab1e15216632b85af09a1061683e818526a6406a193c469037e1a14117814d1d920c9c7878f0b1f5e29442a48859044e16f470d80d894a305340f1802108ea4bcc26796c71c8611e4113808101c2544408d92f6864f1a140a68ec908d20c9c2a48859044e16f470d80d9183216aea668f06864f11a40a681e30d9e133c72180810ac205e428b811b28ca4c0c85b8738845f0e9c344831d20ca0c9c2e985d71476338c6788f3117c106fe0df85ab1e2a137c11745ab88d216ac336848528d23cba2d5c1bf0b5520b642385f319c516ae4df822f9532174c5f041bf8d1200840df82150cda1214117824b1366224c46396bb0b5629448cd882d05a624b46e6892100a25442528c66d0e4604a449e48c78cda12144d9831d118d26ce2da85ad0df2055418193b32335231e2428a51210e14bc39188c72d5e169e0a9812a849700840f185a7029a5aec1258225010224840bc424b829a12143428021049656a40de857519b214bcab645a783c61214010831d04f60b0c37c83cd0b5e169c29b852f2c35169e33696af13ed0b0e11281e3090a00840a980352d5e14bc866427b8b7a386c820422f837e0854242866d0d0a1a2401096b50272132c263831d02a60f3413d822f0c3e038407d80f9285e222a13dc685060616bc32e422f879a121401095a9171e08bc07096af0d761ac451682c30a6e09ea117c0cb08fa28b42d39252842b1a244df96d70ba626ca0dfc02108d206fc299888710f63f341d5924919b207420dfc021045e06fc2a482150c3e226a717c5e90f6108562a48859044e085412541bf845e053401096c7037e11d426796570c3e03842da83492a7108be3448021063a08bc30f884f0ead29463428309060e13043d147578c3e1874010847501c205546e884cf0b6a) (ReplayFast.packedGroup 6 0x103c10a953f03da001c34188310e3e325467c8c4119ea2d6c5ee95830e5e17d48888539026e1e94676483190620854a9f840f0ada175c26f914115d611a44d94dbf980e38046344831842a54fc20792e500ba15b40f6800704160764ad486090c7a175c64a8cf91c6e310231eca9d1c022aba251c63d09451876a9f92e500ba15b433586831b7d103e10a953f03da4b9402e840f1062136438f868928e2577c99d85f51c9d103e10a953f25ca01742fe856d0c2a4ac48dd95672282082c4d981d92b5211a420745df891a2e22207c61d004208543448007062e54fc972805d06e619ac3418b8927ce123425e949f081e1b840bd8fbd209e41bc3ff85df23613746620952717b9224e44983a88453451cb6482289b7f47f44b34d35866e1804683cf0f04f926fe0038aaa9103174c2e88d06842b06bc4408dbf0d3a001c6e889bf042a33c469a8be09ba3311c26c8c609b7f1a7400385d10ba6085454c8aab159a34d60df82c9134922062cc8d35181e4b7c409881d0ec21e0c6ae833b0ab2175c5f0952704820d3a2acd2df102242bc8618e3708860cec40e87830ed6204c3b08aa31102549c175950f069e06842ac4d5d800e2acc2eb8c469a6b1a7400385d10ba62a645558acd15ae0b242f889a4842b11a410a4d1f971e16ea683ca991a0e2b4c9408a829a0f001c55585d1156504669aa811894df29bc9f34cdd8a5214945fe4c19892233ca058c39101612f56249850c96131a7434f8dbe959f14ac56e4275806609d24ccc60517a918ee2c68df28813054c47942c38d3e2c6a13ac031003e45043028408823308ac14f827c816315b41d282c2800f001c23780b1000e04642fe82750c7525c64908fc68f7b006c1d287bd1df924f628f852b1a69247656585cd19c91fb6591932517b51f4e68b85f516c11ef664d866b0042163c32b86511e5118ee64d8533090a221c43d8dfb08bb33cc095427588c211d4010856d1b8a03842428dd082731a7c3d894370bea2dc208cc007023202c4234845d0bfa1b3c23a8461027218b413a951d24061ef213ac63b0b2d04e60038461023202c423485fd06c619ac01088af0fa609d486a81388fa7001c2308021023222bc058846908ba17f41b1859721a21f4a22ec45d01611b1633085d70b962a349928ae2895311d4230927e823302c400384a908ba30642fe84690d8a54d408c801f0416247208cc6890162001c254845d08d226cca6c928f12e23064362858d0cb217f4367953506a60dcc0aa847500421184070869d029a395472c8661127a139c56785cb09ca0c3c08c46c582aa11d4010846101c211a4338869d016211740a686cf0bfa1a24330858f0cb215bc2b894d9250e0d4c947893d0c5a18244b8946f0a723c9436295af2b621fb441a497199ba14a42e58d5c927b0a8418e916e895302c4003845d095120c68a08469075112a634384691a0d11762b68dc50d0e11742fe802108d211d41b189b301c20f2c3e941198cc20464409911d25be18e43398b7721ca30a2204c02111e626a42c743079b52173458441198f6a1ec42548b68800f001c41880b10bfa1a2408c83071316195c32884091e3e4be2204c021077a19ac4b8435384565754a2e4307800e04640a286891bf10c0e2fe80210b2e58844794145835a17340a2830709c6276a0a2c4d52b25046641880b10bfa04641cc8b2c823320c422f8007016220c42328021077a17f43358687029a1d8c08c839d0716163449e8f3517ca4b84181849106a654e40de956c823302c44188465000e1d8c2fe8021077a347c0a686870cd6163c32b856f0ae2436c204899917ca0cdc1048145023254e40849047037a48544578a2c93331a1c30a96952dd11d8e0a685fd1e5e165a181d34726aa57549a780cb08fa3c3a0a2d68f028a032c057414580425a3c9aa95d5269e036c4cc828082334bcc0a2802102325ba40db8085201639f418188af0ec60a0279ac14d1e6a18541f781789e6b0534798c5fd1e5f254c2c843079ace1734575414982920d241834f2d9af6173457a4225a5d2128a003c225016220c42fe93a92a7e00841de8689000d089641880b12c92089278acb6d09aa2da2683c5fd06c6300c266940506be26ca679c6872c65299e0e181c914cd2f8e6838cf3112e2f8a4d9c5fd280a497c2c8483193661a2405885fd1062326c78a831d090a4bcc7f696b89e2b02c42fe883113663c5472a8e591d823cb478f8ea29e5b138c27296009e3f041c09580591df93c5605885fd1062326c4d98021165a0e944968d1e9e1b137c58148319366580c41895131e2a3c3478f85cd0392341a78fca992cc22b3278ac5d70b962c0c552889715dd3c3ea8e82809e1b514c55e4f07925a4a5a14ec25d053a032caed4b2d993600842c786570ae2373256ac65916592b3e34e8acb15aa2b5c58b8ace9dfb00842cb8591074a26a2751cf0d02ce3ef272cc2552c76165a72ace550b9a175c51e4e5593ae172c4f14e1b873e4beca474b2d8ca22cb2418c8311366386a721c38f2809386e34480b1029e21446fcc31d1b6304bc7de830f0b9a222a596c30d165a0c2a6c5c02119360e7c493858f1a8f15c449048318162053c05889b3029a17f46019405071e0e8c010892d0162053460185910d0e19acb018c191a8e14e47f688311bf20ce412383109a8f0534ae392f3019a)) (q (ReplayFast.packedGroup 6 0x834330842b0e062a6c34f8bc1014a1eb47ae857f08420fcc1fc8a9f094a2a7434586c4894b1354947819c885751141008e3c87ef0834003842b0ba62c7c1fb8c5688572a545598aad04020fde0528f5c853b0834400876907ee19d49cd869f1c7a1c0c100957283330054330829d0dba445c215846924c6066425285d3293a5102252c4a5288a0b24872812515d91296330827f1552224c5504199833212940f9442b800e4e9c9cd867508562aea362c6610f62511440989d310ca11bc550468b800e143e3368021090a0f243998701089a051c5c444a58d3e001c25285d3163e393c5de44a5952a562455943f7841a001c84583f70857001c2e98b1f10562ef21fbca9515662ab410080a51ec10a7634e869f28fe3b8a0f9c0070a1e31820ccc0071902174c55b41578bf617cc5d2401582ae37540cc871f0856055c00a86010d160a74252891d0a561b142f983f70a6607ca1fbc52b094a0b2433a960107ee265472a46c582ae2b5c2e68d1687ef129464d92e10e3e198401086dd222e2cb4a9383a503da00d430e96bc853b18046c584691caa1294b008675133500563a080150a5606640ab891c802b1d04362842b002a14cc3e981990fda1c7c0f9c6610dba543488b86572a7a549a00ac19907ee173456b81990e8239243e982c90fda10ac36285fd19360fdc339871f092e055c33087b10dba43949cc876d222e046c080847905da549c39184b1096607b4022840d0d620dcc05a94e31dfa15c414e8e910ffe005408f861d13dd005638f866110121eb40f980152aaa516a3ffc11f0c3a28d23e9c19907ee17344df474190621b161fb85c503321c7c2158157000e19840d78d11188e1d0416485cb1c5a338c9cc8b1708f23ad467d45cb88d252521fbc1990e3e10ac0ab80070cc2312468b8b610fa60b241fb85fd0b96339429590e50236047c3918a3d19fa2cb41fc83730281172e00381570856066468b883107ef2d84624871f1a1e0fdc28b87648333055c6ea85cb0bae10ac0ab80070042066430086c50a661a2c9708c9b08d21ef44308b13156a2b8c4b8869f0cea17cc2958e5509ca4e6a362c1570b5e1b1478685cb0bae001c5818b13156a2b8c292869f0cea211a362c6011c3506660ab819908d21ffc1ef85cb0bae2c4c34f86c48fff055c0cc87ff08d219d42e585d702ae2c4c5468ae30d3e17d477c419982ae1ffc33a81988273198488e8139102520c60a7842a8333172c2eb8b0316262a3434f81988fff172c2eb8007156918760a38c028857055c30e842b2a5118760ab8dd4885710ac38f81570c3a1ffc2e684a515ae0b2423489a50be62b2a3ffc42b0c3a1c7c0ab80071892345c1648469134a17cc672461d8856055c30e468b82ae16ba215c1571baa055ca948157000e175c2e584d908562ad21fbcc491d66343a00ac3f907ee005230ecdd52a5233bc44b95ff17c512960038aab0b9a312210ac5f317b5055e2528157042a0084302861c82af08540ab84a50c020cdc11b87fe894b0854252868a8fdb1fb45ac85f316c51fb62fa85fb19cd1a2e0ab88c7110211a434586cf042a14cc0d780070cc226cc3f68d15193238b451147ed800e08540ab81af118e1b3c440868b08d226cc299866110623b4466f888525ce14e41b98edb0fda14ac67547ed8e3e430c41a87612a561fb2418c71f0cc21aac418876914462d9ca958f0a94470cec76749b38a661c7c6238b3517663b5c4d9488182ae001c46381af0e3e288c33a939b110211a47164a23835e311c74c84691dad26ce24292f4918f055c3ff4893904642bc2ab90c290631c7c5a394451e351ffe60794950ba6072456841af8fae2d7c2fa8d1082af08540ab81af0f4b19b429987818d9e51e20d7c1570c02085401081af0c3b15b49708c9b286257ac30e45d18cda3a1a0d7c599035d1566490874c835f17442eb8d5d181e2c040d784df0ab11b1e295851f18a5055e0ab8215094b4b941d285fd193615b40108683090a0b3a0c3c1870f01103e958818c82af08540ab840f0ba23b8c367866108d217a425283df0d8e2cac9928bf08d8f174433086c717464c946a646c7859219d42e886610d8e14ac9d2819521c91b1e2998ca50676242c2a28ecf0c7b147c69944a58bd219d4771853327361b1c2a9440f8ba2001c6428469000e174459e8c810bea198462b852b274e0f7c31e4157800e1744252840f02ae139426f8a6482af510433a815714460724532440f8ba2001c77184a50cea449c3d285e9106e4e6c1ef84df081e34f23d2c2150a6e19b40108683090a1d34a1696af024e0e3448f46c7a9024ec2252cee3167a320463a84a5190918f659e8c8118ae1a7c99244a38ce21b1a207c661264908a625187fe844b14a44634215842a001ca9f81ed081e089431e8229192a33e46208bdd159a374416487a5225908a600385d709be08a4575463d800e36fc31e92df0bae204c3b08dd0844b0854207953f03da001c11284d909aa08a40038689189a325ca8f933b15a20b2489695270f4b08ec397c75f0ed64432112c007042a103ca9f81ed25ca0dcc11480070e5e175c67795e50ce24b7c11288130c8a1d8416d8bc703922f7a397c0070e5e1e92114d2e12a7e4b9402e85fd0d9e11a411488928f4b2aec7008aa88e5f14a433892df044a204c322876105b62a5c0e48aa0881f) (q (ReplayFast.packedGroup 6 0x741a242fb834a0bea4eac0ef1c0526be4d789d49553199c9784aa58132592a54ed4dd2c99203e2f8880e9007149c4014961a9ba2582547c51f17d92a3630082369517007c055805b294501c600a94e900e2548a1d7d1fd00b60eba544c65d23fa12acb1f4a5d802a150a528c4d909ca29722efd35f0bbd28f62928d689447147cb804a1b8a52147c62e49bb8a3e31b24d9cc610a4231d24bcd6a118c1231e2948c64912f14942958d4091270f2434184850b664bba440c18f0fa121762998994908307ccaa495408d5f1abc359827c84ef09dc986463d8a5618f2416caa109aa2a720ccc19909aa138c50b48078a3e348a3ffcbbb09aa2eda353c5290d4d1ef6294852b17d51e6629495168ee314bc47846a58a4a31d2161c69d0585143e63a8c61112e2ef2250cd710f3e367a245c3c925c215b4aa581f2828b0604083817e82730e4c29b86070ee204ec9758489091625e4a5140af8a56292a00ac0af002a117c0a28139004212841fb87bd05ae2f94108839b00b24bba250c139066e005423284730942117c0a286011a0e480c12c8a2d11e202bc00a81451dce0842057c01508be04e401086a5115e00540a280af030f0e64a3340af89420054239846508de051409c86010f32121419b80210e6602bc14182590a1e3bcc0c346a582720cdc250801508be11cc232814502721804683828524065b8c1438a2d096d061e43084b3071224a40c38034894304e400a80070d4a0cdc23984650c020084683825709420d023dec2d907ed1a9634183c9118d12861e486a509411e8e60a84d517fd051600a8473028a117c00a4739a9f6367a2e9c68b2b3a268499845b5831216c4288865b1ffd16c60c4851287ef22bc13786fa860714945ec8897196d051609c8015060611bc2d880070d120c64300833700422f9400d83f7028a36c22d8c015027200841818be5028e0cdc003868905b216c44dd81091bbd16c616c814709223ffc39c43f7a5c207cca369671235e4c2a181c139002a001c1fb8303000e0cdc1e487a309431284226c64f089912863418fff0df6096442e84d1037257f419743f782720cdc00a80070d120c5c3de8303991616d423783f7000e16c488e8811215e1dac25085cd0b8a0c0c55944a1894216c46b785d3154a598457747bd87921e8c440814b09222174267801d026643023d1c601004222bc070861f0f451a961e488810cb61a923d1cf7f0b7a15d4b3881608d4b052c7ff84ce84ff14a43d141999436137462f4157a98233fc1f84139827211bc00a41398272005437c8157033216d20abc139033200540ab92630df209fa1fbc82d0b8a174c563427f8bd21ffc250908b0d3a001c3448661062e09fc3de889306e620b42e286a484ff0fdc13f46f993160e6497c8571100e519a352c6610bd21a7436e91170df2495c35247bd8cc217a434e86dd222e4b9c977811b0d4a17342e28b0d15c22c5c57c46a58d4a174c9c28c1e8df31a7433086a50ba61be45ce8a5102811a9634e8aa516165114546450f8042213c24292ef1b9a0f0c1f880b302de5094ade41578272001c0cc8c8b002a143c2fe898b073215c4a3384650d4a145c0ab46a58f7a082a287c0070332322c00a84650ffe055a183c69f2b3a13546d64303867651ec305859d2a1e1c0a14ecd7b09aa36a209cc139033200540a285b108ca544c14e81ed1e2a210434e8689000e0c0c2e68e1d0d4a198428784d515410c0e420869d03da001c511429da8ce0c0c0a38f308273066400a829d060e14942328138853b001c0cc8c8b053a26ca511c9ef0d4a288a51ac18b2815288e5a28c0093df31dc26a8c62937f062cac3413996ee001c64592bf0272548458449b3aa26055e9d381570b9a04e457285fb151d266e0e48b6c90830c1c26a8f2c8e73436c86994048b63210434487390941055e0ab81391a9d128625085b0932b1a0c1e484850b661d324b8d55317fa149c5f7491d98fa135463448c78c4e2c942dc48818d060f2490248658a4a14ac62a48478a5214ac69748318a525462415c529142d2006294852518bd1ffe41b85d30fa714ac2928ade8ecb1b6c5b98cce8e8317d46dc46c58c3e16f2352d5270ed219847008f150d551a2e34e869f191d143e6038bcb11262ff20ccc01523320662252c5290a56314224dc529159d07ce341939c833306640f9849b0ba614942958b9308d22dba24dc5250a562a242348a8483e700540f985d3093611bc41b449ba4c611a4215c5250a5235920f9c01503e610ac294851f0a562bb457c92eb15c110ae00a842b094a126c2958a9a893719d428b86a504021d9424d8ace894b14ac572442b88d2498c13dc5290a4a2baa0f9c015000e14a429581f324c62ab20ccc199030a17a4215827b0ba6005423492631726225c5be427b84f62a2a215c0150bea17e423492631b3e225c6b84199833209fc330829d16e210ac2e98b2b173e2d44a1b82c90eda1df440991a706762e8a215c00704fe005453e8a8f05921a7c4d290e5150e047c28789d0853b119400a427f800e2cf42e98a7e83331a240038317041a19840cc908b07ee0a742e9842b0e0609fc34f82b511060cec612442ba93a07dc3b48e3d0d550a760038689062e066400a908b07ee0a745518b0d05921a7c87289a5023e2bb434589e0853b001c34483170332005414e908b07ee) (ReplayFast.packedGroup 6 0x1a3c40987610d3e24d4a7d857312e207d49c2849d1ac924d634f84d5216e15cc4b881f51dd9148e5f584d517dd098634f868f0a46204c26a95d304c116a628b8ff90f5d0d6e164876b0d3e24d456e8d29132a04740f78569155216a41ad82e894031a2418b8b2093db1a7c4f649fd8e464b9c460812702520e44970803484c319843d882610a4e328a291c69f195a32842f985230a8527c600a8b690a852456460891493db17cc293857284670cec1194893802a224a4cacd2904322b72449d4430ae501ae19b900500d62482117c9232dfa08bca47485d97a22684657482b866e01aa1abc6750d1e204c3b0869f0cc20d5c9c285f115d21ec41b9851f25ce2f32405c69f15c513be2f8854280d70b5c12c83330df600f2030cb2500c201ac50f84e509ba138c6258c6518f2498c2998fcd10ba31644788373190e5314640406b80c22c9403584ef14b256bc26a846f14d113be33a8061002a1a3c40987610e92066644393590e0501ae0308675002a2ac43474061964a0054030806b09de20ac4058a1709b2284c0cc85f308c62852277c06100d60054277814f142a17cc295880b8e2a2882277c06100d6005450e84ef0ce22882277c5f10d3e2ba42a183730a3e2862035c061164a005427284dd00d630d40cc8ec309de17cc2318c5089df202c50d8545091a31a4a9784ef18c5202e38a8c6880d72c9427184e500c20054035814f101614cc4788c4f1dae2dcc61f480b829e1a7c622886518aa0e642f988930a8619cc63b406b964a138c2728061002a01ac7e683731016311cb598c4e90173f341b9866124c62174645868f15d2204ca1b8c5680d71a7c63a8c4500d617c428b8e090a860dcc339889318ed13be8d48811215e204c3f9860b297e2e5441383f309de4a3ca5e47e795d21f9c3388bc48aab1c547048c84815f1c8c973811b06e61f9a035cc75188a17c44ca84332b2e31da030c69f002a198433a806b00c202bc34788130aaa17d42a185290bea1a7c78c96fb08d2294a2aac675002a1a3c409876113e626844f5413b8cea1a7c2a140af83862c9426e806100d619d400a8b4b0d1e204c3b08b2d1795018603586750d3e0054330813b015e01843478813090a053c4bb85730a2e202c25786170f8e1554a1b8a4892ef17d42f989f080c302bc09d806b0cea1a7c00a89ed0bea053c0308a24815f04ec0358675002a1a3c40987df0ec212140579421285a046c1b9938516b102be33a869f002a17a42b9868f102619840578ae906e64b9c405d4370a3e291a09dc06b0cea1a7c592801509ca138c09d880b0a663f340a788f10fda185c66f8542901719d400a868f10261a7c330814f16da202ca1b8ce0901723c428b8572827719d400a813b0d1e204485788130ec21f7c59284e510163f34443837302363aac9c28be1184a2174a3d860b183d202e5928015168904ee59284e300d619d400a868f102604ec33a868f10261d843ef8fcd110e0dcc08d8eab06af4e145e8413b8ec22be466141398a4a14a4529406b8cea0054330806b027204ec347881306ae50dc2348a0086af19d434788130ec24e140fa93bd0cd621644d08a4505db14d43c041f58cea1a3c4098761270a5bbc02288110ed60b2417687f30d3e19842f8856711522ba40fa96a10ae6202c08e851f06ad08561648ec4827719d400a86610d1e204c3ef813b286e28047e6814f16c104ee33a801505923c0c2af413980d619d459280150d1e204c3b08139027629544d08b70827727f44d08a26827319d434788130d3e04e45a385170a6e15cc2f9897682731d844fe8a2b270a216426f811b1bd604ec512406b964a005409c81c309ba19d40358bca82732d3c59284e50cea1a7c00a85330d1e204c3b081391f9a221c478814f0c2e046c66f9385042a15ca09cc675002a1a3c40987610fbe19847e6888706e6046c755938517c204e45774b4f964a138c26e8675002a2d3c0358bfc969f2c9427186750d3e005434788130ec22d145a785170a6e15cc2f9938717dd2d16271869f168a145c29b94fb0ae501ae164806a96e717cc38a4b7189aa281a5a3c6750d1e204c3ef8b47140e137c24289ff095e0e645b0c37316b33aac5044b478cea1a3c4098761168d2d3e27184e511e22f7c5a3d48127092d1627186750d1e204c3b087df090a1d34257811b06e64e147558c14967b0dcc7824b3793421c0a59ac25912c12b3e02c8ff69563204c3b08ace928735c4578885f83fa549a39bc693102a1a7c330873729d21a9442f8b0b1561217e2b385f103fa250a2f2c56d10bd08ce33a95270bca08cca874b2da93a2afa595c8130fbe3b2c7554b258d120c6c590c01520e92c4e5f2907100625362585c52529d12c2634f94e895032a0444a81f9164126ee7e683731d56185c4dd4b038bea17cc5a44af9979e54ac5a74aefa86e2fc2576c5f50be62cda50cd2e714311cde39b8bba95c717d4b7d4acfa70e1c0a563c56d1805216633394368bb30d242ec45af8ca22162193c683064d035e26a80d6899316bc264421f8c66087a1a2c02b0689241e55b8906909f230442743bf8aea0efa55bc56f1c852ad604a8e9c955b198474a48db8912236a0afc52902bd2aae34f936485df198c177452180c645b20a0c52b02810986290826085ef0fcc17b42358d3e08d21a1c4110685087e351821e868b)))) (q (q (ReplayFast.packedGroup 6 0x65e01187030cea005434788130ec2549c0f682c90abe046c0cb8215112e3c5c4d08a3c842b008c02281970e0619d400a868f102a0b242af811b10261e9c3b0952703da08bc174899b1e2e0852174c023008a1c0c33a80150d1e0b242af811b10261d842b982e9293a0bb44d08af085db19d401180150d1e204c3b08703008a0b242af811b0ae60ba4a4e86a115f6008c38182c9002a19d492b855e85d32e5c5c6879f0e462e02117c66116a6331c3cf852519663c5c653908f0e1e029465e801706e6108a0cbc675002a1a3c4098761008a008c38182c90abe046c0cb822f1342221c6b8422f8592005433a855f02361a3c4098761090626840ccc8871701065e01180450e060b2400a86750abe046c34788130ec2065c0cc89a1284235c20ccc01509062e5c3cf94211701044e3478813102a1f7c1774045808a066433582ed0cea008c00a81130e060b242af8061008a066411781252899044e0308023008a1c0c0cc822f059219d400a81128333008c38182c9008a19d400a868f0abe204c3b08199024a250a0ccc675002a1c0c164855f02365082089cec51965011633a8113002a1a3c408876b10261d84011870305925bbc0f6804503322684a9f8af11aee56e46bf41998cea005434788130ec21c0c4d08942808b011433a80150d1e204c3b0802303310116089801500461c0c33a868f10261d840228215934251320fac74b050901160118045042a3502022c19700c2008c00a87032dde07b433a868f10261d849c2811b0c0a07d4977837313fa011416488110ed6056408e8215131e34246c2953f160a36940f7821905d215ac1da848107ea0d7210ac1c9022507d61cc85950cae12ca0cbc0230226065c0fa8023002a1c0c33a868f10261d846a4885f15c907d62fb8c7e832f19d400a868f10261d8438193850236065c3cc85d30ae5065e33a80150d1e204c3b087df102a121439192ef0b520dcc2b982ef2aed044e08980230cea005438182c90abe046c09288871965044e0118cc70d12044c33a8061002a1c0c34782c90f3e157c40c8cb302361e7497c92ef193a0dcc26f83e7062e01cc0c0413b8c82129a089c023194e333c01185f70a5619d438182c9002a157c2a1811b024a53543918cb2804704ec011811303ea065c2348015060617d410a94b48607053c34f8573042a33720cbc14f08d219d400a868f10261d8434f81970a8617d4662419799ba065c9c241f5804604ec3358675022600543478811215e0cdc12881f5060608544648c1d28f6182c60b868325ca54fc2b6838f0746081c4b34303802a008c089813b0d1207d426a95cc8507028c2468ee0842b19d410a4233813e026c14141f58cd60cdc128814f0cea1a3c40890af03922ff4b7781ed2a7e359ca808d6c8277008c23480150046044c33a868f10261d8411981f5060604ec2f889a1288104ee11981f502750c0e00a869f0ae607244cf41f599ba07d421542338cea1a3c4098761090a14dc258898702360dcc9c28ae92881078e30b8fcc8227008c23486890466008c0a7869f0cea005451781e306061a3c2a1881310221d843da87c5215e044c1ad835728da4b944d08c9706e658521adc5dd13422f3ca2b8bcc822732ac656811327a90d5e40c87eb0fca2f4c6f18a9683c708cc01180150cea053c347881310221d8485783030a624d7c24681e306ae506a0f1c6090226182c4d08bd30d064b942b681e307460b3a181c3031995044e5e58cb7022626421abc5392db508ce011846904660054517869f0cea1a3c2a188130be21d8442e4233802a008c29b848506ae12c2011c23300461a7c33a80150cc21b3c291835b0d1e204c40890af09de24d449d85290f7a224c28196ee927719d400a868f10261d8434f857313e22684a2149358cea00543478811215e204c3b088871216046c29c93852186510cad2857289df19d400a868f10261a7c3308e2f127624d21adc01509de0054011823316061a7c443811b0cea0d6c2b9435782360d5a449d4371a5e5404694449d8ad2182caba42339126181433a849d002a1a3c40e8783102242bc409876100461b3c130823313da25c44cad47b2346566a4b8c9a117f108ce33a868f10221dac40987610cc250dc6978beb04662b7249dc7610fbe3f34443837302363aac9c28aee912719d400a868f10261d8434f8893126a24ec4f685730be226845f8493b8d3e42dc2b94935802a09fc0fa87bc91f318049c648938c0209840114523a51e1514051449d893a0054277c8310d3e19d42a185f317920854650449d8046221c08d801506ae1814130435b8a563abc5e44261866e08da011c69f002a280401182611e2a544c2b942618cea005434788130ec2121413084df16da16a42b94261890a19d400a868f10261d8433085a91c5e15cc44987ed2dde07b40c3402394021a7c33a806102b200543478813103220443b087eb0046544c24e85730be6148cb77938503da0114a9f89a106b5008e33a80150d1e20443b588130ec21a7c0308159090a16a42b985f10be6008c5f78d3d12760b24b779385023a27f40f680451a622b7ca9f81ef1a7e15a4554821909020ba2011c1c9140219d400a82611ab2280434f867500c2005427788f90046328a47cc69f09be150c2f98ca511f2324c5f2812725f113be6ac869f0cea0054277449d8cea) (q (ReplayFast.packedGroup 6 0x3bbc158828520163caa114c3370e6101c64c185f30e061a34659404580e2544c1148015008a544c50c8715146501c6291801508de01c449a830680e3286c330869305ce01c250dc6a9143101c603894e929e20494a914229a8ce0dcc5069513002a01141144a0d88de2832183d49f060e19c43398847185226cc6bd43078cc21a3c1738542808b011478a830694332da43469442860f0c1c2a141d383a64b24998868d2b3908a634988130f6a08a45b486ff28852836a7189bb004508a6a8993ab0452283250bc657147d284e242839119e628061d2839105d127f624296b52d7605347f68ac70722108a4f8cac729c507ae16981ea88bb12143a696af08b927be443887b090a11760e8845c93db2b542c849bb829a2b1a225c44b24051a36092937b27721a323bdd1a90ef61b524d9c1251195268607b82848c37186c54d499b9a6e15543d8497da37228124bcc1b701c125c6341896692932a1c2fd8adc89b7135426d49439d724f72406c6cf101924ee5288cf909ba290a49ac7ed09b22da2491c4d91e4d247658389e709ae2bca476cb970be22e4a0f2c1e513520344115400b813e008404d800a91cf266ca74400b8016139c85048c7805600b42bb489fa4424404140489794c20fe45274893a15a51ac26548659a96363c1fc8db68df71bec0c6485d9952335c1fc8cbe9097438c945427780aa09da218c60101960b041538d0708620a02403c52b0a3e34e23ffc1f90a1d1f9e07d84768ba714a46be446b8ba611aa3f2c66324511f8e1fc862e8f33528c029917885cf1e6429482e710251e7601689b92c711dae31a850e8ea714a453142618a5209823a3d1a322751cde2fb86aa84bb099469941b581b609740da4725865a0d2c0dac32d036a0cca329ccd7067632321b8c6530ca20dc236cd6d72daa3682364c69d2aa11a96367913b0d92182429c8a2d0ac1185e4258ce30bf62d7a079c0f304f9174e2e986171ae51a2e294851f1ac118de4a48753113d185e1bc837d1a95174e1bd837d1a5916a60e281c3199115ae53581c91461155628f85251a61143e33194ae8a0728a429d8a2a89df57f491b832e860f1a7418344e187120f0c1f844db89ba29b21b4c369099912ce25e830c89630f2c22644a586be43ba245d00d1da600d2240d5b11706136c4fd446380620eb2211c4af0d761652209c3f513ce137c4ef43f589ca138458343ab80ba0eaa1f3c53708690ed602d83ac856f068415b436d84de53420e7c0eb039d0d76331836c86b741b481f859f20f50d5e82e830c860719943c387e306fa160c32092ce85df1a1c0a68ec885d326a478342e7a86e201a130c51f1ac508be2958a8e832f14a428f8bfa815f14a428f8d5a80c34c445c789f6808b19cc338829c804702bc011804500c2231c295814f18b101860118045032e1c0c0578061029e3194b3084d908c6312a030c19700c217bc0118045191e1c0c00a91a910261d843da80af11da1a2462c85fb16820cdc11b831718ca0494b3094d309b2104c5898c4a815f008c0228c81032e02bc2348c58815f14ac0574197808a008c61d81c918f102be2fb8061808a008ca4d868b14b901160308045004602bc23484a482830dcc0a040af80c211a400a802300c20114057869f045e065c2f98bb5187e1364b30422f88de0182057c69f032e17cc2348c50808b008c02280610d3e00540a788871f9a046c30b86c7015e17bc1308aec815f232c38a8bc4808b011435480610d3e008c00a80af190a46a440987df137625e2057c06108d200540118061008a12944438fcd02360dcc3f34045802a008c03080af08d2011434f81978e2a150c31c8bc5134a31a2057c023002a018423480450d3e1984aa6881323522f1478188ca80c302bc0cb8061004620041cf852525ce147c635419992463c5c3928127025226a2057c1970d52008c00a8689033202bc4d987ff2d7e3872057c5250d4a2eec28f80af18d506663548736832f06640cb8061004608bc5dd8c5f0d125984626946d13de38746f488130ec20dac0f6940c845f065c0118a0109aa072461a4199832e008c34f80150d12066411787ff0be2150470e419780c2053c0308023002a06640cb8c751c120dcc4c3419789be065c2f89263188d0666011869f002a53a42f8897d1871018601188650046018417482e70be6008c00a87151239018600a802303321a7c0308aed29d20bbc181811b0e464be4977837306ae30fc26f8c5486af1a7c330835b167631ac1fc81408607232c0e48bba80c30054030802303320ba41ab830318aa137c97c8c3e86071c8c34f86610be620242a183030f5a18dc97c92ef06e60d6c63583f90db21fa21adc69f0cc217cc40487ad09be55c462143578d3e046c09383030be6315447384df17ca30fa181c543119619cc5dd8bbf09be122c5d942ef8d3e30dc6198bb109be17cc4658c3105db046c97c42e9802a008c34f94e90be653920ccc02310ca0662173cc5109aa3152117c2e718c1066601180450d3e00540cc94e90a1e1ffc70485411196127c55741998046011400a81978e2a1a7c5e28555090a1d1c46540458be217cc62b402380461c0c00a96ef008a07dc33a82c90abe065c0928af0832f008c38182c9002a19d42af811b110e065a022c0230e060b2400a8675008a157c08d8197024a066210ac5291479) (ReplayFast.packedGroup 6 0x81c01a4315862a1a0418e4a8792520cd2542c8cf06692a062fe947694db29b45408f2104763baa540c24504724112536d05b1e0208f48164895a80a15bca6c41cd9a0a073464c47a38f4622545e881f716a11f4e4a287d294d7001c1834a699b2631c410c8afc94cf0054338854282bf0dfc0af47498a3a1d22531c48507220e941674a5d83f22ae252cc20124e1239633388e48b670f2434185b294ab295427184dd15d529564ed84d513bd294625d84c321c512e625f84b921c529260bf8ec113ad1c6655287192585058e0b58162811f180404744638036118a4d0c52913b5023e91089a1011d290e0da818d281528fe03180691e1110fe81a843f207528f6003882694670084050809f2102271a1c5c2b504d9094e1ce838b04a623ca518c531084a484a515d35520ba0cb208cc66b0cae15bc08c4a29a5c200d4104890682331a1c49681190069094e0a9891504a608aa430c65728622182513d6bb0786248248ac68712292896056801b00aa241a510c3992609287eab88d92943b061c97c8a1ba56246d24c5c5fd13164be464d8d469433182c2fa86c8833306640224a17890e19b427994a0941b017401a49fd8b1e164402e8df293df345429d8cfa93670e3c1d1892c93370dcc3f24995824a35f24c1c525160d25460928af2926b04945c1492b90e61acc4a249238a4a14a45bd47b3890a1ecc66c47ff8ffe27440fe89ea922b0b54b1848db83a2236a473d3cd0819232e5cc81c513f5143e34e850e911701548bc488183ce03ca423d17907cd155629585549063147c4ee47ff840255e23e9c2d100c11e8e2bc8a808ed70534a43808d02f51d8e07c92008ebf498c29b8dfa8e13438c01a44db89b654522c3c033288d154e2fc87fe849314ec124450386e6161a134c6630bf20804134449b8a3e14945c34409910237ba14bc37d124509fe0228409055a329414b80450812126c31e81e304fd126e156804508122fc46a6804508120ab465280450a06315c00391a910261d8438a85ef09360b848e18b6f066e08dc3b18d268a071a7424d95470bde4e143af8761215e1df436789948937046c09288871a4d0ab6281855309361c240228015081220dc38a82ac8e1300542048045110e078c08d876a8937126c2818409008a17cc63f866d0a66211a2a9c015081201142a988050e2a3092281c709002a1024022827f0a061c4e3d187150e251e8e00a87030f462c22281c409008a140c40247098812011413f87d3002a1c223e9c0150812011413f88050be635c43b1c52308de06fa384c7151aea1d8c612449b808a102400a8ccf0be6594466944098936008c384888b08125afc3e988308813222c20487090046001c3d7871517f1222e38484090be2539a384c70909361024011888b17f214cc00388cb0a3e078c69d48cb82263a342af4709893614cc33684090046001c02288470e2a1c2424187a5000e1c54b818a848e13001c338822f0e061c2457448478f0217a224dc49b108e008c204849b17f2001c44596bf0abe049456e488b8be2355224dc4090046001c44586a909361ef2445d1a910261ed43b087150be21c0c6958581824a0b842c094d284d707e41354855814a4e7a418c00710a9102620480230a5617dcb5f80070226157c1b9811b25de17dc003811306fe1c5457a44099062008c00385f7081214ac38a811306e63f34a1a485582263aa42af44098bee1ef438a8409022520c601188310bee001cb5f965117b120c64188023000e14ac2fb811306e62a5c752855e9063008c41885f7000e044c1bf8abe8227198408986350c663e8a424c2d101b120164a88bf08ed718f42af4763824a157e46586330c7e157a27fc031183107ae2ba81ea8913122427f44f58a3613d23a4c69f162d18765fa92e489e3032469a41ab835613c22b9c56d0c39148e26c868c855b1f1c6a68ee31b460ab458585730a86137c2718c850ce634542918a728e273b8c4d98d748a473b746da45038e7224ac3cf90b689375afc24d871488130dfc6034367864a24c2183c21f0ed6150a173c0f92bb508a60fe836683a702740508510816319ac460848725ce1ecc0584045aa7e01120b6c95d17a904660a98230816f0c7483a4045823202dc0228187004627f44248a1328cd0466022818703a6008a05bc045030e008c0e989fd1466008c022818713fa538c2b885fd002a19ac1738337060e04648d4881b0e26074c343868904520c7409b92e7016e0ce4402888d02da1d243058a6682db2154a9d8503023e05b403a888a860f0cdc0c385fd074a03cc04f8a1285cf008c00a91a9102601140c381d30cc20b9c2048a1325ce0c1a254c4851b99102648a8408860f0c1c20486a91335102634e88e6860f1a7429588e685cf46a440986611ab21c548478b53286e2d22114c31d142d074e2998dfb13dd01c61b99466808b074c022962100e2181401186890ec60c7442894670e7e10244f641d3ac42011419b86050232008c3438689141a0c7445f82d106920d1c498407180e2074cb108045066e181408c8689063a04bc0118687002a22fc19c8a331f7a2014187860b0e91074e02283370c0a588403881190d120c7433583370c0a2034011868705a21cfc4a1830d068e12a2038ca0d2a2600540e98023008a0cdc50680152c4208a419c95130c0a04640a682e300e2))) (q (ReplayFast.packedGroup 6 0x10c20a83810f121e3c3c886f31396235481a83ed1dd103ee81c800b0082111423b808b092e4b9c20394f721ae00c41a884af0e423d9481a83d101c60bfc205903a811733fc04583ef1dd2002c0208777206a40e402d903701c6051445d8f648117002c0208777206a40e402d80e32ac249b459f903711763d940a2808b1dd1002e0208e4d001640e42448215206a111c4c3839300b612ac216839f21a243bc71f921f066e48fc0458ee9207a246c07d4215930e40e4071842f084a3d9481b821501f205bc8644215884a40dc81c8411092e3f7c10a835901c60bfc4e588c520761e5c27684490a9e43ac0db8169a4663fba07cc1451dd1002e4c38489207203e409381290a6e104424b842f072612ac212839f206e002c0b78169088e43448778623207a008468f4169a0721acc81a8169042b0f6481e4169a07240d41ac80e305fe231481d84cd09da112432a8fff0a9d002e7b280e31c9a3ba40059035028b0f6c086c35908724ff446a400b8d66111c86890ef0c52188c228800b1a3d03e635985371c9a40e44c390c9085e0e4c2128ee91eca40dc01c80f9206a434490f8629207a238407dc3e5002a2b6207cc3db06b210e49fe82be81eb04bc095810d095d038e0ac8041049a3ba40718fdf02b647347db40e3849a3ba4020903902d2021c7db40c3832a0d0c7db40bf89823f7a05ec273258d010607d80f501f240ac7b28ee9057201044758a04808303e477480412072029e1f2903c80831bac37b86e90f221d0c07c8ee901ea3d9401c80fb2056038c7268041017a02fc0d281a3033e068481d90311fde3f7c19489172052029c81b9313082a3ff48198215098240d2020c0f51eca03f437586f70572030c81f80f91dd203d47b280fb20560ee4020841102ae05121a1c1911fde042474f414581f603e447080fb205603d47b280f91dd2030c81f82b90dd61bdc1dc804106f21bb403180e313ae05141a190291c3e10fc205c191242e3fba1a1c411019a102c67f913125ce40cc1a186052125010620b804104be098c7fe875920510de607c80fb0856238423a8378885703e4233815687731bac37b80f91dd203d47b280fb205640dc8fa903507720fa44709033082a4a74a00804104be098c2bc8ffd159e40a21dcd03723ea40d4061903f1c9a0ee4018810b021a38a21dcc0f91dd203d47b280fb2056032447583b903223c8c7f743b981f20de681c8a4915a21304180c55720750ae607c8ee9049b05ac81c40c3a072030c81980fb20560a3c07c8ee900c603d47b280390126038c1f082bf0dd2093481d8443034a1f6a126c0f901ea3d9406190331dd200e41f082bf049a09ee0c88fee849b1bac37b86e9018640cc07d902b051e03e4774806301ea3d9401c809301c609344ea87db206206847ef80a7082a245c81b40a7814e098c1949028849b032406580c5088210f481a90372792142422c90f2818703ec815828f01f23ba403180f51eca00e404980e31c9a030c81a844120720f6c15f86e90de21e444ea87db0eba40c40d2819f034240ec7f78fdf042a3ff413381c11dfe0ae210ac10f01f2031410a928d0d0e0c045288b2e842b043c06284c309760ee41a8877281fb06547db40c387d203341af90ef01f640ac14780f91dd203d47b280390126393481c816b018613047ef80fd087a33fc81b40fd83420d7c07180c50a4220f477f80fd09722832061c0f91dd240e407d902b051e018c07a8f650126038c064903b0aae110c0d280c3032213b44498fee8273385c3604135856a07dc354874f1025031e003848280eb01d409a8023018d04d63a98075100228bc19d8cdd059204d413d877f0b1104d6a8985172b0101d63a995130a2e01d4ac080c7000e04d449181390856120c66e413982720b44a89851700ea56040638671000e46a440890af0a72448419c832f0a0e4bfc10a8b950d4d04e637085171c0904d6a8981390856145c03a9581018e04d466e41398dc2544c49b866b042a04e435392e50ada2adc97083a3092627da09cd5130a2e01d4ac080c7000e1d4c8d488130fe61aa42b4860b147a179c19c930e826b5c0c13d407599ba16241bc86a7145e09ec0fb82b52a26119467785cf0ebe1cf4409824d1bd201d40638135062604e23afc27b145e07dc15a86a90e9f1d3c3b08b7e86f30de45174589866e248a1bcc27b0d660de416886b90dc215b49d9437999ba1aa421596bf018e21cc0e1813882bb05744be426d99aa09b40e48da684db0de45d3826d1af2309c2c48dbd0bea2c4c72745898d3a3702136cb151b8233545d382b5038629d461381f70cce1a74896826d19121d7c6a8441b88ae411a1e0c66507810de63008337046e11bc2348d510b12370434e8d791a3235441bc85270cca20243d6841b07e636f49478a1e8b1317cc6de42df84ae0a0209dc2df2a0e1d9c2c487b902752c4e0fb8b148a171a742854b098cd61972582c023024119ee33d867719212c0e0928c6695f7112477d4af9803a5a3257ac09724dd2bc60c88f7a95df24d45984aedad322b94b4b942b16612b96587969717412b8e011942b2dd51d063a08ba295bf008c5798aa710ae2a42258c02d0962122a56ec6ab1672150a2c0c7b50ec25a84294858095ab0b4474d4ab1800e5242557c0150e292aa600a9414954b198c3338be095373f3449d4a8f8412) (q (ReplayFast.packedGroup 6 0x3ba40208ee9206600ec0028fb701c640e40c08557093e0f8451c8e8f146d01060028fb7026640cc023803b01c60f4403c86ef0f8240e42ab9318807b00f47ef80412056010c81482950c4e40fa021c03d1fbe010481580051f6e0654b7c8f64808301041468289051e40c4814903f013e487201ec133206600147db803b1eaa00f477480c31eca1d2c0028fb701fe002c81b843b01c60f441f68077206900f687586ef017204cc81980e3021900ee0059037000a3edc81d9039007a10e481a804300c63ba401d82bf0dd21c1c26080f880c740ec0059037007a10e481a83ed0982012e0028fb702f6022407e4043a07200140538ee900860234819404381f6432201ed039007a029c7748169025900f60a2903f01d240c40d190392076002c81b8099000a3edc020803d1dd200ec07580630526010c008403d828a40fc0749031207600147db8041015a01940258293007a0042032d03b00d240d403280be815b03bc0a4404ba076051481f845701d240c40d1800b206e02640028fb70082467c3ae80c31eca026c025818f015a3fbc12f81b701c20a8c815834d05790526313902a80c7018c0a44145828a04b20a4d149057d05160a296e32065051607490310536068c81c800b206e02640028fb7093e050c774814900ca3f7c0ca8f6502d20514005903706aa00147db804707021e243c283fd09da063ca358fee8293002c81b8099207203a481881a30536050c77480051f6e052407e816987a21d2a0a4c00b206e026481c80e92062068c14d81431dd200147db849f06e640ec0a480e701de3d94815804b04f240f40b487890f220edc81a83ed21b215747fe8597096e228a0b4c00b206e0d540028fb7093e011c1c283810afe104413b8ffc8293002c81b809903460a6c0a18ee906aa00147db849f008e462c3c6824d0701050e03183e101d6452404540e9a07240ec0059037000a3edc02081bd089222e481481332066011c24f835501d23ba40c0806307c203ac04586eb0dda1e2c1c084151eca026c43b903f15ea067c0d08fef1fbe043c1e3927a81d300147db903b028640fc07480fc82870014099903b037a010422488b9028621bc04e809b103d0516208900a828740a414a800b206e178430480051f6e40e4819849f207a0f7c0a1903507da28b425b8cf482870edc2cd8d24826700147db96e301f904b60618f64821b472481e40779e9e1c443cd9260801700147db800b01863d941f98429021a40ec8058ee901d601da086c509121901de81b80051f6e3ba401d80e30082111403b810d08ee0f4403c86e90f2233fc81c80051f6e038c819849f20be40d486b87230302155c529410d800a3edc21480fd832a3d9203bc4690aa240e40028fb71dd200ec07180fd00ee1bbc3e08cff263640ca07ec4451dd2001408690c70e4603f2086c551207200147db803b01c640cc1f0849f2d0503f61b0846f280e10041d3858d123503ee260817a81f33d547ef40c3800a03f2021c0051f6e00f60db800b831e3fba002c00b000a030c7e6803d1fbe041c0059033207204b477483e10085030e01e8fdf001640cc81c80050aa2038c37787c11f9a04b477483e109d6002c01e8fdf000a3f34083908308d209fa046c3df207900f600590332072010401e83d107c20232021c0e3008500f681c8137007a40d40059033000a154407180410e5a3ba40bf808b0dde1f042748497025d022e01f82be807b001401e800b1f9900f601e8469000900f681c80e300820a1c7b2808b206e00f47ef812d01f100f60459037087201041438f65001640cc20a903907a600142a880e324c2043446287971dd213b487587c1239a48cc2758fef0046052401e408b80820a1c7b283b301863f7c045843f03225b147f740c3a072002c81983d301c604b477488d50dd21e4482f903b0376030a045d039001640cc1e980050aa2038c930879721d61f0491984eb1fde09fc08490828017022c256800b0789022e04590352072433c77483db219e3ba4b718f6500b6038c46a86e90dde1c1c3e080fb092e04cc083810902d23f7a07dd039000a154407184e881170014234800b078a12ac868868300b600143a886cf0762051430e400b80165b8c7b2400b821209ea002c0fb001600142328c2b29b1001600281431ec9001681e80210082022c043821501f60fc47749033206e0d541e880e311aa039420a86e9082e500c3c2825f0af215fc7fe80591fee40a40c88263000a3fbc815903f03660a8c40b414380a6002c8ee808ba06e085481980fb07a240f481c808b00a6013402c8f651dd23ff448d857f2801022e7ef90370116038c07d83d107da40d44e5879721d648cc7f78215206615f41718143049b104420a900b1ec9050e07d83d113961e5c3e080e3118a13b4011803d09d606dc180408b9fbe085481980fb07a2002c0718ee9007e050c37487072466022a0a1cee901c601f446a8142842b03ec1e880e307de0fa4774903519fe40dcb71810d1ec90516010903c82873d944709159123503ee81c800b104a547c08d8c9701f6313499d82c90e5e4e1207dc00b104a40e442880410ed502360468ee881174f5c7f7404391aa050c7b2400b8082002c045903301f640dc1aa804324a6575c81d9035092e038c81c83d305fd010e04580fb206e0f448198355092e038c21987211eca) (ReplayFast.packedGroup 6 0x14e42ff82811d3602a419c887708d2119422d8ccd078e0aac08185990f920c5c2608e231cba00147378e57056e39d2055c531066e038c2da86ad0d9e178c06180ab01d2062c07d80fd115e486c07f8ab7151d03fe19b80fb0d5a038c29886cf0bc6030c2da828301fa22bc90d80ab01d2141c2ff80ff0d063afa081c02300ea040c2698e34820701d4011826d0cf6553c0818dbb1b86360469085c70be20c0a081c869107620d460d88d318f503fe29883372b021b3c07d86ad01c6178c06180a90b6a0a0c07e84fd2582008c13688af243602ac18b8211213a00140ee84b90576010a07ec53101c6152a07dc0e30a621b3c2f186ad01860cdc2da80a904ae152c07040e9866e4abc32d87290925038e14183370bfe14c4284840301c603a436040e3866e193c7ff80e327b903a62018283014203a42a688ae81ef0014021826c81d303a420282830a12028419b85ff01ee4424547816104ae03e62a68ccc81ef0cdc14286af0156096401a40e9850610142018509066e00bc00d82d9135e3ffc071c33308da22e2061c531066e16d42ff862905be333205fc1ed14d502e63818b8b13a501060118703008254fc50480150d120c7480b87ff0be2159c50891a910261fcc40890af015a18243388ae913a607c434f8661107e02e419c888d0a72028c838908106523fd417b871908f2041432340b985a2210c508868520c222fc9ef830b0d86089c0d99079098241ac83a83d3068227fa056c4a30bce029e19c824f15a9010638181ed008228242f8856715522842020c689002a0c7473980230d0a210c2b692e500ba28448d48811215e010430484a3067222fc16881d909150106972805d0ada371434283bf0b7216ec105835f00821244547409b8cae163425a408d8a6a520a03cc0790d961ff403ccd6b004601de6b682d100ee2dec19b8d691ad6001c03a91a90e2a20642f7899f0fd601e46b3860b0daa28f410b83390d0e1cc418e830880f319ac168807716f6255ca9f856d040e27f203bccad00ee2bac04d807918be01d4046409b8d3a35b2046cbfd0cce045203ccd6900f2070c52940798d3e17d42c980751ad6299c6b640778bea35a2033c53504fd00e61648983134a551c0f48af2806f0724583401380ee07cc032803d27f219ac1e882e3122a001403380390026001c13a826d0b3e026c0538aa7011a3da47508f77229a01e48b180350dd200dc02c807d25f200040918af2814f004c03b800527f207cc003826d0b3a00f4470823d0c4e3c4a04dc077122a0194033801304ea2a3c3439105117d023603b803d0026001c00282e30af20f440468ef7229a1cec3f785da811b004c003857907a21a6203cc68703ba12cc8714013807201dc00282e3007a0f44788808d00263dec03c9050807300f403b806500ce2454343866b00aa26a44cc9141041624b4871830d097a48941f84013811a00f4788807703e60194033800505c615e41e881db237a094c7bd9067007222ac1b694010dd21bac82b907122c61e2c145821b00260e0c2088894811b02340a68077007a23840328067122a2f9450e932722b2396a046c07700ce1a1c1de830c80cf01dc00282e3007a027404f8091013602840108f7b1e2241448388ff501ca0a44033808d1fc641ec0d38103093101e691e88aa80cf053401e807703e601e4002809f004241441488f1101363dec072809d1fea0284838806727f202340218a332102130442d907520f2138c0d5408d81a6034403b81f30c4101e60508021013e22244db88e10c4e420203bc065007a0f440ec80770b320f2442082e3147e01e404e809f013602840108f7b1e224144838906b1fea0394b4084390f2e462487591431fc60c1483081a91bf901e633580770ada01940ec88412b8a23cc972407780ca42749a380d103b2094ca02806503b24d3c32c95d508fa28aa032c03d28ce538ca9f85fd073a019403c8077123627b40a981e480ef01e403294e32a7e519c01e807709ce0be44a9407780ee01949fc836b008a54fc13694e30cae00f43358d0d011a034406989c70c42182c110408daa7e538c03c9467073a26a40a9895280f300f403294e30ae254fc1168735123501dea33836b008a4fe40c38d8108de01d41b98d571b8617cc6178069824a0f02032c36b008a4fe4573818715e6149c3329467073a538c44889a9163254fc1368b1d0c1619dc57385f30e921b2457e85391502062cb83404193ee4f4201ec04106d601149fc866b28ce538ca9f818707d60e7432b8651284a00f44d49635028e041cadd831922c203dc09096a708de24747de403d8082519ca7183eb284a17f41b5804527f2027c014809b00421b9c01e88b302e63e5a031c02101420c5c01190711302271c1fc894e80830104027806313520fbca024063809e4dd419b90cf0f265012025c26d061e06b47de4047805200bc77a4043a12a0d6a020c3ef0082051ca0283ed284901060279196807b165c2c8839d03c203144d4403b81960a8cb784005807a002c81b8133206600ec21d81a5013200147db903902863ba40c78fef008213b4021946b0095010e0059037013204cc819803b0876069401e81431dd200147db849f06aa038c1e883ed05fe40d2020d039001640dc01d81332066026421d81a5007a050c774835505f61f3c3d0824d07f900f605c8133007a))))) (q (q (q (ReplayFast.packedGroup 6 0x17f4060846f158e51ac07486cf0ae24f8c32c847524fa0cd2060c47500de03a42a4803b0a8e17f4367859101f618b493e80c081f717f42c89047018100ee2a385490bfa1b3c2b686831136187c01d862c81d317f433580e880df17f4335806f01d30cdc86a406f88d21b349c78019293e00ac04e8193041601144de89cf129e271c46f866700dd03965818bc2819314cc28b8a9b2be256c2060c0fd081e2a12054c56f0b2901be30585690cee17cc3a4913b15560ce4a24824f10510176333874880ab14ac029c5fb0db90136b3e8a4e80671d1c862401783da09fa005caf11fe9000e026801d00061acc037800b05a206d429886cf0bc6014c365845b199a0f1c9608fe50d0e5842005c01700061b2c03786cf006614c42f185ff0046553c026801d00a6002c21a86230c561b7c512805500ba139c56f949280bb3f9498e8114801714c400186cf0066013400f801d0d96008caa7806f0d66005ca138075014614e4227875b28160b1c32c800b1c2a1b743d89117106a2bb416d80ff19b6430c5eb405381960324666400b8bfe4b940058594809b00cc037800301ca030200bc0a9009a0b440018033002e1acc03785ff110a017400e8053281614241f340a9800614c40198487002e1acc03785ff110a017400e801f0dc6014c32c83e70eb6502a026c0030a621b3c0198487002e01bc365805d009a13cc315813280bb00cc03785ff01ca211a019c53100061b3c2f1803307420e3403786b3090e0e7c1c9810d006a24a43658885041a3ffc9c1846d10d613f4315813304b64b0201cc677143100ce05480fb0066007400f805d00a233fc00186cb00de1b3c29885e30d661ab42da86290c46333401c92c10046045418b82ab11c2004201cc5312b1a0ecc152832b09ce16f42bb92930a62563428393b3007100ce07d80e9006626e2074c06f00061acc08680fb01520ecc29886cf0bc61b2c01a816d041e0e1c1b280e905a2113408140e98a62000c359806f021a1b3c36586ad0a722ab42ef93b300463854074410d805e26fa07dc0a9076601bc00186cf0a62178c3598395071e0e8c49480fb068a28d448340fb8a62000c36785e307460e3c494806f0d961acc2ff9107031600d48dd824712c2116c2368623078e16f4011831701ed039600186cf0d661ab403780e48153433c05440e5814614c42f1810c815301bc00186cb0d660a0c29c80a9003a007c1d1805d00b60e5c02b8145029228ac7f684c901f64114790901f1f160c5c18e8aed0f46050c07282e302b2223419e88a682934e0c246854d00de000c36785310bc61b2c35986ad0d0618a42368ccd0266089c1e3961082670c5c01c81332012405c1228ede828b0b4418b80fb089a008c2608aed02fa2c147d640fb9fda132483540a98bfe01bc00186cb0d9e123429885e30d5a02a432c82d105ae24a44678317096208b448d8038815301bc00186b30d961b3c141848d0d5a14c42f1810d255e062c2ef80fb00662adc99a838706ca37cc10784c9203e02a484c40fb8a62000c36785e300de1acc3658283091a1ab408692af031600d40a48145097e03ec3148a6d0071051629880030d9e178c957818b006a1ab45d68144829314c400186cf0bc61234957818b006a1ab49d986870ae20516232925c821b12342a684050eb624a4af4934a81f717fc01982471371004601b8ac8800714c4702801100de14c42ff820d021a03ec02e820b073e077c2348465219e233c30a820d0cd61234871867f2766574401184370242000a086c01100de17fc8a080a10eb6113c086400b8046427401c831704da03fc10c800a821b083446780fd150a04b420d810c825b19aca5640fd83b64f8a07dc88b0869004600880fb01f903fe0118c3d039231ea01cc02315722c645488aa70d3e17d401c40438086001207ec0111462519a07dc18b013a241a008c0fd01f6100c07f801123d617fc316846d0361041658f8a9514fe0804559401180de04b40088023020904ce01193f915d9004600880fb014610143ad840301fa04ca0a1c89d16222e8c0fb8c24825b004407d80a3080a1d6c20180fd025a04ce414846d078d04b607f85ff002203ec05184050eb603f42328ccd025a0cd432a8659086e405c34b8875099104b67ad810d90de18b207fc0fb0a9a028a07dc01101fa14c407f846d01b6062407d8afb0a2103f62ff853101f903fe008806f0a6211a466680ff021a484c190831f0266089c342812c8267187c3fe811580460c5c57690112006194c66d410d802214c42ff806f2b021b04960831700462bb471d40ff8a6217fc90980ff0c9e0c8436040ff8bfe01bc236845b08ca333407f810d078e0454096d11b2c2104561118352821b01bc2328023021a1ff4264410d820a10dc80b41058ffa2bb207fc67f0d0e10dc07f4103862e03fe264802315da405a07ec01911821e7207dc1892a6e16c207cca5d190503a6aa78075104642bc1368985292e471c5ca951e81c714a4346401180de00442ff80a327c6096c04f80f8802317fc29880110d820c8c90940ab84063912008c64d0a6214342d8845b08da2344008857a81532b8c36c406f8bfe14c419b80e30b6a02ac1d886c111f2009403780c304f901be07185ff0a620cdc05586c1076223e403785b5050656040f680a90187095c66640a9804a192c327833711f2) (q (ReplayFast.packedGroup 6 0x4bfc526860b172a4f5429c8885148d074600a869f0ce23ab20e6c671002a518a0dbc661101506d640589f4836717c453341af9c22011205fd3f913ce02fc0d789e113ca00544f4867115d20dcc4d080bf25ce20c205fd3f913ce06bc4f081b313b217dc01180bf04fd06ce0db81b50d6252040d789e127f2279c0118041000e06cc2af41b7836a1acc35693f913ce008c003804113b6038c1288a54836b4fe44f381af13c2010401180070906274430383371c7e276c36b812f01c626340568a54836717c44f241af801606b69fc89df13ce06b40d78413029e05a4022801525f223c43b880590d7e27744f4853b13ce04ac0e8888d02120ce449241af835e27a20d8c1ed02363c5c02241af93ce06b44ef92df102242bc0d780450e36278c4f2965b0a76000c4ee41af93ce4b7c409804103da1d840d682e10236249c4ec885913c906b64f389db13be1e7c02041ab9eb206aa060c0c129b1011e00d8046835717e452c419f8a3a067a045c3e1011506a62ba8ef0834f146ca7f41a38732284a0d0c48f06d105b60e9816c833f17ccab8419587a212020c9ca6f2a85061e2b6866b0c0a4b84081897109160b442584169a7f2048e38f8ad902462b2c56b80150be609fc29581ed153205263308adc82472b640918ad115b6052456c801502d105f6005803282d32a6456c8adb2352204c303812315a21c7c19b800b0066160411b8acc82932a0c005803300462ac454c412383922af2046c6b12c0e28b2019cc99030e0234678803316be345438f817d188e048c208800302d233ec0a48d130ce2001c0c7854321ba204c2fa87610f6a1f149418be1208610f417094d303fe0ffa0a4c14902fa164c623412382fa311c0198d15030e0234368871f0c2e1ec4409818f1a26048c36581cd0ef1048e0be8c471a2a061c04686d100661c7c30b87b11026063c68986dd222e591c51d812317c1063e00391a8824700cc5af808d19e2048cab782e082d3000c4f78168830f02342948cf082fb345419d808d0da233c40198b5f0e3e14a40be8617170a2b4a0bec469294d02362e5808c82d311a4682408d9a2a32640468c47067619e40198e2d02d2344c36594a70c2e14cc5528ece82d338b401986171a2a32640468c47067619e438f86611106072415886a51a09023664c808d1a261b2c4398149838628ea046c007011a000c67d8d150066147c0d78714811b34548d488150cc200cc5af871f00aa338a019cc99029200cc0118d12806702340df83372e0a145c3658d150292311c19d86790c021c7c0e48d05046e1b44019408d866e180404694a68293326416883371a2a05a4687867702921b2cb82868102fa145c688860b0ad2061c19c832d1d7a093c3688aaa830f345438f8aa5227505f619b86010392341404681be82d3487c0a4cd13000e32640e48d05066e180411b8cf11a2a19c434788130e3e5a8423481be828b09bc225862c80774f0419b82bb200a00ea07dd5b718f5029e03a852300f101be381806f17de17cc07d8c1b0d3e051460e406f81f6306c0118015014e1c0c34f806f182e05a43828c150be205f40a494e882fb19b45ef806f182e059c2729421140e0cdc2428129024e1f4a0b4c68518362f7c0b388c900ea01e499d835d0d263054409866b0ada4b94a9f87b5275e0dcc4d98207092a302207dc06f16ad029e38180a7182a17c42b38c1d0d3e4fe460d801523522aa440981ed01f62fbc9318ac2814f01bc60b816711924b845f2884102a61244380406f80de05a42e68aa080df4fe460d80230b324fe460d950510321fac60e8167014e1c0c30586d50be6209c10b8bef0672000c343806e814f059c2cc93f91836541440987f3183a1c0c2b4860b0bce029c413417b8be64df20b3c16702d34fe460d4167983a1a7459487030bea299c0b0c7af0293000c9df41458f5e299a09fc33705820b7a099c05b28cd045655b8a28821b3a2c1eb8e8481fb0c741ab40f981f22d0a07dc41105590306001847e80834fe450780411412002c52b40b98d2a0c5434d40418d120102056c5350e15010650780ad0082282a056c7030ace17c4507802321f6204c40887f3215e284405c860b015902e64f58a0f0ce202e2005c4690cd617f4005880d251e0cdc2309608816f182c24e965528f500ee1fb862c80171b3407d800b08d200ec06481c310b900ee2fe846928ee002c07d80c100761b3c05b890b025e048475b40b78d9e11a401d846f01f6002c05b85fd28ee03f40b3816b121604bc7e840fd900e290453c8a4f14c2283c1f183e50be655c43d487b70dfe242c52d40b7816e03ec18e40b7818217f42349477001603ec01d86cf1e2241c40648167016e3efa064c89714f102de485812e801703ec2348045002a02dc104831d2a1204fc7df812b0212002a05bc469008a03ec50d8469008a11bc05b92e5110e44fa05bc46f002a1b3c07d84690bfa00ec01180b7002a158429980c906c643449d140fb8bfa03f4081803b08de007c07d4103ac0a164207ec46908de17f4367803b0ac214cc060866b01fa163c36683a9164e05e40c0831705fa0bcc8fe40fd88de00ec2b780fb8ada03a6943946e818311bc01d84690bfa19ac3678c2d0b22519c32c865100a2242c944406f85a2250a01dc06f08de00ec2a385fd0d9e0304563946b01d218b4823907e81d3) (ReplayFast.packedGroup 6 0xc4a685f31389031e063802281ef008c00385f9090603dc0fc816102260dcc00381ed02c209fc4c3882d29d21a840018a9e81ef008c00384830bf2058418340878cda2144738406b801611a401ac013062e00d43d2801b010e12b4009866d01ee01ac011926919b6524ca70870d04d901ae9b6836501ba4924341926d28f2188c2e14035810e01ac00d80131f9a00d409392e701ee018ca4994e12ac206341bd8f7503223fca07bc023010903761af936c810f004c18b92ef00361214009806b010e037400d92ef2cf21c8c0c6881e81bb0374059814b2bfa0c6c40f40b3899e129426540878e46221c879801b2bad02166858c9e80d70a64b7192ee80c34704142401b866e2a340308063003607a2031c0130045018600d80130cfe20ba01ac02303d1006e01a83c300364bbc21986b125ce498c00987fd00c620ac254403580364bbc01a816f07e100d6242926300364bbc97380b3099a19541b8806a8037006c1c484850e660cdc59a838907320cdc01a88f90ab100d601a83890732121400983370cda1aec256823300c2051c38081e10cfe377a01ac01b07120e642428733066e4f3c4b0402f806a24a4b61401b8712006c017808507320cdc47c8e330712498c009892104b24064ad08962810b12143999263066e1d3435d823301e60ca419282592c3e00d2017c01b1c660e241cc84850e6619b401786830e021c5c8718147109e43a42a7888710560842017c399005e1c8c2428733066e08448518130805f0464412801b002645140178085010e133c20d802301ed00be08c926302ae05fc1cc84850e6608449b48127003638cc1c48013066e19b4528802e8233006c08c8e3307120e64242873300260cdc44387230342133ca359367184106869e0854e82330e64242801b0e660cdc0ba918726ce5b94267886f08a100be3ba8c2080370e6493184850e661d42009c01b0cda0b44009802f01fa046434384851c8104669778059252e0eec24285a70e0103f633684850d0e0b44009801b01fa161c42540fd890a0b4433693110036004c07e85370756004c00d802f10424bba07ec66d0d0e006c24290e30026109c108402f8036004c168802f01fa5aec1e58687090a19b4871936921462cbc25440fdad6a5aec229866d27ca0f3a017d6bb029a006c00982d10d0e121433687010786212a00dc01305a21a1c19b84850cda00bc0a6801b034207cc38080fd0e66046451386011101068600d802f029a0b443438337090a19b497784af02521aec11980f30342079c49041f3803600bcb5d814d00264924b3c8ded06be248401a805102f1006e017814d090a498c303898724b20e8400d4119918e197207ed26300260b443438337090a19b43a681f325de4a5c35d839b03e208cc2e881fe80c30cdc3a692ef0d760e6c1198034805f0184242925900c2221c07e802e80c3180408c801305a21a1c242866d252e018410591390aee23bc266420b85a24a5c08c80fd063a23a2030c2d102321a1c33681a080370cdc11982d10d0e121426693ad06be3fb4242866d0036018208cc119040f016c10541199f9a03f497385a7005e14dc545401385a24a5c08c89bb002603f418e411980260b4494b8571090a03f434392f907324c143b88207230e55b40678a270231081e97c801305a24a5c2b8860501fa0cdc1198a270639004e00982d1252e15bc2b88485025a03f4343866d046257cc0a982070a6614dc45e8a8f005d081e336868705a21214096823102a64a5c3028337040e12d404d82331401081e336868705a21214096823102a64a5c2b895f3026704ac02c813281fb0b4434384850cda081c07e814d12560c4c186913919b103f6103874d090a5abc07e820b803604aa103c6870c4907fe2bb884b003a220207ec68701f907ce1c492ee81fb1894219402f84fe07a2014c15305aa00bc34380fd12e9006e014801b02a61a1c01784910e020b540f9869501f907ce343815305aa4a1497e41e98b5215aa014c01b006200a41da967902a61a1c33696530a6e11740f4921f063907a624882d511de2452014c66b0036054c16a8687025e0e7c5638a88803700c4014802f124207c4885846303d2006c014802f032507c60a9868707d2594a0f4c0310036180c27f41938cd626cc31d41198ada15c4104831d0231011e343866b0792064c0f9856d2a82011c0d4801311e60bc417c80cf2766466c26741e58aca17242a9413183ba076c37d910880af0e9c1d68057026104ee2fb837f02750786017801b222a259a0dbc1b72cf1077e39c94fb0bee35020e9c6ab0fca07463b48a02839b1c0c00a933683972adc2c341b7805e00a41258462836b149c3d840f58c72023e003868e8097159442f81fd0b924e2a013c1d3000607442f885ef039a06dc3da86890cc2154402589f9036a023c4f98271004e21fa047c0030a6e236c493839f0f31012e0e9800303a217c400a83370096297c29d91a921ba20542ee802305a20dba025c0230e7e061c00a91a9102242bc05f81d10bde074c07a8041000607343b0804b03da0b84187860b27aa072a025c3370d1215441b5808f10a20c74344812f002a154480a804b042e1dea07ac0030a6e249c1cf8a8b01e9074e0e885f30be207343b0801512ee09fc525884d03da081c02091a90f3e5bbc16d8811148a285416390af10c2))) (q (ReplayFast.packedGroup 6 0x53497994730922123c13f9083010205e208cc73f116903d61688347044e54e206ec00b00263f34925827e8163014c00580070d2646a401984d909ca35d453988871f9a5aec23480dc811f11bc029406d811e19cc00386932352346ca8284d9090635ec0098ba880a7001c349808f0c6646a4330806d002604640a781af03da02c426f8167173635143e380f500a502c608c806d011e19cc0038693235202c46d484e3029102c6003806d023206bc0f6814f0026023c31991a90cc2011c0588ceb17d2288c07a805316cd052653b8d1b1382262a08cc06d0026001c349808f0ce646a40a484df02aa04645d480f71b69055601980f716cd05266d180f717350466242871707921c0408c81550682034c460854e80db001c349808f0ce619bc8d486892a3e136c14e814d008e0f2438081a928e601b4326848d064e466c0678db3010654441f88465075d03d688b881501ea0b6a00bc1490c6618fc8c6400d802e00320c9c0170df9064600b8f1c831f005c41e4177802e452a0abceb102ee010208cc2270d8903662fc850481af0b248ec40c9841a09fa05ec0bd2256366a063c0bd27f2366a05ecc13017a2e4406480c71b2103260648d0301ae00540898d6305da035c00a96ef18e6032468182e10ed22074347867303aa011c6ca40d7817a556c5c840bd802a02f46c880d91ac61e7c06b4113824a1e7c17081d726ad0366064801b1a0502f610e80bd2dde358c0098c728193032457f93f91b36175c34988130fbe03646c88c1303fa4cdc6cc40d99982002c0e48d8881932bfc9fc8d9b09b2175c26f8d631b12221c7e68c1302360dcc06480230b16004c5c840d780163622064c00b1b2102f69fc84971ac6304c09282611b36008c2e0800703ae157c34786a30b02204a04cc68327cd025e4a88aa680ab11244bc404d801653e2020ca79012e29c42f8804d00aa298435080410cce147c36e87b7013202f4527409988d207a2026ca7900aa298435080410cce27ec2fa8099149e568c06487870f56013420f4099813229e44fd85f500aa298435080410ace080428f885711ca1f9452d811b1679015653d80970006293c34e80410cce29c42fb805513f614ac36e87b7017b057c01a8a5a80ab29c40018a4f0d3a010410080bd05c2010410085f70cce048402a852f08a902f60018a4f0082199c88b8054813329c404bc00b03d1025634e838a812756d45f44091839201ba00bc091012e005c4a3809510261e9c049819112c9025600b81130232008a049c091012e005c4a385f70226008c00a809901261f7c3d3809506e63b642c18421083a158c28e8685109225ea04ac7c5012a4c1405e4095812e005c4a38095013211e4243897b0a3a13e205ec091012e005c4a381130046005407b898f115a035c05e4017812e02440898015002e055a04bc0910226008c00a80950132036445487f50ff220543f087cb031e023c3498eab06e6261c04b896f256e13740ea82ef10c5025e04c809700ea4fb206cc0910226008c06c80f7115a02f4089809101b203dc456898f002a064c34988130f8a025404c92b7000625ea0c9c1130046135405e40d98226008c06c88130233063c4e440d98f8a14d40488113002a025404c87030906000c456897b0f024adc3368964817b004c4b24091823202444d3800b0392263a048c1130046005405e87f5102a063c0478693136219cc20e8091022651b40a7893309b225ba05ec1130046066420e86850d3e198404a8099012e064c04889b1127e063c2f988130bd61f142b1864108e225cc16880d9036a256a048c11300461a1400a80990126025c335856d2a7e3714168809111ce414c05e8f90812317f42b6810325ca54fc335811300461a1400a80910132025c16891fd092a53640ed90528327044c0118199083a025404c81930ac618d43208643011e204c3b087c503421c14005953f00ea07b427c82db0006230a0d0c0950132000c4b992b72722256a0c9c1130046066420e8099012e17ac2f685f50c12064c4d888a10342204c0c741a18bfe025404c87c5066e000c4b992b724a2256c11b8988832717fc0898023012215b4a9f92e502060efc0c941998232026404b94391362002c0e4899c8323026404985f70e39030642980c082af4cdc4da88a88233243c08c889902ae22dc0cc800311fe147c35081130322001c2fa81488233055c45b800311fe046447d80130321066645b81991206002c0d0419983da22dc0cc81a1920a07f44364199916e044c3cf88fb0332071442241918046044a0abc11302ae240c00589050046001c47b85f70a561c5448c415791ee14ac08981a11132055c47d84d5299a22da0abc11304fe07b40c88813116e055c26f801b11e9055e0898e0102ad0686089827f03da23dc3308097027a1a7448c4191822623dc3309437121d055e349800711c5046604a8099023104c633187368227044c36587fd0227244c08981c9132d044e00589ad026225fc296811312d619b44e281570f0222c2089c13112fe273434e811311b904c63678095012613b428f81910f9a1c9c0cd811b034204c44b541a18a663a3c7e396e3218e15842838ab48323147c04a8099256e13dc766896a82c306f427e415791521fec3aa85f1111e024c04b826a8263240446e4119a56e1f3439380931201044e04a80930fba) (q (ReplayFast.packedGroup 6 0x22e01286b70d721ab433686b50aae05ac045807900de1bbc092872b021a04cc703834d0272382c010921c826719b40b8812e810f046401286ad0d6a04cc72e808708e639c4a6483e91cd618b4739808b00420914378921d0eba20cc73440878066046435b866b0d5a19a43368e710ac20f841ed80871cd639b40718180826719243dd412384ce057208cc6490c9a1d142654115804a375c35c86690cda1ad41018dc9020e55ac9938dc7050a373c1338271032a043e2378032821b06940e740f587be0f8c6f24057806619b402b941c80b71adc35c86ad0d6a00cc08080f500b6080c09c4109804a08f411d8dd68207167c13640f58cd619b41f4920e80e701cc07a810c82030f941f08e8481f725a474040f581ea3aec6f040f587aa0f746ee402581ea00943698669062e19ac1068e3b0f460414ad08143067639a207ac6490c9e19a407a82a1053e584207ac02512a903a65768dfe81c7016c90740dd8f621aac41a80dc810b198c35587690f6220d43b686770aca37d4a3d938505d6142c08086130c22056c0c74033a7f20214071803302fa03a4330871f0af2008c02988130f6217bc3eb81bf0be21b3c29a858119ea19b496a40e98e3e1c0c0be81b317d100ce04280e3002a1c7c35480e90066008c029881301ea1c0c07d96a117b903ee595805281eb021407480f5006503a600580e382063b54042801501f600cc0818075021e038c0098e7e81c703ec019810300ea0214084805310261d8408a8e4901d2249c08d80e305c1045676a8102821f5bbc0d885b68207021408180fb0066198438f810900a6204c3b087b10fda043c2fa8b5d16461e7c0a78b5a821f00cc684870316c61e7c0b48cf503ee235c493410980460212081c0fb000a00ca07dc0850cc21c7c01180531026205407d86dd0fae17c43818581002633d207dc0851daa03d6b81812281d314945ae40e383ee048a042cbe70cce038c680871f010a002c01980e916ca17e4100851f10ae1aac4728cf70ed2046c16d864313363a3a074c0e31a02021419b8a8d19ee146c005803317ce34742f8806908d211aa071cbe7193e038c5b2816903ee34843338095000633a2071cbe71a3a0014019800319d217cc333871f0a561b743db815f006a33da058c4a10e050266053806e811b014c409807500db19843d886a30d3e005c381405789b201b201ec6a12ab900ee26c80e2806f2fcc02b402d801600da002d2e10c0a19ac19b802d0076001432d86550cb20b4416c9673020604545f28a63249e569a002c005066e3ffc01d866b00164b840168605030e28ac224854f115e0aec001848d145a51dc28989a303160c745f281331cb223840d6816907ea3a8a01dc03b0cd64b8419b802d007a19642b68a2a807b0cdc97086050b22061c9aa822b25824272016c09f003200b40688945031900ee00293f9007600f4074808d062e13042d5408d813200149fc83370c0a00f43a580b101d20a140118317240209b4ae78042807702349fc8005066e4b8430280e9062e246c470817f03020824160803b193630aa074d2e10c0a19ac074408da7f2001429c92e10c0a19ac046831701d31cfc16886870bb254e44fe8347029a0d04563408dac3a05fc0118ab9026e2a9c564876f1639001697086050cd6001439f82d113fa195c2b7808d151e054c9d64005866e4b84002931d045a53740c34005800a0236a9f80652d7a15bc074403b9efa2a72002c6050322084c0c380050196036c12b813f007615bc0e592ad2ce500ee109820900460cdc3028929151e2584610803b021e0424365951d062e11943b18156800b008c0c88213030e08240f680a325c2002c302808d028a09cc35886cb062e09b400280fb02aa2a3c0a48a690a3203d43118043250e0d040a890da81eb008c1368317000a0464aa7967302ce186401e88e1157203d48884167862e0014011826d250e4254021816d2b9e21ac4704155862e002c30280311936123c5f2850d2106059c40f408d8426061c104833725c2002c302866b0e4a063432d86550cb20b6464d81cb2ce62f94927808d09a205547be946b06610646104833725c219ac160826f0e4a196c32a86592ce606341af84c6831b1c9432c865512ce19f44b0416d95722a9c564911f1639059e01881cb2ac206320aad4db02d905260c5851482332f0c10c8aa681eb2b9c2f98b1881c315a42d240dda8f6430c221833b05921e0c3b486e5069e549c88680ef034a064200bc007002d036610080d881934fe465a80dd196e01e40648cb101c214ec6558bcb157e37a440980031942216465940e1a7f232d465b80c919622afc2e6899121b9037655f800b195e03740fe8bca81bb1b3465a80dd186a014c40987df001632bc0648cb10b8a038206ec6cd196a002c65780c9196208a45e540c9a43e32d406e800b195e2f2c6598023002a014c40987df01924cda070d337196503766598cb70d3a01d406e8b4b0bea4fe45338cb481bb32dc5e580dd01c232bc2b393f901922aa465a40e191fa061a06ec8fd0be2061c65740c983fa2afa05ed0e50c8a1612058d0d910e2165a049c5fd0b22002c86c82e6811f000c064408180a6204c00386610f621c5435080bc80db137c03c4053811e0b4402980070d2646a4058806d08d2037449d8093090603d423a8461023203841e395390a92) (ReplayFast.packedGroup 6 0x6aa000c001031902de0008a50815f000425c40ad80021eca055c0011019022e000878081130004128408780024eca042c001123d01fe000913880fb0004871407b80021972039c8e52a8e0412030c1c90191016e00e801f0aed015e0008147098a1c2202ac5f51665014629e8192809f19845f888050e1d00fe34e8667009d003e2fb869d0fca07440984009807e002c004800f27f2363a007c03f00aa003c004805118222a7cb238bb9243e031c60685c9016e1c0a028c00900a24fe457e40518012015c0fe8051007e031c234869d1b2e201c72785671ac23b2c3f240578cc60154028800f007e591c90f80c70d3a015c63780dd08d224f202bc0c70d3a00fc007964700a2012c2e4854108d21b1a02ac00927f232fa028c00927f2015c6c785f11b2d003e0048055007e1b3402040098012031c011805700a202bc6c680810bea0184007405180b6008c0298009018e204c34e803f0b02357c0d985170002014c40980c70d3a2ac42c0805080b700fc02d8009032e00fc01180810bee11a45f64009807e00240118053000e204c030827f03da01cc1178bed0bee29aa039c7610fbe504416d811b0c86140c747406188d200fa004c03f00b600fc005803f0a6611a40008023007e09fc31e81ed002e1e04004405b8016302a02ac1c3018e01545e6811f00ae32eca2c8ac080ab00fc02a81590171015e005803e80ab070c65f40518f022de2027c08501b900fe9fc8795007e32e465f8bcd0f3e03240118cbd00a6204c4058013169900fe0e4806f1b0e008ca998d85002a014c40988591a62031c01f807500f2029c0d981130066360c0f6836a807f008c6c2806f00a6204c42c8d31029e360c2f896bf15ed00de00080ac804b006c019400f802a1c542f98b6b000a34ca004c25d04ca17e45b54001807e002435a86b9001e0004335820d009e4a84326802500c2464c32484cb0012003c35a86b9000219ac106804f2542076c44f8175004a01848c980f126d239f4324864f10ee0c4402b4001806e080c7498055001e009433586b90cd21ad400080731cc63914028824115da09f42d1805b159101ce1018036800300041f6800880a33944749864b0c9219a474485bf020500de3368037025e1ad401286b900a20a1402a866b0cd203a2028c0372442002201bc00100aa003c00480250d6e19ac32486b90d5a19a435a864d02e605d46ff8e0702720904587857f2dce3832000c009004a1ae435a803703ea000201bd32d00110006004874b0012003c01b817502e60154028800101560154335866915d900060128dff1c0e099c00040518066002433586490cd219b43268ba117062bbc1be8e0d00a2483c266403780aa003c00480250cd61ae4334866d0d6a09540448285024200dc074405b804a39e41a68e6280af002400781730cd2377a02ac0151272003c35b86b90d5a1ad401b8015027100de004866d02ea04ba007c00f006e0024324864d083205bc904403780121924336864d083259b40839208801f39cc019800f1cda0f64738400f8066003c73583df1ce1003e004866b0cda5b4a004c00900ae00dc01286b70d5a1ad4316844908de11cc07540098c9e002435c832e8013002404e8057006e009435686b50c5a11cc1548054801300dc004864b0c92003c2df864f0d7200fc20d832c807f009435686b50c59003e02b846f08e600dc2248009004a1adc32486ad0d6a193426681bb2c4e13f2004c025001200dc22980570d6e192432786ad0cd219b435a862d1bce11bc239805b01d637946e58ddb01c6374c188810905ca3872004c03708a6015c1e880250d6e1ab435a805b08e611bc1f4862d00e603ac0048e771cc23894076808b02ca035403f4009804a1ad4356862d00f6399c0048243047a38e4b798e4a8013016c02b83e900e6009403d8e2102ca1adc01b845308e611bc35a86ad0c5a03ac72f803f07a201f4374870722c6038c7259291001e002203dc03f0d6e00dc229805708e611bc01286b50d5a18b407583d101da022c043807a81d70abc0b0408b848a022a043c6f100b6021c071c0250d6a1ab48e5862c810f1d743278649062220cc33483171cd101ce01286b50d5a18b402b8473006e3a047318e93253e008412286f110ee043202dc4c1006d015e02b80e3010e11a4039405780ae00cc02d808681c7192402b864d006e00cc04383db01c6133402dc3e500b5038e101866d0cd221442608e0f02e239b2043c057010e372c08a82031b9205c46ec4087806604dc0438ddd01ea379a043c0570cd61924336864d040613340718dc880af379401b80250cd619b402b80871cc63a041d3892f06be13042088df7076a2fcc7138e1301d6048c722408792d200ca039c0330cd619b41d3807280af3a2401983dd1d2500de324864d098e021c08c803708d200cc335866d074e015a01bc119010e00cc01b8057820203ea01bc087004a19ac35c866d074e10bc1af83b517e600dc1028057128103ae122823f1c8d022e11c823f1ca65bcc72340878c92193426386490c9a132c01286b50d5a18b41f484730232022c0438e651d063a5c73d82450221022e4ac921c810f0464043847308de009435a86ad0c5a0fa41e8802501d6022cb708e611d020084122816b243a01fc06a8e76811700940458e631d260914010929f243a1bc4086d67b1cf1)))) (q (q (ReplayFast.packedGroup 6 0xb4423d80530162008c0ac89a500d218e4024800d06720cfc19e832f03064adc3ee84fb01ce017a006c9a50c72199428d86ab0ed20b2c08e806908f60894862957d1dca03bc14781c1038614f400681930f7e0dd40884007800e5772028c00700a100b6003802c809b001c02640e5800e039204bc007012d010600380408023001c008416b800e538207cc00701f105a600381e882cf001c66d4165800e09b20b0c00715d9057600388ca82b7001c49a4159800e26520abc0072855055600394f882a7001c2e94151800e11aa0a4c0070d1505160038e148287001c715413f800e3862090c007024104e6003865e826f001caa74135800e52ea099c007289d048e003941e823f001c9344119800e253a08ac00711bd044e00389928223001c275410f800e3322086c0071a5904260038c5a820b001c5ba4103800e2fda080c0071aa503f60038ca881f7001c6a140f7800e252a07ac00717ad03c60038bc281db001c60240eb800e335a071c0071af903860038c8c817f001c6d540b1800e270a053c0071879028e0038c668137001c58e4099800e2e0a04ac0071731023e0038b54811b001c5d54087800e2eba040c007116501ee0038c7a80ef001c6ab4075800e36ba036c0071921019e0038d8080cb001c6174063800e2b9a02dc007166101560038a9080a7001c6e1404f800e2a9a022c007159100ee0038ab8804b001c5794023800e35f4aa78e4e802f001c58c401585a201ea003c017002a001c00280250046510c3cf8b6c80470014011805310261ed423280030066002426c887f024a01bc381809500a900960038015004a053c013c0c9039201e2012c02305a2001c002801700a6204c3b0804528862da40f682e102364a5c95886510ae2026c50b86bf1485005e0118015000e001400b804503da4ddc958808d004a155450092e6804b014c0368812802f008c00b80030101005e0038015029e01d200ac00b000f001c0138017004a008a003c027000e005c00a87150bd214dc01d9481002e17a40c280152352204c3b082e108d2067201dc1c90ec9009e00380770a3e002400181e3106d0096029881500ee3b8c33087410db9001e00a803b000e005c01285290e2a009c237804e804b005403b8d7523521c540128bfe809f005403a80770e2500ee00b803b00ee1d5c2fa80b0807711a42f4402580ee2df409a80c8802f005400b807700c635d4013846f0049009e03b803300763092012c0771b46013c01384df0049009e03b8015009e368c7718b0b05ea498c013404f80ee2292013c0fd0045005e03b8017004e018c6b84027802e01dc01384970161009e00b810f00ee005401187030076004c6b84017804e1b3c30080152352204c3b0881500ee0cdc0458037151a02ac28b8067001207b4011804f002e0b8409290b6804f009c011833700ee005402d8065106e077c38a406585a246a440c87eb0ce201dc0019263001201e427a86910a7229940a684cf07660f246ce860b01c1016e01980130131009e00a91a9102242bc40a867100ee3b8c19b802305a2009c00493d506de177475640278046149400a802700b60ce41688e9b04ae4f7c0c4873f066e46a440d87d900ee1a2400987312a72021c0a683410b5e1b6429c855a80b7008c0328027000609fc168873f002a46a440890af226614e4343848d010e03ac98080a300b60f3428683f71459019601182d1066e00548d48811215e182441393d5067200240438065004f0714013406585a21cc42d69538800f029c003801500ca19841618b1b152617d44058ead102619d40298aba80cb023c0028064814f0014047409589aa4b7c40987c50f6a1022032c6710d3a023c00386610a4a0254053804503da0194019802309be014c40987610f8a02fc3cf94a505b6252432292570492002205fc61b14f901960038095014e18dc04781c5017e262c4a4879f00c9029e05384650065029e00384df00063ccc0044095800e1494557408f80ee2b140e4800680cb072454b4007811e008c02988130ec2001c005806f012a029c03c8033024a0b840f68064812b008c168808f0bca023c005802300de014c4098761012a09fc0f682e1023621f40d192ee812b053c047c077160211a403b8aa30046014c4098ae110b22c3203bc02301da008c071800700a6204c3ef808f03da4cdc03b8d2b000e087c029881300ee19842fb94090129038e0298813011e07b400387df266e1c0c0038053102607b410f8580811f09fc03bc08f0d12008c02988130f6a1194019833701c60224001807681db004c04740e380c6023a03bc009052e03240e4807681ab2424004408f8046014c40987610fbe001c2bc808f04fe17a40f685010399023e047846900121a840118053102615e433080f709361ec447681c90db5023e2bc808e812b1ef43d8405199a2524c02880951b750146a4980d5001236ec07180511a9503566dd80d5292503ae03e821081d3199c41140e3866e0222028c337161e308ca4c89ab0822038c3be80e9069e07040e382b3151a35cc02681250a3e1a7472789a500d255f40f781fb059a0ddc02840e989da0cdc28f83390676320c16893df065a36dc432804d0306093c31740e3a86e36da04acb0f29322e84572809508d2352a06acb0f293214b4045800317422b9404a8d4a818f1f4406440b98402) (q (ReplayFast.packedGroup 6 0x1884021401b90d605fa004c009002a27c2004c00f003604a40a7810700324fe4006801d0ae226a404e8008803b0064007801b08660e440a58129020e121400e809d059e130c0558774803b4fe40068019001e006c2198391025205bc001814f020e046c00a8485001200ac16b8bad005e04b426184c5016a04d40b280d501c6007400f869f00d2040a00fc3f9014a3e3c75380331f0d00769fc805b010e017408240098d3e10cc1c893f9090a15644ae809f023200241fc801d0102181419b80f2803b045433381408037041cafe9237246a036c57c812b074a257c32c8595022e1af44884019890a1aec35f84ad0032006c21180a90cb215c400784ef200a12a200dc019020e12b435f86bb00b2163c32c90051351006600a8ac7095a1aec2c7401580361be424280150e021c5c0dd8019110e1d3405f845f01cd006600a8717090a1c040dd83c90d06003c9fc80510cc6498c00d813f0b662364399846f09c20fc422f8cff06e612b408f92150026021200ad3f902ca003c931801b027e01440b08003002a012c34e811d1d5201ca00ac16100a21594931813f009e01942e4850e802702740508012801f4fe40074013819e4852007c00f0026007400c801f074a21ec254816880270054443801302d100560078687090a005408580290ada2c22014c015002600a200ac12b00271a1c2428013001e053456380148027003c2428a2125f223c405f80132d6a5aec09384530786039c06782e8802712140078a21008e4be4014812a801f003c35887fd001e02fc2998687090a004c169807f02d25ad4b5d953908a606f40734013801e02fc29986bf00260b440b496b500623ffcb444031807200c425481f1036d004e0098161001e14dc009813f00a202fc35085330a2e1afc022805b11ca3aa408e4045a9321a841688333049e04f40b54039801e1afc4a2400f8e9a003c2198593040d003e028874d0026121407585630006003c7e68373040e5ad406e86a108d204fc022400f8026000ca4c80510e9a046c046926308660dcc1038edd2d6a059429c80390172021c0828157001d00e6009800300b6019401c800c811b026c08a808d1be2010204dc0132932026c040808d02b9026e0018051090a17e410095850181012e036804b013501ee3ea810880eb01d4087803f00f5020e04183f0818304dc36e4099824a0192012c0ed013207dc01240858182021208fc00d0ace1a8400187e50f0e00dc3d5819e823b198c0e9411180a207f403781608203018c02a8879009d03c6081810500ee1a7406c402da7f200b2075c6870029024603780eb0206024402d800300160194028869d02621d5442a804e81d711a4048403387b600ca074c5d50065039e276854e81c713b420640098a260022070c189001103762a280088183062c00440bf8a5e0022058c52d001102b6246800881570014060408d815a37ea037c00d0d3e0cdc00280f500a252642f8856700061e1c3f8806f049e0234004817b02060224048408d81ea180419b808c80df526434f80510be2000c36e856701ea01943008017066e0cb416382d101e219e419d87f700de0024046c0ab012101be03283371d8e11ec0378a8d01d901ae28e87e280d3551c0844003800601a40f1851f0011000e0a18003029101a608f8003024501860e4808e80bf3824006404d86f600ca022c1610fc900b60168044806f040c1008104802f005c01b8023009a005e19b8601002e018413e82b100be00dc19c800d000a05540344061806e07b402f800d000a01440b58803004d017e2328033006e018200bc037001a017c00181230012008c0028051004e11ec0468033002e203c035800700dd0236232805e80d701441be80170c61017e002815500be0ac40068037067201a634f9499023e05ac02886dd218a1edc07a815f006a032200bc01700a1017e0068329049e00dc02f800500a201a4004811f046a4fb430483f3145a484a034c05f000a014401b800d049e13b4099896d02d5017e01b805f0066018600180090246003434f800500460144a4c85f10dba445c3db806100de01e4003837d29a5018602893fb00c1017e232800d000a01442b385f129320ca4153809f049e00dc08f800d15564b143048a2d08e62bec96b800907f205aa01bc05f00d2180419b86cf011610c401b83672a1501a602f8601066e02ac004800b00a22a3404586cf006e0d24278824f001a11bc0a88a2d0c1250cc3fc87f10f5a20e40cf80fd021251ec03b405f866e2a34367803700be0d240dc8317001611bc0a883a70b5641940208867160a04bc0b1405f866e022c218834b05a224c2029c023009b001401a4023800a003402885370866000c091926300660dcc70480178baa0042006c017001a01ac029401781d6005c2348022802f03ac0468101004614ac075813700160144098875510aa005a006c0eb0046017c026800d0006002202fc0e30cca04dc0a986ab0ed2017c59b80e080bf03ac006800900a6070c177804080a702fc0e480ea801b03ac0068023839202fa006c00d0046002c0a240238e060034046800b00a20804011400d81c611ec28d866501d6014c09b800d01c20cec33c805f0e0637d406e80e905923b942d094ee80bf0cdc02f400d866e003402fc08900990036381833704be1544071851b01d604dc07487c3215e) (ReplayFast.packedGroup 5 0x342f8800f03060cdc04482350c1e198c2b392c507f604dc41187c304be02ec3e8853f0d86044c86280ef02ee0444727806e8023031c087400b802e00241688e9b049e003c0c1800500a200342f881370cc6000c19b825f001601dc07e86ab0dba08d439387b70c1a183c0378011151a014a008c0f70006004408681a70336239402481c1038e1bd2005c5f100d500260078183000a014400685f1026e198c001833700de00040058013011201d435580090a761da49da803c8027159c2f886630d561b740048769276a1fa403d400f8002000c0028051001a17c400b93df00de0cdc19782c70cc604dc355876905ba002e00180e5027200fc0074009aa8e01b2003c01308d2004c0058051000e00240018001027e005400c80e5014601b407c837f0d3a04ec32187e48033000c164801b007e021c033800f0031006e001808f0272032400cc201027500560848077006e38c2009c00701fe002400082c90026056c09c800f06761dfc04b40138012059c00c80030d3a551c2fa800c800f002400380130006002c09b8015001a17d400cc0610129005633380011012439447287b90c8a07b40128071094d004e0018161026e051447240078012000c000815b024204e404b814d03ee0ad4007869d000e014410681e50bf203641348165023a0084074824f03d636cc1e483730105001e00480010016001c0e4813880230494086400f8132019a004c09101e9000600893f90002014400a800901d204dc0078063009a0402007d3f9002a00240078001001a0144074803b002201542429421285a046c1b980d7009d00469fc800100a2005400480e9006a11a4008400980124fe4001800100a2261c1b9805e80134fe40008015006a014400180f1009a4fe4000805f00a1000600492ef074a17f464d8009124e221c00a93f90e9a1ac405f81690026163404980190d0658ac00095f701cd000600a8009110e17f464d874d017e004c242807d0d7e003c26584c700ae027c0688000803300243a686b1002a249c44385fd19360e9405f93f902d2004c2c6809302f2005400488870bfa326c1d2874d017e4fe449381690026051c0a5801924da1f9c3108a2c803302fcb4485fd19361afc1d2910921d1004ea9f94e3250e15c42b98ac728de43a40a580e680134fe4004800b02d10026004801908660e44093801527f2003c18b801301a6037c0668a8f119a0b1443588e10059004e005814f002a004c23b800f0296053c004801908660e440938059018a40644908a81016e076c3ba8a868027003c9fc83170016002400c84330722005424280b30026006c49080cb03ba07642f280af02ca))) (q (ReplayFast.packedGroup 2 0xc00586ab0ed2208c857806f0392032409c8c9709ae01042ab8b9502ca0f24b5c9385014d003e0048167001702c40454009866e002c044800f0012059a007c3370016022401140098016000c0028051001a17c40078183066e022409b866310461f0c00880270016005c00482d11d36093c001800500a2) (q (ReplayFast.packedGroup 1 0x1b743db806f0002003c00b9711002201d403c82d127be057c74d80e1018603ea008c051001a17c403780110392000c06481390179004600685f10cc6) (ReplayFast.packedGroup 0 0x27f2001c00480ad000a014400685f10cc604dc00180090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38842 : (runProg 6 (evenMask 217) (s38842,get4 s38842 0) p38842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h64 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7500,(R u1 Z4 1)⟩,⟨Z882,(R Z4788 u90 90),Z882,Z882⟩,⟨Z1897,(R Z5377 u90 90),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6115,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z178,(R Z4167 u84 84),(R Z7780 u116 116),Z178⟩,⟨Z1126,(R (R Z5060 u84 84) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2100 57),(R Z5495 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),(R Z6614 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4442 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1379,(R Z5172 u84 84),Z1379,Z1379⟩,⟨Z2326,Z5685,Z2326,Z2326⟩,⟨Z3386,Z6832,Z3386,Z3386⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4644,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1734,(R Z5273 u117 117),Z1734,Z1734⟩,⟨Z2579,(R Z5788 u127 127),Z2579,Z2579⟩,⟨Z3617,(R Z7012 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7561 u108 108),(R u65 Z24 65)⟩,⟨Z943,(R Z4812 u127 127),Z943,Z943⟩,⟨Z1949,(R (R Z5404 u90 90) u117 117),Z1949,Z1949⟩,⟨(R (R Z2877 u117 117) u127 127),Z6190,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,(R (R Z7849 u108 108) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,(R Z5598 u96 96),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z453 14),Z4491,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u93 Z1479 93),(R (R Z5195 u90 90) u96 96),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u62 Z2360 62),(R Z5707 u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z6867 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4674,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1756,Z5301,Z1756,Z1756⟩,⟨Z2626,Z5841,Z2626,Z2626⟩,⟨Z3663,Z7052,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u90 90),Z7605,(R u1 Z41 1)⟩,⟨Z983,Z4847,Z983,Z983⟩,⟨(R u7 Z1996 7),Z5444,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6374,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1212 120),(R (R Z5119 u84 84) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2233 107),(R (R Z5631 u96 96) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6754 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4532,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1574 u29 29),(R Z5218 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2423 u43 43),(R Z5734 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3515,Z6893,Z3515,Z3515⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4708 u127 127),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1791 u43 43),(R (R Z5323 u90 90) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2664 u116 116),(R Z5868 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3729,Z7137,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u127 127),(R (R Z7739 u28 28) u116 116),Z88⟩,⟨Z1077,Z4881,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5467,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6502,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4312 u90 90) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5142 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2260,Z5656,Z2260,Z2260⟩,⟨Z3333,(R Z6804 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z551 16),Z4571,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1692 65),Z5253,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5766,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3564,(R Z6955 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R Z4762 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z5357 u90 90),Z1833,Z1833⟩,⟨Z2735,Z6002,Z2735,Z2735⟩,⟨Z3778,(R (R Z7253 u28 28) u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z7512 u28 28),(R u1 Z12 1)⟩,⟨Z909,(R Z4793 u90 90),Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z5390 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6130 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z189,(R Z4172 u84 84),Z7800,Z189⟩,⟨(R u7 Z1132 7),(R Z5066 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5501,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6638 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4450 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5177 u84 84) u127 127),Z1389,Z1389⟩,⟨Z2336,(R Z5689 u117 117),Z2336,Z2336⟩,⟨Z3424,(R Z6841 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u93 Z641 93),Z4651,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1740,Z5286,Z1740,Z1740⟩,⟨Z2585,(R Z5822 u127 127),Z2585,Z2585⟩,⟨Z3632,(R Z7018 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4830 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1954 104),(R (R Z5411 u90 90) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6226 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z289,Z4235,Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z5606 u96 96),Z2162,Z2162⟩,⟨(R u62 Z3191 62),(R Z6727 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z481,(R Z4498 u117 117),Z481,Z481⟩,⟨(R u93 Z1487 93),(R Z5201 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5712,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3471,(R Z6878 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z4680 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R Z5306 u127 127),Z1760,Z1760⟩,⟨Z2637,(R Z5846 u127 127),Z2637,Z2637⟩,⟨Z3674,(R Z7064 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R Z7632 u116 116),(R u1 Z45 1)⟩,⟨(R Z994 u28 28),Z4852,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5449,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2949 121),Z6398,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4288 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5125 u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5636 u96 96),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R Z3234 u64 64),(R Z6760 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z525,(R Z4540 u117 117),Z525,Z525⟩,⟨(R u93 Z1591 93),(R Z5236 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2434 107),(R Z5739 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z6898,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z4719 u117 117) u127 127),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u107 Z1799 107),(R (R Z5341 u90 90) u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2670,Z5958,Z2670,Z2670⟩,⟨Z3738,Z7149,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4126 u84 84) u90 90),(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4885 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5472 u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4342,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z5149 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u43 43),Z5661,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3351,(R Z6808 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z559 16),Z4582,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1700 65),Z5258,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R Z5770 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z6972 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4767 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1845 104),(R (R Z5362 u90 90) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2743,Z6026,Z2743,Z2743⟩,⟨Z3784,(R Z7274 u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7522 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4798 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z5395 u90 90),Z1924,Z1924⟩,⟨Z2842,Z6146,Z2842,Z2842⟩⟩,⟨⟨Z194,(R Z4184 u84 84),(R (R Z7813 u108 108) u116 116),Z194⟩,⟨(R u7 Z1141 7),(R Z5071 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5508 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6666 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4462 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5182 u84 84) u127 127),Z1393,Z1393⟩,⟨(R Z2345 u125 125),(R Z5694 u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,(R (R Z6846 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4660 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1746,(R Z5291 u127 127),Z1746,Z1746⟩,⟨(R Z2608 u116 116),(R Z5827 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,(R Z7025 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨Z969,(R Z4836 u96 96),Z969,Z969⟩,⟨(R u104 Z1965 104),(R Z5431 u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2936 57),(R Z6278 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z296,Z4247,Z296,Z296⟩,⟨Z1182,(R Z5095 u84 84),Z1182,Z1182⟩,⟨(R Z2185 u108 108),(R Z5612 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3202 126),(R Z6738 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4510 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5206 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2382 126),Z5725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4691 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,(R (R Z5314 u90 90) u96 96),Z1764,Z1764⟩,⟨Z2656,(R Z5853 u117 117),Z2656,Z2656⟩,⟨Z3706,Z7088,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R (R Z7650 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),Z4860,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),Z5454,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6434 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4295 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5131 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2241 107),(R Z5641 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,Z6767,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z532 107),(R Z4552 u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1659,(R Z5241 u96 96),Z1659,Z1659⟩,⟨Z2454,Z5745,Z2454,Z2454⟩,⟨Z3531,Z6920,Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z4751 u84 84),Z811,Z811⟩,⟨Z1818,(R (R Z5346 u90 90) u96 96),Z1818,Z1818⟩,⟨Z2680,Z5977,Z2680,Z2680⟩,⟨Z3754,(R Z7159 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u84 84),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4892,Z1105,Z1105⟩,⟨(R u104 Z2074 104),Z5486,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3019 57),(R (R Z6554 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5153 u84 84) u117 117),Z1369,Z1369⟩,⟨Z2310,Z5666,Z2310,Z2310⟩,⟨Z3357,Z6815,Z3357,Z3357⟩⟩,⟨⟨Z575,Z4624,Z575,Z575⟩,⟨Z1706,Z5263,Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z5775 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z6985,Z3579,Z3579⟩⟩,⟨⟨Z868,Z4773,Z868,Z868⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5367 u90 90),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u62 Z2777 62),(R Z6062 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,Z7340,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7530 u28 28),(R u65 Z20 65)⟩,⟨Z926,Z4805,Z926,Z926⟩,⟨Z1943,(R (R Z5399 u90 90) u117 117),Z1943,Z1943⟩,⟨(R Z2850 u56 56),Z6166,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4203 u96 96),(R (R Z7828 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,(R Z5592 u96 96),Z2140,Z2140⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6710 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z436,(R (R Z4467 u96 96) u127 127),Z436,Z436⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z5700,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z6857,Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4668,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1752,Z5296,Z1752,Z1752⟩,⟨Z2613,(R (R Z5834 u117 117) u127 127),Z2613,Z2613⟩,⟨Z3649,Z7044,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R (R Z7593 u28 28) u108 108),(R u1 Z36 1)⟩,⟨Z976,Z4842,Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z5437 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6358,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4266 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R Z5100 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2226 107),(R Z5625 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),(R Z6744 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z514,Z4524,Z514,Z514⟩,⟨Z1553,Z5212,Z1553,Z1553⟩,⟨Z2401,Z5730,Z2401,Z2401⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),Z4702,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R Z5319 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2660 u116 116),(R (R Z5859 u117 117) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,Z7115,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R Z7714 u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R Z4864 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 Z2058 104),(R Z5460 u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2962 121),(R Z6478 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4300 u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5136 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2256,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2256,Z2256⟩,⟨Z3325,(R Z6777 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z546,Z4566,Z546,Z546⟩,⟨(R u1 Z1672 1),Z5247,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u16 Z2467 16),Z5761,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3546,(R Z6928 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4757 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1826,Z1826⟩,⟨(R Z2689 u56 56),(R Z5990 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3762,(R Z7170 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4160 u84 84),(R (R Z7766 u28 28) u116 116),Z163⟩,⟨Z1118,(R Z4899 u117 117),Z1118,Z1118⟩,⟨Z2083,(R Z5490 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z6586 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4428 u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1375,(R Z5166 u84 84),Z1375,Z1375⟩,⟨Z2320,(R Z5671 u127 127),Z2320,Z2320⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4632,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1723,Z5269,Z1723,Z1723⟩,⟨Z2560,Z5781,Z2560,Z2560⟩,⟨Z3611,(R (R Z6997 u28 28) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z877,Z4778,Z877,Z877⟩,⟨Z1879,(R (R Z5372 u90 90) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2790 62),(R Z6094 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3808,(R Z7379 u108 108),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R Z7502 u28 28),(R u1 Z5 1)⟩,⟨Z885,(R Z4789 u90 90),Z885,Z885⟩,⟨Z1899,(R (R Z5378 u90 90) u117 117),Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z6118,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z182,(R Z4168 u84 84),(R (R Z7792 u108 108) u116 116),Z182⟩,⟨Z1127,(R Z5061 u84 84),Z1127,Z1127⟩,⟨(R Z2105 u43 43),Z5497,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6618,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4443 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5173 u84 84),Z1381,Z1381⟩,⟨Z2330,(R Z5686 u127 127),Z2330,Z2330⟩,⟨Z3388,(R Z6835 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4646 u127 127),Z599,Z599⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨Z2581,Z5817,Z2581,Z2581⟩,⟨Z3619,Z7013,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7562 u108 108) u116 116),(R u65 Z25 65)⟩,⟨Z954,(R Z4826 u96 96),Z954,Z954⟩,⟨(R Z1950 u40 40),(R Z5406 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6194 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4232,(R (R Z7851 u108 108) u116 116),(R u14 Z265 14)⟩,⟨(R u71 Z1165 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R Z5601 u96 96),Z2157,Z2157⟩,⟨(R u62 Z3181 62),Z6722,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z456,Z4492,Z456,Z456⟩,⟨(R u93 Z1481 93),(R Z5196 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 Z2362 62),Z5709,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3455,Z6868,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4675,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1757,(R Z5302 u127 127),Z1757,Z1757⟩,⟨Z2632,(R Z5842 u127 127),Z2632,Z2632⟩,⟨Z3665,Z7056,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3988 u90 90),(R Z7614 u108 108),(R u1 Z42 1)⟩,⟨Z986,(R Z4848 u127 127),Z986,Z986⟩,⟨(R u7 Z1997 7),Z5446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6378,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4283 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R Z5120 u84 84) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2234 107),(R Z5632 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3231,Z6756,Z3231,Z3231⟩⟩,⟨⟨Z520,Z4534,Z520,Z520⟩,⟨Z1578,Z5220,Z1578,Z1578⟩,⟨(R Z2426 u43 43),Z5736,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3517,Z6894,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4713 u117 117),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u107 Z1793 107),(R Z5325 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2665,(R (R Z5871 u117 117) u127 127),Z2665,Z2665⟩,⟨Z3733,Z7139,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4047 u127 127),(R Z7742 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z4882 u127 127),Z1079,Z1079⟩,⟨(R u104 Z2067 104),Z5468,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6518 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4319 u96 96),Z334,Z334⟩,⟨Z1341,(R Z5143 u84 84),Z1341,Z1341⟩,⟨Z2261,Z5657,Z2261,Z2261⟩,⟨Z3337,Z6805,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z553 16),Z4572,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u65 Z1694 65),(R Z5254 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5767 u127 127),Z2507,Z2507⟩,⟨Z3566,(R Z6957 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R Z4763 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z5358 u90 90),Z1834,Z1834⟩,⟨Z2738,Z6006,Z2738,Z2738⟩,⟨Z3780,(R (R Z7255 u28 28) u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z7515,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4794 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5391 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6134,Z2836,Z2836⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4176 u84 84) u117 117),(R Z7801 u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5067 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5502 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3079,(R Z6646 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z421 65),(R Z4452 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5178 u84 84),Z1390,Z1390⟩,⟨Z2339,Z5691,Z2339,Z2339⟩,⟨Z3425,(R Z6842 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u93 Z644 93),Z4654,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1741,Z5287,Z1741,Z1741⟩,⟨Z2586,Z5823,Z2586,Z2586⟩,⟨Z3633,(R Z7020 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4831 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1961 104),(R (R Z5413 u90 90) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6238,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z292,Z4236,Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5090 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R Z5609 u96 96),Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6729 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4500 u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5202 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5713 u117 117),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3472,(R (R Z6879 u108 108) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4685,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨Z2651,(R Z5848 u117 117),Z2651,Z2651⟩,⟨Z3675,Z7067,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R Z7641 u116 116),(R u65 Z62 65)⟩,⟨(R Z995 u28 28),Z4853,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5450 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2951 121),Z6406,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4290 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R Z5127 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5637 u96 96) u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6761,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4545,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5237 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u107 Z2438 107),Z5741,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3525,(R Z6899 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u16 Z775 16),(R Z4730 u127 127),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u107 Z1805 107),(R (R Z5342 u90 90) u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2674,Z5962,Z2674,Z2674⟩,⟨Z3739,Z7151,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4128 u84 84) u90 90),(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),Z4887,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2071 104),Z5481,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4352,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1364 u28 28),(R Z5150 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u43 43),(R Z5662 u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z564 16),Z4583,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1701 65),Z5260,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z5772,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩,⟨⟨Z859,(R Z4768 u90 90),Z859,Z859⟩,⟨Z1848,(R Z5363 u90 90),Z1848,Z1848⟩,⟨Z2744,Z6030,Z2744,Z2744⟩,⟨Z3789,(R Z7276 u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7525 u28 28),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),Z4801,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1930,(R (R Z5396 u90 90) u127 127),Z1930,Z1930⟩,⟨Z2843,(R Z6154 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4187 u84 84) u127 127),(R Z7814 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z5587 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6694 u108 108) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4463 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1430,(R (R Z5183 u84 84) u117 117),Z1430,Z1430⟩,⟨(R Z2346 u125 125),Z5696,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3437,(R Z6847 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u14 Z657 14),Z4665,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1749,Z5292,Z1749,Z1749⟩,⟨(R Z2610 u116 116),Z5830,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3644,(R (R Z7032 u108 108) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨Z971,(R (R Z4837 u96 96) u127 127),Z971,Z971⟩,⟨(R u104 Z1966 104),(R Z5432 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2938 57),(R Z6286 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4248,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1187,(R Z5096 u84 84),Z1187,Z1187⟩,⟨(R Z2186 u108 108),(R (R Z5613 u96 96) u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3203 126),Z6740,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4511 u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5207 u90 90) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2386 126),Z5726,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4692 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5315 u90 90),Z1765,Z1765⟩,⟨Z2657,Z5855,Z2657,Z2657⟩,⟨Z3707,(R Z7091 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R Z7676 u116 116),(R u65 Z66 65)⟩,⟨Z1046,Z4861,Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z5456,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6442 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4296 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5132 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R (R Z5642 u96 96) u127 127),Z2253,Z2253⟩,⟨Z3319,Z6770,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z535 107),Z4560,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1663 1),(R (R Z5243 u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2455,(R Z5748 u117 117),Z2455,Z2455⟩,⟨Z3533,(R Z6922 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4752 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R (R Z5347 u90 90) u96 96),Z1820,Z1820⟩,⟨Z2681,Z5978,Z2681,Z2681⟩,⟨Z3756,Z7160,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4148 u84 84),(R (R Z7763 u28 28) u108 108),Z141⟩,⟨Z1108,(R Z4893 u127 127),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5487 u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3020 57),(R (R Z6562 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4422 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5155 u84 84),Z1370,Z1370⟩,⟨Z2316,Z5667,Z2316,Z2316⟩,⟨Z3359,(R Z6816 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z580,Z4627,Z580,Z580⟩,⟨Z1712,(R Z5264 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z5777,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z6990 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z869,Z4774,Z869,Z869⟩,⟨Z1871,(R Z5368 u90 90),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6070,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,(R Z7354 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7535 u108 108),(R u65 Z21 65)⟩,⟨Z938,Z4806,Z938,Z938⟩,⟨(R Z1945 u40 40),(R Z5401 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2851,Z6178,Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4206,(R Z7829 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,(R Z5593 u96 96),Z2147,Z2147⟩,⟨(R (R Z3123 u108 108) u116 116),Z6713,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 Z2354 62),(R Z5701 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,(R Z6859 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4670 u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1753,(R Z5297 u127 127),Z1753,Z1753⟩,⟨Z2619,(R Z5837 u127 127),Z2619,Z2619⟩,⟨Z3651,(R Z7049 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7594 u28 28),(R u1 Z37 1)⟩,⟨Z977,Z4843,Z977,Z977⟩,⟨(R u7 Z1992 7),(R (R Z5439 u96 96) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),(R Z6362 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4271 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R (R Z5101 u84 84) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2228 107),(R Z5626 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3207 126),Z6745,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4527,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1560,Z5215,Z1560,Z1560⟩,⟨Z2404,(R Z5731 u127 127),Z2404,Z2404⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),Z4703,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5320 u90 90),Z1788,Z1788⟩,⟨(R Z2661 u116 116),(R Z5862 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,(R Z7130 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u117 117),(R Z7716 u116 116),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),Z4866,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5462,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6486 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4306 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5137 u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2257,(R (R Z5652 u96 96) u127 127),Z2257,Z2257⟩,⟨Z3326,Z6793,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z547 16),Z4567,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1674 1),Z5248,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5762,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3547,Z6947,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z4758 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z5352 u90 90),Z1827,Z1827⟩,⟨(R Z2692 u56 56),Z5994,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3763,(R Z7172 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),(R (R Z7768 u28 28) u116 116),Z164⟩,⟨Z1123,(R Z4903 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z5492,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6590,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4431 u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1376,(R (R Z5168 u84 84) u117 117),Z1376,Z1376⟩,⟨Z2321,Z5681,Z2321,Z2321⟩,⟨Z3382,(R Z6825 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4635 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1724,Z5270,Z1724,Z1724⟩,⟨Z2572,(R Z5782 u127 127),Z2572,Z2572⟩,⟨Z3613,(R (R Z6999 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z878,Z4782,Z878,Z878⟩,⟨Z1885,(R Z5374 u90 90),Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6102,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3809,Z7490,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,Z7506,(R u1 Z6 1)⟩,⟨Z887,(R Z4791 u90 90),Z887,Z887⟩,⟨Z1902,(R Z5380 u90 90),Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z6122,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z185,(R Z4170 u84 84),Z7797,Z185⟩,⟨Z1128,(R Z5062 u84 84),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5498 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),(R Z6622 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4447 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R (R Z5174 u84 84) u117 117),Z1384,Z1384⟩,⟨Z2332,Z5687,Z2332,Z2332⟩,⟨Z3390,(R Z6837 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z625 u29 29),(R Z4648 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1736,(R Z5276 u127 127),Z1736,Z1736⟩,⟨Z2582,(R Z5819 u117 117),Z2582,Z2582⟩,⟨Z3620,(R Z7014 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7563 u108 108),(R u65 Z26 65)⟩,⟨Z958,(R Z4827 u96 96),Z958,Z958⟩,⟨(R u104 Z1951 104),(R (R Z5407 u90 90) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2913 120),Z6202,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4233,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1167 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,(R Z5602 u96 96),Z2159,Z2159⟩,⟨(R u62 Z3182 62),Z6724,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u14 Z459 14),Z4494,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u93 Z1484 93),(R Z5197 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5710,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,(R Z6870 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4676,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1758,(R Z5303 u117 117),Z1758,Z1758⟩,⟨Z2634,(R Z5843 u117 117),Z2634,Z2634⟩,⟨Z3668,(R Z7058 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3999 u96 96),(R Z7616 u116 116),(R u1 Z43 1)⟩,⟨Z989,Z4849,Z989,Z989⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5447,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2947 57),(R Z6386 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5121 u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2235 107),(R Z5633 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3232 u64 64),Z6757,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z522,Z4535,Z522,Z522⟩,⟨(R Z1579 u29 29),(R Z5221 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2428 107),(R Z5737 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,Z6895,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4715 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1794,(R (R Z5326 u90 90) u127 127),Z1794,Z1794⟩,⟨Z2668,(R Z5947 u116 116),Z2668,Z2668⟩,⟨Z3735,(R Z7143 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4123 u84 84),(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5469 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6522,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4326,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5144 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2262,Z5658,Z2262,Z2262⟩,⟨Z3339,Z6806,Z3339,Z3339⟩⟩,⟨⟨Z555,(R Z4575 u117 117),Z555,Z555⟩,⟨(R u65 Z1695 65),Z5256,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z5768,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z6961 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4764 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R (R Z5359 u90 90) u117 117),Z1838,Z1838⟩,⟨Z2740,(R Z6014 u108 108),Z2740,Z2740⟩,⟨Z3782,Z7258,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7516,(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4795 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5392 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2839,Z6138,Z2839,Z2839⟩⟩,⟨⟨(R Z191 u84 84),(R Z4182 u84 84),Z7802,(R Z191 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5068 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5504 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3092 u64 64),Z6650,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4454 u96 96) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5179 u84 84) u117 117),Z1391,Z1391⟩,⟨(R Z2342 u125 125),(R Z5692 u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,(R (R Z6844 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),Z4655,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,(R Z5288 u117 117),Z1743,Z1743⟩,⟨Z2596,(R Z5824 u117 117),Z2596,Z2596⟩,⟨Z3635,Z7021,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7581,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z4832 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1962 104),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6254 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4239 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1174 71),(R Z5091 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z5610 u96 96),Z2180,Z2180⟩,⟨(R u126 Z3200 126),Z6731,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4506,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5203 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2377 126),Z5715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z6880 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),Z4687,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,(R (R Z5309 u117 117) u127 127),Z1762,Z1762⟩,⟨Z2652,(R (R Z5849 u117 117) u127 127),Z2652,Z2652⟩,⟨Z3677,(R Z7085 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,(R Z7644 u28 28),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),Z4854,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2016 71),Z5452,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R Z6410 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4291 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5128 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5638 u96 96),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z6762 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4547,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u16 Z1614 16),(R Z5239 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2440 107),(R Z5742 u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3527,Z6900,Z3527,Z3527⟩⟩,⟨⟨(R u16 Z777 16),(R Z4731 u127 127),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u107 Z1808 107),(R (R Z5344 u90 90) u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2675,Z5966,Z2675,Z2675⟩,⟨Z3741,(R Z7154 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4139 u84 84) u96 96),(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4888 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5482,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4356 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R Z5151 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z5664,Z2295,Z2295⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R Z570 u28 28),Z4584,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1703 65),Z5261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z5773 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z6979,Z3574,Z3574⟩⟩,⟨⟨Z864,(R Z4771 u96 96),Z864,Z864⟩,⟨(R u104 Z1851 104),(R Z5365 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2745,Z6034,Z2745,Z2745⟩,⟨Z3799,(R (R Z7288 u108 108) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R (R Z7527 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4802,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5397 u90 90),Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z6158,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4188 u84 84) u127 127),(R Z7821 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5588 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6698 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4464 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5185 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R Z2347 u125 125),(R Z5697 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z6852 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4666,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨Z2611,(R Z5831 u127 127),Z2611,Z2611⟩,⟨Z3645,(R Z7034 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨Z973,Z4838,Z973,Z973⟩,⟨Z1975,(R Z5433 u96 96),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6350,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4252 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1193,(R Z5097 u84 84),Z1193,Z1193⟩,⟨Z2187,(R Z5615 u96 96),Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z6741,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4515,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5210,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2388 126),Z5727,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4695 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5316 u90 90),Z1768,Z1768⟩,⟨Z2658,(R Z5856 u127 127),Z2658,Z2658⟩,⟨Z3708,(R Z7093 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R (R Z7693 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R Z1049 u29 29),Z4862,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),Z5457,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6446,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4298 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5133 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z5645 u96 96),Z2254,Z2254⟩,⟨Z3322,Z6772,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z538 107),Z4562,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1666 1),(R Z5245 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2458 16),(R (R Z5749 u117 117) u127 127),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3534,Z6925,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4755 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1821,Z1821⟩,⟨Z2682,Z5982,Z2682,Z2682⟩,⟨Z3759,Z7162,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,(R Z4150 u84 84),(R (R (R Z7764 u28 28) u108 108) u116 116),Z161⟩,⟨Z1113,Z4896,Z1113,Z1113⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5488,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6566 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4423 u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1372,(R (R Z5156 u84 84) u127 127),Z1372,Z1372⟩,⟨Z2318,(R Z5668 u117 117),Z2318,Z2318⟩,⟨Z3372,Z6817,Z3372,Z3372⟩⟩,⟨⟨Z586,Z4628,Z586,Z586⟩,⟨Z1714,Z5266,Z1714,Z1714⟩,⟨(R u121 Z2548 121),(R Z5778 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z6993 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z873,Z4776,Z873,Z873⟩,⟨Z1876,(R (R Z5369 u90 90) u117 117),Z1876,Z1876⟩,⟨(R u62 Z2781 62),Z6074,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,(R (R Z7360 u28 28) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7548 u108 108),(R u65 Z22 65)⟩,⟨Z940,Z4807,Z940,Z940⟩,⟨(R Z1946 u40 40),(R (R Z5402 u90 90) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2857 120),Z6182,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4211,(R Z7832 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2149,(R (R Z5594 u96 96) u117 117),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6714,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u14 Z446 14),Z4488,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5192 u84 84) u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2356 62),(R Z5703 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,(R Z6861 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z4671 u127 127),Z705,Z705⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨Z2620,Z5838,Z2620,Z2620⟩,⟨Z3656,Z7050,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,(R (R Z7595 u28 28) u116 116),(R u1 Z38 1)⟩,⟨Z980,Z4844,Z980,Z980⟩,⟨(R u7 Z1993 7),(R Z5441 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),(R Z6363 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4274 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R (R Z5115 u84 84) u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2230 107),(R (R Z5628 u96 96) u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3208 126),Z6748,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4528,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1562,Z5216,Z1562,Z1562⟩,⟨Z2415,Z5732,Z2415,Z2415⟩,⟨Z3509,(R Z6891 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),Z4704,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u43 43),(R Z5321 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2662 u116 116),(R Z5864 u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3725,(R (R Z7133 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R (R Z7728 u108 108) u116 116),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z4867 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2061 104),Z5465,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6494 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4307 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5138 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2258,Z5653,Z2258,Z2258⟩,⟨Z3327,Z6795,Z3327,Z3327⟩⟩,⟨⟨Z548,Z4568,Z548,Z548⟩,⟨Z1680,Z5251,Z1680,Z1680⟩,⟨(R u104 Z2482 104),Z5763,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3550,(R Z6949 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R Z4760 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R Z5353 u90 90),Z1828,Z1828⟩,⟨Z2722,Z5998,Z2722,Z2722⟩,⟨Z3775,Z7181,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z165,(R Z4164 u84 84),(R Z7772 u108 108),Z165⟩,⟨Z1124,(R (R Z5057 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u57 Z2091 57),(R Z5493 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z6594 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4432 u96 96),Z387,Z387⟩,⟨Z1377,(R Z5170 u84 84),Z1377,Z1377⟩,⟨Z2322,Z5682,Z2322,Z2322⟩,⟨Z3384,Z6826,Z3384,Z3384⟩⟩,⟨⟨(R Z596 u108 108),(R Z4636 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1726,Z5271,Z1726,Z1726⟩,⟨Z2573,(R Z5784 u117 117),Z2573,Z2573⟩,⟨Z3615,Z7002,Z3615,Z3615⟩⟩,⟨⟨Z879,(R (R Z4786 u90 90) u96 96),Z879,Z879⟩,⟨Z1893,(R Z5375 u90 90),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6106,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3818,(R Z7491 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7510 u116 116),(R u1 Z7 1)⟩,⟨Z897,(R Z4792 u90 90),Z897,Z897⟩,⟨Z1919,(R (R Z5381 u90 90) u127 127),Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z6126,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4171 u84 84),(R Z7799 u108 108),(R Z188 u84 84)⟩,⟨Z1129,(R Z5063 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5499 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6626,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4448 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5176 u84 84),Z1388,Z1388⟩,⟨Z2334,Z5688,Z2334,Z2334⟩,⟨Z3422,(R Z6839 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z637 93),Z4650,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1739,Z5285,Z1739,Z1739⟩,⟨Z2584,Z5821,Z2584,Z2584⟩,⟨Z3623,Z7016,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7566 u116 116),(R u65 Z27 65)⟩,⟨Z961,(R Z4828 u96 96),Z961,Z961⟩,⟨(R u104 Z1952 104),(R Z5410 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6218 u108 108),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z270,Z4234,Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,(R (R Z5604 u96 96) u117 117),Z2161,Z2161⟩,⟨(R u62 Z3189 62),Z6725,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z470,Z4495,Z470,Z470⟩,⟨(R u93 Z1485 93),(R Z5198 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2365 62),Z5711,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,(R Z6872 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R Z4679 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨Z2635,Z5845,Z2635,Z2635⟩,⟨Z3672,Z7062,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R (R Z7628 u108 108) u116 116),(R u1 Z44 1)⟩,⟨(R Z991 u28 28),Z4851,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5448,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2948 57),(R Z6394 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4286 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5122 u84 84) u96 96),Z1235,Z1235⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5634 u96 96) u117 117),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3233 u64 64),Z6758,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4539 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1590 93),(R Z5235 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2432 107),Z5738,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R Z6897 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4716 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1797,(R (R Z5340 u90 90) u96 96),Z1797,Z1797⟩,⟨Z2669,Z5954,Z2669,Z2669⟩,⟨Z3737,(R Z7148 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4124 u84 84),(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨(R u104 Z2069 104),Z5471,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6526 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4328,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1362 u28 28),(R Z5146 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2263 u43 43),(R Z5659 u117 117),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3341,Z6807,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z557 16),(R Z4576 u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1698 65),(R Z5257 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z5769,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z6964,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R Z4766 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1844 u40 40),(R Z5361 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2741,(R Z6022 u116 116),Z2741,Z2741⟩,⟨Z3783,Z7265,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7520 u116 116),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z4797 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R (R Z5393 u90 90) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2840,Z6142,Z2840,Z2840⟩⟩,⟨⟨(R Z192 u84 84),(R Z4183 u84 84),(R Z7812 u108 108),(R Z192 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5505 u117 117) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6658 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4455 u96 96) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5181 u84 84),Z1392,Z1392⟩,⟨(R Z2344 u125 125),Z5693,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R Z6845 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4659 u117 117),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1744,Z5290,Z1744,Z1744⟩,⟨(R Z2607 u116 116),Z5826,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3641,(R Z7023 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7586 u116 116),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z4834 u96 96) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z5417 u90 90) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2935 57),Z6262,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4240 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5092 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u108 108),(R Z5611 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3201 126),Z6732,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4508,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5204 u90 90) u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2380 126),(R Z5716 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R Z6883 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),Z4688,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R Z5312 u127 127),Z1763,Z1763⟩,⟨Z2655,(R Z5852 u127 127),Z2655,Z2655⟩,⟨Z3679,Z7087,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R (R Z7648 u28 28) u108 108),(R u65 Z64 65)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5453 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6422,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4292 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1251 57),(R Z5130 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5639 u96 96) u117 117),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6766,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z531,Z4548,Z531,Z531⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5240 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z5743 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3528,Z6910,Z3528,Z3528⟩⟩,⟨⟨(R u16 Z783 16),(R Z4732 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1814,(R (R Z5345 u90 90) u96 96),Z1814,Z1814⟩,⟨Z2676,Z5974,Z2676,Z2676⟩,⟨Z3752,(R Z7156 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z4889,Z1103,Z1103⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5483,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3018,(R Z6546 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4362,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1366 u28 28),(R Z5152 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2297,Z5665,Z2297,Z2297⟩,⟨Z3355,(R Z6814 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z574,(R Z4587 u127 127),Z574,Z574⟩,⟨(R u65 Z1704 65),Z5262,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z5774,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z6980 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z866,Z4772,Z866,Z866⟩,⟨(R u104 Z1857 104),(R Z5366 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2772,Z6046,Z2772,Z2772⟩,⟨Z3800,(R Z7322 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R (R Z7529 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z917,Z4803,Z917,Z917⟩,⟨Z1942,(R Z5398 u90 90),Z1942,Z1942⟩,⟨(R Z2849 u56 56),(R Z6162 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4194,(R Z7827 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5591 u96 96),Z2136,Z2136⟩,⟨(R Z3120 u108 108),(R Z6702 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4466 u96 96) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5186 u84 84) u127 127),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2348,(R Z5698 u117 117),Z2348,Z2348⟩,⟨Z3445,Z6856,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4667,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1751,(R Z5294 u117 117),Z1751,Z1751⟩,⟨(R Z2612 u116 116),(R Z5833 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3647,(R Z7043 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7591 u28 28),Z35⟩,⟨Z974,Z4839,Z974,Z974⟩,⟨Z1977,(R Z5436 u96 96),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6354,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4263 u90 90) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1194,(R (R Z5098 u84 84) u117 117),Z1194,Z1194⟩,⟨(R Z2188 u108 108),(R (R Z5616 u96 96) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),Z6742,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4516,Z493,Z493⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5211,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2391 126),(R Z5728 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z4696 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,(R Z5317 u90 90),Z1771,Z1771⟩,⟨Z2659,(R Z5858 u117 117),Z2659,Z2659⟩,⟨Z3710,(R Z7097 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R (R Z7695 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),Z4863,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),Z5458,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6454 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4299 u90 90) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5134 u84 84) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2255,(R (R Z5648 u96 96) u117 117),Z2255,Z2255⟩,⟨Z3323,(R Z6775 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z540,Z4564,Z540,Z540⟩,⟨(R u1 Z1668 1),(R (R Z5246 u96 96) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u16 Z2461 16),(R Z5752 u127 127),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3545,Z6926,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R Z4756 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5350 u90 90) u96 96),Z1822,Z1822⟩,⟨Z2686,Z5986,Z2686,Z2686⟩,⟨Z3760,(R (R Z7168 u108 108) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,(R Z4152 u84 84),(R (R Z7765 u28 28) u108 108),Z162⟩,⟨Z1114,(R Z4897 u127 127),Z1114,Z1114⟩,⟨(R u104 Z2078 104),Z5489,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3029 57),Z6570,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4427 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5165 u84 84),Z1373,Z1373⟩,⟨Z2319,Z5670,Z2319,Z2319⟩,⟨Z3373,(R Z6819 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z593 u80 80),Z4631,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1717,(R Z5267 u127 127),Z1717,Z1717⟩,⟨(R Z2556 u117 117),(R Z5779 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,(R Z6994 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z875,Z4777,Z875,Z875⟩,⟨Z1877,(R Z5371 u90 90),Z1877,Z1877⟩,⟨(R u62 Z2789 62),(R Z6086 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,Z7370,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7550 u116 116),(R u65 Z23 65)⟩,⟨Z942,(R Z4809 u117 117),Z942,Z942⟩,⟨(R Z1948 u40 40),(R Z5403 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2858 120),Z6186,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4212,(R (R Z7838 u108 108) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5596 u96 96),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6715,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u14 Z452 14),Z4490,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u93 Z1476 93),(R Z5193 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z5704 u117 117) u127 127),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3452,(R Z6865 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4672 u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1755,(R Z5299 u117 117),Z1755,Z1755⟩,⟨Z2623,(R Z5839 u117 117),Z2623,Z2623⟩,⟨Z3661,(R Z7051 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3985 u90 90),(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨Z982,(R Z4845 u117 117),Z982,Z982⟩,⟨(R u7 Z1995 7),Z5443,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z6370,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R (R Z5117 u84 84) u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2232 107),(R Z5630 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3209 126),Z6752,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4531,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1563,Z5217,Z1563,Z1563⟩,⟨Z2417,Z5733,Z2417,Z2417⟩,⟨Z3512,Z6892,Z3512,Z3512⟩⟩,⟨⟨(R Z754 u80 80),(R Z4707 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1790 u43 43),(R Z5322 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2663 u116 116),(R (R Z5865 u117 117) u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3727,(R (R Z7135 u28 28) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z87,Z4044,(R (R Z7737 u28 28) u108 108),Z87⟩,⟨Z1076,Z4877,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5466,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z2965,Z6498,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),(R Z4308 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),(R Z5141 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2259,Z5655,Z2259,Z2259⟩,⟨Z3328,(R Z6796 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z550,Z4570,Z550,Z550⟩,⟨(R u65 Z1689 65),Z5252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2488 104),(R Z5764 u117 117),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3563,Z6953,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z4761 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R Z5356 u90 90),Z1832,Z1832⟩,⟨Z2729,Z6001,Z2729,Z2729⟩,⟨Z3776,(R Z7217 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z166,(R Z4166 u84 84),(R Z7778 u108 108),Z166⟩,⟨Z1125,(R Z5058 u84 84),Z1125,Z1125⟩,⟨(R u57 Z2093 57),Z5494,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6602,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4439 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R (R Z5171 u84 84) u127 127),Z1378,Z1378⟩,⟨Z2325,(R Z5683 u117 117),Z2325,Z2325⟩,⟨Z3385,(R Z6829 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4643,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1729,Z5272,Z1729,Z1729⟩,⟨Z2576,(R (R Z5785 u117 117) u127 127),Z2576,Z2576⟩,⟨Z3616,Z7009,Z3616,Z3616⟩⟩,⟨⟨Z881,(R Z4787 u90 90),Z881,Z881⟩,⟨Z1894,(R Z5376 u90 90),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6114,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3821,(R Z7499 u116 116),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38842 ok38842)
