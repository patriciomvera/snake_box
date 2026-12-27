import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s34471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 999881586956746772) (lf 57349)) (node (lf 12013854883) (lf 123152819290123) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1008911876090232890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 1130496975696117792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960827576454) (lf 136348502523915) (lf 7674728322658879438870) (lf 109960827576454)) (node (lf 130304007577765) (lf 1116998268757737496) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 8412724209487914467392) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958094) (lf 138003206357080) (lf 1958094) (lf 1958094))) (node (node (lf 14026940553) (lf 1008900883859898412) (lf 7969903257133114802212) (lf 14026940553)) (node (lf 16711622839) (lf 900805694495195164) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 1117004865827848268) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 7969714090555602108424) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 918844284206678088) (lf 114361961480272) (lf 18143888187405)) (node (lf 97926681115943860034904068) (lf 954857686116761644) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967070927) (lf 104462732402696) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 882782497342128140) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335429) (lf 3375457) (lf 101166210138132) (lf 1335429)) (node (lf 3691307043) (lf 126452897808486) (lf 3691307043) (lf 3691307043)) (node (lf 42336231399437) (lf 981901273039798330) (lf 42336231399437) (lf 42336231399437)) (node (lf 843849) (lf 138001461313572) (lf 843849) (lf 843849))) (node (node (lf 80999653353768227677749252) (lf 116557561364504) (lf 828755800259641370) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 1026943867054456856) (lf 62126769446959) (lf 62126769446959)) (node (lf 941365585509941392) (lf 8265096218100487585864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811091) (lf 630578715964833800) (lf 811091) (lf 811091))) (node (node (lf 10182728842672787832836) (lf 954863185889493046) (lf 999900283486847014) (lf 10182728842672787832836)) (node (lf 106115691372703) (lf 8412697168098940895260) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930377) (lf 1035944470044786772) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 7969741112153366380552) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 981896874993221643) (lf 936856480001867844) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 9150620983040286703660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025212113) (lf 792710508083281932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 7453178237092054122508) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 118753161953300) (lf 2483101701)) (node (lf 3288637449) (lf 864776894657298456) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 125351842578490) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535475754) (lf 1130500274902138922) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647185) (lf 819740903148535836) (lf 6494001599448057430048) (lf 647185)) (node (lf 1499315) (lf 7527046286976412385308) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 1026930673720262728) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 104462731608072) (lf 958565) (lf 958565))) (node (node (lf 48929945346069) (lf 109960223064122) (lf 828759099868315690) (lf 48929945346069)) (node (lf 141300197744801) (lf 1116978477548830748) (lf 141300197744801) (lf 141300197744801)) (node (lf 9224371956933029609626) (lf 119854284488794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 972878683709308936) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 1008922873824018516) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8486403093894271664182) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005191840) (lf 138002668584980) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522881) (lf 7453232280287582666764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3416479) (lf 828753600967917590) (lf 73735)) (node (lf 11476942986) (lf 100062672109592) (lf 11476942986) (lf 11476942986)) (node (lf 7449747535) (lf 7822338327135587500096) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 1130517867491098672) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 85769423388683) (lf 7674728328156437577760) (lf 1140957193)) (node (lf 101717107957911) (lf 85769423634460) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054487) (lf 8412697194487219961932) (lf 14967054487) (lf 14967054487)) (node (lf 141303956299961) (lf 7674521149379438624776) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50031738707987) (lf 918839882200645643) (lf 104465416372272) (lf 50031738707987)) (node (lf 13624713411) (lf 8412580083304722071596) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 1117018059967430756) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 972852292208869384) (lf 3211543) (lf 3211543))) (node (node (lf 106113677893777) (lf 1035947770123173978) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286921) (lf 981884781841825846) (lf 5973286921) (lf 5973286921)) (node (lf 107598678076771388835266596) (lf 1130491477735243802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260747) (lf 882782497476739084) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 104463939616788) (lf 548869)) (node (lf 8338730055520019054755) (lf 1035953265466703883) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 1026930672914726970) (lf 120410282221763) (lf 120410282221763)) (node (lf 135255434215590) (lf 138001461280800) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 221195) (lf 94567328481304) (lf 999881586957139990) (lf 221195)) (node (lf 1062946280693907620) (lf 109958276907032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 9150593972437638709312) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211025) (lf 1130517868833275972) (lf 7584211025) (lf 7584211025))) (node (node (lf 1204243) (lf 94565516541963) (lf 8781415882289246978086) (lf 1204243)) (node (lf 33539064422427) (lf 8043699236229295472668) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210304249880) (lf 981901274113589332) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986864223) (lf 828752500516749320) (lf 7986864223) (lf 7986864223))) (node (node (lf 85837127663780156267462668) (lf 981894679258415176) (lf 114361557975110) (lf 85837127663780156267462668)) (node (lf 117111747289283) (lf 8486484153190006341676) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051105) (lf 1130514566271811592) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326241) (lf 972854491231715340) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3514795) (lf 104465416192020) (lf 1335431)) (node (lf 127005875298467) (lf 1117019159478976523) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 116555346772026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121000009) (lf 1130496976098770982) (lf 8121000009) (lf 8121000009))) (node (node (lf 95118293082253) (lf 123151744958475) (lf 8781415875692177211418) (lf 95118293082253)) (node (lf 7583834161) (lf 1117015860944044056) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 6272523563778688778248) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 936853187238428710) (lf 1237015)) (node (lf 105565935550622) (lf 8412724189696705167388) (lf 105565935550622) (lf 105565935550622)) (node (lf 52232909840411) (lf 1117009263874408532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 765686708141637640) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1026932874287022156) (lf 8191327254005001420868) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 954863182198292534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 1130511268005314572) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 855771899526119436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 6272586621870053474326) (lf 4630618117)) (node (lf 1400875) (lf 85769423388696) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1117019159478976570) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 138000118366250) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 7674593220167616217120) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 9150359765465805717532) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 9150620998433449492552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 936823494652624904) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 119856096297018) (lf 909828291207708714) (lf 18143619751945)) (node (lf 141300197630113) (lf 8264961094718503436332) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321755) (lf 1026943867859796064) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 104462732017672) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 1035944469373550603) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973286983) (lf 8265060179407863906358) (lf 5973286983) (lf 5973286983)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 855777397084340236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3539325) (lf 7674593214670058078230) (lf 1122439)) (node (lf 59926672416811) (lf 119852807700504) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 9150503900445091135552) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 16845881528) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 828753601907441700) (lf 2214731785)) (node (lf 105015642841239) (lf 8043645193033766928412) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060287918230) (lf 8412724216084984234060) (lf 122060287918230) (lf 122060287918230)) (node (lf 140754200477880) (lf 6272586614173472079880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120407194837147) (lf 981890277923356683) (lf 999903582692818992) (lf 120407194837147)) (node (lf 15235375299) (lf 8486403088396713525292) (lf 15235375299) (lf 15235375299)) (node (lf 15101304989) (lf 136347495825514) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 7969930263337716285448) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079196) (lf 119856096428122) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119311039013001) (lf 1008906379606097974) (lf 119311039013001) (lf 119311039013001)) (node (lf 129757741859012) (lf 1130496975293464602) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440973) (lf 7969903243938975268876) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 765699900402040852) (lf 548875)) (node (lf 125905692565667) (lf 125351842578443) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 1117002666804314170) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121016421) (lf 1130517866417356832) (lf 8121016421) (lf 8121016421))) (node (node (lf 1269899) (lf 9328607256) (lf 828750302701420570) (lf 1269899)) (node (lf 3288719403) (lf 1008922871206674456) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 9150620994035402981440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 138003608223814) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570256915) (lf 100059450884107) (lf 7969786164642314584102) (lf 5570256915)) (node (lf 1414163272302936090) (lf 8043735265026314502172) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14564368585) (lf 8486511196778003169364) (lf 14564368585) (lf 14564368585)) (node (lf 25636487262) (lf 6272640657369000624136) (lf 25636487262) (lf 25636487262))) (node (node (lf 121506840682637) (lf 1035937874518523976) (lf 999913478834339920) (lf 121506840682637)) (node (lf 125907840344261) (lf 1008900881645305900) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555735073) (lf 1130534357481406472) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195179) (lf 7453160222693544607756) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3359083) (lf 118759604551700) (lf 1597579)) (node (lf 126456052375686) (lf 136348502524010) (lf 126456052375686) (lf 126456052375686)) (node (lf 130306155323595) (lf 119853881704506) (lf 130306155323595) (lf 130306155323595)) (node (lf 991345) (lf 138001461329958) (lf 991345) (lf 991345))) (node (node (lf 6346382602072256233604) (lf 9329000472) (lf 999900282681540634) (lf 6346382602072256233604)) (node (lf 12886352044) (lf 1117018059967332376) (lf 12886352044) (lf 12886352044)) (node (lf 14698586323) (lf 981894677446475848) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 7231754255613330292744) (lf 2056419) (lf 2056419))) (node (node (lf 10256524826167014998022) (lf 100064887128118) (lf 909818389160575014) (lf 10256524826167014998022)) (node (lf 175926223011872) (lf 9150593952646429409308) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765561280206010400794) (lf 1008926170815397978) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 792708305905909768) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 112157300195339) (lf 7969930299621600002122) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 1116992771199549494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 1130522263121756172) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 8781370831999322030092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 6493974572352735019030) (lf 9463472261)) (node (lf 58827831894059) (lf 900814488306286616) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707800064226900869260) (lf 7527172407557188288576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742765) (lf 1130534359763107882) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 981870490002604060) (lf 104465953980448) (lf 1695889)) (node (lf 1458340) (lf 8264961085922410414108) (lf 1458340) (lf 1458340)) (node (lf 121510599237829) (lf 8043735291414593568844) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 5903633718300100444168) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454868) (lf 9329000506) (lf 999903582290165802) (lf 10330573015638421454868)) (node (lf 1153027619828400288) (lf 981879282807029804) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510321749) (lf 9150621011627589025888) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 1071961174046523400) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 116555749425163) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416069) (lf 8412670160794827784246) (lf 5436416069) (lf 5436416069)) (node (lf 15369789635) (lf 138001461198870) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 7969786150348663422988) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 3441023) (lf 101165136658454) (lf 4899020805)) (node (lf 90673421238059478307651620) (lf 7516667928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966989007) (lf 954868681233039424) (lf 14966989007) (lf 14966989007)) (node (lf 7584211023) (lf 138002669437008) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 7969759141945038684196) (lf 5436088337)) (node (lf 135801968320663) (lf 864776897476165660) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830104726) (lf 9150593979034708475980) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056411) (lf 6051252706886319079432) (lf 2056411) (lf 2056411))) (node (node (lf 981871590655615114) (lf 1035933474257109003) (lf 972874282441424944) (lf 981871590655615114)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 693631310173995020) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1117012562409111563) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 1035927977370370102) (lf 118760746287240) (lf 118760746287240)) (node (lf 129757741613220) (lf 1130511268944838682) (lf 129757741613220) (lf 129757741613220)) (node (lf 3211601) (lf 738672804676943892) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 972865486348091412) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1117018061242564708) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1035940071326974010) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584145481) (lf 1130494776941264932) (lf 7584145481) (lf 7584145481))) (node (node (lf 24740957921293) (lf 109960491499544) (lf 6272640667264605274138) (lf 24740957921293)) (node (lf 7449468971) (lf 1008926169741606936) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 8265060189303468556360) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 1130525565817438282) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 900819990360948790) (lf 101166210400294) (lf 12013756563)) (node (lf 4094124061) (lf 954848890023739420) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1026937270387376212) (lf 16711885001) (lf 16711885001)) (node (lf 141303889002688) (lf 7231871349203642138632) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120956816408716) (lf 109960491778120) (lf 118760007204934) (lf 120956816408716)) (node (lf 125908377247941) (lf 1026915280557473836) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600452128) (lf 1130491476795719692) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 6272586616372495335436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 118760007204884) (lf 7158066364012550996100)) (node (lf 319525) (lf 136347495825419) (lf 319525) (lf 319525)) (node (lf 112713566560397) (lf 1035951066443415610) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930565173323) (lf 1130517866820010022) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 7527046286980775231620) (lf 136347495104523) (lf 882790194058133530) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 7517061144) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 1008916275210747976) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 738665108095533064) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 1116992772206690358) (lf 8781559997477323096102) (lf 12282159251)) (node (lf 106115691389105) (lf 1035913683316555804) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 104465953783816) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 1117004865827602443) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 864791191127326774) (lf 1646665) (lf 1646665)) (node (lf 141302345441441) (lf 137999849668628) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408193) (lf 6494001588452941152268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7969714098252183502870) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 1116987273641295896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 8412616123096857378880) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 138001461411888) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 909831589071503392) (lf 1695879)) (node (lf 1396180759362289702) (lf 918820090991296540) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120960574963908) (lf 954875278302806092) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577781943) (lf 828744803935240200) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029859676187) (lf 136347495383051) (lf 7969930282029413957674) (lf 50029859676187)) (node (lf 5033746499) (lf 7379562415175108132908) (lf 5033746499) (lf 5033746499)) (node (lf 6241820701) (lf 1035953266137808996) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 7969876220142187741192) (lf 3227925) (lf 3227925))) (node (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512329) (lf 8265123229802647207990) (lf 4899512329) (lf 4899512329)) (node (lf 1035953273856082082) (lf 1130517865746268182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 936849886958714892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 9059893259) (lf 936853186164686870) (lf 79174032212100)) (node (lf 97318390292645) (lf 1026926274868150296) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8412697187890150195264) (lf 16040845519) (lf 16040845519)) (node (lf 7449927727) (lf 16845881414) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 8781442902787499622436) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 8043681221830785957916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 1035940071595622476) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711431637323710524) (lf 855771899257683976) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 18143888236565) (lf 105562176880704) (lf 8191327243009885143088) (lf 18143888236565)) (node (lf 55531042021381) (lf 9150503889449974857772) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338079) (lf 1130494775062216712) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 765688905285664780) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 1035951068926492768) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1116992771199991862) (lf 58829979623499) (lf 58829979623499)) (node (lf 6912794663) (lf 1130525562596212762) (lf 6912794663) (lf 6912794663)) (node (lf 3375445) (lf 104463671148564) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 720660604922314772) (lf 90117)) (node (lf 15235080355) (lf 1117015861950873696) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 105560632983610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255904018658) (lf 792721503199559712) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 109960827576452) (lf 85770966892568) (lf 7969876227838769135638) (lf 109960827576452)) (node (lf 130304007577741) (lf 954873077803057176) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 8486511185782886891584) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040902862) (lf 138003609010270) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879587985) (lf 1035922481355735084) (lf 828755801064947750) (lf 11879587985)) (node (lf 136902151184567) (lf 900805694897848348) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 1117004865827897420) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105565) (lf 8191075019440519381000) (lf 2105565) (lf 2105565))) (node (node (lf 33537050976269) (lf 918844280247222283) (lf 118760007991384) (lf 33537050976269)) (node (lf 112713432342723) (lf 954857686519414828) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070879) (lf 138001461084168) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 76970511728652) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3408225) (lf 104464745021460) (lf 1597573)) (node (lf 3691372583) (lf 126451354222603) (lf 3691372583) (lf 3691372583)) (node (lf 44535388872717) (lf 1008922871206674490) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098341) (lf 137999715713060) (lf 8121098341) (lf 8121098341))) (node (node (lf 81000833945388945089052676) (lf 119855827861528) (lf 855777398023864346) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 1035951066443415576) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 8412670170690432434248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 5682227753418909384712) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 981884783385329718) (lf 1071957877524906022) (lf 83418980732527781374738436)) (node (lf 105565935550622) (lf 8486484144393913319452) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454554312) (lf 9150621005030519259220) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 8781397851398063046664) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 981896878281670732) (lf 972885277557702724) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 94565517049900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025179345) (lf 1130500272888872972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 7969687071156861091852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 122052099489812) (lf 4630585349)) (node (lf 401445) (lf 1026906483658555416) (lf 401445) (lf 401445)) (node (lf 114912724033677) (lf 1117018059967332410) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535279146) (lf 138001058709546) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 385035) (lf 819740897712504843) (lf 828753601639006240) (lf 385035)) (node (lf 1466531) (lf 7822194192156302082076) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 9150611991234194735176) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 882780298318872584) (lf 958549) (lf 958549))) (node (node (lf 18143619768329) (lf 112155286781963) (lf 855780697632538666) (lf 18143619768329)) (node (lf 106115288670369) (lf 7379517379178834346028) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224362949183415074970) (lf 1117012562409242714) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 999900281473581064) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793629) (lf 1008922874092453972) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852103) (lf 900819988549009462) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005126304) (lf 1130488178931875862) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3547567) (lf 8781397853597086302220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3441021) (lf 855775198732140566) (lf 188423)) (node (lf 1417261) (lf 100063074762776) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8043699256020504772672) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 1130525564072607792) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 85771236016156) (lf 8781532972581023940640) (lf 2214731789)) (node (lf 105015777091751) (lf 1116978477548388380) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577667223) (lf 981896876067078220) (lf 16577667223) (lf 16577667223)) (node (lf 136905775325369) (lf 7969669054559328321544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85231410240267290920763402) (lf 954868679756480523) (lf 909831590145245232) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 864785693971841068) (lf 14161584323) (lf 14161584323)) (node (lf 14832853149) (lf 126451354255462) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 999873890375745544) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 1035947767908483083) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 9150566945342316298294) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307497681061) (lf 1130493676758532122) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293515) (lf 7969876222341210996748) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 84667093172244) (lf 548871)) (node (lf 1351717) (lf 1035953267949748324) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 1035937872303685690) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135255904018598) (lf 1130511269347491872) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 352267) (lf 100064618266648) (lf 7674755344256643710998) (lf 352267)) (node (lf 1062946280693907596) (lf 109958679560216) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 1026926275673751616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210993) (lf 138002265882694) (lf 7584210993) (lf 7584210993))) (node (node (lf 1543675923) (lf 94567329038380) (lf 828759099599880230) (lf 1543675923)) (node (lf 32439015923739) (lf 8265060165114212745244) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601361141784) (lf 981901274516242516) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 210014640652382) (lf 855774098280972296) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85837127663781805736230924) (lf 1008916276754251848) (lf 118759604551750) (lf 85837127663781805736230924)) (node (lf 125907840311491) (lf 981879283881033772) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 1130517864806744072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 999876089398591500) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3539297) (lf 12752191508) (lf 1597575)) (node (lf 100066766635142) (lf 1117019160754192486) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344827939107644646129676) (lf 116555749425210) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991333) (lf 1130500274633703462) (lf 991333) (lf 991333))) (node (node (lf 95118293049477) (lf 125353386082328) (lf 909828290133966874) (lf 95118293049477)) (node (lf 62126769446929) (lf 1035953265466703896) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 8412697192288196706376) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 6493884492663606050824) (lf 2023651) (lf 2023651))) (node (node (lf 30238247673875) (lf 1008906378532012043) (lf 972881984257458214) (lf 30238247673875)) (node (lf 12819284126) (lf 8486511165991677591580) (lf 12819284126) (lf 12819284126)) (node (lf 12765570287955625001034) (lf 8412724223781565628506) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3449251) (lf 7969759126551875895304) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 1035940073541779532) (lf 1071967769371164742) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 1008906378532044854) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025113761) (lf 137998105100300) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 720652910891106316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 828747003898052630) (lf 2483200005)) (node (lf 32438747504683) (lf 1116978477548142616) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886822541) (lf 7517061178) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 1130514568553513002) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187979) (lf 918820095219302428) (lf 8191102054232423186464) (lf 1187979)) (node (lf 12416606373) (lf 7084369465202851627036) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726246480931749908) (lf 109958679838792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 972852292208459784) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 126452897726522) (lf 936849888971980842) (lf 48930482233365)) (node (lf 1153027620231119024) (lf 819749697698054188) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241869909) (lf 9150612004428334268512) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 909831587460890632) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 116555346771979) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 918834387058524214) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181475939) (lf 1130496975025029142) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 7453250294686092181516) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3359103) (lf 8191102048734865047574) (lf 1237127)) (node (lf 24741897609229) (lf 123151745237016) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8043735284817523802176) (lf 7449731143) (lf 7449731143)) (node (lf 7584211051) (lf 16845832262) (lf 7584211051) (lf 7584211051))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 855775199671664676) (lf 3288473609)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060246) (lf 8486511192379956658252) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1153058410315055288) (lf 828747002958528520) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120407060603027) (lf 1008911876090232843) (lf 882802288686039088) (lf 120407060603027)) (node (lf 1613893) (lf 900814490588217388) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 137998776573974) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 8191291192222633558024) (lf 3490073) (lf 3490073))) (node (node (lf 8265006124671624773776) (lf 119854284357643) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118761216090308) (lf 9150593966940080570422) (lf 118761216090308) (lf 118761216090308)) (node (lf 129757741858980) (lf 1130500273828397082) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457357) (lf 8191264172823892541452) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 101165807435796) (lf 286739)) (node (lf 15369281699) (lf 125353654616164) (lf 15369281699) (lf 15369281699)) (node (lf 981896882577490058) (lf 954875276826345530) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 6913040457) (lf 1130522264463933472) (lf 6913040457) (lf 6913040457))) (node (node (lf 1400971) (lf 105562176487448) (lf 855771900465643546) (lf 1400971)) (node (lf 3288719399) (lf 1035944469373550616) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 105560633327680) (lf 123709085573325) (lf 123709085573325)) (node (lf 974965) (lf 138004682096710) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 8781442903887011250214) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 8265096193911231774748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711885013) (lf 1008922871877861460) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 6494001586253917896712) (lf 17249018081) (lf 17249018081))) (node (node (lf 87971467575436) (lf 1035937872303685643) (lf 936856487383924804) (lf 87971467575436)) (node (lf 125908377215173) (lf 1008900882047959084) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 137998104690700) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 7674521151578461880332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3391851) (lf 107764890763284) (lf 1335443)) (node (lf 1035927981061849222) (lf 136347495776267) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 119854284357690) (lf 114912724082829) (lf 114912724082829)) (node (lf 925769) (lf 1130511269750145062) (lf 925769) (lf 925769))) (node (node (lf 7526974222789667537028) (lf 9060614168) (lf 909831588668850202) (lf 7526974222789667537028)) (node (lf 11879678096) (lf 126450951569432) (lf 11879678096) (lf 11879678096)) (node (lf 14295916739) (lf 8412724213885960978504) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 630578719320277000) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 100064618741814) (lf 936839987327451174) (lf 10256632912558071889926)) (node (lf 1441187618913386528) (lf 8486529180390187106332) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610379350171) (lf 9150593986731289870426) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 7674638242969750470664) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 112159515033676) (lf 8191327260602071187536) (lf 10671579287)) (node (lf 12027736542807803314182) (lf 7379562420672666271798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890896033) (lf 137998775795732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 855774098549407756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 828750302432985110) (lf 11074084997)) (node (lf 58827831861283) (lf 1026915279751708696) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132620) (lf 7822320312737077985344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 101166881873968) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302667) (lf 1008892084880637963) (lf 936849888300892192) (lf 1302667)) (node (lf 1507492) (lf 819740901605031964) (lf 1507492) (lf 1507492)) (node (lf 990910679573217476) (lf 8265096220299510841420) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2040055) (lf 6051207670890045292552) (lf 2040055) (lf 2040055))) (node (node (lf 10330573015638421438472) (lf 7516667915) (lf 1071961176328224810) (lf 10330573015638421438472)) (node (lf 1597507) (lf 1008900880973905964) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 123152819372128) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 882780298453483528) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293649) (lf 116557561593940) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120437257) (lf 954863183674900534) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789603) (lf 1130511268676403222) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 8781442889593360089100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677860873) (lf 3473791) (lf 936849887629803542) (lf 1677860873)) (node (lf 90673421184014633310388236) (lf 136347495383064) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040730831) (lf 954868681635692608) (lf 16040730831) (lf 16040730831)) (node (lf 7584210991) (lf 138003608961118) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 900814492802809900) (lf 828759099465662500) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 864776897878818844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1026932872340865100) (lf 1777753) (lf 1777753)) (node (lf 958557) (lf 6125039683181291503624) (lf 958557) (lf 958557))) (node (node (lf 981870491076804746) (lf 1035933476740448320) (lf 1071953475719970864) (lf 981870491076804746)) (node (lf 55531042054213) (lf 8265060173910305767468) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034767) (lf 1130488177992351752) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 720652908340871180) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 118761216090248) (lf 9150620988537844842550) (lf 118761216090248) (lf 118761216090248)) (node (lf 1892455) (lf 137999044624410) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 747680004065902612) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 999887084514967572) (lf 1106053)) (node (lf 15369281669) (lf 126452897759334) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162635) (lf 112157300195386) (lf 59928820162635) (lf 59928820162635)) (node (lf 925799) (lf 1130496975964553252) (lf 925799) (lf 925799))) (node (node (lf 24740957888517) (lf 112159246352408) (lf 828753601236353050) (lf 24740957888517)) (node (lf 7449468967) (lf 1026940568519524376) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8486421118188385828936) (lf 123709085524113) (lf 123709085524113)) (node (lf 974947) (lf 1130534361910591562) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 909828290939273254) (lf 14161240211)) (node (lf 4362575917) (lf 954848890426392604) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 1026937270790029396) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 747672309632122888) (lf 3195139) (lf 3195139))) (node (node (lf 120957017759884) (lf 109960223391816) (lf 972891881472720976) (lf 120957017759884)) (node (lf 117111747289221) (lf 9150611975841031946284) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738332016672) (lf 1130493675819008012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506477) (lf 828747003226963980) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3285391) (lf 107756837699604) (lf 1089541)) (node (lf 3288653833) (lf 136348770959472) (lf 3288653833) (lf 3288653833)) (node (lf 121509793849485) (lf 123152416636986) (lf 121509793849485) (lf 121509793849485)) (node (lf 59930565173291) (lf 1130522264866586662) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 139275) (lf 136348770959384) (lf 972862187813519386) (lf 139275)) (node (lf 3959873587) (lf 136347495776280) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 9150593976835685220424) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 747672307484491784) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 1116992771199516683) (lf 7969930279830390702118) (lf 819742003734659206)) (node (lf 106115691389089) (lf 1035913683719208988) (lf 106115691389089) (lf 106115691389089)) (node (lf 120410684874907) (lf 1035947768177016922) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 882806691161735176) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1117004867103031372) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 7822320307239519846454) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345375905) (lf 138000520839188) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440961) (lf 828753600296828940) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 8191075027137100775446) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 900819985864507416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 8486403099391829803072) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 1130511270421233712) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 85769020735499) (lf 936853186835775520) (lf 1695903)) (node (lf 1396180759362289686) (lf 981870486714007580) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 120960776315076) (lf 954875278705459276) (lf 120960776315076) (lf 120960776315076)) (node (lf 2023607) (lf 855766401699463176) (lf 2023607) (lf 2023607))) (node (node (lf 50029725442067) (lf 136348770959418) (lf 104465954111536) (lf 50029725442067)) (node (lf 5570617411) (lf 7822284272944942678060) (lf 5570617411) (lf 5570617411)) (node (lf 6241755165) (lf 9150621013826612281444) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 8781532959386884407304) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919787536) (lf 1008926169741606923) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973352521) (lf 8412697182392592056374) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 1130522263792844822) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 909831587729326092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 85771235328007) (lf 972881983183716374) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1035933474257109016) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8486484164185122619456) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 111063426048074) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 104465954013220) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 8265042150715703230492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1035940071998275660) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 7231844327605877866504) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236557) (lf 105560632983563) (lf 107764891713604) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 8043735273822407524396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756454942) (lf 1130496974085505032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 792710503452540940) (lf 3473693) (lf 3473693))) (node (node (lf 12013838499) (lf 123152416636939) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 900825483422728250) (lf 58829979607107) (lf 58829979607107)) (node (lf 65428391780423) (lf 1130534358689366042) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 82468069883924) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 765696601867108372) (lf 155653)) (node (lf 12013887651) (lf 1117015860944044043) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1116998268757737530) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 1130500274231050272) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1138699) (lf 85771235328024) (lf 8191237156723686408214) (lf 1138699)) (node (lf 130303739076749) (lf 1008916274136809496) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 1008911876761583680) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040902862) (lf 138004682752110) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027071633) (lf 1035922479140667403) (lf 855777398829170726) (lf 14027071633)) (node (lf 16711688377) (lf 9150485866255372320796) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 8265123246295321624660) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941725) (lf 6125057697579801018376) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280084) (lf 954873081225707592) (lf 130854635896942) (lf 85837127663781805736280084)) (node (lf 117111478853827) (lf 9150539918246993887276) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708908190) (lf 1130511267736879112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 909804095509004300) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3440993) (lf 792726996127137812) (lf 1138823)) (node (lf 6912663591) (lf 126453166243942) (lf 6912663591) (lf 6912663591)) (node (lf 59928551661581) (lf 1026937269984591930) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584129097) (lf 1130514568150859812) (lf 7584129097) (lf 7584129097))) (node (node (lf 81000834017446539126980612) (lf 119856096296984) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 123152416636952) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229322158224) (lf 8486457146985404858440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 5903588682303826657288) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 981884780365135883) (lf 882809991709884454) (lf 10182981044251920580612)) (node (lf 12886466742) (lf 981870488190664732) (lf 12886466742) (lf 12886466742)) (node (lf 1794139) (lf 116555749605460) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 828755799051681800) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 1008918473160097803) (lf 7969903274725300846660) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 138001058463756) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506487) (lf 6272613637970259607564) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 936859778536783892) (lf 1409392645)) (node (lf 303113) (lf 1035913683047514136) (lf 303113) (lf 303113)) (node (lf 121510062301325) (lf 126450951569466) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355929156955920744490) (lf 138001461362730) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 385031) (lf 819740903416971292) (lf 855775199403229216) (lf 385031)) (node (lf 1466515) (lf 8043555121041219354652) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 1035937872572366920) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 74771488473096) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 116557292929082) (lf 7969786166841337839658) (lf 48930482233367)) (node (lf 141300197695665) (lf 7822239236948668891180) (lf 141300197695665) (lf 141300197695665)) (node (lf 9224371956382669815962) (lf 1117012562409291866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 1071957875511640072) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793625) (lf 1026937272601968724) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436416071) (lf 9150485880549023481910) (lf 5436416071) (lf 5436416071)) (node (lf 9445746397715736690848) (lf 1130491477466808342) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178821) (lf 6494019602851450667020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3473789) (lf 7231871356900223533078) (lf 319495)) (node (lf 26941055131685) (lf 105557411708952) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8265060184905422045248) (lf 6375989323) (lf 6375989323)) (node (lf 130307430383788) (lf 1130534360165761072) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 936836688792567840) (lf 3288473613)) (node (lf 105015777091735) (lf 7379562406379015110684) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005335) (lf 981896876469731404) (lf 14967005335) (lf 14967005335)) (node (lf 141303956054201) (lf 8191029983444245594120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590831888008332066826) (lf 981890277923356679) (lf 936853187909517360) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 9150449846254446313516) (lf 15235326147) (lf 15235326147)) (node (lf 15101305045) (lf 1117019159479009382) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 1071931485487415304) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745649808) (lf 1035947770391609434) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912455598217) (lf 8412724203990356328502) (lf 114912455598217) (lf 114912455598217)) (node (lf 125909316706469) (lf 1130494776270176282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 909804095509413900) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 972862187813158932) (lf 155659)) (node (lf 6778363941) (lf 125351439925259) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 109958276907066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720846502) (lf 137999447277600) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 100064886702104) (lf 7969930271034297679894) (lf 614411)) (node (lf 1062944631225090188) (lf 1117002666804314136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901283135817486237712) (lf 9150611986836148224064) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 138002668585030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 855780697364103206) (lf 1812111379)) (node (lf 1414163272303001642) (lf 918820093407363100) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12691900407449987383320) (lf 9150566961834990714964) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 25636552814) (lf 738665110377365512) (lf 25636552814) (lf 25636552814))) (node (node (lf 88521223397517) (lf 1008916274136809483) (lf 130854232637510) (lf 88521223397517)) (node (lf 125908377182403) (lf 981879284283686956) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 1130522262853320712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 1071933684510261260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3424613) (lf 12348604436) (lf 1204363)) (node (lf 126455045701766) (lf 7517061131) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082885) (lf 1117009263874179130) (lf 114912724082885) (lf 114912724082885)) (node (lf 827465) (lf 101166210785318) (lf 827465) (lf 827465))) (node (node (lf 112710479093893) (lf 126452897726488) (lf 936849887898239002) (lf 112710479093893)) (node (lf 106114751766673) (lf 125351439925272) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 8486484168583169130568) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 828739306377019400) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 1008906381418037302) (lf 882796791127900198) (lf 30238650343447)) (node (lf 1581121) (lf 1008892085552283676) (lf 1581121) (lf 1581121)) (node (lf 12765570287955625000986) (lf 8486511200076538052698) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3482023) (lf 828759097586614280) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 1035940071326973963) (lf 972891874627551302) (lf 10805829783)) (node (lf 56630151028807) (lf 1035927976698921014) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345490593) (lf 1130514566540247052) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440955) (lf 7453205258689818394636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 855768601662275606) (lf 4630683653)) (node (lf 58827026571307) (lf 94561892663320) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132676) (lf 136347495776314) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742821) (lf 1130517867088445482) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 954848888546885643) (lf 828759099197227040) (lf 1187975)) (node (lf 12349489316) (lf 7379517370382741323804) (lf 12349489316) (lf 12349489316)) (node (lf 102762974726248130400518164) (lf 1117002666804592712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974951) (lf 999873890375335944) (lf 974951) (lf 974951))) (node (node (lf 48929945329673) (lf 126450682773515) (lf 1071957877793341482) (lf 48929945329673)) (node (lf 1153027620231119008) (lf 900814488306401324) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241869901) (lf 1035951066711900256) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 936853185225162760) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 116557561544788) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528713) (lf 8043735279319965663286) (lf 4899528713) (lf 4899528713)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 7969759128750899150860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3383707) (lf 855780696290361366) (lf 1368199)) (node (lf 59926403964941) (lf 125351036928024) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 138002266783818) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 8781397866791225835556) (lf 5435957257)) (node (lf 105015642742935) (lf 8412580074508629049372) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254427451542) (lf 1008918473831350348) (lf 135254427451542) (lf 135254427451542)) (node (lf 136905708208312) (lf 855768600722751496) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 711654513434574986) (lf 1026926274868150283) (lf 7969876242132420296752) (lf 711654513434574986)) (node (lf 46734412128323) (lf 900814490990870572) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832803997) (lf 16845881461) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 8191327221019652587528) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079184) (lf 119856096477274) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972891882211803272) (lf 1026920778115612726) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 125909249589412) (lf 138001058578458) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490125) (lf 8781559983183671934988) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 104464342319124) (lf 548883)) (node (lf 11611185285) (lf 1117018060974129252) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 981896874993221690) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 843877) (lf 1130525562998865952) (lf 843877) (lf 843877))) (node (node (lf 1663115) (lf 105557411430411) (lf 720660607472500762) (lf 1663115)) (node (lf 7449485359) (lf 116555749425176) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 1116998268758081600) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 1130517869235929162) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 864791188308672523) (lf 104465954029606) (lf 12013723795)) (node (lf 4362575931) (lf 8412670146501176623132) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 1008922872280514644) (lf 15101272265) (lf 15101272265)) (node (lf 17249018049) (lf 828753600028393480) (lf 17249018049) (lf 17249018049))) (node (node (lf 120957017759898) (lf 1035937874786959432) (lf 972885284402954308) (lf 120957017759898)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1130488178260787212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 7969669056758351577100) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3457387) (lf 111063425695764) (lf 1597587)) (node (lf 3288653861) (lf 136348770959466) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849541) (lf 1117012562409111610) (lf 121509793849541) (lf 121509793849541)) (node (lf 991305) (lf 137999849930790) (lf 991305) (lf 991305))) (node (node (lf 7527046280383705464964) (lf 7516389387) (lf 936853186433122330) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 126451354222616) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 8486511190180933402696) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 7969624018563054534664) (lf 2056371) (lf 2056371))) (node (node (lf 10256632915856673923078) (lf 100063074762763) (lf 972868784883286054) (lf 10256632915856673923078)) (node (lf 175926222913568) (lf 1026906484464451612) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245066955) (lf 8486529214475047567450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 7969786148149640167432) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 112157702848523) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 7822284278442500816950) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 141302345441489) (lf 137999044263956) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 855771900197208086) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 94565113888792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 8043681241621995257920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 138001058758704) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695883) (lf 1026906483658555403) (lf 972878685319921696) (lf 1695883)) (node (lf 1499191) (lf 9150404801462079504412) (lf 1499191) (lf 1499191)) (node (lf 120960776315090) (lf 8412670172889455689804) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712130743) (lf 6124994647185017716744) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 9329049658) (lf 1071950177185087530) (lf 1269787)) (node (lf 4765294659) (lf 94565516656684) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 1117015860944126048) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 7453367386077380771848) (lf 3178773) (lf 3178773))) (node (node (lf 87045020344130017658339344) (lf 1117009264881107028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973286981) (lf 954863184077553718) (lf 5973286981) (lf 5973286981)) (node (lf 15504007363) (lf 137998776188950) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 104465953816588) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151881) (lf 3506559) (lf 972878684648833046) (lf 4899151881)) (node (lf 90673421238059478307651596) (lf 900825483422728216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 9150539929242110165056) (lf 14966972619) (lf 14966972619)) (node (lf 7449960551) (lf 138004682702958) (lf 7449960551) (lf 7449960551))) (node (node (lf 9731940489) (lf 918828891312324652) (lf 855780697229885476) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1026932872743518284) (lf 53332287332425) (lf 53332287332425)) (node (lf 893021) (lf 6493974564656153624584) (lf 893021) (lf 893021))) (node (node (lf 981871590588432522) (lf 105562176831552) (lf 7969903263730184568880) (lf 981871590588432522)) (node (lf 55531042086981) (lf 918828889097732140) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338139) (lf 1130491476527284232) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 738667307118788620) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 100063075188790) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1130514567479771162) (lf 7449927751) (lf 7449927751)) (node (lf 3260753) (lf 792716001010696212) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 104464610787348) (lf 1138821)) (node (lf 1026915284114751620) (lf 126450951569419) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 112157702848570) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121016393) (lf 1130500274499485732) (lf 8121016393) (lf 8121016393))) (node (node (lf 42333143932933) (lf 112159514787864) (lf 747682205236772890) (lf 42333143932933)) (node (lf 1450033) (lf 119853881704472) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 918844282663174216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974931) (lf 1130525566220091472) (lf 974931) (lf 974931))) (node (node (lf 945853788618670227) (lf 918834388870463542) (lf 936849888703545382) (lf 945853788618670227)) (node (lf 4362575901) (lf 9150539909450900865052) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930389) (lf 9150611997831264501844) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 7453232278088559411208) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 109960491827272) (lf 999913479236993104) (lf 1302559)) (node (lf 125907840311429) (lf 1035922479409578028) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944727638820388896) (lf 1130494775330652172) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 855768600991186956) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3309935) (lf 936856480001851412) (lf 872488965)) (node (lf 401447) (lf 774704900767711256) (lf 401447) (lf 401447)) (node (lf 130305886871693) (lf 123152819290170) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076604459) (lf 1130525563401519142) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 774704900767711243) (lf 6125057710773940551712) (lf 253969)) (node (lf 3959840803) (lf 136347495825432) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 1126035161941164210) (lf 792708304429285384) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143619768341) (lf 1116992772475125814) (lf 8781587019075087368230) (lf 18143619768341)) (node (lf 141300197744825) (lf 9150620974244193681436) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956933029675210) (lf 1035947768579670106) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 101164197134344) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 981901276059746388) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8265042165009354391606) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 16845832212) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473729) (lf 855775198061051916) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882795696314450053) (lf 3375485) (lf 855774099220496406) (lf 882795696314450053)) (node (lf 11544125578) (lf 981884780365135896) (lf 11544125578) (lf 11544125578)) (node (lf 5436465223) (lf 900825486107148352) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 138000521019440) (lf 7315497005) (lf 7315497005))) (node (node (lf 927828394321723526) (lf 85771235967004) (lf 972881983854805024) (lf 927828394321723526)) (node (lf 1396180759362191382) (lf 1008892084880883740) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 14967054547) (lf 9150539935839179931724) (lf 14967054547) (lf 14967054547)) (node (lf 2039929) (lf 7231799291609604079624) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 900825487650652224) (lf 936849889374634032) (lf 50031738724379)) (node (lf 5570650179) (lf 8043645201829859950636) (lf 5570650179) (lf 5570650179)) (node (lf 15101305051) (lf 125351842627684) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 909801896486158344) (lf 3326229) (lf 3326229))) (node (node (lf 123705863954589) (lf 1008926172627337306) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852041) (lf 8486484158687564480566) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 1130525562327777302) (lf 7315693637) (lf 7315693637)) (node (lf 3195211) (lf 936853185493598220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900799099506311300) (lf 100064886702087) (lf 1071961174986047510) (lf 900799099506311300)) (node (lf 95119232770189) (lf 105560230330392) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 981890279399964736) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958118) (lf 138002266832970) (lf 1958118) (lf 1958118))) (node (node (lf 10805715081) (lf 981879286095626284) (lf 936853187104210980) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 8412616103305648078876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 9150621000632472748108) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056429) (lf 720650711867850760) (lf 2056429) (lf 2056429))) (node (node (lf 51129505521691) (lf 1116998269764829248) (lf 12752191558) (lf 51129505521691)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321435) (lf 1130500272620437512) (lf 15101321435) (lf 15101321435)) (node (lf 3490077) (lf 101164465160204) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 123154631311456) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 954868679756480570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 1130493677161185312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 936831191234035732) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 101165404733460) (lf 286725)) (node (lf 15235113123) (lf 1117015862219309152) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1008916274136809530) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857387704486) (lf 138001058627616) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 106507) (lf 94560952975371) (lf 936831191234428950) (lf 106507)) (node (lf 792728653582860428) (lf 1035937872303685656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 1008911877164236864) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211053) (lf 138001863196740) (lf 7584211053) (lf 7584211053))) (node (node (lf 14027202705) (lf 94567328989228) (lf 765703200816054310) (lf 14027202705)) (node (lf 136352328261814) (lf 7822338307344378200092) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 8412697198885266473044) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754267504860) (lf 6493992579054663139336) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85837127663781805736280076) (lf 981894678989979720) (lf 936856486981271620) (lf 85837127663781805736280076)) (node (lf 125907571876035) (lf 8265123224305089069100) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 137997836664840) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 936825693675880460) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3490145) (lf 101166478606356) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1117019160485757030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344237589254090412032012) (lf 1035944469373550650) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 925797) (lf 1130525563267301412) (lf 925797) (lf 925797))) (node (node (lf 81000834017453136398098442) (lf 123154362794008) (lf 7674611231267590848538) (lf 81000834017453136398098442)) (node (lf 62126769446957) (lf 123152819290136) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229187940496) (lf 954873079682203720) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13651122103079349665842) (lf 6124949611188743929864) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10182981046450943836164) (lf 981884783653765174) (lf 104464745283622) (lf 10182981046450943836164)) (node (lf 12886466718) (lf 9150566931048665137180) (lf 12886466718) (lf 12886466718)) (node (lf 51133398212635) (lf 1117009263874359380) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 855777396815904776) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 1008918476045942860) (lf 7969930296323065118788) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1116987273641852972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025179297) (lf 138001461116940) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 828750301761896460) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 5903651740395191353366) (lf 2483134469)) (node (lf 401417) (lf 85769020735512) (lf 401417) (lf 401417)) (node (lf 130306155323533) (lf 126451354222650) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164155175485482) (lf 1130511270018580522) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647199) (lf 85765799510027) (lf 747685503771656224) (lf 647199)) (node (lf 12282388643) (lf 774704905331245084) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 1035937872975020104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 909801896485748744) (lf 991351) (lf 991351))) (node (node (lf 48929945346057) (lf 119852807700491) (lf 104465954062378) (lf 48929945346057)) (node (lf 141300197695649) (lf 8043600165833586163756) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810525) (lf 1026943867457142880) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 882809989696618504) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293663) (lf 1035944471588290644) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453641) (lf 7822338321638029361206) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746396616225063072) (lf 1130493676490096662) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195205) (lf 828755799320117260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3506557) (lf 747680006213517334) (lf 581639)) (node (lf 26941055131661) (lf 112155286781976) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 918839884616663104) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 12752191605) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1116978477548142603) (lf 6494001601647080685604) (lf 5435957261)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830153938) (lf 9150566957436944203852) (lf 135254830153938) (lf 135254830153938)) (node (lf 140754200477912) (lf 5903651732698609958920) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85232590957989897410068490) (lf 981890280943468608) (lf 972881984928546864) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 8265042159511796252716) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 1117019159479058534) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7969903241739952013320) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821505680) (lf 119853881704459) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502109321) (lf 1008906379203444790) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307497435301) (lf 765696606900404250) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375437) (lf 7674755338759085572108) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 747685501624123412) (lf 286731)) (node (lf 11611185315) (lf 125353386180708) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 109958679560250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584145509) (lf 1130514567882424352) (lf 7584145509) (lf 7584145509))) (node (node (lf 1155211) (lf 9060171800) (lf 6272613645666841002010) (lf 1155211)) (node (lf 1062946280693858444) (lf 1117004865827602456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 1035933474928508992) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583965233) (lf 138003205521478) (lf 7583965233) (lf 7583965233))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 792724798580326438) (lf 1812127763)) (node (lf 1414163272303001626) (lf 9150503880653881835548) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101272277) (lf 8412724220483030745172) (lf 15101272277) (lf 15101272277)) (node (lf 25636552798) (lf 8781388844198808289288) (lf 25636552798) (lf 25636552798))) (node (node (lf 121506572230797) (lf 1026930675263766600) (lf 972891881070067792) (lf 121506572230797)) (node (lf 117111747322053) (lf 9150566939844758159404) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 1130525561388253192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 7231799293808627335180) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3457381) (lf 114361557975060) (lf 1335435)) (node (lf 1035927981061849222) (lf 9329049706) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301387) (lf 1008926169741606970) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121098313) (lf 138001058676774) (lf 8121098313) (lf 8121098313))) (node (node (lf 112711552966797) (lf 126450682494987) (lf 972878684917268506) (lf 112711552966797)) (node (lf 105564995944592) (lf 125351842578456) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 981894677043822664) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 855760904141242376) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 100064618692662) (lf 7969876236634862157862) (lf 84022336846697872777953286)) (node (lf 175926223011888) (lf 1008892085954936860) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765570287955624935450) (lf 1008926170412744794) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 855780695350837256) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 1035940073810214988) (lf 1071971067906097222) (lf 12819112095)) (node (lf 12027628456416746422278) (lf 100063074795574) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 123709890961617) (lf 1130517865075179532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 7969714092754625363980) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 6125039690877872898070) (lf 4630814725)) (node (lf 58827831877675) (lf 864785690750451736) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 136347495825466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742797) (lf 1130525563669954602) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 981870486713761803) (lf 855780696961450016) (lf 1302673)) (node (lf 1507506) (lf 7822239228152575868956) (lf 1507506) (lf 1507506)) (node (lf 119311307530437) (lf 1117002666804641864) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 1071931485487005704) (lf 974903) (lf 974903))) (node (node (lf 48930482233353) (lf 7114014731) (lf 909831589742592042) (lf 48930482233353)) (node (lf 1153027620231053472) (lf 954857684640153644) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241869853) (lf 1035951067114553440) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 972881982244192264) (lf 3244303) (lf 3244303))) (node (node (lf 53328528744465) (lf 116557293158484) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852101) (lf 8265096208204882935862) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504023779) (lf 138001058545686) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 855780695619272716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3408255) (lf 104465953898518) (lf 1122313)) (node (lf 26941055082509) (lf 7114014744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8412670166292385923136) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 114361558278224) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 94561892663307) (lf 855777398694952996) (lf 3288604689)) (node (lf 135802505322647) (lf 8486367050803601473564) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254830153878) (lf 1008918474234003532) (lf 135254830153878) (lf 135254830153878)) (node (lf 140754200232120) (lf 693629114103578632) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 8043492070650799079562) (lf 1035933476472012864) (lf 936845484885590064) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 9150485875051465343020) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832738461) (lf 137997836255240) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 675616911396077580) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453062800) (lf 1117012563415990362) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114362699776136) (lf 9150611981338590085174) (lf 114362699776136) (lf 114362699776136)) (node (lf 1062975421309026468) (lf 138001461231642) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178833) (lf 7969930265536739541004) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 87965628104724) (lf 548899)) (node (lf 15369347237) (lf 1117018059967332363) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1008918473160097850) (lf 1679437) (lf 1679437)) (node (lf 8121098343) (lf 1130534359092019232) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155085) (lf 109960223064088) (lf 7969714100451206758426) (lf 1155085)) (node (lf 3154468903) (lf 1117009263874179096) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1116998268758130752) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 1130522267282505802) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 882806693175001126) (lf 14161207443)) (node (lf 4094124077) (lf 8486457122796149047324) (lf 4094124077) (lf 4094124077)) (node (lf 16711950553) (lf 9150593983432754987092) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 855775197792616456) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084556) (lf 109958276907019) (lf 114361960628294) (lf 990879889489084556)) (node (lf 125907571875973) (lf 1026915280154820652) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517664) (lf 720652914045222924) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 6125012663782550487052) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3506539) (lf 114361960628244) (lf 1597603)) (node (lf 2617548809) (lf 136348502524016) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 1026943867054456890) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030211084331) (lf 1130514568285077542) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046286980976582794) (lf 136348502523928) (lf 972881983452151834) (lf 7527046286980976582794)) (node (lf 12886352016) (lf 1117019159478976536) (lf 12886352016) (lf 12886352016)) (node (lf 1794259) (lf 1008916274808094792) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 720650709317615624) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 100064887177270) (lf 1071947978161831974) (lf 10256632915856606773254)) (node (lf 1441187618913386528) (lf 9150611967044938924060) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066907) (lf 1026940569324912730) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 8781442887394336833544) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1117004866834595916) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 8265006136212335362102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709622460577) (lf 137999446966292) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375425) (lf 6272640659568023879692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 7231844335302459260950) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 94565516541976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 8265042170506912530496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 104465416757296) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 882809991307231264) (lf 1302663)) (node (lf 1396146124410372118) (lf 864776894657544220) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 118761551708356) (lf 8486457149184428113996) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023655) (lf 6493929528659879837704) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 136348502523962) (lf 7969903260431649685546) (lf 32437673631771)) (node (lf 5033730115) (lf 1116987273641410604) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 1117015860944175200) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 7674728314962298044424) (lf 3195157) (lf 3195157))) (node (node (lf 87046200935750735069642768) (lf 1117009263874179083) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 909828289194442764) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 104463671541782) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 981890277923356696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 7449960527) (lf 138001864179780) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 7969786163542802956324) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 7527172387765978988572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 9150611993433217990732) (lf 66526963769429) (lf 66526963769429)) (node (lf 761917) (lf 828750301493461000) (lf 761917) (lf 761917))) (node (node (lf 1286173) (lf 105560230330379) (lf 7969930285327948841008) (lf 1286173)) (node (lf 46734412128261) (lf 918828889500385324) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338127) (lf 1130493675550572552) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 747674506507747340) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 1116992771199942710) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927719) (lf 1130517866014703642) (lf 7449927719) (lf 7449927719)) (node (lf 3342673) (lf 101165136265236) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 792724797103849492) (lf 1204357)) (node (lf 1368103) (lf 126453166194790) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1117004865827602490) (lf 59928551710789) (lf 59928551710789)) (node (lf 991335) (lf 138001058660388) (lf 991335) (lf 991335))) (node (node (lf 42334217805837) (lf 116557292929048) (lf 6494019610548032061466) (lf 42334217805837)) (node (lf 4362477615) (lf 119854284357656) (lf 4362477615) (lf 4362477615)) (node (lf 8265082710607389065360) (lf 9150503904843137646664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 1130534362313244752) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 954863185621057590) (lf 972878685722574886) (lf 46731190542357)) (node (lf 4094009373) (lf 8265123215508996046876) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 1035944469642133588) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 7674593206973476683784) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1117002667811340360) (lf 999917877283504216) (lf 2214846491)) (node (lf 125908377182341) (lf 1035922479812231212) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212121) (lf 1130496974353940492) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359031) (lf 693631313126834188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 114354578571284) (lf 1409359877)) (node (lf 319497) (lf 85765799510040) (lf 319497) (lf 319497)) (node (lf 121510062301381) (lf 1117015860944044090) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535475786) (lf 1130534359494672422) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385041) (lf 774704907143184412) (lf 6493992592248802672672) (lf 385041)) (node (lf 3959840787) (lf 7379472334386467536924) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1026930673317609544) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 101164196724744) (lf 991349) (lf 991349))) (node (node (lf 13745439023113) (lf 105557411708939) (lf 8191327237512327004198) (lf 13745439023113)) (node (lf 106115691323553) (lf 1116978477548781596) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224371956933029675162) (lf 9150621008329054142554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 936849886690279432) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 981901276328181844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4899528773) (lf 8412616117599299239990) (lf 4899528773) (lf 4899528773)) (node (lf 8302034753247350751392) (lf 16845881364) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506497) (lf 747674508655378444) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3391869) (lf 6494001593950499291158) (lf 1105927)) (node (lf 94569476931722) (lf 1035927976698888216) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 9150485886046581620800) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 1130514568956166192) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 85770967580700) (lf 999903581619077152) (lf 1187857)) (node (lf 101717107957927) (lf 85769020981276) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577716441) (lf 8265123241897275113548) (lf 16577716441) (lf 16577716441)) (node (lf 1693419988264583256) (lf 675614715594063880) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738740763) (lf 900825483422728203) (lf 882809992380973104) (lf 50031738740763)) (node (lf 6644392003) (lf 8265006130714777223212) (lf 6644392003) (lf 6644392003)) (node (lf 14832853205) (lf 1117018059967381604) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 936823494653034504) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454623) (lf 1026940571136852058) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416009) (lf 981884781439172662) (lf 5436416009) (lf 5436416009)) (node (lf 6778560549) (lf 1130534358420930582) (lf 6778560549) (lf 6778560549)) (node (lf 3244363) (lf 972881982512627724) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960357789828) (lf 136348770959367) (lf 7453367393773962166294) (lf 109960357789828)) (node (lf 97318390243469) (lf 105560632983576) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 9150566950839874437184) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040902862) (lf 138002669486160) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879456905) (lf 1008900880973791243) (lf 972881984123240484) (lf 11879456905)) (node (lf 12953526455) (lf 8486403079600620503068) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865689) (lf 112157703094348) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056413) (lf 7674566185375712411656) (lf 2056413) (lf 2056413))) (node (node (lf 15944730714125) (lf 1116998268757737483) (lf 111063426596938) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 8412670155297269645356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 138001058430984) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 104463000043532) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 123154362925152) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 981890277923356730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526567) (lf 1130494776672829472) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 972859988789870612) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p34471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4764435530d80ae02c2985c85b0f214c260cf817b0192028c983c74b10b21cfa982c08f00a202c2981c66b18894c063788d3d188e057459d407b80d601ec97fc6ff25fb01440cc529388de4a4a97dc46708d63a2a394c7d901921ca43a952f98e424bde3a780c8a5eb212c3e952f380ca019c71a52f18bfa4bb2949c08f0de24a4a977c6fb0d6a1aa417c835106494bb61ac83b6a5d717f41d852e9a4e24b9e0198260a5b34b2c702528588d6397293bc63d06b214a42014e1b81224a12392c109021e4a846f4471d9cea1c9438e92da9bfb025423780dc8e3b4b1494a806d0dfe1bc417192ad24fa0cac11580d301b606740de81b5004200dc0f881f7032e105493b871d1c0a37ac6d18e1d1c82398c72f817b0a5209ac562471d80c6386c6fe871d04ca099c6cd4dfd80c637f47124e1b8dfe065c3788d9f1c3637a47008e4b1c9e09bc0bd8529158949de0dc80d3252a4b646e5472580da1c940fb927725b54b8e97180c8a5cb212c3b152e38ea2486409752e181921d3c3908763026d4b7e0d281a71bb94b76044808b1bd14b6e35a82cea5af21643af47258e4a01b435a92d704554aae03192aaa5ab0324941d2830e694ae6036927785c608aa392c6fd011e4b4c1448e750de200840198037254249dc06780db033a06f40d780b50162105420b81770e4a06e496a472580664a840f880210dfa4b4c144806d01160a6496d80630e4a37f46f58e631cbe043c23685290c7a100495c81648ee720ec3b94dfd8482099438e80791b111c7614c808b0de2119c31e8b8b04ae1e4438e874d019203bc6f085291c291c9670e8de31bfa389c712810f01de1c9293bc06d06560b8c93b80791c3e39541208d7ea5b71bf4969828925b20cac17182ed1b9d4b6601992a1006e1bc406d81bd037210546e68dc71b86375c6ee82650c7a14a45c552d5a5aa372a96bc2e3059949de37d80cf01ee49da96ace011c8237a47278e4b01de0a54044810f0e4b11b42948724a5a707fc13052d18be60eda967c33905c60c92966c32d05aa0c92965c18d25654b2611d8e64a58f216c3b752c58dfa0a2c961c28f2583024c0fc8260a57f21643e752bd81921dbc3f0c85b0e991c960b2876f0ee61c74392874d0fc2032400583fca57706bc19f8326a5731dcc41d87e0a56f1e040eb52a7821e018c95352b5864e0374196845903aa03249418780a5671bc4958c09102e14abe35a86a900d601b417c927ea55b06bc19d8326a557043c954c0c9254f1d3c952c7210ec604c2951c23b1c7d4a860da9270a53f1d9441d878ca53b0754090929b8f064a6642d87569ceb4a5c94c8e7505fe0caa94cc327252f1acc35481bd037213c294ac09304b94a4e2198410a4270254909529180a201e2947c86f251b2184419528b81f20aca942c6f125094a261f3807ea50f0244942c11302e94a0e42c874aa50311a4749527f81ae0caa93ec0cf065549ee036927983ee08aa03fc06900fd210e18086e88e5b1cb4421527786a20c9a8f3c05523cd49ce37f86b324e549d607e8078a4e70e4c26952718de249be04881748f4f0e3c2b584d28e631cc43d3526d8a261baa101c20104061af2935c51f0dcd1cbe26487ff0dbe1cbc42a52698aaa072c2cb52678f6e0cc2932c15d03091cce426873310d6498e363870ea47748ec3d4524985820b3a2ccc6f90b32492442f52438582490a930c6d50e2a0c0c375525f904e1cbc92ec7bf0661496e39987b6a4b31edc92bc73310d6494a92ac4af0a261352929c6cf0e1d4946257924f8ada1352926c7b70f3f21b43cf524b8ff649264308822a48f1afc36f52458ac21c1a921c301059d1ff642987fc901320244368774a483046435e476b8e5e1daa91fc81110521ec291ec86d101148ee436884ca473040c157523783c6171a395c72b0f460b6a91ac033006a1762226c56b0cbe0e6422652338e261b9a918c86b10da20fa917c595094f21444298824893b127406884a6a45b17a438284d2a4571b3c16c5229803e00d41d1522780d203fc03c52258c3e311a911d2231ed20f147b0522387b60f247af5221819e03442c2521f81a2036c0f3521d80d203f403d400180120014000845d07860ebc098921b8faa486641d8764a42f06c42c2521581aa036401c41fb83f607f435e521388ea1052908c6d30dcd483e034810507d201ea906c0fd035a0792905c47901b948262b384528ddf1c5437752078da21bb2902c45b091d480e07e81ad03cd480607e91ff80d201e28fec0fd00d20f9c03d481590b220528fdc56708ad07be06680d703d507a60f780cf03d147e63318706a3ef01a407f807ca3eb040c8f9c343056d47c624585bb8f9e13be42c87ee89d313bc35684e88b6716ec2d98706a3df16a42d08706a3db36242948d8ea3cb02541b091e4a3d706c42d591e988e216128f3c06902020f9403d51e5885a11bc20651e38df20cbc42f88610f71478610d82130071477e36585050dbd47762b78706a3b715341fc864f0a561be440491d990da21728ebc64f07f2190a8eac27123a71be43cc884510c9474633191cf8ace1c1a8e6c6bb059d472e2a4852ca393125424d80dca38f1c348e2c84d238721b443551c18d7e1b2c36f51bfa37e0c5418e8ae0a37f2bcc18c8c02a37b12cc25a8038a3770aec8dcc315061946de153865704e146d6241848719e1) (ReplayFast.packedGroup 6 0x3794044832d01d2033c14f8e2b1c260abc6ce8263274700f49cf53a1a732033c11d93a1056e37aa9d0c19d0476050c0748061011236d43b2883b0ea21e349c7823727394e7e0bd80a0a73b067406d8e1d03ea0a5c0648227250a17cc3428e6485730ae471381bd1c414e6e0e086ff032a4e660db8e1b26a54b461488e588467036c06b80d30de239f420a8e79006e0d4c9688232a4f3035c93c539787820ec29cac5f304594e4e2c78490a7230cb415b528188da4a029c7c0cf056d4e362348dd4a7174b943b847e1803203243f0871a8f2720743c94e1d9c3a4b04720427983f209e29c4c4151cbd1f2642587c88fb31ed43ec538781f238c49c1c339056d4dee047827b04b94ca622c932926f31a0471f5307a60e03229b3c74d019113be064849109de1d2a9adc09325a54c366fc8336a58b03e415752b982ee05ec7098da484f3024c13c825e94ab07dc95c4a4794aa291a941c06101c24a0a6dec13f1b794a0e050807724731ce43a14db5821e04ba36fc1b5064d0956045825485cb0b946ed8db50dbe386c04886b50d521bf40d592cb258a0bdc17e92d323ea0a2a6dac6df05ca1ad41678db52472091c11f92bb05c638aa91cc247247239626dbc31b05460cda552c315066129f618a832e8dbf0b946da86de94df21bc3d5c8610f55214603080e90342075409792e50f0905c604886f102e21bfc0cd80971c364d6c6d981491b891b7e6ed8db714de29f418a86df048e0cba36fc6f1153a29bc6ed8e1b0dfe1bec3dc87bb0f82218442987c30f56214443b830f0d321a7c387857126f215d455d8aa50dbe13cc2e04db79c364a0c70d8dc5027e36da941c149028636ca93fc103056d498e3fb87b50e911d1e3c9881d0e8d0ae607c82b89c27023c07c827f2619377e95d8dea9bb737b46ef8de31bb6384c6b9806900a601e406783271bdd384e1728def05c608fc6f24df9a6ee1eea15cc27f0571377e35a820b05a1376e1728db58d6a0bfc1674bdf8df2213c430885e97730324941807694c3007c028819b02e5295652a8dc5029e35c252ac147028a35d2523cddb1c26050c6c6492f8d02377a397c6bf095613fc2a5872e894f129c2cb42e585ca4b6a3d4c33906490b963d486b505a20b949ba8dbf1b6a29ba172c6b505a21ea41928a6f26c20b923d4d37b0f52291c96d936117720cec6f0927d0de22f7c49786a90d6636e41958dc3037a37e42ba8be709d61454530808126cd291e9ba87a9270236fc6da8a608f534dec9c087a9064a4dd46df8db514f91ea696d93810de21bec182927f26ea37bc6df80911b6a2aec3d4834f1cb206ac0ba801f2402091c6c147a9a6ea36fc6da812905761aa43598343148e0c3c3d487b310da1f0c42688772382498c279857109d5291e37f831706322954523827f033549fe9c086cf067649fc19c936127054e163908e2aa7070aec37f82e5032a37ac52383191b2a0c3c02b932b0f5a35cc429823b0f460b629c0c6b505a14df6437880b90c2202a6dad37d027e014c6c142e59bde36d419d8de1027a05246e18d7300a60b929bfc2a9065d4dee18a937b05760c3c3d987c310ee0cb41928e6926ea04a4183925326f20c5415d830f0f5221b43db9375066204f46df53798ae21bc435486b3153a15d49bc8aa4a6f70cb41928e691bde02449ba81290de22984183937b1d0606dc0ba801f1b7e4df609e813f1c1248046c1537b8de22f7c35486b30ae215d45f393798a2e13aa933d35d0f5221b4933537790a621429bacdef1c363742962d2bb25894dce6e793719c3637b23fdc8610ff54dbe1308e44a6db143c26a536b867237b292dc32f24b61ea29b4c1e3069d4d9e0a18d72a6cb4c7c73e5363812209729b0c1b50655386e0d98e1aa6bf00fc6df535d85760c3a9adc143027e36dc9658d92a6b311cc34047578eae216c39b533b9bd218f46fa5297853a4a5c38e933b047a38ba94bd33b252e38bc11a823b1c3e35fc0299344a3db47b46b95357890a0fe474a5297a52e0cac1769355a6a24d4e35986a909e14d4623c8680a69f11cc06e534d85220a4c714472580c6393c39281a9026d4d2e99f832aa69311a471a534784823862982c0f5260936569a393491b2605e46ca5349830205ec6da53479b6e37840bf8d98a68b01a403c934381a21a029a0c4590d014cee99c933b267f036c34042e580d20b9493e8078a6774cec1955319a632370c0cf8dc4a67b0674700819f034237a470d8dcaa6730a7499c478f90b21e3a99dc2ff064d4ce611e8720a66f1bc4208931f082e4cd601e80a2a66707d42fe8226a663043c9705327846a08ec6bb473990961ce2390c7211b7306e4172832a8e431c749748db91b921c840d092ad1bfd4ba604280890116379471481b525d136e606f80eb1af201a499347218e3a372499080631cea4ca414a80c90e9e1c843b18db91bfe0cec192932f85aa4b826dcd32f027a36e2997d321265b018c098532b81ea01e2994c46b1c694b8603192e0a64f03ac0728d7925223672990c109021e4c82992c86d0f514c8e08285b703d94c869508de4a63f1bc404a84111b5610cc746531d8bea358a98dc0ef01d635d298cc1a1034a378298bc6b50d5206bc95682f906554c5671b85fd1d151d0642d8740a62737942fe8df2a3b31a9c37c91d9108d4c46435870ea61f1afc931886b8df2)) (q (ReplayFast.packedGroup 6 0x387e03081430261387606782b29b8701c49ad9399158f0b943afd33b1bf5100e31e84028e131d3c42587d306a600dc03083c1272a0ec2277c2d504550d7e99f846b06bb39d4742430b82861d7a15cc58f09dd0a7e9678e7284d34b3c6e742338e721fca0b3c0712732067406d806102ce37ac72c81af037206f438e8e051b9a398c3428143021e17cc72e83cd08d204c490d83b482cf036c3408ac7273201c49ad92dd033a018438e8db30f5238246f78d6d1d0a391474181ad053e3744064810f0e9a08cc42d863d0a521dbc3c887dd02ce0594200840306160c242ad8709002e0d7c1ae826904ad0a7e15c846d08d606c4748426984d24762119c19d053e03243a7884b0fa64cbc1194ac780e2036c340871d158e4d6c6d9939900e24d6c96e819d00c237bc74286711b852b1e37d81c100e2036c340871d069e4d6c56382a31806324c1278e449c33050c4284ac780e24d6c06d86810e3a36cc0e093990dfe1bf470c8def012e05ec0cb828b158d386606d8e851c321184233846b26c938669cc8def00e24d6c96e819d00c2370e06482410e9e38846e1884b24f237443b182d51c17050c6da4de3a5f63a4c2318e9a909321247414dc98e9603226e3d2931cf9370e7108e6905ce49e26d9d2d11c8901c606d868100e10a7e2348e7880e30a7c0dc80711b533a1414d8e3080e30a7c0dc8e85053e06e470c80711d0505f60fc82371c4d01c614f81b902fa01c4718823b1ad708dc70e407182fa4e64038892f9bca08ec6f5417d88da24bc9cc819d01b6034c03086f102fa0b946f28d6b25ba4cec06484150e9e4c4c6f9835306c2212c6f887d3272d35ae9cc8279046e378a0bec29f035a06e4704846d125e06740308089019201c43a588590e7e0a7c0dc808901a6391412e937b04c64e8c6d3407188da24bc0ce8061011203243a7884b0fa61d3442d87dd0f221dbc3a588590e7e0a7c0d681b901b6034c378817d0822105420b83531ad60d8423d92931b6636a40388dab02f64cda6d4c0891c663674021817b014501c604480610bfa0ec403883c1261236a26d9c0611bfe383470585fd272d35ae06980db0de20a7c0dc81ad08da0674030808901921d3442d876f0f221f740be841506a61d3c42587d31ad637fc7088e0d078e4baa6b5c29f035a034c37880db037211b40ce8061011203243a6885b0ede1e443ee817d0822105c3a588590fde39fc73c858f078e122a0bec08908da06743788e091c624dbc6b68e7d0a5218f461882570802100c184830b0e1205f2497c29f035a06e43c6c0e91c110a7e14f80d31b921e346e5826103f208dc6e3478d853e036c497829f1b920a5c70c8ddd271a1e349cc8dc3011235ac0ce80610de236cc6eb85290c7a30c438483090616374498b8dc501d203243a6885b0ede1e443ee82570802100c0bec65d002a0d741af91d902fa05926d9c78d2732370c04480db01a6018437884151baa0d4c1b085fd1ba6010c1e083b10fa2216c38d8019021a36ca70cc29f037a21260dd8dd08f1b034c0f881f504c2372a15cc46b1c190a7e15c829f1092382411d8e691cb20d0c3c6484982520a7c15c9317019e08ec70393831c091ea60d881bd1c111e3606782b71cb11d1643088490d4d1c8635486b30ae213c215cc29f1bfe04a498b8e30853f0a7c15c87450e421e3416a87a91c5d1e36390829f05721d140de8e3d26924c8497493991bca050c074819d01b601846da88510eca05ec41d8d9d0ea24dec0648e2905324de2390c2b9053e1d140e0812901b638ac97786810e411d160de80e92732067406d80d300c21bc43c687451c321e143c3884b10761c7c3b187511c3e08ec11182211bd6398c044810f0192006423283532711387e0a1819d00c200140984e198e8a1e340a180e9033a076c70c876510761d440de80e927320674030823b044637ac73180890b1e0324730928526b2399270cc19d02861d149cc8061047637ac08781308e8b1e3416a81bd0f5239cc3a282371c3d1d169cc8ded0112050c074819d01b6034c03082792572390c0ea92a7052e1e1c064883b08be11942348745266e39b23c6d39904761e346f58ded06724e823c6c19d0476050c07480610112043c6da88510eca05dc0bd883b27421d443c68237273a0ce46d28e131c3d0ae614f82b91c611d7e08780892652058a15cd399028603a40ce80611bde043c3af8177254a075214fc32d053e0b541928e1905721d7e99a875f007a01046d38e211c264e6e11d8e588ebf4e646f7810f028603a40ce806100ee1cd442c875f02614dbe06981f103ea4dba99ac3b9273639fc99a8e77078239e29cdc3c71cf14cd69cc8def021e02240a180e9033a036c067806102621d7c42c873f0f024e1c0eb8587093e105c22193351b4d4e1e0bc8dbe85734e6416a83251bde043c0a180e9033a01840bb82b903ae4a96952878485731bfc0e09399032e0b541928def021e050c0ce80db019e01842c381310ebe216439a82b9077239e41e083c71cee39fc221849e85731bfc0e09399032e0b541928129037e15c40a180e900c201dc020823b05723962994d2a50ee13866196829f05aa0c94718429f865a050c0749399033a033c030939b274237940448db50ebe1d9442c883b0e7e1d4499480c9053e386402082411c5638bc157938704c64e7c6ce429fa732) (q (ReplayFast.packedGroup 6 0x10474541bf8206171a020c74d10b61c6c3a588590e7e02240308e231b5601040df415b81120184064874d10b61c6c3a588590e7e366c02082371c6e36741ac815a9b371d3442d871b0e96216439f808900c238946cd8359007a056e0ad80a0a5e3018497843f78bfa0eda14fc3f7053d4ba6346867518954b4e3378c4a9c6718340bec5fd1889059e0be81671d0638cc14fce3d053e1c72719c16707ef0fdc384c07125a60c9a1fbc23b1cc506fe74d80a107ee056e0ad801882cf05f403881bf1c66059c07480e101da1c2497d871c82cf059c0be81bf1c660d7414c80952502069c04480610de203243a5874f10b2212c39f87ef0fa64c4c38e8e591cf24ba473f931f0e114c4e0be92810112069c0b381bf1c660d7414c806101921d3c42587d30e9621643f780711be24c4c73f92cf1ce14c7e133846f1c4e3a6a964c0d1056d38ce0df80711c6603a407580e101da1c2496492fb9be24aec7084e3382ce05f41ae8299037e4a040d3808900c203243a5874f10b2212c3f792fb1c664762975d3851c5d38ce3c587d3012a01c4378857525d24bac8f2846f08221054015835301ba38cc24c86750cde354a97dc17d250202240d3816706ba0a6403080c90e9e212c3c587d30e9621643f781bf00e237c497d931380e24ba4980ce79064e0ce473552fba5d63a3297cc0711ca338c47288326a5df0b541954df1812a1bc46f852eb853201c40308e391cfe07d42fe832b05aa089a6f8c46f020e37c420a52e980c20f1c04a86f10aea0ebc2458353082e104a0b3c0710d521acc0b3935b1c8a391e19582ed09e11c969cd8e3082cf1c940be835d037e01c40b38e471b520a5414d83271c56394619c8e2e9c8f1bc404a8261006e104c20b841508de07e412e82630d521ac43069281034e022403080c90e96216439f87ef1d36391c05785751ca24c042478e390bfa3a32728c66b0cde4c0c0ae8b388e4b06fc0be9281034e02240308e511c52391414d816725f21d8c038832b05aa1c946e58db91c854b2672d92931cc138fe9648e3e82cf025403880df01d60384076816704c200a406e846f1cc24dec6d74e9b807a0292723cd9d046e366a3c6c0e901d6391c70741bf82fa14a474d878d1c960a6494081a7011201840df80c901d203ac7078e5f257639f2953c3431cd906fe0be8529034e01c4030874f10961d8c73e832b064e0b5474c8e37037e1c723c6c5290f1906fe17692bb037e382c7074e99847639b419c8e5e82fb371c9ac817c9ba7398c11d8e3c82fb05f4340476588b601841ac87649b8701843b2c3c7076105f66e18e9d01aa3a44741817d1c9e1d946e992de8ecb01c419583c71b863a641ac845b00c21d9495352d3867239ca3b2c2d51d32116c076808900c21f4c3ea884b10761d3c3b280c905220a5c7318e3d25760bb470a8e0b037d4a9e1d892a58be619f272dc0eb01c2368a719c0610fa60ec41e08e330476396a942ce41047638a293bce39047639828ecce3504763972742ce5f047638da6e1c6810a521aa435984771b8613c2723d2bb1cbd37c601580dc9ba736e4739417da5a609840be8e3c9b8f11dc3404dc39cfa36e47364c318126098401b86f108ee10523d4c0f701b91e3604992d304c238dc0fc82371c491dbe3408e9280e3476403847099d0639fc6d385291b8d059e7278d9f1c9a14a49498e4a80e3059c07580e900e2381438492cf1c0d1c263c6816686bf3a4c7068de308c205ec98f430ba59e390a134d35b1c8506763a980c882cf06740b381af1cf106fe6ee85291bad059e0b381bd033a39e20b3c26902ce01c49cc81bf259e06747354269833a06e473c419da73201c49ad92dd033a018499f835f04d237ec6f48dc305320322134d33f00e24d6c378876f04d20c2c6188709037a391474292e90c7a39f2384c6f10ede09a41858c3124ee4cfc9cc81bf1cea19ac619430b8ede09a493b819d00c2374c38481bd0f520c2c6e847098ede49dc1af933f273201c49ad92dd033a01840df8e750e12032414c8e47021e372a384cdd30ede1c226e9c76f24ee0d7c99f815b250a06f472392a48edf49dc6f84269a54e49dc1af933f273201c49ad92dd033a01846e9826901924bac9a94269a4ee059c9cc807126b64b740ce874d10b61dbc0b2810f04d237426e9d2a724ee0d7c99f939900e24d6c96e819d00c205846e980c91c8e4bae0de92cd9c8a0a647424e4780e24d6c9cc819d01b6034c03086f1037e39d414c8e011b96393c2948e1f1c961d9420a883b06a60d843ea83af0782391a6e9c19d0e9e212c3b187090ae206f43d48e1f10911c263a7884b0ec61d2c42c878124ee059c0389399033a01840df92cf1c0e1c240a181d5259a36d2384d27706be01c406d80d701a61bc46ee85291bae105438483611ba549de1af933f273201c49ad92dd033a018409481b910923914742829901921d3442d87dd25d249dc73e52e9a73201c49ad92dd06be0674030933f1d0a391414c80c901b6035c06986f12573105438483611ced4a9e35486b3254e06b40d884f0a54f4a140de928503724d4a952d2850372059c03892cf06be4e649ad92dd033a0184064874f10961d8c7038e1f1b9d4a169c38e08a3b306b46f8c1b126a5370e1af933f00e24e6406d80d701a61bc46e184150e120d846f84e27882e1042098c13f0261) (ReplayFast.packedGroup 6 0x59c03880410b0a055437f817d04ba168c083832706724abc06e808f1c1a3a3c6d58197029e05ec44247538d020d722fdc0410bf61a043a9871d037d1d4e020807102b217ec340835d08c24d6c04481bf06564aec16a82ed15be39246ea8299266117ee23d815902ce01c402081bf23b2097637885850dfe1ad435486fb25760c9c19585c70672138417c41bf9cf205660b386f100e201042c2808900c205640df825d0d020d7438e846b1cb217ec20582950796067c0a785bb81921d2c3a7885910961cd43e9807700120eba12ec1bf02b201040b3808900c21bc42dd835d08d6097418587d310961d3c064819f02be4ca43a991eb047637fa3a9c6a90d62183471c85fd1b35102e378840a8bf739fc2d18e808b770104340440b9cfe47ac70441bf82b21bc40b38071008216142c3808900c211741e381bf26b61a041ae871d1c8a396414c868d09221fcc3fb884b0f6a1f4c3a983b50192057c97441bf878e11740ac86f102ce01c402085850b0e0224030868106ba0c2c0df815f0192306c20541bf8d521ac43068c190bf50566378816700e201042c2808900c21aa43598159262606fc0be868106ba378c3c8829915be03243e78e7d0b763a523e7c63d0f9d2b7e0aa819f263238244a8c2ed06551f3e1ac806d00e2018437f86fb0e9a1d3c42d884b0fba1f4c1ff83af076e105c1dc83c10be608b4010802f006e3a7c08385c71d12143c1d14791a6b61bc42c286a90d66393472285bb8b460cac17684ec837f056403886f102ce01042c2931326b6022422e868106ba06fc73e8e4b25760cac14c8e0f05aa0bb40cf93311bad06fe030804102ce1bc403885850b0e05641e3868106ba117423d80890dfe1bec1ac83af0f9e1f4c42c884b0fde1d3c248848b07f219cc064815f12a2303474f8515037d0c262f985ba82b301040b3808900e20184340835d08d60c243c8825d0fa6212c3a780c9033e05640be8e0f25f638220bec6f123d64aec73f415980821a041ae846b011201c4184879100c2059c12e87d310961d3c064815902be067c3e788590e7e055437f86f107ea05f49908097007a028c1fc8e3315be47ac0cb425d88d61bc4038858500c209741a983591ada4c5471d83b49adb1bc4625c09508291e4614c829b1b520c9c7148e390672024c0838527a55e037212ec46b0de201c42c28061075e0edc1e585fd04b90c26020868106ba11ac378816700e216142c3808900c20f1c184840b0a4e17f43c88e3105324aec064819f1bfd149e030804102ce1bc403885850b0e1a041ae83c70612102c23586a90d62183404485270bf51e4637893150bfa025420a8e29006e09822fdc46b260616ee1da85bb0921102e23586f10e961d3c42c884b0fde1f4c24583af076a105c1a9840b26290c261e380410d020d7423586a90d621834378816700e216142c3808900c20d641d787cf0fa6216442587ef0e9e1244184852782be032414d92f8861319bc6cd404182ce11e40208e790612397438e841b847638d2184c071260201060b3847908e2010473f83091cc21c7411d8e38861301c40b38471008239fc19383391ce101060b3847906ba11d422c8571011201841e3804105321e446cc871d1cfa35b472c85270c7a1a34625815f061203243a5874f10b2212c3f787d3091a1d9420d85fb262136660b384790f220d74020829908ea116404480610d621aa43068e850c7a306c064815f1c45306e3a7884b0fa60f1c0308d988f23059c23a8c1b0f2239f49678e6c8f2336740b3847906ba010414c80d1011218f43c88e23a5a631123c8c5f30eca1f44159885b04c61e4412c4d9d9836059c23a807102ba05846ce8e7d06560c9c95d82d505da0cb47078e191bad367622c808902ce11e41ae8041053201840af80c90e9e212c3e983c71b330d641d74c1b82ce010423a80711836366473e8327067239b26ccc16708f21aa4358860d06ba01c431e8c450bfa394260dc16708f20d74020829908ea1164044807100c2057c064874f10961f4c3c592f903ea17f43b2822725de39f2020c16708f2010460d935b0e3a391260dc16708f201041ae847508b21ac4354860d250a056c0af8d9b183317f49748e2a82b7056c185c295053638aa020c04126b60c2c722404182ce11e41ae847508e2116404480610d621aa43068d9d1c463064020937b1c8a38a495d829b25e24cf439440419b4e010495d819f1b31306637f86fd012e10742298c1b0cea30626cec459011201c40af815d266a07c4020937b1c8a0c9c19c8e428083059c23c835d08ea11646cf80411b394cd60b3847906ba11d422c8e4b1c6e010614d804083e300f41ac841d01461d0c42587d303e13a7e03680dc9c2f1bc46d791eb1b3105f637886b10d521a043068e9f23d6383c70b8dff0c7a05f274fce951d3e18f471953298de238148f58e60a6431bc499091eb1c024dec6cc53219b5e4dec7264e338d621aa47198e388edf11843b7531f87a6122a989c0950de210541b0802b08221bf46f880dd01f247ea71dc3cb078e3a5c2d18e949c4b03441594e23a62a366e9818c46906720cc43083f790de1c2a0f8c061078e0eba0adce850112056c0f88e2a84bb38ec2d18e3883e3024c13081f9268d056e1ac806101921d3c42587d307ed0106049808900c2032413c937b04ba098413181f102b6)))) (q (q (ReplayFast.packedGroup 6 0x18341ae8e5902fb1a340df41678d02056e0ab80410de2056c9ad81670e3a39640be89e506ba391423a868d1cfa18f46a0417d8082055c0ad935b02ce1c7472c92cd078e022403086f101921d3c42587d306ba1a346a086750769059e0ad807108f2059c4f2895125bd059e23c815b00e21aa43598e4708ee055c044806102fa056c9ad8e4482b7055c02086f10d621aa40b3860d02b6069c1ae81bf0d1a38ac73181f10bfa11d469d863d1d0906fe3788d410cea34f20adc15702ce0974044807100c203240ad874f10961e2c0df832b1cea0b5499992ea84bb36a41858e7482b7055c06a8167250a098401b808900c203243a588590fde07c412e815b254509761e386f10826105c246868d1c7d059e0ab847902ce069c6e9416782ae0974124816704d34d3414b8e2a82cf01c40df832708ee059c74c8e3682cf022403080c90e9e212c3e9816684bb03540ab8089250a09840fc825d04d20a4c9a3426982ae07c212ec47700c203243a7884b0fa607c433e85f304761d9471b41f19ad638aa0dfc1570e4905f696887090191055e038815708b205f40df868125020d7c74841bf82fa11642318469037e37c43408de2837f1bc474e8e95262616120bec4590de2117422d85fb0b0a4c4c745415784ba01c40ab81bf15be4aec0be89e4837f055c12e935b00da0104044815500e2018437f86f1037e09a495d832706560cb416a82ed03e21a0473a8721053203243a7884b0ec60a7c0838df101ba023c4f481970c7a2344707817b1b591c860388e4d1c02372c0838143021e0374428808f02f6367a0f8c08900c239240f8829901921d3c425876315f10a7e0308e111c163762134c1bf1cf107c674984731d1906fe0ab825d011201c40df832b05aa0bb40f886811cea1f3c0878721053e1e4414c92e083e306fc12e807106560bb40ab935b0082022403081f11cea1c8414f847108ea393474a829904d11f3e0df825d00e20cac176815726b6010404480611bb2372c6f882991bae09a60648d9918321d320f8c6a90d661f3a0dfc15704ba4d6c020808900e201840df868103e106fe0ab825d26b60104044807100c206fc0f8d2cd01921d3442d87dd1c8a39fc1ae8df11b3239f20dfc4731cfd055e12e806d0082022403886f1037e09a456f92bb020603740478095129239e46d38e7d02ae07c2134c26904ba01c419582ed05aa4b3c95d81bf26b61f7c3a942699cf206fc12e935b00da010404480610de209a496680c90e9a216c3ee8e4506ba366473e8095257109a634081bf84ba06fc96782691cd52be66ea8e0b1c191f7e04480611c860a64064874f10961d8c6e78db50286381a134c1bf04ba01c419582ed05aa4aec56f808900c20f1c3ef8e750e420a7c23a8269053203243a7884b0fa61d8c57c4d9986b2100a57cc3af002a0d6409b8dd684d3097496782688fbf1acc0df825d00e20cac17686a90f9f11e427841bf9cf21f3c12e8041011201841e38d99034a27941ae8dd108ea39f41ac81bf0fbe212c3e98af89b3309749ad87cf259a01040448061019236643a6885b0fba3a0c1ae84751cfa0d640df4d99878e0974044806101921d3c42587d30e422be6734806d05ce08c42f983b48f9f11e44f287cf1cf127960d38e828f9f39a423b847901a21f3c8f98e088f9f11ec12e935b0082022403086ff0df607042e1870901921f3c2c78e828f9f1bc46178d2f04a23912384d2a50e9e212c3e987651cf9097603887cf0e12116412e86811cea11ac7468df11bc5097622c847b08ba09742fd47098f9e01c41938339255e01043788af90e12279471c81071be21a0406e8e371cea024c4f4863d1c5127963e78071064e0ce4735870915f21f3c038832706724abc02086f10d621aa43408e750c1a17f473889e5020e0372384caf90f9e01c495d80410dfe1bc437d847b04ba170c3848dff1c7a163c69786811a6219ac73a4709a576366c384875295f31f3c0388327067239ac3e78071064e0ce471786a915f21ac430687cf1cea01043788d988e13369423d8071064e0cb495d86ff0df6170c6ce87089b4b01c419383392576381a6cec08900c20a6c064874b10b21fbc3c080410de2163c69781db0cd601d49c94af980e21f3c193833908e639c43e792bb08f2366c038832706722be47354d9b834e067c70a4af98f9e01c419383391c5e1f3c23b8071064e0ce40448af9052e4a9473683590eca01c41938339008202243e8885b0fba0ff420e8e4326f6369257cc07106560b5403080c90e9e212c3e9878b254a370c00b822688230d7471886f10d621aa46cd435f8de2116403885850082055437f8de31d1a0254208929323ca47ac2d18497032e3a1c1af8e8f07ae2be26cdc60d1b3317f469d866b1a79306e3e88c1990b61f723b7c45908ba1dba523c09301b9224604a84108f9f08fc71845fb88be3a42205c10303cd06fe20183fd1c8a10749bd8da682cf4a943b241599b4e4dec722404180e2059c02080df01d203ac07080ed08164ca470b92bb064e023c708833908e2149a020c1670f9e01040df93510e3901063e785fb02b21bc40b38071008216140aa806f0dfe05f40df832b05da3a342d18107148e3a7c0478891032e057444247cf8bf60564378816700e201042c281bf0f9e49dc2d186a90d6613b46dc8e6a8f9f06fc2fd81590de2) (ReplayFast.packedGroup 6 0x18346c18e7d1c6239e41ae806901fe055a03dd3551c8a01ec09886a90d6218340ea80ff00d639f47188e7906ba055e20885fd0c7a31140ae8b3925fe01e2098c75f1bb501ee3408131020601ac02086b50d521acc23c81571ae6139c03d834305ea059e126813a82af11e4098810300821aa4359816702ae363c273807b068639ca0b3c10300821aa43598d8909ce4a9c03dc1ed241a145403d4157a5e61164098806b02ae4b74294816710b61d343e88817019207842bd858724064bfc93a424d803e49d20f0c52925e611649ac80411b16361c1ac81e10af5059e294845926b201ac3ee81d51cfe39e41ac83fd083a059c6d341d58082360a098c68126b2055c0ea813083c312241d741d59cfe03c4704417d808235d40788d8a81070154041416780a24caa0abce45052e38c2098d2f308f211649ac92dd01921d3c425878b0262055c16a80d100d601046c18079003e04ea0abd2f31c6207d4952822682631d4441d881b08b2392c6f48e4d1c9e3804061c52900e3163c2bd404182620104038832b05c64b6a020c13100e21bc4020809504ba386c0ba8035082a11d4193832b262e0cb416a80c2808301c4378825d012205d4019826104ba059c098804105ca055c94b870882e320ec3ad4157826201c470d832706564c5c19682d526a2030e378809100e205d408492b302ee386c06181571c3206a470a41579b8a068c6ee40c38262030c0ab81d502e2371c38e41718262030c0ab81d500e20cac17682d5064e0cb49ad80950de24aec39092b302ea0c241af8177021211dc14f82991ce9055e098807101d203b413492fb0bf5030e098804105ca01c4378852726b60c9c195832d05aa0bb4061830b0f1a09a404892b302ea17ec0bb810925764d6414f863d1ce9030e098852700e20cac17682e3064e4d6c37d815709de0244959817702e21c741a892cb03c205f43a59297018601041728dbb1c82368c72e8e61007e04fc12683c725051d2e6e682911b9505c637884ef012201c40ba8109256605dc098832b05aa0c9c196804105ca1bfc37d92bb06be05c414f819b053209441268e7514d229349ac8479015e170c5338a7126ae29aa277d35509dd055e098852700e20cac171832700da018437886fb0e420244959817502120c241a881e101ba11643a580c9011602340ab474b826201c419582e305aa01843a7884b0ec61d2c6de812e8e9704c4038832b05c601049b943098de202440388175021200cc959817702620cac17682d5064e0cb49ad806d00c24aec1af8171053e034422c808b256a03241848dc48e4304c4293807106560b8c0208dec8a4f04c435a86a903aa09a470d85fb0dbe4d8419c82f884d303ac07481310082377c6f041d5826201c437886b50d520754193832b065a0b5429380911c364acc0ba931705f205dc019810906720984134829e8a4f04c4038832700823794149936b1bd507560ea813100820b9429386771ce9149e9a081d584ba1bc4048807102ea042401992b302ee386c0988061064e0cac98b8261065a0b540b8829f011603243a5874f10b2212c3c0876303aa04bc6e2425d8a4e059e098804100e21ad4354832706560ce49b882f88263010403880610de209746f78e5926ea024470d81750bf600cc01a81090e4239f420a84131cf2116423b846f08ea105c0b38261259a0d74741808b035204c4064472180824dd46f786f1012201c40ba8dbf027e0424013803304ba17ec172808d0e4238c49ad8e451b6618f41ae87250ea606a49a88e828ea7018418480c88e4b118c73c430980c21d3c425876306111c8612e939a826301843a5874f10b2212c3f787630e4204c46ec4721878e1a3424647099cbe390431e8e648bf701c407480eb25b2396a293c041125d097602082e500e20184378825d1bde4dd41ae809102ea4d7c01a8dbf027e059c04582990c7a39f420a8e7908b211bc23a830b1cfe3a0c1e381a917710d7e37f86f106bd13be0208ac6853f372c70c8e0084bb010403886ff0de24d641858def1cfe02449598175004e0a7c02093751b7e04fc9af806108b211dc73e8e7906b2097220dce1b09e10d7e04892b302ea009c14fc29f01b90c2e020807101d203840768e111b5e4b2c6fb413182623702184c4ef025d0a7e07c8103033509761e38077075e06fe95f873482cf010403886f11bde3914039c09100e5055e02080710de237d47258073a5ce05d2020c07102ae037c07480eb01da01040398e5b1c0a3984047816702fb11cc956852680e701040ab80e91b4901060ab80eb1cb201040ab81bf02fa0d7407680711cfe37c473e863d0de201cc54e41f19c620d7437886b10d52183473c85fd1a7506fe0ab80eb1cb2055c070815882fb4d640ab80ed1cfd055e123815682b7105c250415782ae05f40b3815b02ae398433384730ea505f60ab8e5882b71dbc0ad41678e3a059a0adc15b00e206fc195817d05c639aa0dfc15b1cf105f620d81571cb9059e11f8e2a82b7055c02086f10d621aa40b3815b0e3a39d4306817d037e38ac2fe866b1a75056e0ab816702b60f1c020807100c21bc472c81f113ca0d742c2868d02fa161c18441f182ce07c49ad92cd0082055c72c815b078e022403086f101921d2c3a6885910b61fbc3ee835d1c8a1a346cc89ed091a389c73e41f182ae059c02086b10d52)) (q (ReplayFast.packedGroup 6 0x4ea6efc4b70aba15f429e4ddd843a0b0c1674ddb81ce012421180a49bb306b419f81ec9baf16d43834dd5835e07b26e9c3e90101374608382b29b9f176435e4dcd8ada1c1a6e5c5b70939372619c8db89b8b064415b8dc386921c1a54ec283153937061a287069b7f040c19f82ae9b7b360c3a14dbb85820b326dcc107056d36d622f87da9b6716ac0f64dafa472028a6d5c1bb027536a6926832e9b4f00748ff430b80d60c2a6d2c29925ed09760de825c9b4706f49054d9d8a2212bc3d34d9b8b26122a6ccc355075d36460dc806b269d363e0eb80a31b1b1d043c14d8b86c60e9a6c4c5570df1361e23c868285d30bbc17486bc9b0b1d643a14c45988a04826c1d2e526591d1e01e80e10e8d35fe08681209afb108c0514d7b820247fa6bcc59303ad35de16586bc9aeb4cb490c87229ae7033c1934285850a1c1a6b8d32510b935be0fd821c9ad74cb4622d2d70ea92ee63ed92b6967313140914af9a65a4e2c0b24a6794ce04ea56fc05323fd2b1e1aa83b0953b111c05a4a6b8f821be2534c6531051299e08a82ce94c31d0c3ac8120949b03ec22180b48e8f02843a3825693db04140f349e58df225463e0833086c70d941b186bc90db015c142844b016921a60d387da90cf218c413859490cb041424f42fb821e04da17ac6db05e90bce17986af05f521860d392aa8263021c098485f81c64c2242dc0ed263d216622f939288070234201485388ca4bb2425c087250504be0d0812e908b068470f483d810e3a6a41dc04123d901de03080768bc31b042f040a5810e029212bc08b04ad059604481648767019c1d943b180ce0ec2050c08701410ffe04683fe875f019c1d743b780ce0eda1dac0670769089e0328226826f018c09b413380c604ca09ac06302690ff604683fc8803023420040a3810e028a053c087014d133636184cc89971b0c26544c98d86132212dc08b04b5131e36184c684b3022c12c4835863646da3d1c8530f451da64298768905b214c416482990c2217a3cbc8610f2d1dde43087768e3f212c38f48039096200a3acc84b0eb11f6e42c8dc88f8721643ed47c18f861f023d9c7c30f651e763e1879c8eff1f0c3bf48279052209a408c82910211ffe41487fe8fdb20a43f6477d90521df2418c84510691fae42287ea905f211441746a790da1a9a40fc86d10611ed63da881e900f1ed440347f78f6a1fda3e6c7b50f99207640e883c903720ec40d4805907620123c3c83b0f0d1c6e42d871a8f8f216c3e346f990d21be2431c8670df1217e42f86f890bb217437c484790ca1be2393c8630df11a9e42386a680331c9c00c47238e46006238fc71f00311c6e38d801882c7067c0b149498da249aa497c56d24a92146369926c881b025420640b9811e02e205ac08f016908ae036822a881f02542074413812a104a117c06d045d08b6036822c846301b411842618126098212fc09304bd14fe378853e8a831bc42a045438de2150a29ec6f10a7904ee035813a810301a404040b3811e02ca058c08f016102de04780b680fb01a403e416f812205ba0b6c09102d905ce04881728a8b1bc42a2484980a647da3f2c05523f91f7e0208d908fbb01046c747d3808236323e7c0411b151e660208d888f2301046c3478d808236123c5c0411af91dbe0208d7a8edb01046bc4765808235da3b1c0411ae91d7e0208d708eb701046b74753808235ca384c06b0e11058e044810d02f2058a3a8c44309411d3e38c87068e9b21143cc474b868e1c1c32f821c8e4b1c5c8e7472180d606b409d471d8a3248420b3c06b035a059a384c05124e917ee2d885b90e0d149e2c284b70a850b9608284a082eb1ed43f240c385da01e419c938f064d01ee42c876c80f301ec04880410de201e40d58175004e007c93a8d8280f301ec0208d8305ca01a437f80792656033c061412f821604f409744ef806a0ea2244c091036e0972176c0411afd0b9604886ff0de22982061c19b256501ee6f7807b01860b9472c80411b0603f49ad8e451cfa01b437f86fd03e201e4710828900a24bfc02a82651b7e369c1768e7685cb01046c180fd26b601b437e82e4882b07c416842ed88aa05fc2108ac085cb0bb4172841182060aca185c1ad01b90bb6036805324e9032602083431afd030e03d935b25ba0bb473e8e4501860d7431e835d1cb21ac435486031cf21a2c98e40c3a6b21c94704819f1cb203bc9ad8db31cf2019c06487511076206c73f868108f2030c741430983ee0872176c07b0082360c0f080ff26b601b437e82b305cb4a44146407b80f638c411e8e58853f01049938d7884f31d44064426980a201a499541f180a6480203dc07b1bdd0786029922682b30144913407b811201ec06d92f30d02378c73e8e3106ba39e49b783590bfa07846e8810f03e218f4722815904f2388402380190e36216c3e892ec83e31aa471880db0d020d7473c85fd0d62183437f81f1188a14a40ae8e83167206c40ca41e19c62036c340835d1cf217f435486b10c1a1bfc3788129035a2124704852903e218f4722815926f605ec0cb8b2280f701046c1807b01260784130425d820e093623880dc83c303fc0abc029004201e2098d307014901ee35886a900f6055c0988e7d1c6239141ae863d0c1a39e40f885fd02be31120abcdef26a2279203dce4500f604c435480410d62) (q (ReplayFast.packedGroup 6 0x1e9c1724427884e27dc71d8a290e26241438e82e4884f1fa44f18089011a022c2a48e5d084e203a504c4d30d6e17a24c9c2e5011a021c26d8e9106d60e3c50489ad0cb210aa482c7e913c624144fb857509e6152404680891cba202c41185951c7628a428c8e62920b38ec28b8a288fd338ec51487e9120a27dc2a889c912e3144c73f49058fd21bd42b186f11c7628a43898e8b0e0e27248f58557132626b429084970cc638a42e38a23120a20e40f1879d1fca25c23f4ca230ac61bc471d8a290112022c3f487070e2a396c4b8819b0382253418a83110f561ee4199c2a906651fa632487e9143a27dc74a8e27141226b436091f6943b1fa43248e3b14520234043808b143a39dc4188e8b13921b0c8fb8847135a3a6c215890506ea19845044e8b8a3a39fa3f4c08d01161fa272dce3b14520234045871313ee396c48280af135a195474947e98fd21f9a730c3150621396e71d8a290e2a25c438989f7010e022c32b8e9b054e09d43ca879b0f3a48f43f686f90d821b0c5048e5b139136c607d84a2906b0c14375c6d30dd51fa640f916a884f20c48b643ab811a022c8b643a18742008c1d542e5884e264c74589c905ca27dc27a80870fd249ac51184871fde10b424e47e9884e264c74589c905ca27dc27a808d1fd226b4240849d2361109e4c98e8b13920b944fb85510fd213d42138e3b14520234045883506e60dc450489ad1d2a36c474b91570b8a1c1c13d871522ea25c41548a229b63264c74589c9084e0b944fb84f50aa21fa441a837314123a547308371135a38ec5148087220236c422b870708de1c544b884a5020a066c7d781cd11b14406219808b22b209f42f8483593263a2c4e482e513ee13d40468087234a3f8c5118487234e10cc24e47e9932647b44c98e8b13920b944fb890509ea154421386c31d2a1fa441a910124ea17a241ace3b1452023404585c90d621c1c50e87150ca219144b88a2310721e7441a527593263a2c4e482e513ee13d4043805b24ea3fa421c842d1cc23fba7f4c08d010e3fa42218e61236149d64c98e8b13920b944fb84f5011a021c4d683a309020d847f491b124db03ec05a5101811a021c7da91010be249ae02c84391ca30d841d147e99c7628a4046808b04161fa438a8a1d12e20c6c72886428fd31b9c35585ea85cb264c74589c9084e38ec5148089011a1c4c3f48e1913c61bc41728706a4231ae42f751fd8ffe218a172c9931d162724213808d01121fa470c89e30de247ac71d8a290e261b0c8fb857d1bbe16f42e0846f05c947de32486631c5224144188e9b108d47ae2ab89ad23d6197c8f6ca230c4a28228f5ce3b145238d638987068fd3288c4078831011a022c8b544278a8e109c4fb8e330ace15742b4880d135a278c46c87fd06e212ac45784ca884f151c044808d010e13d48f58e191c6a278c46c8561135a12041b884270fd21ff426688af823e22ba8f5c547011a021c40787eb23d6278c2b089ad09020dc421351eb9016208c27a85470aea39842ca4e8b811202340438e7f13c63a0c2a3856b0aca26b44fb84811cba203c3f58e8b085147662ba85490b2d39fe2af84b109a938ee71d8e7e9c3f193470f51b7895e4db271dc08d011638ec427928d22db288c8b5ca1d1cef192c73b4fed896213627f2c6f50dee021c0458e389d3b085c1684e9b862e253274cc089010e39ac0c34e5b811202340438e991cb639744f1855f09b20dac1c98399132626b424084269d33151c2a4855313c626b42588e798732136271dce3b13261b1c73c89f70a02491a321c65110ba207c3214e8f8db613c271dc6c71c763a3a74ac08d0116192432f89ad14463a4e50e8e271cda39da747ce7913ee1b1c92384f713923a261c98e85895e135a73cce851d123a3c73c8e918726136a747c6c71c753a3638b85bc9d1719545114e898aca39e64e48e791c993a1636389931d0a491a743c84710621912742c4f309f627242b28e83895e1352740c81f0f2939fe3158a089cfb0e642f74e7989fe22ba73bc66b0c8539d63fe87ac9ce71c5c0f1834c9cdb207c3f34e6b839622ba732c3932459398e4c98e61890e288a72fc5d3007139762ba852e9cb7022404684a9096214c44f14e518cd6288a727c7fd099139363639246904b208c41287fb26ee132434e92469c9707442ce4e49890a391e32a84289c8b174c2e880389c4715547114e43903e2172720c47b0b2938fe27b84c706d6066c22b81c108f6167270cc54b1c3138f66fc83309c7713cc9234e39854e09d271bc6490e0d38ce044808d0a8e15742b28e329c6b0224046856d0ac638ce4f18e19139138c699287749c571a5c37c41f983f2097a714c65f143a387c5044e27811a021c7134e1f811a022c70f4e27890a10a2711c089010e0c740e681869c434ddc9234e1f8b96191270dc7170e0d386625585309c2f023423387da8f53023c3d44e158ac2150a708c0590165383e4488c4b06c247ea706c7410fa1382e0318853243604da704c04500c6038c704812f25ae1cfa704c1810141381e2b4819a9c0b010c1e083b11c0306fc03b4dff9bee45c41eb916a9bef0f041e5916c9be33fb42fe8fe49bdf15742b3816f003e02ca6f6c051016516062c084b70a7937ae0d9811302d9171633184548b7f171438185be9b1b02846c681d69bc704640b64de18366) (ReplayFast.packedGroup 6 0x141c0a388f31dd61e9c1f288f5083a42b2826c8bf1112034c0658091120240260f381cb21212276182904d113a4024318890aa5730c642ac9105a572057435f9104a36f025404884a90956150c47e51058df21ecc9ae50b5811e02440c9508f8c9e241a804d08f0c62402284cc08f01261984968500986860ce4047809103264024471508f811e024c1458661200b18c480250258a36134a802c62b14253f16382828a913b0c14826889d13653ede04780911dd315b40cc49c3811e02444e14ea98dae13b24d9c63112a9268e2b291b69197027c4d9489d860a413444e89a3200a024c017822b01a6032c0478da7211e0d0c19d81e71dd215742b390251196426404f8fc51d5208ec7db5099812a024c85a88d0a11f3e9446288dd0576151c35f82069b4f032c6d3500584c6032c15989a30e060c14826889d01a6401480850258a8e0c5c35f8931257a1b2c2af855d0ac24a0c4d9865d1c4338843935005849e034c0659005257a15740f3500581a6032c047809111ba22c40f385650ace27344d9811f013e3dc24d1c305209a40144d14ee9805e08ac04980912132427c11d8ee8a00b401400e920106760d0c017822b211d3f1604780931f8a05fc812508f8126450c882823b1e4d40161279004a08f09ac1328fcea00b18c451749a3a4ee0c14826889d25b240144d18fa50c62238a4d1c24f208d232e465815d1345411e94892bca00b032c00e8091200a093c8ff88b111ba27f40e59047200604fc77350058126024482480930122423c7d29005027a22127d9cfb304ce43d296cc71704c6034c06582b320230cac1a74fa581264b647d2817b02fe40427d2d2d9011e024c7bc81791f494be60698095065601e295ed2bd11b922760478091113a270e2b481e3032d22760478091138622742b7819893870c5c35f808f0122197497c90a50ada158c45081930676270c27b8bdf8e4e4ddc72649c3812a024c4ee90b513f9228635f88a11242270c5ef91dea5f3023c04892f8913b0c5c35f808f0122227448e89a723be4ddc979872725f3151c0cc52f38ca226ca978c3f90a554bb627c914f89561322851c0950122157c851504da4ee034c065801d005e256c826914f11d205744f992ed0aba157c50389d9117647fc0f3822b023e072c807d00f047e3ada976c95b24ee41348a788e902ba4a444f9514fa14a023c04980910e0a453c487828b0686064a8a7c56313e615bc4dd8095011e024c0488193067628d485ac24f07f2453a851c4b10a85413682688e901aa032c04780930122428c48790a50e0a15bc2b4828b1376281c51d84a30672121485a50a5811e02440cc50a3812a023c0498091033215bc2b18a35137627cc12783f9214941360498091209a28d412790a306764b62826c90f0196023c00e8093012222ec82692eb85161984849ca190c4e28ea826c339068641348ff909302863bb2974c12905b5379e04980910626379c6b852e790621eba96fc09f13454b66047809301223e64847818120094b4e14580cb056d4b4610b828ca59f093c721ce430c814b36435870c840f0c5c10352cb908e1cb434852bd82ba27a295cc09511fa377c48052b78d720b42959d2b3145e195c48352b38c9619444855009811e02447d4cfa9201149d636592b29f5349d480a817f1f511cae3958870a013402484952b59b860a0614082b2a5670b6c923873110ad4abe39587aca553194449852a7894a114a951c571261d4a4e2ba852ca523025404884b70a8548e601e8077247220f2942c9bf09ee2772941c9cd09ee27f2940c92109ee24b293bc02d01a604ea727ce4f0e4d47f68fe84c6a01340240c08f9ca4eb05e40bd8f7e9f5f05fc7d7523383fe08b28fbc0590169081e328824f10ba4c941864205840a081c35e51ed83ee08b28f5c40f189647162b08426a36303e413d80b4a2eb06d40b6516d8d9a1c328b5c103035e03728acc10322af06c406e5153835e0ca2880c6290c46331a7f7c6170c3a18446604fe980d613a27f2c569236d26a62e585e093033f944c0837313513f961ba8371131d3a6e20e84191f01385e70b83069d331afc8e0831b17bd3a5e18d82a723c5385e0d78e169c0338041d74e178da607b416ec51724650b5e16b869f05b9096e01e841d0145005e14992bc8017119c31e829901ce1074051873f0f1e1f0c1ff84010016005c70b815f04b53a5641388629673013459c475787ae131403b875702453a4e08c926e9cd7018c9544e6380b600e272dc5d51c771b6435e4e3388d617d41d84e29902221d440788310cd618fc713c69b0e1528a628785150745288e1418a1d81f202d24fbc24f0cd6454a4f1d1c1238a1c3a4e4c56f015e066a4d6c35104ba171a4c9c597129b209c43a49058ffa21c246cc7150e0d22be2b28e1a8fd315942694427896e14fa172c42711b20b9418c894c875719ac38642e5875620dc45783ab106e26b417287e910221fb4418890513ee38cc4c988470d8627224d6c3ab106e38ec5148713120a27da172c7e90efa021c21388d90112061c0e08811115e0b9448289f71c66171c51184970caa26b2457c7e90efa021c21388d90112061c0c488af1cd627da482c77d120922be21388d91c7628a428e88af139124163f484271d3223623f4c42711b238ec51485590ab615542a789c9135a27dc4f1851d0962))))) (q (q (q (ReplayFast.packedGroup 6 0x44ca70ac9c5115528ae5158ef3047a3bd26f3c0cd056d2be6036806914563bcc11c8ef0945708fc12390c0940f01b403490cb047e3c0a4fec5510b2927de2b1870693e701b4034900e93bf3af411f901e93bb08ec11b90f293b301b403582c105f1274e035806920e63cfc0a190d2939b19842f849c580da26fe2e786089377036406684a493671cec3ea83c7075e002403b42098d6e1aec10449a78ac6066a4ccc355077a0eba480c0511201265602a92889313036c06881ec927b03443424937887224c61b0840c925b04340bf8164924f0a5407292f68a6f14dc9374921840608aa17dc1a505f5247607b818d0161246625c83690d7916062b084070b01241e0d2810f02f204f457c490181ea01f247cc831101d2026404818691eb1b6c35e48f38ad2170a476c4b709e123a60d78a469067192c2ba88e90d421a74419863e91d315d43258e29115d130e35084c30bc123762e785e891a317ac2f4805b1ca1231636d84e691630b1416848af8a9215d4295488d8cc602bc1454889870e0e5c01c44ef803e13ba442c0590171214636980988f4f3c5488b83c1223100c644e80310f4e0264428863110fb186c5154851944a187c51d47a780621e9c512861f0da628ea3d3c631006218cc30d8a2b132a1c5438e4031913a035406980310da20cac3d38631146a1a0433591848f4f035404a809322fe451c51786810c7a4612018c031113a02643d38a3b0c56426450947a78c62227404c80310c4e426450c434b8da2026638a86e8806300c41a589b312b500c644e80310e2e026c04c80d501a6024c4878a3b06561a044fb8a34806302641a5889d00620aec3d38851214627cc487808f012221f477488e890fb26ec0478091013e05747cd4851940e28d485189f30a92243c328824f0ad6428c4f98317011e02446f3815d033223a23d3c0990696243c503803113b228d4336c5510d8623421a5c715113a034c065832b05660d2a31cc5190dd50fee1fd8f9308323e3a1fdc41d0842420215ec02f045509b624288668063026444e893d04da00c44938715113a034c06592910ac60cac0f3834c8063023c04882bd118a3ba401842bf9d2a165a018c2bd118a2484496871501aa032c018801d0dd6146448c90a50ade247424f83a309020dc48c342bd925a1c5406980cb012205dc0ae8851124222340f381cb023e400a136c099127a1c5444e809b8a2e1baa04cc89d24ee025431c8885111209b4462892d0f4e02646ef8926813324842ac92a9062e1afc0ae84ab10ba48f440f8e190a5a11940ae89210ab24aa443e8317011e02140498091126e24c412783fb1f3241246f38099013606a435182bf057a190438d866d26cd1e9e851892702ba024c04890a1049e24c2136d2f9113a18e444288891162428c47687a704da22bc4ee426d8d7e023c04980910a9e057415d831721423e6c13688dc8f4f18e4442889d111223b415d83170d7e19243d3854f02ba237637c87b3061d2296208834c8f4f227431c88851162222447690a313ba229428790a3011e232c8c18507131212bc3d392df1fa9232e069832a916318e4442889d111223b406988b111960cac06a809313a61a044fb48d18576081a465c24f0ca20aec18b808f012615646f38fc702fe409a458c9cd0c72221444e888911da0c5c2ac86cb0d7e4acc414884f248e13fc45848bf892e171a450c6b9043a0b32444c9c3012a024c852856f0ac6269c4ee89fd049e0fe48a448858c72227445f88cb1112428c18b86bf1f6e2344442854923be213c414865111b9222644e88cb11da22242a385510a924a444df48898b0e0c5c85a88a109ee2222450c8a10ca22732444c1c1062e1afc04a808f1112209c2ce847b2382213c41486490cba4bcc229c56f08a523b606a80d301260cac34088e313ee2372465c587062e1afc95488c51f6e4a04490855110c61ffc413808f0122232c0e081929197154404a808f0b3a42942b78563123a249c25588f3098d22fe44e88bf11962484851892702ba05dc2c380d301960244804888c919722fc2aa85870c720c5c35f889d1196196c37c88290f66213c47691c111ea4a140ae935c91eb025404884b725461512476c89d0c7222fc35f8555062e232c32d8829109e477c37c87b30576428c187815d1149232e36585550b0e0c5c35f88ed1052213c923850111960aec2aa8206919713cc0bb808f01224a0c4cc90a3095e4af43d388cb1f3523b604a808f0c92197432892f311da27342b5839908a923b62c380d501a602444e290a313be16140ae8575216122fe31c84f70aaa0c5c35f88bf0c6224da45fd1c1109e4acc4144889862e1afc42a886323824aa231cc89d25f223b444486388c77108c266463991f23bac45f855906320aec365863912021c5c31d88f491fb404c803817b1ef923d636582bb11f20c642ac863911ea423c95c463b9202156418c85671c6e441231cc6bf012a024c27b9247109e20a484788f511fa1d1448386390c76452247ec095012212a42558e1511f93bae36589c312023bac25591b70ac623f2775c4f70aa202540478091248e213c42a87fb104e42d426381c10b3a06642b788f511e7108c20c8fd69113227493b90a311fa22242b68565117e05748264889a14623f404a808f0122222485288bf02ba3e6c855904b095e413428787e9215e) (ReplayFast.packedGroup 6 0x3acc8d0d1910e0d04c603483d11ebe16d43c881a30772038c024870701b20334034805f0052128420b86630862097c7ae8f2908ca0a5c098826705663cc28c8c0d9019a111c2504ec38eb628a403483bf1d854616036912d8dae1822809c5af20253bae1e28eeaa02701a48098ec8a10f15c403593529ffb01ac03483bf1db93b3e514875b00da01a478d83bf1e3128a61ec8a289d8f1b5c2784eb784de02926ebc3df234128a63ad83cd00da08fc89648538c5e22ca3add0e5230a1d6c1e68069077200ac00d80d9019a421c7648a29093d1d6e766918521ca468c8d6875b079a06a423480d900da01a402f8ec91d76464421684430b6e17e47638ea11d6e214c07192f525ee0a6c3408ece8eb7159c034875b077201ac6eb8ffca35b468c8c283b9079a46b28d9cdc11bcd46b603480d9019a129476451a3878a46128c8c087011a3a8421c8ec6a30b461481f806907be3b128c7c3391bcd462e12791baa30f01ac35b86ab09e1461687283b9209a16bc03487911baf410c6eb517f8b6e26ea8bcc3df1e79453e35d86af09e145261e583bd1e75451e11d916e9bef08ec6fb513581ae1c5c194510587920f547a950f381b200ac6b692ad00f143968588ecca1c343841e583c7231d43868c583dd2311432603483cd244542d61ec83e1234542c62b88fe8a15f036406690af0941410e06c80cd208542be8fc82b2a1571c5c1e383cb1dd216a46f391769dd33ba48d950a38ace0e8a84ac2351e6141c603586b30d5213b2061c06901861e2a821c4410941030e06c8069005635b406150418a96453a81dc02b00360e9c32f83a2a01301b489a900922653fee1ef83e123593b3676680691d8a3fec1ef903e9ff701a47668ec520860ee482685a320820f5c81d80691d8a01ac7fd85a32082051c2d590170056006c4d1857d07464254221900b032641c47c14ecd879a3b32850c5a30949425606c80d7019a009c0b787511c0d41c60bd888285bb1b4c16e4ecd80d23b341e480691d9642542d19070a12b01a48269071a10e3b22826c3b91375385645b92470c3a1b1445686291c2941262e785eaa05b1adc35584ec9dd70efc7ab485f8112217a305c6d71dd5181e30586ab0c0d3eae2b58e829d4b035c06681ec890f0f14752902d078a01a47528f3d00d641c409f8486912706044494f9f9f3e42540bf8faa9f3f06040bc8f9e9d4b0f7c7524e79895e15ac73c4fc78d8e1c2a773c5390b093a961e2806901ae03347528efd03da3b4619d8f489d4b0f14034806b1dbe3b4409e8ec49d47198c05784569b0b0d641fe498b834a4aaa4c2c0d7004e47740b7491392263a940bf8ee6922706040bc8ea29127028c6c28122856b2be444984f3056a412428c851313b2244c826898b1f8e261484092571041413606b80cd03da0f7c8269051027a421a847c069078a3cf2843c069210d244e06b80cd03da245c48983df2099421e1e28ec4a10315442cb505180d601a41e28edea09b01a41e28efca0971214459504991260ad428c8ed1112d404e80983c707a640ea809c0691d8a0eec76149d380d601a44e9500f8a924c42095c12d02561f827b6ce0d01450c0e36a830301313c0e330870695f31b4c182809891272be4781889300da08fc89f4f03912601a457c8f6c9da3229c243c4871165224e44988358e2a20d2449c8931da208ec15a83dd08f601a4781900f028e0fcc44b49d98daa0c044ec500f81ae03340f6806b056e4142781c593029e229a768c2b508f6035c066806b00d207b47818edf1da20f0c1f98fc69e070ad406b80cd00d207b480788a70b262be4781500f81ae03340f680690282051475b4893856a035c066806d00d601a40f68893201e3b540a28ef2a01f01b40358147029e413a449c0cd056e035c0f6806d1126229c459859305524302702c3551c094026036806907860f7478d4a0781b2035c0358a070b093e4e76b81411d793bae03584af09d93ba66dc91789ca3394444542b5856a3fa457cc0d901ae01ac2c286d3140f12dc27642f39e82051476c42b585e6146415a8a0693a7274c57c8ebf00d601a409e8ed895f301ac4e980691ded274e4e9814302923fda4e9d013027e414a113c227253e04da4c0d1dd11ad0ad606c80d70b0a1bc428984df09ba40244e986e513760c144c08561056a1c1a4c0c06d0056006c1d18af91dd2439487090c91dd617e44c28991138a2602774c06b02863ba47e34af980d22be215ac0d900da01a4015801b0052197c1d386810c16176435e82b515f33bfc7af8f57077e3f1a15ac0cd0cc60ad403582cb1f262be2804c0d7019a07b44dd8305205e01ac0348f3f1ed704fc8394a078a32281c80449d381b2033425289d2940f1464179806901b203348078a07094a3daa503c3052092050c503504980d6422482d83cd1f8d409e03580691dca409c781500f81ae03348075027827a3b32807c30503d940264dd9190a00f036403686d113fb1a0430542f3a00e0bcc44588a709e6494c43a8513104e27f444f42f381ae01b403582f30daa02641935007914e13cc80383011115401e182889324a621d44138595200e0aa445950078dee400c1828892a007494c7ebc32f12531f0443b4913925207444894fc79316225c0e8895c9f27050c0a48ffc9dd70f648704ee9879a421a728c225115938de03683cd047e)) (q (ReplayFast.packedGroup 6 0x1b5c27686b70c1104be098810b03de0ee40348dbd0b5a3c040d0812f08ba0eb42318f69115a4cb47b3860b0ec23acc44f87411eb20dc4026889b0e3610cc75a412f9b7a01a409885ad10f23c046b581ef025e0b547a78dc900d207bc1dc8f690776121c7ac88a71b1e44d42e34dc9834201b40348f210216372479a829303eb03bc735412f90f20684034806d1e42042c1dc80cd00be04bc3b08dd725c603c407180ef1ed23ad479a87511eb20d5402681f51e5609ec1594dd780da01a479082931e6a463c7a745ad877201a40f78dd71ed20eec7ac8dff1b1e16b26ffcd6b1d4a01a46ff4ec3866e1674756c8270f7d36f603481ef1b7a0efc7ac4e178cbe47726dec069026204f47808d6b01ae03346de81ed1bff0cec7a74dbd8772363c0348131027a3c042d6c5ad1d0640ea2d6c0690fa616b43834d6b826201a46b58dbd1bfe04fc0a08f409bff36f40f7806b00d23b641e590749b7b04c46b589d300d207bc1dc806b1b7a3b641e3917f1ed536f60348d6b026204fc1dc89d322fe3cfc6b58131027e423a6b5c0691bde35ac8478f3e9ad701a46f7806d1e2a07bc6b591491e763d041aa8dbd0ece41342d18ec31e8536f60f780691ad637bc1dc91491e8245fc0348def026201ac76c810b1dee06849964d6b8772036406684a51bfe105c09880691bde0ee43a88ead008a01ac76c810b1ad63bdc0d08dbd0e3535ae2db8d6a9bff0ee406c80cd0056006c24f89a307451d4606c80cd0ea11116015801b089211126f7c3cd03dd16962da85af0e0d09f60d4932c83df37fc0f785a504fa0ee48708d6b1375169613e81ef077247d46f78dff1c2e45c41ee85a522dd385e6ff8def04fa385c0f74eb38056006c71bc42d23ca39fc1d14e178772169411d90088b4b410c2d24dff877207bc13e917f07be38da6f7c27d03de0ee485a917f08fd379e153831b066d375e8268d6b8b563fa22d2c0d9019a129403487910b6511fe1ec8dd684fb07bc13e806d047e431a13ec27d1ad607bc036847f0b4935ae23f8d6a890f161c2434d6b84fa46246f38339232d16968a3913288ff0f7c0f7444589a20e8a13ec27d034201ac0d1908903de04c40a480690f220ee482691ef0b4211148c8819b110509f61dc80d9019a12940f7813108fe1e142d2814900da01ac13e90670216360a13ec27d029201a43c883b901b2033411d891d1106128406689c908860acc6ff491d8b5e46822d2c1ef026205247038445110511fe2c381ef0262052407481d7088b035c0bb8027026207bc13e8f9f02de15740c083b9088a410c1ec8fe0888b01a43c891ef0e0e16d47f4427d82f205dc06b80cd004e006c0598567088610cc13e8ddf02dd09f60348791077242e48d083d7217507be034879102620ee40358f3d1dbe042c0f78f61088a3bf409e81a1265a4b943c2827d08fe3d7c2d7891d01c6169248ec5af0b0e01a40358edf034204f43c881d7030216968d08eb288ff161c034806b1dbe0684085813d265a4b943c287670f6a1e4406b80cd004e006c07881d702ee06040bc8eb31dde02cc058816f1bde198c29287070b4a3d8c22f857a84fb01a40358edf02623cf42228efd0342042c09e932d25ca1e141dc89bb1ebe03c424381d702ee0604759806908fe09f4794447f81e201a40358edf0342042c09e932d25ca1e140368f1b01ae009c04582971cd611fc0eb816d02f23bba13ec0cd003602c403680691e3609f413d90951e191c6e0c0891c84fb033400d827d016107d604581f50e35247607180a2888b111475280691da1111603481ef1ec216dc0358edf0b4e3d8c0d48f5f08be16e4085844503c615a4066850f123a3bbc0448d6b23ea3cc407992e11e920b5470b4d6b80d201b478d829323ea3cc248ec0691ebe05dc0368f1b0f220ee402f818d1d661c1c043804501ce40ec7a98d7d23ea1cfc79882930fb5111603480d7019a3b440f241ef80d20ee406b80cd0056006c2798445098213d42628f53074624746b581ef0ace079a6b5c06900d63b7c0a084f301ae009c87288a71dde13a42be816e83df40ec034879103dd16b62d68fe8923b0ee422284c10056006c03484c51ea60e8c81d806b1dbe0504085856f123a066c27980690f221c1c1a390b101ae03340348f630b5a07b248ec3b90056006c1d1856f207601b40348f1b00d63b7c3c8926b088602bc7ae8f5f011a116c8d98f31052603cc73581a1034a3bf448e8eee888b01a40358edf028213cc06b8027202635ac75984451dde05bc0c78e83113d1116034806b1dbe05048098d6b1d6613cc3c880cd0036428c05980b121ca111433181ef80d613a438383470b5a07ba222c069088a11247af83cf1ea54396034806b1dbe050477e81791105428e034806b1dbe05042799251113d35ae034806b1dbe042c8518eef034a35ac7a250a381ae009c937501389e601ac73f84e90ae215f415a89c1938214044ea4f45808a05fc0914ecf8eb21dc26c7c02b003615948514a298302363a449c04501c6224a3adc6b709b104c61dc80d9019a04c4252875b14523b360348ec59dd63d4c1e88f5e826328a43ad90e500d204c47628069077e3bec2db8eea9d8701a479e846901b21f641db85f30bfa1a0c7a241319d9e28a43ad90e51d9a01a48098ec302623d4a8d0c5b5234104c6034879107720f447af85b50262) (q (ReplayFast.packedGroup 6 0x3ac63268eb09d6f207c73b4eb18b963a1a751cd690ca6357a4f1c6cf13c536360718d8c9bdf01346f749b381da26ca72ec0fd010138a68238fb2924f021c4934e0b8352382a4d4c64d135126ee04789ba91570c644554dd9820637626fdc10d1e89011e0238eb69beb0f3485a4df38a964bb2419c66b106537b63258e289bd318448804d7d81ce35f26f2c5491cb9216607888588807119c201484b807a212a6f0c565204908061008dec8f6b116c3da42f1836e0bc22d4c1b70b51280e2dc8a02875b268c1d6471b808a1c6a618c56f1d452a760898de0907b03ec54e479981c220f23afc089011a37d46f9808b1bd24d6c6f28c311bf61ac43548eb085271bc40b980352562036c62581b500f1030e0148261004e035c93892dd00d601a43af8753021e1e4401586f101b2312c3cc8463018601b43b68293034a01e498b931b265e0caa75ac6bf23bd14de0db853681371c4c04d4eb38d4214c2758c5fd0c1a0b92752c089011a12a4258853113b53a560f188f29c2b474c13a4dff8a22134a6fbc79704e937be26281248b7716ec00180111c0137b616f822e9bb707dc1174dd78d760be21d9c355076526a61ba89a899e7375c6ed86550ca633ca6edcdd71aba196467f4dd78c96193c3268cf49b9337247d790969b7b159426a4d8f8c4a18643178d5a998b19bc3358cc49ad71b642e78602999318c430d8cc8997b488c1e68ffa945318cc3188cc28c47183c3128623199127166618fef197914de08d8536937701a407a920a930b0fa4480498181ea37b248ec4b10a7d22ae2a79264914f175c01c47b586ae10641fe4751823614ec93746c9809e0f442ef837c85e311d477342eb812a01ac17882eb04061af41b480388b6b1b5c30145ad83720ca21e0c089021e06943f041ef86aa11746ed874325ea0eba0adc1e71c360792098c8a700d613dc45b84e90ae20ad2020c0d9019a01ac1dc81ef0082056c2d683cb078e4234252815b008207bc09883b900d616b41e583c121060f1c84687511f2a16d482c81810292381c44145b5877216b41e5806b078e42341e09083208601a43af85b28b5b01ac03483b91dc60f0c1de8ee11dba410c2d68fe900d601a43af91ee82b707bc1e6815a8b3715bc0cd415b80d20104035815b03de41341e28ee082b701040f781310772166c36483c1007e16bc2d185b50b6e161c03580690ebe03640668707123a410c82b90851f1e03a40a481a302b628a2364c59b00d601a4020875f03de16941dc90431ff9166e0358069008237bc8288ee0825f0b0416840419bde04bc020813103de01a42cd813d0d9222ac2db87b4915704bc766487981b21a02429c18d01651ed61df8efa8b3704bc0f7859b0d930ee403489bb1dd5166e02088530a2e22da267d32d0ec24a6409244458a9612ac263412f9b1e01046b581ef026204bc222813f0772133c03486c90b36410c77f89a300d23a9419d8f4c8d93036406680690d92280c2528efe8b3704fc1dc84cf09a2166c38344cf8b3601a4015801b074e0e8c81d87b5099e173c8c247b58dca148c364c5b50b723bfa2cdc06921e61d8a267c06d00d2133c2fc8f1f22fe3bca267c9c7023e2602222c041088a144c6b58041088a1b8c0978d8f06d613cc035889f0a2e229c15a85510ae213c425484c70ff6208c2ce4445877200ac00d88b7088a0e9c26789c50d91133e45b86d70d9111160978d8f008213cc098810b00d6133c4d188a71c2a213c42a87ab104e166c2ce8571035209f437b85550a9213c43b086db258e222c0b2935d111d04be0208131077204f40978587088a148c45b87b51cf218a445547b5825e04c409e804109e6111470a8855104e22dc6c7889b0aa616542b89187230a1b2630e88ac888b04bc2c38131027a07041dc80411ad601ac015801b0dc61b9415a8571210e144c27883a3207612dc4c28707088a37bc43c412f826204f402088a70a2e04c409e88a7077206841b5804109e6042c0f7802b003622dc4d183a7113e4cb43b387b50d9236f492384690af6213c2a584ab025d1b2636286c9138a22b26dec041026204f445b84f303de01b4923884d23861c2c33386070bea22b26c7c3c503dd280e1a38ea493833a542ce45a98a7205ba0fac1a103e9168619c8328825f1fec2634041877227040f7812f078e0f2c1e08041234e363c036913b1ad642c42d085c70b5247d48bb45a980da08ec89d45a183de08ec8554041938204bc0f790b1140616842d483c1079601041dc806d1b7a270409790b114060ee4020904323dd37260c081791f45280e1dc81ef07960f0402091a92086363c70d8a029b7b44bc8578df6940707bc1e383cb00da44fc11d8ee893830ee406c80cd094a43240f743ad80d613a406c80d7075916b61dc80d901ae01ac015801b09d227041d183ad9cfe1612097c1ef219204c4097814103de16b41d649c180d613a47d58571056a270427a84fb140516b603584e90ae216ac6de43ad82820ef408583b900d601a4274857120e236f42d489a30afa372477d81a1265a1d843b387410fb20eb42d64dc98056006c3a8904310f226141d14dbd914e0ad428088b690f301a44898193110516b61de83b901b201b40348f190b5a22b42fe86831eb516b606c80cd00d217cc1db84a100120d6420b871b1eaa10cc75843ad80d601b41d688ad090f) (ReplayFast.packedGroup 6 0x471e1648038994311c424f4a85950a2a0c2828ca0950b13fc27b8a84a3471b1c8e344f5a34613d495c8d16a6f30c543878a6f06214dd645882d1058600e29b9c241046a3c529b8c6db09760b2435e536f85a60b44160830688a702bc229536da0f604fc7a74f2da216277479645bb80ce16ea9b5c7a310e138d62b48e34a6cb1b443045337a66e442c11f8f2c8b8b15bc2e2535fa4de064a9abccc9198e187c66753558e0606529a9c5630a794d3615d822524554d261549002a68f045427653418906391a99ec4bf0a7d4cee2ab91e2a66f08f499ac2471e2948262b48e1a9c1f006c015806907520fc2202d2091c1e10149094dab89da36ac2734fe187e63f848ff5333819e0ca2309c6131acd4cc628a83f0a65f14541f5437386ea0dca45fc515117d4ca618d86cf26514cae8b38f4f047644aa994c66b264f0a9c89753219d0209d298fc30506994c76494870c92a31bdc4a88eb2a63730643f853198da24c5e38985210dcd126624c854b0a9a337224ccd0d0aae339a1b9c373193d124e24c849301b94c563188d489f2b4a3c7ca53138a9a33b2987c6d70d7a229e2ea88a687130e2426c530d806e0872399c6c70e6548be18d922ea6131444741530780b635ba7f1cfe3065d4c0e3138d68a60312e42ea90aaa5ff189c6a252fb896e1af297cc4b91cb5495e32d864d17491fe692b87f8a5e719ac69452eda4c6122a416c6c110594b8e18382cea5bf19ac82652078602481a847c31b211d264e4c9870e9c4f389c32050478636411a96ec62718f9270624289c0a5b3146437650838636420a8efc8290f72477a5cbcb970c9619443268b98a5a315445bd52cb8aa2152468552bd8aa2152468351a581fa066a7f1c7b90f2e09c2416c82d0e4d0dc61b891a7234a10747f151c7a38e491a95cc50319514ace06d849ea55b12e48f052ab85522d62954c7b91b6d4a9e30f8d20a5470a9c18d92caa53f0c6c0e89047a08e1be2949c6d306021bb2947c47511214a2625c86bca50b18c46535283a5321f42940d23d0a59203640687fd088949ae8d68059033149963358eb2a4b30e5c2f64cef8aae33ba917c2a320050fde41483f6a44711d4207520b8b9e16d28fec22b0c1147d62e785eca3df1074348508383a20cda668d08319a1477e1538336a36f48bc92351b3a36619743278b80a36733643288b70a35b06540cc80f70169341601080370745334668285530a923342682ccd30a9a341271dc5cf1c7546a62559292a347468c27a44fb89ee13ec27f8a84a34713e427e8cba9a6715442a58d32a3430a8c197519f8aa2152c63b44f595522a3427a8a96a33b023c04a80cb01aa4a9a44bc041112d465e3188a8aa323152468646698b9a19a43204e218d7e38828c7c069019a036425183eea2ff06bc0ca50dfa2fe46742c990dea2ff16342c590daa2df43748cd858f233d45b60f681969f2b22447ca84f0a29306540cc80f703d93ebe7d78454a28f048c94d81d684db154c136513f86c2103a7e3c66b1f8d20ce1fc883296eb2dd432786510c962dda89dd13b1a8219445c6513b8c96195c5c550bba17619443258ba6a26b44d4327865116f144d65d2865d1a0144be7eb870ca203192c3288b929ea7197c7a950f382aa14c2872c66b0c7e1a6c38650e1896e3cea864c8290f720cda85dcd690cae2e92684c5510a9234225bacb7519fe19745d142bf83960afa85cc36108252dd632a865716e92e5e85c86570ca62e5a85ccd5d0cb62e8a85ac13b09e1338e2a9854919c542c68588d330a9e2cc2858c5490aaa2c9a253c4a7248d42be644855515e92f7e35f8bdea1571b5c35e50a3a1462c3c2a98b30a147156c2aa8cf0a12f4964198509580b61362847c2a323c526a633a89a9251e45b25bdcb7b0a922df2588cb110a92153c5894b119a0a15545884f6b9ed6139a843c65b105120762ac9086831f063c14647d7903a1f5a846c54b0aa234ba843c54b0aa22c7a842c4ab2075420e2a585570aa2337a838c0f70161415e36986bca0a3155c4234ad18aa22b4272fc5f10bd60e7472f504d9fae3aca823c7c11b6d410e25b88c4a0771b0c8fe502582aa0612809c6d709cd40263338eb29353173433a863e905b20b44d44b07a012404c58385531625404e2aa855b19a540262ab85510ab22c2a7fecb1d0ab633727fdc1cd13c93fbe1b485d89fc30fac02a83f292a3254443b4fb3868647fc1764aa1839a0724550460d8dae18327d7cc4b08de115a768ced115d93eae06d8328873715ac1cd84d89f4701044cf495d808225727cac0db02753e3e01982609ebf036c7af4f6b8d6e180a7b3d30d248d3ace367870c9c7f15bc42788550ff6209c71f4e87a47e386247cce870d2a1a5c32288f90a613a1e42e8e87247a3aca7afc261006e312a7adc4f709f632e27aac6b70d56139a7a9c39111b93d160d9811302dd3d0e08284a49e7b173c79846cd8d9a19bc3854f3b8da614642734f318da2180a795c66b0cea331a457c4ab115d3c7e25d86bc9e3312ec09c8e8e9e1b35542ba8d428e5f047c3974eff855a0a3a399c733248d191e2e686750c8d33166628cca9dfb125c29085bc9df739dc335883110e61c3271ece3d23813bae337916c9dd306ac06e4ee7839a270276fc6530df13b763258d609da3072c53c4eb18d823ac20f5c1ab03d53b36325864d1a91)))) (q (q (ReplayFast.packedGroup 6 0x50460f185c0a81f161c251540787e20fcca03940d888638427b6c0e7279e10747b6484581da2112549cd110a0a2a4aa05c4f709fe2a8aa04c4f709fe2a9aa03c0fb01ea0fca82dc04d20b5501618a91e2a68f4d1c6d5540386ce14d46254271862e09c2a00c2c305994eee3308217209144de33085eaa26703f40f344d38ad60e64269510fa77600e283ec4b7273d3efe112907c800f44cc89b910f000e3efa9ffc2a9170507662c781d8a7fb060402280e30142197438d5147821606848a3416f8aba15a40b753fb80ae49b29fccd6d06c201e2848c2bb06193e6e33586409f2f3e5c8488f9aa7ef197c2f853f58ada13626ffc4af1bfd3e5e0c08f9a90e706040bc8f9690d745f42fc91148c7f192c43988310c7e439434a886a90e721cc42386930e19496e92d91baa35715ac26d51399d6624a46db51318b7a04142e050178d861564414500da01a44c42fa9138a01b17e42fb91aa9f4f3e9c7c1500b9f1240340bd90189f4f405c0bd900a9f373e9c0bc8f9aa12305fc84853f1a7e2187c31586311ab14fc69f893f39ac2186c6ad53f18c2a4fbe3138d66a7db18b46b05075857a0372179c2f3029e050c83a53eb807a02829f4c10f26594f9e23a853912613d8e7b185291eb945c61239170a7cb081412f53e38e0e110408384a09feb200c2844ed7807a01da75ecff51dae3af29f0c9d311053e6604580891f31374e09e8f7c8d93108c38d86c90f9a1d22577c1011ba529165958a4503a22bba9ccc0fd273145be0dd91e89af303c46bc50dfa1be45ba9efc1ff045545268a481ad03294f7607e81ec9b370f0c6cd47d786c2488a33dc7d70cf54f6e27f85591c414f6622d848ca5b31b4c96c53d78ab2047c266524596f218c45bb523f8baa18221b4c6b70a7e150c1b492229b6311d42064817863a0cc23f1c6bb0d5e13aa3c9c57b02ca4b1c40b473f897613b2395c2ff249114b618c882888cf0bfc6dd44018de249121fed21309cd096602d826a84af10cc6d84255a47e14b20bac06f266d029e367872b24a5002e0d5816c80130d642318067011a06940ce936702ea4c2c3a083fd04aa057405340078c7a0a54233841d0016099c004800707fe095c3c987e280171074133863d052a03cc233800b014a1cfc3c787c304b20574200472386ae013c3914203840608ba9eac1a91e014f4e2348998a7a311744cc424d820201a40de824ca79f118c1ac83aea79b04340cf8164a797044c2d44757807e1d5a1a0c3410e0d416e1aa83bd098a0dea813c3e90202168c650501b81f611bc21980b3004610327fac14902863fd248ec55f12394006035902720b6406c0a19000a0b704fc0a4905aa7531b4c4be53658aa620a248dc933090a246a83ec2bb05b141de036806b20fa418c2fe9076894f154427b84a6a67b01b403586b90d560be27f9c5191fd127d6036806b00d23b5482781491fe521e643c89f493ff173c036936493eb27d4036860693eb27fc30d89f4a52f08141304efd8ace3bf24d9c45d1365380609e8e009d2b158c9d445c5815e1712588c7171d29207640e8b109cfb197c73e49bb837a26ea023c0e5008d43de2ae90f6a10f158c99e4dc58cc24a5a095c0630255360e0a08d8290c303ec6e2445181122182227c4510e0a113a025c04b07920d542ef84c506fd38060d08f00908b0f4c0218076800b050c4d983c72432211400a80051c01253636090868b2b16544a6870ea7930ab406e53c78a9a1c9a9e2c2a923c540c68188d690caa3402818c64b0c9e340a7a0d0311e8204fc83a53c384c20a329e0c57524a53bfe0548efe9dc702440478ee2a77f023c04a84549ec337d47b08f58a77b04e417c53bba38e4e129dcc6ad0d5e04729dbc5d1071a17a2842c54b21093b5e0a4813d1dad4ed630086bca767078c703538b8db218229b9c39f26e506be19381af036a065a94bc5d3042217aa944c1ab24dd45b636d9288915f086c9c5480d901a22ba8a2c2c11cb5334e2828cd284e3093c13850f78afa109a878d2970f1543be124815506213f461c684b309b13f368e186930e1d305660a8c2f0a9a305a60ac5490aa6305278fc6d71e3d35ce0d78d7303d93ed67da8d170aa633727dac5510aae33c2714ce2922863f2413790ee9dc7032c069916c84d70254771426584ca45147e8826b21ed09967da826504de3f327dacfb504ce43c29d8c78b252e01e29d7cb5b0aa22d7a9d6c571084d31862a8855318c14eae08181eca75305ac0cc533d82d64cf247ac4b711e94e9e127830ca74b015403f52b3819e4aca9d1d15b1faa09bc87d535f858a4d7a82cc7411afb01246be4fff836a49ba771c36100713b2e77190191d96050c7ff4f0182164cb2771cf011dc6052482c4f01827a04fc78053a18c7a095a950c03700661bc493792a101b635b66b68078a73f0d9c206539da7264ab69c292aca3430c6c8d0539b8922048494c87f0a73306b40f65397a4de06529cac31526b94e4e16088f4a6a70c5c9ae4f61877e3d8290ac563097e05ac90a92230a8548562b193530a7e103c0b59214a71b05a429f536da6da40e29c5d37b059d4e2636c91c70d794e1e01f80769e5b1f040e88db693bb3cb478489dd21d145e61e29178a70b1b6c78f5383a56e17aa9bdc2c3058a00e29b9c38d26e9471e16391c6949b016452652b9896e4d4a796d3731e59) (q (ReplayFast.packedGroup 6 0xec7dc8f6e807704d401d8a8482af1d9c3ec83b4826b033c115802103ee47fc09a8ea08077055c0678229025200ec7bd8eed84862b7c7ba4157819e055a542cea1048a3dd45428f7c90373a8406791ff00a63e5a293cea1048e3dea0ffc2d5045504d61228f7480e307fc9ef8f09007703fc11691ff1ede3e7c7b98f5d004600ec02980550a4e04d47c08f8707a23e7c7b980ff1f0611741aa8f510fa21f543e3881b06fa105c776922308263e2c2928070826b01547c085f31f3e3dcc16a8aef1f120f540a28f83026a486c1d94fb9848a3dd47be8fa785ce49ea7d2c45d0fe64bd44cc4f9f81fa3df40f88f75048647cc7bd44fb89f63dea7cbc2391ee9089e11e8f7a801f003400782269ebb06847ae4f65820e3e1c7b28f8302063dcc07f8ea1020e3e1c06f80049ecb11747c142b988be0ae27b1c06901fe0372731c3631cc53d767be82e71edd3d461d885f30bf23ddc0abc15704593d2e07983bb0fe61a3c7534f3d87763e0402a83b900fd3cce19c8f7c9e533c947ba4f2781fe3c961218f7a849b11a41268f8a9e3b49fc78dc3431ef93c46079868f09213c261738f7c9e0f11ac1da4f0585c63df2283c5070fe50936231845d1f0a3e1c04a824c952308f41218f7d1eee3dd4542ca551efd141e97a83b48a03042439044fb847207847ba40a98152066a27ac4f5150a13ec283850115213bce27f85051a1d23f67cb88fc9de3435477b814720a510d621a8dc09ddf158c9c64eed9dda41142108f869ddb108c20c8f849dcf355427c8d269dc70d547194135834204d2761c45d0b260f0c2484eaf80b60ea2755c0e124713a9e20c93d89d2f03b41ee8491046601da748d263091937fe18e85551d8527a618e89e89b9300541d74da79b4e08fc11c8f089b4f43a41228f14944b2894755823d1d4d289611f82471f7114ce0db85332561282e11c823f1e1d277e4ef90bd047e3bc24efc24504723bca487c9df121e08f475d4253944a094c5058a2504a63c1a517c4c5077a2a0a512c243048a08e47894a0b847a3c12482c9050889270607f8080930f15d427884b7130d256e25790aa91c7154c4e0401d890a1672003c01d12b6001c84c863111c526be32f8a0a92b7256c4d78006921712ac08f84c891c7023c048819311c6242c7d24a1fa38248ec8dd4a139b92402a505c56b07324efa4fec3931bfd27e62b2851b1d2121fe28d8dbc803b007406980cb03da21fc0f2401d806227e417f80cb003a47fc1598007012618c44858f25048e45024fcc007213240124d7c6311425256e315800692ab1c0c771490f847e091c80f434b860a0d2a465c6f10aba1c1a23fc66323b90f0635786b90c05094632b8e9682eb43440a1906e81ab04fc8154025879a11fa003c00704a20f0401280d50daa032c047809306020adc4aa86e881ab00941e080d50196007401782af05820c041668175043a08b43408d6a90ff15a48524843827e408a012c3c101a60ca4123823f004a03540659075056e44321e0c3030061094e11f8247048a439a128c95b000e08fc51a88430e56018406a80d3004a032c04a808f0126024483a9277113a446c7dd909b2232440c83080e1007a118c1ac825304a20f02421ca35000e091c065809310fa256c42182af121e093c8a1484381960adc421487d81a60c9a421c08f01264baa15ec555063207348644009a5ea4f3a003c87f1196002415e887d0daa001c3898842800f369c36a830301aa19fc00389730e06210a4b9c65f1415001e017822d01aa032c2518007144a25cc4fc89af055212147994007800e27f47914a0ba33a0e449df40078126282c04a900d011e02442fb85f5000e4272505ca0b0bee17d48834a0ba2aa17e488449fd8bf23d92465c87f0012032c15b830310f921fe00482bd283635aa342c6810c0d0026004868521320af243ec87d14751a160658031055d02767cf8fa68013232c04a808f010a024c0488da70d0a21fc51a927712b63d247768f271d5e3d2c7978edb04a2093c12980e508c60d640d2810f001209e43f083f90ee602740b249e98aaa3b9a342c2bd1b4e27f450580d50d0a00bc11789e91e35282e06a8685144a287c3358f5093fb03543408f3c93d317e44f448a1a22617e48b945279eea177c7c042bd9b4e0af450588a1057a149c2fc861501a600bc50c8303064e08b478b48a1857a149c4f485f9143e034c19588a093d30354341802f045e025478e809313fa3c8c2fa8a1e91430354049868513d222824fecf110c7a3c8a4f4cf270c7a3d42450c0951e9505ee0bd81d6857b424c45086d101aa0af44fe48a18da20354065808f003a024c017830306021ba43808681056e3cc414588a092ab1c04145490b921628bc12789548a4f507c2938a3501263ca404a8f5d0c7a506c7b2452781223bbc0498f29012a3d743c880d501a61b44a1086e90e061c4c34085271eca3d8c2a089e8a8430c0444e80d306463d22a0fca0b0c2a186c509541d896e15124f4c63d13d13c6e7b285f71e35282e50586271449506e06a86809cbf197c72f54198d5e0b3273ec65f0bd11d6e2b583990eb639f2573cc6d0aaa2b9a989cb1d0aa22cc2697c5550aa22c5256ec5530ab62b72671cce3262634baa0bc28d01f202ca108c5d3042239f298ed31d1549505613d93048267042c0995413a57e20020dfc1bf279d) (ReplayFast.packedGroup 6 0x328a792c5d704c13c8e2db88649e3b173c8554f1ba4fa0aca784d0c320c2050c78a4f05864a456a778c3011b753bb6182809a9db30b049ce4ebfa49a0b623a2c2bb0e89123622e848c9d4f1414726400588ba0012750c14b16713a7e38a931e9d370e449fb4e4f86360c5c56b4e0b863e0c645ab4a8588ea2a12702c16d02e606dc29e4de987f641fa6e9c033006e341472f83a6900703dc05b40c18a12200440192bf0f0a0ebc06380c103ad36d6234858d075e504c2844d938fa21cdc1d780c100ed219e237840c8af711942c6857a883f106420f88669b1f052c6bc929b16711d5e08687569aef015c0cc4507849e141a6acc64125ce0c3227dce45042e13ea374c2170c531c149b9921105a118766bb86e88c27339c32e8b8e80bb01746c786130c5218746ac46139b1e35842ed8d8f0c25361e029807e9417282c791824521d934ce95b85ec958f173c92c4a938d3a15647274a9185be08a452a93f9270a398a542c3611895271618e831515b519a62ac8668931714542744669823e393a311c46f08662242300d40b152517fe04a847522ad17f624b91fa8bdf41cc817813f1e7d17560d591328b433d042d08ff7029a3b622d0c14702823afa17bc6ad0d760bda179c2f31de1134e25784d28a4f0b1474e45078c9619a227dc6610bdd124e12782bb062e0c32235c21505a1114e98985590aaa345a191cd332322345a175c66308a5089e21c90b880e31c0c0cd406381e236d202ec9c51bd2188c667400f9efe003c031403b88ce08c2007cf3300e217cc007805d00763dea02eceed001f01c42f98f8300ba3e340038069001e364c07f81011ef63e1c22e83c5044e3ddc30082431eea3df4029927b03ee0b7c01c85ff1cc60d4c1b38f8107623e1497a8f4a844f03440038f6480e3001c0388f77044e03447b242279f0601c47bb85f9044e00ee7c1805d1f1a001c7cf8f7300d200ec09a824d1f0e03747c28a8508ba0f1423c83591f160ec42c792f50fe6122c74d829780aa47fa038c22d23da00847ba8f2723fd017602e85f51f05017602e8f77047a13ea02ec071246647b402e40718cce001c034800f0c0e01c402981f7007209e62ea85b480e3199c3038f7500ba01c4792405d80ba3e1c8f38f751f0611ac7c083bf06aa0ec43e8930b0202001c01d8f791e5207cc74f846f1f0a0acc131900480bb2a447bd89c1052e3e247c18a911ef60f143448a851f3e3dcc1f38f81033a0bac97a8f8b0fe6017413c42979f060f143448a8508d63e7c7b985071d8509e67538f84849b11dc7b1419d88ba0eec5634135820e4d3a031cf7700763c14195400f807600b401380351f06018c7b8800f08b211a4231845d1f163e147c38539081a124c178400f801e3e2c0ce80631ee23e0c7028f6f003e009c09a8f7b09123e1c1268f73000a489c750424d826a3c747bd41359f7200cc09a822a83ff161c245419d804e00b401d80df150a03742388f86801f003c7bb8033033a07fc29385f3045907fe0848e051ede06740d4829703fe4b820cec00f1eee0b54702857100c63dc408d80331d8e08ba007c00f049a3dfa007cf83033a3e342fe8e051ede06a414b81090a4e003c970424d847a3dec01d82d50b41067611e8f7b1c0a3dbc0d48297021200ec78d81ff25c2067416a8f731efe0cfc19141ff8066022c784419d847a3dec78d8e051ede06a414b81091cd64b846e982d5208a3dfa031cf7f00c63dec0ff8f771f0609347bf803b25de02247028f6f034a018c7bd8f5104f1018e7058f8d1c0a3dbc0448f83052e009c016803b1e36018c06e8f630206041c7508f731f0e050c22e898a80c7382c7c68e051ede06940448f8300c60a5c22c847708e606747c28f870fb20d646c383ae849b093479e45a18b423df2705c1ff1eee089c7be8f7f208a3e0c23581ff1eee17f47028f6f034a022414b810905aa4b84293cf831c0a3dbc0848027005a00ec06f8a8501ba3e1c238846f1f16382c7c241ff82aa07fc7028033045e0b2425d811c84f3042414b92e083ff3e0c013802d007607fc22c845d0a4e03720ffce0502aa3e3c78d8f6f034a0224031829704f248640ff82fa9f1f4ee41e086030d6e04720ffc03303fd3cce11f8ea09c0b00b47998e051eca3dda799c0d11efe38147bb823d1ef63ccc15b4f65807608f411f8f7b1ec63a8279ec23b1d413c6e013802d0076037c54280dd08e63e1a784c2611ef138167848e048a4f3e1c08381010a4d3816019822a852f0a5c019822b026a0a5a6c3c3c71e7a3a822ffc5ff27690a5e7bb82971f1e3de215cc1a305710fb62be926e85d73e0c2fa8f8306aa11741dc83b125ea1fcc344885880bb025401d84751ec6025423a8d871f1a3c6c7b98f831f0211ec01d8d931d420fb470285f30bfa3ddc8f68e9f00ba08c411680331eca500c1758f6e9c0b11745428e049e3711ec01d8f9f02060fb42d38f1b03d9361e23a8f831f0211ec01d8f6307da361c78e8f729b0f00ec23a8f631d4211745428d870be63816702814309c23dba829c5250af5411601d85a0a01703a40a78076a00b0a649d04a8581da03c45424f978776366240dc6170a1900ee01d8f771f2e206a7dcc23d1eed3e5e01d823f1eed3d7618a925a9ea303bc0758a859ee63e7c75041359e0a3dfa01dc03b1ede033c09a8ea123fe0084784822a826b))) (q (ReplayFast.packedGroup 6 0x3ba60488ee8961f1c5c2e04a29961e18ac514863519812c3e58793ed199d2c3e3138a2894ab34e42ba8d4a8c7f04dc6c34535810e02347d043098a6a11d49cf42f7a1c6108c7d8415782ae4cb216fc66b0c7d04de0fb822d026e1cac93d4137a4f642b40fb82f703c23e4409b847b059607c416f812900a6082c03486d9060247fc13480cb07d641cc81e84bd0a2a1adc2e78de91e4a3a3c184815514aa0a2c2b88ffd0152192481f8b4116621214587503f9f6a40fc8408af4a10b0a8c1548ba6a10331d46028c69191a325418c882ca07f411418e9081207d411636086c31a3940fe60f8c2d188620b4626503da15a07dc17b81e10596014c03491bd15721af47928a549ffb198c0f082691ff9029622d841d0916498c0524fc5a68635aa7d3c51b0fd13e4609b90ad05ee0b2c16f805300d249ec8ff80cb03ee11ec0948fa707d613cc7c88e8e9f4f1acc35b84bc9f2315c43994ab9a37a136252ac2f70e0a3f1446e9044897f1954a02413780a647fc08080cb24f61b6416a90ad03ee0bdc1658a5503e217cc16f83b900d241cc25e85cf114e0c2486d8109034204dc3b387d9097e40f41d9903e897f014c8ff810124f604a455c44bda2da443a227c4c51b690fee262804d06fd0f0625f84bd00710b7e7d3927b05be0d9e18092d885bf09a402991ff03c249ec06891ed0db241cc16f81f706ce09842078f530612198c145436786ce451216fcf9124f60f0416f8a5500a647fc8f68101019609a417b81f700d2113c03c83fb25f200e408d8e3b210a340c67ac62b19e94216318862719ed3e46029934500d2014c8ff80cb23da49ec1e082df1bd21b643014de98d6e42121fdc3fb1bd2422c7c850ada49249ea1e0c053268a0f02845c42321150f068f683c1059d424e33185fc85ef49ec16082cf000e014c8ff91ed1f4e49ec03480d107ce295417b50738d624d143014a91863a279217bc6d91d5240b454882f69f4f49ec7d3924895730b5413182692492295455c502f991618ac64b446188c21a342484ffda6b60a2a7ecc55d0e2612dc369857d1cdf424c2754e4f8892384206ac0d51e71361623b840e90d3022443445ef896e13aa08ccffd0ab2155c587400b859e0b140059249230206e409d400b801639bc8ae92491c9e0b4a072ce1305a5002e169902f1fb201146c290730216444c08c8263059e0b1400590ad02fe39bc8ae80e50bdd39be7378d848233361408c915d1cdf4aec8c0411983f23f648178d852226452c737817f215a002c08c82ce9cdf099c072902f008a41cc08585ef81421d0c3ac812103e217ba6c2d02f20e6434c889924905a60b3c35d86af1b0a3f64709915d1c9f09a48848f3e9b0b068409e810b1cde01140c080e302424a743ac832d0e861e1405080a327fa075c1318e4f0aa636148f14e719ce2064a889d18122260b3c16282d322623ffe0c9819b0ac63ffa898cf7722ba492493d823d2239444e924911322a64602889c2d3222607c479f511385a649248c0833f22ba442611d927b2239441e1e691889ce3269c7c64d85821603940228e7102421d643a180a104ce4f948a544a5820e129260dcd8518364f3a876c1c92639439e35786b90c092de65bc8cf70cba2e6a5bcc65b0cb22de2872d257173619446af50d588ee24c2868d2810ee93afe75f83309c7b1b04329852c9b5336a49a649078a26134a2b9c7ab10160c3c35291ca83eb0aec8e08e3d24ea213c42b813d0346042c70087ab0f824b948dd935d065e1e14045829102f2241c07781f50ae6075a864cec1028e3fe2855c08f050d429609c811ca12717040d69092a13b15640ae84ab04ab09549ae47e9895e1fa2849d13103ca17027fdc5551ff5421608e88a6a103217498893250d3e3dfa56ccc170aaa2b6283fc1cd102d41e60e88aa49fbb07345524ae795ce15642a88aea99a713fc6694e099aae13e46944ab99fba382483c4aad955a2abc3268ab8955b194c3258aaca0eb2a9c53f81cd14913816702854282f7067c0bd490b8a96242a6fcc1d11bf13b0e0788ec29f37192c7cd42718ca209c26d9c1b11b653e060198f809b0b118c6c24eef820e3bba79ec7171e793e5e22e8f96a0df198c200504580a60c22126c09504993fde0d69322871315ac1c44ed781c23b5a7dcc6d7247d095e23782569f3f05049ea4f9982f24f32744c5111d113bf63898efc9f1f021c7cc4f8d83664a1a7c5c6a90d62182433e4f8981f650327c3c2c1255907be1dd81ee9b07042c6c1482d8cb220b27c2c64b21c93e0e32b92a29f03007c90a413189e604c27bfc315061d23d637888f4917f159c45f4e498aa639227bec58725a13dee2a591a881ef03dc708485381ee214a0bdc0e302f53de60d293e89eef09fc9454f7584ce4faa771c3bf1dc5375e3568dd6883f218c8428811083e14aa6fccaa51bf23a9a6ffc1cd1bfd00762a9801c9ee71b4c28986e69ee310fc6e04f6f8aea1652494c1cd12513dae2e793510c053d960e884f9210126b638b8569135a39ca7b1c569246d3d4636b8f6a9e9707245524f418e1a48c434846698d8619a2273c6d7095e139a79ec56928213cce18e93c49253494c49488169e53186c57f4f279e4e359c33a8d689e4f19ac3378d6482eb05d479c4eef88e6129217ac2f50275160e2c18eee84ef0c7c04f855b23a609da651c6c10d86) (q (ReplayFast.packedGroup 6 0x4272014c05f038214ac43c82370052227c06a85710aea228c25b86e281ab1b1c2534029846e14ac43c85050e6600a42958879046e141402f81c11d4e215441391d9137a213c3d589450ae2185c48f842701aa0aec0aa86f7061d00a62958879046e14140e3805f0382030c035801b0052154427b86c71d4e129c42a85710aea209c2ce8617124612dc27886af059e0b441a387071236198c3a546178ae2182e0e382ff12f113de29588790aa208dc02f81c10d96129c06ac52b10f215c406b82d5065608dc282806d00d2468c33380d5230e18344a5822520ee210c78b40d58a5621e411b8505238221343cf80d705aa0cac365806905760b6c06a82370a5621e428291c1109a1e7c3658fbf2346199c02f8571038e030c1a387070c922f7c18b852b018601b4015801b230e18344818f0308fe13da11bc1c700be0704295887900d622dc4ea84f90aa208dc17f89390d9e264c2b8857513de12dc27886d7146e186c513423780be030c036806b046e182c49c4237838e030c06b80cd00da01a416a832b222a3ce411b823b21f64ad48ad41d380da01ac835858f20d1017e29588790b4216ec279861700be04b48c381d3200216562ba806d0c3e44b44f041d380d612dc27886d70c3e468c0e98a20825b035c036806b00d224e4800857513de12dc278832b0dae289c11290c520c6050c78b405f8a5621e42d085bb09e6185c1dc80d700d2017c2b8832b0e66220449c89d512ae154415d86cf24a61654053886f10e221d409687fb0f46209c3858597039e050c7a4845d0e520d6a44bc33d0e0d1c2e15d822305b10d6e7cb891706b6131a30bc8b7113e185c44546e380d607d627886d703e9185e8e0884f101601ac0ca81551ef6228c25b861f13c622b42b88ec68b7714ac7f485710b7622dc44f81310e6516ee29588791166141427c89d48b43071c17f89408a57071c29582ff0b4114ae29585ba8c17375c99e93928b7724cc31889388a5725bc28a86e30ae2071c38b806b112e237c305902d0afa16ec51b89ef13aa1b3c2558617117e12644db870b10de202c29583f91461185e03686670cde183451345bb89fe273c30b85bb138d237e37185ab00d20fca44bc6e300d2225c459c06b00d23b2a371c5151fd1168628a86e30b4222cc30b85bb1159168603580690b41225e2d583f28dc701ac03485a1116d182e2b289fd0c164fc2356c77d03150abe2af8fec83a719ac50d41c7808203340368069003600a435682af04a6257410e86e3112e071c46f89f903a5225e03480cd0d5a0abc036890f112e01ac5158ebd027a08f44fa41c7931e071c356806d00d2033415782530052006c10e895d0186035c99185b114060fbc2f38706931f1b8c4bac04111bf267c318899a8dc71ab406682af05ba2572356c0cd00da01a415b86ad0dc625d4507890f11be18ac51b48df819a0adc4ae80411336030c06b806d00d238d429081e5280e237c4beca2b030228924aec89712ba035c066806d00d221e40f681d1145525d60368069019a0adc10b82528dc71ab40368069019a0adc129821712ba0aa40368069019a0adc44b80c301ae01ac75e897d145618c40f681e51c6a2852356c1c700821c0438286610cc61b8c4c78a0f0d5a18c450a46e392ba25f415489d88d5b25d435686e309aa383a4ecc6150c5628848038a3692fb01a406682b700da225c02080d700d63af451581ed0c4e1854315899b14424c6451b49758056006c98b86e70a3e13da44bc1c7112e25d44be8307116e1b6c4ec8571140e13cc39949d9838e225c4ba897d060e0b0445b88791fd2461c27988f50e6615d4451497d856a15c47f9497585ba25be4598631116d245e22e83ae911f1aec26c486b8cc237322ddc06b205a46122bbc0af0cc60a3a27bc3a9231d0eb67568334817b02f403b41c792de071c44f89170a220eb20e3c96f10d622dc4b78917038e21e40358515205a0a6e8c281f592fa22b20e9c0c300d200ac00d83f307e2125c2d985e70751071e4a081c709ee161c4ae896f01ae0334036806903da222c8618ef7238225d442b41c789ee25744b781d3038e222c8e0884f109a1fec8e1879f0536223c18a81f50e650a6e4b7888b0aa2245c1dc80d700d21324352832924a63acc2bb922b1e720a6c2dd917c9323068c0eb497d8c2e22ca4bcc06d00d6375c747496f80d225bc4ae891700d60bcc28a887903a23bdc036823f1e1125d63e0823b066925be06b80cd03da245c03485151fd236cc1f94967a39a4fd248bc91712834cf4035806d1bae030c9c94917922e01ac03485a1112d245e4b381c110d63e8c02089170d962574279924710ae1f04552894092cf035c0358069112e0ca40ba486b93b24b6406b83290082259c036898f13fe21aa4b3c9670082266a435c86b1321259e80380410c1e2642296c54f0a5925764ae806b12f23f1c43c903f0a3225f44ba85710aea259c25b84f10dae25ba4bac9791f8e40fc279895d0a3225d281fc06b1fd240b4503903f27513f1e4bc895d0a2a41ca4bac97d0d8e491c42691c31f8e25d2839c06b205a40fc16e897ca07f46144b7c61712dd40f618b831915913ff635c86af0d6a1aec49086089f63016c6ee4fa1872239f2504c3930a3e1b9c38087031411136e2b684da9ccb1aac356851f1cc9174e11785d303ee17aa7c8d35b050d) (ReplayFast.packedGroup 6 0x119c4e389cf85823a724e3c2b104a526f611491ed1b7608a410082d092eb18c430f8d210aa2353a2f6cd630ca22e7a21fc6350dba332430f8cc68453247c21f8975026f173c36c8007137e08a409b84f71ed63c6209bc1370bd925d648f93bb123e173c36e82c111ea25d44ad86fd0bd2261c9db83990e56104c15893b092eb173c003852309ea26dc6c38974936f119c9b749ad8c62317221fc91f135a1b7421f8f531f8a128a4d6c4731ad510fe2e7849d0cbe39f421f839923ce148c27a87d30e561d3a489c51507e5027604e83cd078a244c76449ab800e13dc31c85e8933f18fc4df499b948a07240e68aa2931f1b6c2578940930f361c9d285f092f30ad42e885a092eb1f4c2d0496f8aae38824aec5510aa6335a4abd23526e1252e32c9364928b155c6874583896e160a01bc03704bd180630f860092831af437f84d489631bc425886bc87df07447b34137826e0fba49cc31b16a524ce2a58551185d126e24d91fe923f18ac36e8a290c62247c28a89331a6e24e44d18d1a92732abc27f8e4d109e0b043fd82d1088a0dac1f583f109362b7a499c57d208509de32e827692470a8c53e491fa62a18c448f872b1915247e5578df9188124762b693089237154c2a88cd491c71954471490b880234da190c32101b9240e32b82a7280923b66978559165123a618e901691cb12e439448df89fe2a2a46bc0ab0749230609e91468ae70c649e0857502ba15cc43748b7842a00e22f7c57d0bdd22ce2b385c6915f04f42664827904e36f2456c155084f158c21348a7815e15bc0cb48a38aea403a44fd09724ce15c40aa891c91371c648ee488f8e2e4da2445c15527591e7e0f189c30f3e3cf20e1c56f03852226140887990f23302404c8090a61220e257872891032b342aa8bbc89b313642ad85551931136657d855315ed12ce26c8069096a12cc10a820f007121e6140864b197d21c606880db03c901ae0358198909b093c7ae40d781ae2fec18d8b4c90872a748a441b5836a45fa413c6bb25c502de07c80b68037006c55c47e180363ba21e0c01b07811ea600d8de8897b006c25e479f803626b2374c01b0dd113ee00d84fa8bff006c2ff474b8036374a399c01b114d1ca600d930e8c53006c314470b803637f2371c01b1cc5096600d8258826b006c09a463b80364e2231cc01b1c89185e00d93c884d7006c135460b80363e1a2ddc01b115d168600d8ed88b3b006c9bd459780364dca2cac01b26e9164600d91c68a57006c72f44f780362222253c01b11d1122600d9158871f006c5234373803645aa1adc01b0f510cde00d8da284bb006c12e432b8036122215ac01b23c1037600d80dc8537006c8e44039803600e2145c01b2379071e18e81c9066d03566678c9f01aa071c65d42818c9a194c66541f5862e38820e9d03b0d3a38820e3c485234d070e05785c503320fd4879416182ba242c73a935c82bf198c057828c82630c5c9d3412da5820a2a06cc15f02c21f8206bc317062a2d6206acca906e6330a066ca9d11d9030e92f859c80d74a240cd40418cbe47ea00dc1c700360c1400d809b0082006c15a857110f2030c03586d3130d030e0e3801b0e2a18e2036c57113c5009e32f8724803725d4013852b10f2035c066801b116e01b44f7855f0ac627540f388e50396047c4f9406d8b42006c49c86cf004e151c295887901b2035c29285750b0a3fa4279806d0382264a036c52b003622dc43c80d901ae14942c285a10259006e2d080270a8e14ac43c801b00da14147538855104e165c93480c30ac60352061c1c101b2035c2c2900080db036406b806d0b0a3fa427984f680db1b1c2a388790abe158444f889b0262412c8db401b8a5621e403585710aea006c45184b703e9006e2958879004e3a9c42a8827109e1fec28285710a8e01ac7f4851100da158425b856309e21b5c30f801b019a02cc4e389ab11ae072c08f859d0c76003a036c571230e1652034c88f05a100ae16886bb27e900a616886bb09a9009e013852b0a220364066806907e20fcc1c784a2804f00a4295887901ae0334013918703ce182c01582cf0186070c0e9828100da0a6c45b406d80da01ac03481cb027a3b54112918511ad0a0646081cb1115074e0368069038e3be419c8a2a8387030c014802700d63fa430584f30a5621e41dc803f03a603b4140858f0292164445b8883113e222c03b81c323821cd442792bf25ae1fec780835b21110a0601480270c16030c0e980cd0a56035c0f3806d047e432c036806b209e431c0d4810b027e4cb490c89b283a7033429580d703ce01b40e9823f21960ee4036806b209e431c0d4810b027e11a40ab861f116d074e01f8fe909e6461c035852b10f20ee403680e9029222dc441888b00ee15540e186cb0e6a46dc95f92d71e020a040e9906707c611a46cc90648503461472840c3804e00ac16782d1038e030c066806d00d2243c1408dc0805701ac8a74027838e1cac29580d901ae161425b85710052009c1958e050056185c014852b019a035c0f38879038e030c2dd8dc109e64f844e984f7094d185e2b880d7005214ac43c80cd00da01a40f385bb09e6035425384f7039628aa27bc9e31115129e2aa88b71272072c11bc6cf1325035647289e3118100ae0e380d7019a1c0401582b303ce0d3a015c0d90056198c207405f8632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b749f881d3015218c45ce8b350a0a3ad4427806d8c561b5c09b86cb0d7e310418b831917322b4448e8d1b0e8a01b469b47459ffa1b5c255874505a2172410791fc80db01b450746018a2a2bda2eec2130585100611588ec815318c40e985dd123a1002015c02b27ea086c30040298a3615b441380291b7a3e9c38b81e327661acc5018707015221b2392c57d141d17b65168e1f142110062ee8137000e1b742008b7727e22ae45ce86cb09fe1c9459a85511d6a17b47108649172e18ac0578e3f095212ac69b86f11d2a3ff423587288e4b17745ce84ff03a614542f6849712263f8407a80fd1c0d17b655c86cb19e625bc67a440183a610047a98725045212542f693bb1c4204dc35f869b0d962fd45a58baf13ea482a42ac27f14391c9609b84010dba3ff497185dd03c6074c200890b0dae0be2200d2a715462c5c27f86cb0bda10044ba8e2088032a8c58b86cb09fe074c09b80070dba17b4710855710aa0e4473e8e9b0cbe1ac42e887250801242e2b489f31c3623743548f6b121527ce0f18b4d27763d4c2f38e07016a03ec997490b96220f8c79e48558c3e33ea2eec5dd10aa3a240e944d7851614441c984d690ab17742f681d30d8e21545248b1b159a13fc7a989f31c41215636385dd0bda215448593db254d242e2ee8857826e1cba42ac5dd026e2c5c397c8ed03ef08ac0fb82c28bdb074c39788570bda085c74d472f9ea64eec5ba45dd973a2b442ee872f03a620962b293088e5f2ae436581d3166a15542828e211b3a33ca273c51109cd17765568b7b15a22ddc5ce84ff15721b2c08f86dd27e217748e088250e2e213c42a8b350ff61dac0e59269099205442b884a902523b1a2eec11f23821cbc42787fb099a38843248cf30bba242a556c6c70dba40bc5688b77155a13fc5cec62b155d2ab62ac8e21248e2ab442a811f03921dac0a982471ecd2dee568855916ef18ac68d4b4d84362b1a59ac62b1a912b363188acc962f187c55a4af7896e15f48094ad18c562cd200cc0190f9a0dfa567cacf0aa215645954acf9a22155458b4a478a922c2a4f9c9f3148d2b3630f8b3a954704dc5514ab9826e18ac5f64aa7954e2c6c2aa8d14954f15442ac8b2e9547187c5f84a4799b6156c58d4a378a223a12518c6bb0d5e248487349ab842626aa513cc810aa231ba4a2c4ab25e1246e48d894519d1288618b8c00943f0e541c2859c942b28545e48557179d286e5f3855117a528562a98551178d283e2c184b7210e42d2503c6bb268d27be2ce82ce8d4327bc5e78555159d0b0e16182d08bc31a842f048ed8dae26fa21fcd2f11da343a0e9c1d3087d27d633392ce83a71b740e993bb14511806109828a83a727d40e986dd0c0228a226ac56d1fa200a426a84b5056918062b685cf026e001c2578e8327ea26542cb8ffd0c02256a4fac1d30c6a1b7451489ad13ea18c464e855b160527d631a81d3141e27d436589ff140e3882507c63116da0c7c5814a07826e1b7451485cf09e612bc91693a51ffa256c37e8601209127d631a89f4938f271c586854d1649271e2ad854f19c926b62e789c6804b009476248dfa2f2441c79f41f5a1e20d3a0e9c9e32776074c31a928483a7278c2e7863503ea074c46f84ff232d237e4d689ff026e237c3188bc316da32742ab8e9891bf1b7409b800713a6100618385ba83a718d40fa89e3026e47d4824865f0c620dac4ff88df03a507d631881370c6a2f0c4f186cb0b9e237c503871716da27fc923884f0ff6100464e855703e9100632f8e7d08020dac2228cb0940f2db44ff8f5b197215440fac1f5181d27867fe82d083a7074c2ab8cff16ee2f2c63389e11839074e0e98a07062a0c6c5aa4a0796c60c5c60149ff93fe332c3288b6c93eb04dc4fa4a039ec629349d949ff8c96195c5b549f58c622f0a4f9c5590aae2c324f7c55915a1278e36e8a2893c3093c50f49d98cc2085c2f849d59efa2dec2a58b8693a70e2c73e45ed8c3e17b24aec057033517b64ae85ec90af187c42b8d630c9e33ea4e3c3991cf926de7eb83aa87830f0429e49878cc2386a4aec64b0cae2e7248fcaa70aa22a5242bc64b0caa33e22f7c95d19d6155c6884495892a34542a98cda892b15446774229a81234542828a94826f08a44d1891f092a198432f8649026e001c2f784670c62187c6908ab5173e33ec64786c709fe0c6c4b745ef8dfa178c2d04495826e10fc114891f0d7e1b6c28a86310c3e348455a86c709fe491c42793770ff6215c10b821304362e7c4d581390e56358c2f78c8f0ca2125469e831b278e33ea42bc5150bd617c435b836b118a11142be8d3c826f247c36e81370dfa173c00385a1136d04de48f8229026e247c82480070b9e4eec4c385a10c0307e43b786310c6a332c607824f16d912561c8849707d504de09b8d6b092a1a0217cd1f505f20f8c1f7d0490e0a1c047b585c285f3412438287011ed61702114c91f045210fc7448229123e18044e382170c62187c6a78b9f05f20bfc7268ab5191e3cb442b42f9938e247c11483ef0c7e0be24e3c22908ce18c430f8d4f156a323c6fc8c46937b187c5cf43ef845210fc48f83ef1d1218021f7c229123e26f44e382170c62187c6a78b9f0d8e274c17f8ab5191e0a8c18d83ee93a7247c17cc43f0436084c16080070db60be409c89790dfa26aa4e3c91f137a) (ReplayFast.packedGroup 6 0x2d121fecdab006a0ff20b9cf95006a104a04ec0b906862c2c18282ff013a225c0b984350c521134295865f004e0e742ee84f5058a37042918127089232f43ac8a131e522c0a21ac43708690e8659a867d141505ce2208f70813b18a40e9809c8213085c35c9136813b042444b862901720d0c5858305110a2394165821b0426179c0938dc109a248a429185a50aba05cc9ab809d0c6a0e82472c1090c5202e41a18b0b060a0bfc6e8806905a20b0c29186af04560fbc468c67d00da2bda44bc62913b202e4314886504262c2c165821b024e0c146e88b4a90cb34cc314410996160c14314810909c60b2c10d82130edb049c5b94759953a14cc27444e385fe0e9e4ba82d082130e9c31480b902121c149c182171ba10e9e1d381f5161618a469982cb0426086c093830526ad0e9e3148d33042e374405c4109962e127205cc2ff16ea02e43c5927b047a1db206ac05b074d02e605c8b7505962c2c18282ff0c52086c1098e79004e049c29184f51bb603549ab83cd22e1035679a823d1e4102e606a89a301720cec31481090dfa1ac4468807882132dd431482130436035405c81df05962c2c182812702122dcc2d88e1b0bce2d2a0facb2d07c20f541ed8f56821316dc4f685e726ae3d846fa910481732dd43148217060a0b2c17f927b043602e40fa8b0b0426049c9ab806d074225f448740d5860a042429180d516564d5a06ac3050212148c27a87d316ea0b2c58580d50436084c093c5cf03b1035618281090a4613d424e80d482132dd4182810906760d1c90f8865024e138c9ab80250bce4fe4472870689c7049c182805c824f2dd417f810905960c1490f833b24f63ee46b6895b145104262578b7505962c2c18286290436085c05c81f512b61d642f2838d0d7a0ad40849357112e0d3c3818e8309c6049a44bc30516ea18a416581f512b61d649ab85e7093a225c472c4d119791d665ba8629042e086c05c82cb03ea256c1828e8509e61274012867d166a468c58243a18c422cf20fac6fb03e903561d080d483b33c7c4728038824f0bfc5ba8ddb09820c141968b7709be1274093890f144a28ac03a8181149218c45254127921e28945158181008a049c3aa875925ae1e147008ee503b23b825bbce7f197a13a495991e8899f042c2674b7585fe0b0c115825296e732f49ab4629860a28a2034c62900d1035659680d4951b01c47ff834e93c72a2c3188a8c81ab278c24e80d4965b2cb41e883d91ed12dbe6678c9f090a32ea5a7c20d04ed2c166668b6f193e2c1466782a5013e19ac7e943c7878e3c525a5c02526ad2d1637e85e8966b3cac66245f7966a17dc2fc918c966b44642fa9122878f44641e3911c965b469c1ef8f5881330c14a0c809893db16cc4f6461f950e187c54643a7a61a0e9a595c49d19792ca612c836104260e9a1a6c33f0699003e01f803d001d2c6602d82d2962f1c5c1a193e30b8311c42e04b0b85fe227257bcf2714152bb66c382d295a3198c0ad4acd849e2e124d7c5590a962c9a1a8c4811a05058618c8160869b0d4478d834c80171274005456b9a16153c58d401b80361d6a108c5530a9a156c58f401b935e0e642b5865f1fa23ebc02b801b042202c406880fb1896113255cc54f0a9a2c2a556cb2b0a9e34b2551ce5b0e6618ea550d29702bd2a4e5a2855116910e6e1cd85510ab22cb24dec9bd0aae15446764a658126023c96944458ca6351a0e1c1c30889274e049808f051924e64808f148993274c18a8938873f132495e854b1a5501a67e88069073e1652523c55716e528862a98c12939b083c2ca42af87320aba374c6e92132085c4e68e9d1fa20e7c2ce452b909e0ad429549d394422d7a1c4c389059d259e4b389d292b7173c4ad4a3f839224ca50ecd8726dd281e3578a038a46281a4fad27f0aed259e4b38fb7071a16ea11dc23b22b527ce618826b05d5274e1698fb112cd26f666c85531a2525d63578a0692df291c584493395e6074459747458e8a2a847688c808c171acc305446181e61182489c5171fb11d2e0708f74805f00bc3a5482781e2209a0ecc0f103b1001607480048a57213c29545978b2e00ae7db802a92171c5c7b144d59f6e1352082c1051b6521fe01a8f8090af1bfc0cd484f8ba2274a29ac0890a691afe35f9044905b1a4c5494793834e1e4a305c6b70c151d2e010874a8af7068c2bd4757829a1d5a031c1a300c5209e22e8d9a83b3068c0ec4723811a1c8a412c55710591ba684c86e889f7426427d45bb8b760b4a3a2caed1486074459446dd8dba2d6c18b8bfc8dbb0c6c18a8b4e8d8f1b1c18e8315147d1b1e520831914c9165e7db85968a0b1b5c25785111b5502a60548de089ff2fa42a88bd48737344c2aa8b1887131aec1c4839a899b2f442a88be487370e6c2ce428b93aa0a2c846824f12650a2e145824f1842152461144c9a57a343a145cd091a2502a61ca828b10fd01b603680a903a7198410b85eb0d723a72054c0a90992074c18b86312449132642b806c89530fc424dcd7b07d5074e31889bc80db04dc28286310d8e074c36e93f101522e7424d802916ee13fc923806d109d126e37b8ad1173a04dc36e93f10d8e145436b882516ee047c27f9247109e1fec26484cd09520dac6d5932f2662007c24d406d80da2ae2282c5050c622ae20e1c36b03851b2e9b583aa8a0b)) (q (ReplayFast.packedGroup 6 0x41b40a18f2e975f4db4864814d02823b6a5a5c19b169606625ccc26901022e6416880cf01fa158c9af4b9f8e26474248cc91908192e7632f91ce973309a48d2808096f7361c9d28d3296ef1c0c038819903564f725bad11908d244825b9c2171b752dc633e87de96df11d42c244bd8cc24f0a01cc591007212f4149850e948f291c8ec4b4b83564eaa523d24b2081190636d86408a1f0b245a544d38a1e134a1fbcf2707ed17362e68e42873b15d4655438b87160e742c8494b8d82252a504cd570aa234a2406cd270aa235521b5cc3105d60dac1fa880c92df321c2a88c728c830b249de4437870617121fecc750aa232221a8c641148e2df21a6c3fd1aae0d446674205840a10da108c21112de28241a64b2ba33e2caa5a7cc710aa232125a5c4bb21492d162ab8c6c965b024c8554b2b98d615246364857815e1c5c8e881e310ad2c5e54e84ea96174cfc09a8dc705d52c160ae8f7a95ef2bdc2a4854f165d2bde698855516492bd646082da89970dd426543f78ae20fda56ec2a5169d25be108896e95730b047fe4975858225d2504c5491571266e7328a0881b3022406c426d8caa09b2404c54f10110ae607882b88b8f0cb44cd446d854a09da14fc29f0f15043e236810e878309ac1e040a581ce02922e0c5c10b8d2b6632e8ce4959b1adc9fa4ac180f20ce41764abf83c615a40ca4aa9872647d2546c55b08552a160db80dc846b43ec88a823522b5292e28a890a944b2b7456c4a13972615445c1436386c626ba507cecd1aa5281e2798ea89407189c5a049f78cbe17aa46fc36311bd27b618e8ffa915f421464b9085115d27a667b8d3907f2357a4e6c31b1fc526be0fd8dce92fb35dc8d644b39f6e12cc1ca8385139a00e242acd510c36355a320c5530aa22dc2226d28d10521b0c34a8d27089a190202bc05710a900a6014802a89ab144426a490f862a499a472ccf119ba13e454748df9d5e0b42457c2a516c91ea6627862718851e9635c87a8855f08bc6ed940080370abc00d476b82a21dac3d248a59a962cdc0e68c8c912f1b5c50747258e4a2bd418c8c04910b3a8c3268edc90cb2cdc2aa8d4a8fa70c3c61e476d967a156c67e42cd859a340a26ec4dd1abd1d6668e84f91a951c9618e831515c51abe2428dfe8c6b050c7f8456b8ad615642a58b248c5312144f4461f8aa230da2f3cc3d0aa230aa2f1cc010aa22ff22eec557184516969658d310a9634522cdc6590df1043e08787928187074406143a7874e166c0e88b308b3b3be409f90548b372a041d38af48aff02bc1c190928a571fec4574523a0663d1c0a490d689c7325418e8b3e89bf2aec3358abc86e30dc452544a589a2129226ecc43049e2e6a268c3170636301225cc4b920ad12965ab831516c911366938acd1859112637889f68883325c18a8c4e87130e246b086530cb2340a21bd417051110d64d78d0d0a9e2c721fed1b516dd0fb68b3823d22550e9e0e581c919110e2632a865319ed0dc655481cd15010d362aa8cde86931b043618d1a868b382455e42cd86ea34a2132c7030692065a12fc6570cb63582034cba71ad2313c6ab8bf90cda34a2015c02b04be01a438b8aed01020bfc06780fd01fe404212fc02b03eb1ad46c382d080d307d40158d8700fe0084040890101fe0b4435d86af050e097c06780fd003e2a346f18023020203449d28b0b060a18a403493f709ea148c207826514262b0455f837115850a1e94b828683eb2bb4015417385a608544f740b9862e35c49a9402b80564b6c395802b0172026c0b981f5042e28a20fac02b03ea05cc93d933683eb00ac05c8717069a00ac05c8717114905ce01582cd0d5e1aec4908da6817300ac428872b0171049e81e8e0b15c502e609380b902e6376c0158a29042e148c9ab8cbd266e38942524173824e00ac50382cc824f049c01580310711049e395802b10a200ac05c812726ad02e605c802b0dae280c16740b9805600c416982cf058a02e45144127893a237a05cc2b5276e1c147e8409d8842306a015c2ff013a00ac09380b90672075205cc0b9111d049e093802b013a0c140b985231cf228a20b9d25109ea1f4a093c02b05fe1bc435986a902e601e419c80b98f164d2c99c402b860a02e40158027145100ae05c809d0ade2c2c18282ff0c52385c1a3802b07320e2c1ce852309ea16742cd819505a2110c54e82131d96049c65e861e8057197c2b7802b0a46065454e83ec8173027405c8343068a18a40fa83fd24520e9c2b48f031ba22c442bf857d272d0e9e04e80b9068a18a40fa83fd060a148c1d343fd8b2e179c6e643a7860a2c2c04e862903ea127417f92511a0a0e9c165821b0ed907d604e80b90c520d0c17f81d31ba207d45888569241215fc9d98195144625741fe43eda05a17a20dac01f07d902e604e82ff0c5202e40da8fe52412341411585e704a506d605c862916160c140da82cb0436084c2f281d926ae01b431986211acd06d6182809d0c52165c29184e2817318a404e82ff03ea078c2b48717111e48240ca8f03036a0ff416580b90bc6242c58884dd09be1af21fec2d10d5e1c9474941f5813a18a40158b0b060a148c24e88650596086c109812703ea4d5a05cd3fb2765027618282ff01720d0c1a28339013a1acc35486f10dfe01e40b983fd145210d4542842d0732170c29144358d62) (q (ReplayFast.packedGroup 6 0x5160a28c4882c30fe416f414580363244205820b02c22cf40a28ba1041a356c2cb92b71a461b0c6b382510aae27dc67e416182ee174c3b6866d0f721ab45d08d6702c238f46ad46ad8cda1ee43cb85d319fa006c64883150546197404f8275049e3592336c01b19220c549bf8d668ba74fc42e981611741174e205820b0036324418a8923041a1ee46ad875b1a46405c3288d6482c3006c64883151ace4dfc3dc86e91a46058480b440b828a2e8400d8c910546248c3dc879704e235921fbce572809080e0e5820282c3192c6b2401b803605160e993f0816f15247b7401b9ace05146a8801b19fa2e841fb8b3d013e05840158ab7054a072c2e98d5b072619b45f68e1d016e102c6cb466d88da082c69945d38d822b7200dc66d02c20fdc00d416187ee2cf40a28d510aaa2e8418f85d317e6348c3618d670cae0582336cd670c4e356a2ddc863023e072c35641618d9e3c9c966414580564fbc6ad89f91a46174c5f986cf07ee2cf45d08c4905762adc08f866d1a7e05840ae85bb26a60514957466da1ee15f46f5898a8b7705744558e3126a50fde5d083f7062e31221fbcba10cda16ec67e85d30052348c2ab86c30cba2fcc367884f07ee3cf2427c66d0f931454015466d9aa22e842e98bf300563594624866d123a348a365c9052781187648e802a8ba73c9c23382ff0ba63594624861d1742093c33e914c8c3b085c9f845d3a582119a2ddc1e30e2e22fc01545ad8a7236c2066c0cd23890e860458da4865318e473e42d78a521e4a11ac84f0b75051e04d806d199d026e0a38b030056317416e809b1971051e49781468137026c66086c1050227b20a3c2dd1972329c2a8802b05ba32e45458c5d03a2026c66086c1181e051c14089e4828f0c540a3409b81362a2a0a3c02b18b9026e04d8bc3005631746078325062a051c14e82b11b52085c3309049198d051e0158c5d0136051c8ad82a316da085c3309049055e08d204dc02b18ba051c5b98b6d05620a8c04d8cb903a243346b9915a85971b3c16c936b24a5080e27c8a46828f267418086d304061c0437d86e5028e173c82488dd0596084c78f86e2828f2dec5e18cc7074208942e9802b18ba2f0c54582d7028e44ac22b911085af0c9478b824121d5051e2d6938f028e0ca478b4147828e053c16b924d066916b68868f13028e16b482f43a19786331c1128a8b0056317410b8ddb1b0e2db415882a3203e44440a68f1284070c045e186cf005631743698a8b0dce2dec7b982dd09e6329c65c86c303a215444c9857519621bc425b861d04060e8410b8b6d166a44e230ec02b18ba173c9dd861d16da4124324929e81370c0404d46c990ee1f049bf45c78d9e1b2c16c4457a6660ada11fc2a31719003e007807683df3be411f90c4838b00ac183419d833a091c11f910c833b3cbc11e8f1681df019c046846325ed005e0e2819d01de005c0f78269048608f42e3863f224a306c8118fbd0302449c57784570d1e108c6be92630919171e87582e71489115e87e863f225107160ce801703de265451f82e7047a306a0cec19d002e07bc0e281e1147e0b9c60d8239182507160ce9167029640a20cec26915de265422b83b9038a078431f91651f9e457c8b0910d01e211742fc8bd3033a072c82c87d088af26545778269138245947e7915f2052108c38d874325ea3e5c8b041c5838a171c9b741c5802e0bfc0f74065847243d200bc1ef0b8e0c1c0e086c9069e1c0c380826900e2005c577899508ae01940e2863f05a23ff410041c5a24a3ef48869129204606043478423161901960f785c7060e005c57781c10d920d3c13480710e2e0194610813d047a40a2032c1c1153a13847d48065047a45942c79168802f07040f785c7060e1b241a7826900e21c5c51f8a9d1f5225d416880530c7e47fc60d8101002e01965988631165d005e06f81c1038a437c9108525002e40e42c99036802f01940a58fdf233642dc8b39199010e24b422e80168d93171c0f082d101fe47fc02a8d331ffa4fc20f7c2691faa038c6188aef132a46048bd8049084640ac38d87430e924bd43e487f70d9202046c380ff274607ba364c3b922fa0d5461745c78b8e1b24618d183029640aa364c5c7132a45ec3648101230209a461880ff27463f540f7c1ef22f91b262e382691faa30c487d91ff00aa45ec815814b23062bbc8c0917d06aa1b22618c5c725b2361a2e3c5c71862014c8ff863f2686181a618c30113c2171a60dd12b0296408a2e3cc1b0b8e14645cccd87173130be0ce837d0c1e123260dc30104d2306c2e34c21847a41b260ec4ed09d212dc9104c1b838228fc54e81928b8f0b742e34c13a1fe052c80e45c783823a7c2e34a45a03a04f482e45c7982629142e381cb1905304e30d8932947f28fc09e8145207128fe7fc814b20f524ce49981cb147e321a601d0cf047a4312146c70105624e3c1c7828c97fb2f5c2a88bea97e30fd46ef4bed9c06200c6d04be78a2a3cf25f2c6c320a12f7e52c824f14e52c3e2be855d161d1ed642d931b0f692f4e21191f103391bb636986ec90b7116c20c885a891b0eec2464bcba5ae4afc2348dc904f92f26142897c949f2f2452782a90546295a5adcbcb05520a945ad4bcb97060a8c6394bc9854a0a8c53f4bc7978e3cbc12290f4939b0a8c4e64bc78486091c7854143a19e) (ReplayFast.packedGroup 6 0x445c0b58417083a044207ec0f51e2a037c88f803d05d6402c39b8741020e4474211816a81eb446407a8fbb01be447c0238107223a040c88b80fd082e10743eb911a81fb041c88e80fd2186037c88f88270fe21d0407a839b1f75040e07e90c301ea3eec083911d08463e9441340df820e447406f911901f23eec08180ff2216099c88b84230d1e098210cc2190915099e4ca810284c3123410cc7f325ea3e5a081c0cb01a2011c88c81032186122414541039e2a041c081911c83f3426c088d3e7223503e607a80f90515040e270800520c1018e95f8f96808f041c88e9121008e163c86180fd1e2a040c10c4047a24244641c58fbb008e430c07e810300c60c8c88d406381fa3c54081910b020e447422f82eb01be018c24587f113ba1d043cc826304ce07e2031c107223a034420b8423073d011e0438067020e447422f82eb01be034402380630fde122c20b841d08460e7c88d404784c2041c88e845f05d6044478a80ff22160a4488183650fe61fc497a8741008e4f3c88d4047820e447415c8047258243a215cc417084636141b091168223068c083911d08be0bac06f80d102221fcc40c848b082e1074211911b222e414c498411180de0704175873902223b5a130d12304c2442c08190c300ce0bac083911d057219cc42c87f30cf20bac97a8f068573430c8918087020e44741758689057109860438067020e447422f82eb01be03440678e2f053a0a54346846105721fc43f790c30e821f6c43480fd13ba06a488a909b1e2a0c8c830803d2236044c1308417084604ec88b82ef20fa07ec12c438b81f20e2a1d1cd8522450e7e89f9116873703f40b590c2871703d499b436585d6041c788911c86a3053481043239e2a00f48858107223a0bac052826304ce07e44ee430582964082175c3b9020e44741e3911907764e9488b428ba66a442a138ceab008e098c13390e903f307e48814261814605dc8ba423589c24182083c1011e2a041c10cc247221505ae38d90208223430c78a81098292408204dc6c10ca6217200dc09b0222006c4b7409b8432026c0b5824f02120a8c7ae416b822205aa10cc5e70223026c084801b0222178c99482608223042404d82630a8e1bdc08882a71eba0cbc14587b90f56400c44593948223042415d809b08a60862084c1110136098c084823500360c9415884ff054e286c1279295228508d6088801b0745044600d809b04c60ac4088809b00362cac1518263051601b41388322822308d408885e70a8e4a4403683650c4e0e7c1c5861b05d508d611a839b0a8e4a44088816b0c360c141fe838b0c4e0d421fec13710190e6e04d82a30736044413186f100360ac412782710e32385c1fe843f14110ff6313849484e30c0494a9140846b151c9488111003625bc036862707fa289c18082348433006c5a741118222026c00d821905461bdc138820b1de2285419787b90f5612e2138c09b0036086415189bd0bba09c43a687bd14f912e600d8219013626f48c585dc803701b400d4453849e0c3221fc62b0b49006e57c8fb5141200ac30d801b1ea6189c21f430d8cd61bd437b830d1ab21ecc34d887707550d466a385511a310c166a685511a3d0bae6138551187109866148551187505ae69285511aa504265d485511755026e18284b9013604dc191409b8a8e4a441cd84b901361bc41a88109015e198c0e9844908a61adc35c86ab154207ec130888d04ca370c175816b12ba2a8c7f7445386a216042a3839b013604241a8929108a6074c18285830c2e22349ad860d27e112e618286f7097218ac5fe86cf101a0d9425e815526ba1ecc43b83ab141112f62a3839b06a204240578198897304240e98305092b01b421f439f8c3e3092084c109060b026c428830501350d4604d83510a8e334437881110e2a3c0c314891a822301b47da409b81360e7c088443f9a3a15446a5439f873601b47da866306461bc444d4365985a154461f4111813604260368b850aa22e5204dc09b275e490c5498a130dee4dfc3db91c324ca10fa04dc39f03a61bdc1b2809b144e169436781090aa20aa44db8d1882131b3c0e986f7055226dc6a3409b86ca189c4b781090dee18b404d891f03a2425c2b890e082130d94313896f073604242a392910bce0aec0578e950a4a05dc37986f70d9e354c2e581110f6e29f45528615053a07046a7888d0aee2574368873326b61822088d1c3264a1a9c386870f0fa6044433b879286cb0e6c084854725220d940e984ff0c4e13321d1cbb50aa22eda1b2c0af1d2a1bc436a8ef105820c0410786e302e610242e2421998c22d146324109892a18a448d86610212237430d85ee821318a448d8dc50de2151c1cd929102120e8c27b821906ca12e21d1c87f073504263148109123508661d180ab043212f22eec66d0bba305a336c551144118a631384948b4b346c2a88d48873f27542d281d30c4e0e7a229cb0b0aee4b04446443f972215445c0439b873610fc3138aa687370e6c583865f0a8e18a4229881d0de22362314c631154d0e6e57386290d421b3c37b8aa7055244bc335839a8c5318a409b84528c532a9c3148627087d18a62a3881d160e25cc314838b8cbe1b5437888dd0b9e0e2c97d4629954e186c56745d38da21b9a205c93320e90cae3588217226d0bae2b782eb065614f21fcc6550c51)))) (q (q (ReplayFast.packedGroup 6 0x69c0bf892d0146149420b90b8807b40840c0858f00790bbe88c80df01ce0064810804500ee117439a92bf075e00540029061036613848908095008e0bbc23b80dc85df446422e80672246445400c9021008a039c03b873d0fee1ce495d910b08c215e44934005803226cc90c8047000a09f4175d0c30bfe4482163c0470105037e23d91190786037c1e342b980da0d32083d02102fe043439a873700f61d040838164851716dc2514107a04205fc02381a72242445423a84a706e6041a142d021021606040228019188a3802135c46f008e09ac78a83e9094109ae1359119204201bc07482850e6a1cec95f8787051605dc0c08fbb20363e2429c91170f4e2dd46cc428b88de011c25180190b0e168c0eb81a322410a160749021007e11bc00c804700ee0ee4250426ba23207048108019213604340bc819f04d63c5401f80e9050a1e143c18739258e01dc0b2824b0f4d0a160e0911904d63c540749021007e426c0cf817908de006402381d70b0e127c1dc83e300ee445c39a92bf25ae099c7bc8d9920c206ec5ba426ba13611bc02383e9204e127c89085af006e3eec02881950165099e023870a84c30d8402a83e51c6d05060cf9021021a41840a08f1501d2360c3ab8771222e0594125c52523c905068309021021a00648f39117167205043aa416388de161c02381630fc2430a0b1d0210032011c0d180e30302075c3c2870b25ca06cc7809060806f4084022808708d2019c2c38019021a069c0bf8259223e16dc86180e302f636345dc878304c64b1c0b281630a4a092c433803722050966810810d08d200643c9852523ca445c119d3d325062ce20fcc9011f7507b6422823310b5079e78a88450e6e4a646f740438086402a0efc80500da14320a0d2d71ef104fe8f38f1481fb105c21c80fd091500f607080191dae00f439d91210f0e2642083d1030e96442a081ced701c236ba07cd2bf25ae0ebc00a932c807b03c400c803d1dae1cdc39d87410f0e028c12d817b082e07e2056cf1500321ce476b8fbb266e3ddc6d3409da826142a025c3cb009306fc76b401981f2430c00c8f15048e041c8854019809244745778049223a03e486180190b56448488f91e7222e44649e987d10f8e07c4810804b21d10066810911f009244748f3911701f2430c023814120c206b490184db013a1c0c2b780190e16446a00cd11f00323eec2108cd30dd6239204ec049223a479c07c90c3223e0504830920309b64e6488b80191f7606640898a9d24c201ac27a8525096e0ee4462911905e2027488d40198092447407c90c30206408400c8417015a10cc221911b222e0d5c09f8f151202483c1dc911f2232118c82d87c5257e0eba09fc049223a006422380f92186040c81081911c5e04fc0a69061223e3fdc1a09114803303e4861902100323c5409f9061029a447c024911d1fee077c19f911483bf4cdc00cc1df01f2430c081818d21360224810810d00924474023890100a2479c1dc83e9222e136c88f9119098a0504033835520c200640d6910b094605ac239868b2245077e07c90c32042012488e85b7223e05340f641038092447407c90c3008e09a478a81df03ce16dc13040498092040c0f6c2691e29040e08181ed01f2430c023825903ce16c4130c351223d096607c90c3035a09648304103808e07b407c90c304c2040c0f242618092077e13480f904c2430a081c2670b0e07b488c845d009211ec07c90c3008e38bc0ef826b1e2a0f1c0768285100641c420b80590916445c08187f2850b38bc02380f9218601240f6826703be09ac38b828502b60a0c4ee426b93022b449824267809209a407c90c3008e07b40f38261835a098483041ed81f2430c81081ed1e2a04fc8308267222a376499b4267809203e4861902103da3c540a6911f0322011c71785b90e0e099c88b805910da112c51189dc84cf012407c90c3031a426c81081ed1e2a053488f85a7224216e42c38267223614a43da42679c5e03e4861804903221c1c0f6818d087a2f2408389dc83db09a4024c1ed20c2012488f814120410126024911703da41844ca82619e2a096609f902083db09640f680f9218644540d6813b005a0cfc7d5837284b307b407c90c325763eec024911704c205dc81080450c8203e486181ad05ea0b1c88c83c51eda446c135825900aa369a130c0f9218606b402382298e560792052c263014907b60238049222e0a5c99b416b83da08a43778344829f08a41a2410981ce3a440514049808e01241dc83d301023c52024c04901f2430c083d2bb22290126024828a80c73e5c88c40499f76041c02990e90bbe4464211804906aa0df403187c481f303e4830813d2041041e02391fe803307848d890e92206013c2ef81f3003103e607c81091e2a053c0838aef2239053e182911e820f03c40d9899509c2446488b912116ea0efc7cb858f25ea1fcc78888590916442c34484192246093488d40f982123c54810814b223e265488b909b204205e42709121020e0ee41f4911d16ea03c42c780f9022309a47dd4107808e0202081d2f51b3103e621192ed1af903d620e83612235037e4ca911e808f011c07c8fba808f032c068804701be430c244910b01ea4cd207ec45b2235037e07a8f15007a037c88f804705d6041c88e85932016053c39b873b0e821e1c0bd909b01fa) (ReplayFast.packedGroup 6 0x10ec20b807d2136043400c80a521d2030459c875d0f9a177c1c040c1a042011c71780c0814b01ec0228fbb014602bc810843d087601f484d80471c5e384c05280c182f2430c0d8815a814b442c0228fbb00f610cc88e868f014602bc810911f0872445c26291ab1635028e810911f008a3eec03d8439222e13140268433223a0f3c20b807d2136043400c8047014602c40bb8b390eba1f341c085db1bba0b4a051d021223e006402881e680f701ec011922280f7028c88b830908ea408403e909b021a01147dd911f0032011c71780b302ee2ce43aa807b014a430c0c8889110fe0da42928165034a418488a82e90e410296810911f00fa426c086819f1b1e029488e40a3808a037c7dd407d8146448429c81b700fa05dc958407d80fa447488f80451f76028c89084750a7224dc88b902100320304830810b16721d5495f93d12231030605191210a723e32051c07d223a01147dd911f07ea408400c858b01ca04140c690c30346030407881d70f0a1e043c492e50fee3e7c83081b3020e445c21c82c710b2028c207410781e2162c00c81a303ae1e243fb8781012a0fd402383cf10b2028c06e410581ca01147dd83f500fa447401b911f0b1615c48108981087210ec88b91ab098a2c4c2de871301eb2c743188b1a81cb01147dd83f500fa447401b911f0b16117c810801902ee260420b8439222e13141e780e509163fd43f940e580fa44740228fbb02ee03cc072910a806f3c54076803680fb01147dd804708de10cc03e817701e901f602380451f7610cc237807d01eb02cc011840e80fb01147dd807d224210cc237911f031a430c20780c18b1a408400c835306c2445c88c84c5077a030203ec5390c45011688f9021012e011403e90c301c6060407a80152242041484d853923ca445c262810720c223042c382f0820f4f2c70382f0820b01f486180f5224240840c08015223e02960a081bb04cd01f688f80952042006403e8f1501c244641e58ed7014a426c0bf8757020e00541259116814b01f478a8019223e44641e58ed70e76201439b87c70e6a4afc1fa80a52242408429c810523ca445c26283550766142c30883fa820b0fd403e80a5224214e478a911f22320f2c23a80e1223a00540bb93cb242e055c830407da232041488f90210032011c03e8055222e3a145174105a232447c81080190772042423d8261222e13140919061020a44849e987d10faa4a644028dfb0a16426c09b8a9c820b16ac08292030dde136c0368a96824744641aa9021098a070402280191c5a042c09181631332031c2674163898a01143e887d50f8e4a64402837b167214242a9842503061662091cf9f24364f4a084d119223e408400c911d002a039c0bb817f21360424830815702c644842c5812282c714e423a921682af408400c85870246448429c85a9006a484a091c10b08ba06a45e581570fde200440d8490821306ac9e5920d2406044c0b78e8c81eb0fd40529021223e006407181a30302163400a81d704c21e1488b92f527a64462052cf1501c200de01b911a81474afc88d84772232448c3378f06806f447c01b911d0b163c541ee8019204200fc03b81df0e7500de88f8f15008e11bc01b84a3204200fc00c80471c5e105c219842f085a10c47dd911707ae01dc081873702ee06040bf87412186426c0f58dc304e2442a01bd11f20423c5400c8037092e10b48d5911707ae13145414037a66e369c02b91191f76058c01b909a810706fc03b403d9afe426a00ac015266e00541e380150246098c78a81a72042020c086909b223a011400c8103082e107488d83610b5a448401e90c31b7e445200ac1a7002a016c810808302164184086909b03664474022804700fa48041dc83e72186447c2c980a30d121a3c891910b049a446c05282b2814744740d38047002a016c810807d223211741f3911f2402430c1dc804502f603d40844015808e43a400a826304de0acc8854015a23a039c810804501421d0c97a81a701460154041810d2136024400a8019008e01f490083b907ce430c88f91190b26363422e83b1034617dc88a83372241028e05181239e2a00641e3884a8147098c02382b313b9020e88e81a704b6447c04182c72042011400c80a3082e05ac091875d100e1f5c890858b0a1105ae88e825b0106069c1b080a3082e05ac175868907450bae88e911908ba096c88f82c701ce40840228019273505ae260911f008e161c2c9858b090a430c89081b102d5028e88e911908ba096c88f8083058e039c8108045008e028c3a487f70916209c2c582ea858f0f0c88c408384b6447c0d3911d2042011400c8047223610741638f1505de0ee404142efa042011488e911b1eda4462163c3dd0205096e88e80e72042011400c82c71e2a0bbc88d8a6104b50bbe00281a6858f26540d3d11d222e35f43a192f500c505ee22e9021008a0f0c084841d2236105c07380190b263b0c3fa878703ae05ec0d1909b0b5a448206fc047087202541b0817323ed001604a8019008e037c1dc83e707c6446478a911d1dae117439a92bf075e0ed400a85f7000a11dc83084e1224200f418590c281bf037c88e846f085a09ac79190c281bf037c1638f1481bf039c06f911908ba40840228019136601dc3b987350e6e4afc3a083af002a001483084e1224200f486182ef2136)) (q (ReplayFast.packedGroup 6 0x442c13d827f02263d141e082090a790116004800f223a163c07881a30032011c022910b00c64b943c2939103b5018e7009020808b40840078009223a163c078800522361194022848f0fe64b947004045a042042c0078009223a163c07881a300320a840ed878525ca09f2021c013001201f47dd800f223a163c002911b003207b449c4013a2320ee4004807d1f76003c88e858f01e2068c002911b0032011c1ac8045222e004c88f89170faa4bd43c387f3008635e2022c00522360d640078009223a163c07884650832122c3f992f5122d004e1dc800900fa3eec007911d0b1e03c40d18019008e0f9c05687850fe6010c0eb4009801e068c002911b2042006404a9117009a0114009800907720fa478a911901d201dc39c80ee8013025488b8005223640840048fbb08421c6c3a0806f223100260098095223200244c287a68013011400781a3000a446c031800901dd01be02280052236003c23281a3011a019c0319366806f042c7354013a23e025488b800522364084262800f00de426c041808d08ca068c02280131e2a00dc03d85251e8a136c1ea80191505020e002911b012a445c0079021098a0d5c00c83b91b6a446203dd11f01062004810800f012a445c262858d003201ec2844083800a446c00788150af501be08681790a523a847678f98808b02fc8108095222e0134002911b0032011478a91190f4e020a022c0052236025488b8357001e408400c804507720fa488c844f223d01160229061001e15c4002902100de043484d8f8d257237aa037c04520c201bc885884921d2031405f8095222e003c0d180052236408400c80470126440c14c81f3222a448c3918d911dde1e1c048808f0b0e21cc0eb4093808a4184037910b012a445c00780052236408400c8093013a448c88c80a10466447c4c28fbb08421c6c7068ee2814340840bb8181282a3eea04ec0052236003c2329021026a3bbc0d98587213605e416b406f808e0a4414a91152206448c0498d90808b025488b9021001e38040378f15050a3eec48090210216001488d846500320ee4022911880df486439d80bf2042025488b804d003201bc3d38076812b02548f38f15079a446204ac13f000a446c8108019007e03a403b8735257e4f3c88c400f800a446c0078463223100de810911f098a001488d801920c2042c48080371f7501ee1de9118801f003c88a404382ee03f470840378842224a009c06107ae03a496a8042801f003c88f9121000a446c8108047037a00dc238838f2206004c88b804d098a0d5c03d8f1500c20f5c07480430e6a1cdc39c87c30f8e0dec2108fbb011e0cdc89183a10806067c0d0852521363e34830407ba042003c88f8013222e1314890800522360064023807b224626ec19b8fbb01221084449810d213501ee8108013222e013489081bd008e00dc238838f22060704002911b053201ec12e8091011e426c0c988fd1f7621ec210885e80f7442c8818299000a446c31e91170d16446477185f50cf5004e01b813f001e447c1f080e9204200fc89081bd008e00dc238838f2206003c88f900b0e6e1d040098fbb030202843a582631ba2442a009c73725321cd43c79021007e06f40238471071e440c002911b0032023c5268f89066e098c0bb9123200a004c0904037801e447c89080052236408400c8047223a01f407885931f76023c19b9123006e3c5401f81ed07ba402c74b91170e6a1cf434680590f1e1fdc88580fd016a46c402b8263220643a40f99004806f003c88f911d008e448403e8fbb011e0cdc891807b2232001488d83590d1238cc97a87f31d85003e8908037001e025403e81f9078d02568908037008e11c4850400f801e448203ed02103020052031c0e301d224e47dd400fa232001488d800f204100de88c8005223640841dc800f89c24f3c04e9060800b018c7dd800f218640840c08015000a445c0268037003209ac20b8aef1e2a1e9c081407b87722402031d11900c601ec04a804701ba06f488a406380c610cc88e8005222e0eec22e800f218603c420b91210b1e086203dc0630866447400291170776117400790c301e2105c810801908ea101c890807d0346163c0eb848b02ee05e43f7909b17963d14830406380f6447400790c3000a445c01b902100c6138488c906108ba0eec6cc809da4363802031c00f218601ec88e80f1000a445c00c91210346163c03e81d702ee260478a884500c61cd203ec0630f0101ee00790c304d600da007c037008e003c7dd807b08de10cc145407ba23a001488b801900c61cd4422807b1e29018e0029117257e018a03dc111001f001488b80372042003c88c8aef223a005407384231f2e11741dd817702fe4bd484d87f303fe1752007c0971e2a038478a8005222e00dc810801922321e9c0078735257e4b5c6cc80c716ea3c0411a404584fa1d9c3ec8d98800b00dc06f80051f7500de0228fbb006e014488f9021008e446403d80b3082e10cc21c911d0146445a03dc07b2242447c88c902100fa426c08680451f7600640bb823301be445a01bc07b224201f484d80451f76447c1fa80471e2a00dc88e846f086644641e5809d02ee503c12c409da04200647c4806d222e131404e93d28147416c3e292bf27a101ee03d80451f76028c0579021223e10e488b84c5009a10cc88e83cf087a) (q (ReplayFast.packedGroup 6 0x2fe2a68944817b06ac1ad40378d9e00da05ac11f040502ce4cf90488163155c26540298e5600a2056c56d0965028e18d80a2814b0c5444f40a38cae38e2050cef30eb1016e02d8b28813b49543818f728127024c04e8c09062a051c5df8a290d9e0aec43c80a1014632cc497801b19461c9c37c940513ca4b3498887a30f660aac15081d10ce20b6c228935c81470b7451440a1977e21e457e80a105ba32ca050c315125227b40e6839d113e328a04ed243026e330a04ac61b028d024e0158c58812319ac0a340838d2644ba01ec7fb101600f203ec38711b901ee32b886280ef468418d8df70f710186154814680b3018402c8af91801010e157804280b3016403081d316a601ec151832d099201f403b899b00761b0c8f1407d80ee006c26a8d9d144901ee32b8c3c80ef30f43198c0680df144c949406386021b5416093a505da2c646c5405980b230da030c06d187d01663138c3c80830e44020405385525012028c24f1399013611d8f38809700ac2b2851b24e6386a024c6d70a0a144439f40478a261bb2022c24f061a081a021c225000100f625581c28077345401d8b7d0c4e343c3308217209200f201dc03b00da345a01dcd15007631b41a5803d8c36344201dcd1500762f3c9948d128077308c01d81371a2d00ee68a82a7065a098c00d83010562394c481403786360a8c8974019a2022e4432b8d52802b194412782bb1ab1004e00991f5000e1b5c56385cf11da0e1c82486fd002a1aec16840158c762482009c013001e0022009c013002a19f400c4015802a004c1588e250d0600ec50540198032091c1218f0e80333cdc12290f8802b003c0098dc5226e173c11688d08027004c00a83e712ea0b4200acd330027014c8ff803702020fac021801300a647fc0658639006e17a438283290c7e23b4068867f020207c4134800f0a2a066c0368f2700323c9c00a8855007a0bdc24281cb1579010e31f88ed001e00fa01bc01300a647fc06583870569004e009839107ca18fc476800f006e00fe0368144807b186c5a0403780a647fc49e80d103c209a401a863f081e40340368f27002a0064450841d047a3f0a00cd13d0bf246ba00ac61b1a05004e0098053006a00b44f740138c7e23b400780130a22145400a8139022a3a7400c401580261454288863f11da003c00a821705fe006603681450c3601a200ac053097600d4016863f060e1b6c2c8811d0dbe0bf2009c0530935003e28c871d0da61bec007801f09761cfc08a86bd05a21794254400f85ba1b4c28c871d0e02003c009902d183a0a5c2f440138a321bb438e8701001e004c02991ff019e0c0409d40138be217ac1cb8297019618e2007c51905ba1b4c38e87010df6003c1f8839707220fcc23884a30196307427b863909ca07ec2f5400f8a320fc41c3871d0e021bb47aa84e90bd60c0493b82b4801301b479340058f9605c409240018012430c002911b2042006488c84630002003c0bb8013002a479c88b8aef223e136c26289990fa21bb494c8a97167204dc2804015a2323c541e69021007e003c0bb8005223644641ac8009218600640248d931f764a640c6803c8027004c0078009218605dc00a8fbb032206341dc83c725fa4872009c00f0012430c0bb80151f764474000803701da004a01bc005223644649e787d90e7a003c00490c302ee00547dd8001204200649c380138e123c52007c001001e002486181ad14cd003e00490c3008e00040d6822880034464002911b06b2118c8308013076e4a9488c800522360d6423190610002004c1db800f0ec230641ff86752245003e83090210032003a009d02100321f5490c800f82663de416a909b26c24452000d02120c2001488d911908c6006420b8001223a003c88b84211f76004c78a87a7009a36643ea87d924321cf405e8f008027408408580052236118c00490c3003201444c08853241e05dc84d911f034a0ef459c80f90ea9003e8308001223a105c88c80092186011c0078fbb00263c541f28043224206a401b40438b56328201bc0092186004c78a87e5223e4084002911b00323c043b387d907924f3a009c00522360064009804b223d004e00480372185003e8308001223a105c002911b2232118c00490c3204200647178f89031a426c0d2800f2216479c78a803f01d6004c88f803787c6372a009c3cb00ee03e439a400f9f12016441e88608003105c810810b000a446c88c835900ce0024861808d0032011c20e84191f76445c02c80f723ee214c0bb909b034a003c07680f31e2a442c3f2827b04fe447c88190e9000207cc6ba400f834a408408591190012430c002911b001e1d8497292c701de0594294912103620d6c23c9123052a0a64885827b2205003e0d2902100323c02004c019008e003c0d18009223a01f4078858f1f76010c88b8013082e38440bb81d700de1e12009c00900fa3eec009803700c224e201bc00f001244742c780f1000a446c23281a3011a408400c8045177205dc0bc909b0012447407880052236003c23281a3011a408400c8deb006e4182022c04520c2018c037c013001201f47dd911900de24041e3406f800a446c1ac92f50012245c88e4063801201f47dd8043222e0164047800f223a163c07881a30ae2001488d90210032011c3c287f303ae076c902817702f20a840588e4f2136) (ReplayFast.packedGroup 6 0xc948a8407380660224045807311fe23c44778e610f561ee483c888680e70234043808b00e624fc4a980a30f2a470c40f8f85129d01ce01980730112022c18b83110f561ee43d788310e9a1ecc08380db021104363dc89228213021c0458a2d014625da083c08d01161624198897b1cee25da06dc08d0116194432286950df10216042803326c5021601992951b8e022c04490a91f1e00cc12b82b1214e427c3468909054625ea039c089010e022c4b5805911fe39843d7874d01462802019c0db010a042403985351f1a00cc04680871fd61b4c49784e909e2146425d926f25124acc7d68fe70b1e048206dc109011a021c039856f035e3f6a039c085020e036c19380730219041e01980850212041c7c7811d111a4e3c091411d8116021c7c78d9f0239048e937803524fe2724206410d82123e3c36f81090219041e0428107064e01ce03981090112021c7ce4107810a3d7a019c109006606dc0d88192806702140848b6f0da602340438dad0a6a49bc749853700661af42c28087011a022c7e584791e4a041c172410d810e022c7e441079be208b47e04085820e042404285630331021604286f11d2a11fc0b48327021a14ec20481730dc22a840fd88b6821b02340438fda820f158c0848089010e041c0d78f9c820f24bc0868123021202340438169020e0c9c7ed41238036022404589a500b200ec5008655062a39843618d70821b25ec086896a82430224046808b12d6276c02c803b1d0e3982086c10d12c104464b48e61128d041e178853b02223cec083411d9f1a1b4c8a784f11232036c3a84109815e0234045811d0212154c086897b145a254c18a8eb103a6284208ec089011a022c4b589fb140239dc41c87b31cc20162088c1090902154c044808d010e022c086897b145a254c3278e6108521fb43d8410d81120234043808b1c921f9c99280fd0217253c730897682130224046808b12c226d44d88e7710721ecc7308942820f26344c1899701fa051a039cf5f00e5041647586cf26f102a649f922f1221012e0548eed0095040e149875e809702340458a33020628e402589d7020a20dc73b404b8152041c50b81030095041e5198e1f10721ecc083895882071c1437e86491466040c47380a9011a021c0458109142e261c4868a39063e39dc15293208213189c51c41078206239c044808b06320c4c15d872b127504160548717011202344088e19119627c2081c103020a02a42b481e30e2e0234043802910ae275c4dc8a33020e155c32787e7085210ac23d837511e6285c0de89870a4e49c43af41038152078c0468087011624345198651020e1e5441f8a39054a19ac77d8273020626a434886c50416285c172847b07dd041e046808b103e39dc51c4105815239cc17f893b14661b3c046808b1df628e2081c651010e022c1068e1f1d0209ca054c0a902062be44f88089011a379440888750aea1cac929893a82072be450240a995f202a2080d2e71ced03f60468087011639247368e76815302a4473808d011618744eb801b14721b0c51980f31cee20c44238627142e074c486831712b102a650280a9121a034e51c80d30c4e285a069ca392776186c17240cb9cee28ca054c0a90cae28e2054c31f0aaa022404380a913ae1b0c37c877f0312047c45c40a98056155404480870abe22e40e581870efe1be436089fd142d01be09b92430289015618a937e8093125c4594031805a00ac0168031007215b492a830713460c9473480550092198c0578b4b2586223202ac56d24aa268c38c886a809300e42b69255060e12bc9fa89a3005a0e94081909500aa2d2c7c889dc806315b492a84af27ea0e34514402d946e0e542888039095e2474024802d0196034c8ff813b0062040406580d303ca00b409d830705e601b445d40498a2204141078e7f009212bc054806f09ce48847f0406f820a28dc1c2839300de12bc50f80fd135d041651b8395070a00e42ca80cb165a00c415b41018da613b207ec6d327e101262888a37072600e473f89a3013a4fc4024916f09cd01be28886a9095e1ad407e4039895e1b6c160806f0a2200e407ec6b1128100e601c82c1139e01bc51b86db095e07ec28883631d5204e400386e281f301b407c403980de14446ce89cf05821b6c257930901fa28dc4c7924f0e0a1bfc1ca803913a6220c080410391ae4fd2037c9cf00de28a2080c5d9135e008410240fd870a28da01cc01f01fa00e428786db09760a4c1648d6f05a103f609c850f0db612ec278872b01fa145401c851109de146414986630a661d3a07ec13909763aa4287829312ae00e60098035003e00b401985e5007103e61d3837081ef1d14313840a81e722140e990ba81e303c430a861b155d03c65558627156903be75d82391d7103060608cb509f23292076c147054a4aaa03dc31700f503ae18a89e481d30c7453581c681cf039c11c82432181039e85f823d21790396382818e817b02f40c6887081c71b0453440df81be29b43138a7081bf29c406f8633001e024206fca710c6229ca048ca8901be294404880e314b600ac01b8a7481c7278c0a380df14a20a9444c861b0c4e0c0c54380930562173c1808dbb1caa1682070c2171de1037e0a380d10c362a1a06ed3bb0c4e024a068c0c5018f4eec04940c58c4e051a028c65100a1030628184fd0075))))) (q (q (q (ReplayFast.packedGroup 6 0x4d646b54047a4920c040158a1c806700cc03786d9008e492417389be808f28a4180804700c5016e98382d0806704bc36d924906024e94160805d0bca016c171803300ba00ac02d887d0c15016e02d82c123da0bf2019c0330d79017602d92490602017202dd249060228a492482c10bca4e2c30182e300b612c44d690d500f2256a02dc5e50c06506c92485e527160b8c30182130582040c371805b00f1040e92485e527160b8c01a810300f211dc6b641038bca1682080c06d009503f61808a2880df188403740e183b2173c10e40d38732034a06dcb371a9615cc62140d38a3a1fa2017c23124f608ac01791f48197032c0e581c918ed032e53b81cd153102ee11f8c7c815334d498c8d2a81370a941548b5c811b0b8408a8720811711c454240898f923cf2042c2b11c0501ee5a0866b167d01ce03d87ed1c91012e02581d300e5012e06f804b1502296449187b90f564a3455d8bdf02621a8c7cd8abc80ef1b0c6c4404b80e62af40438abd00962a3c0448a590cba00ac03b8aa9152e2aec26f808480ef00ac0448a59157a0a940258a8f0cba22ec105821301162a5c361855700ee2aea045cb4d09ad02269dd81450c362af2025cabd0056012c5588f53010f186c0a2403d807a0dac4118e40810b155c36180df14b22f7c15283171c2a2f94321872d23dd01de52c80df17be0c5c8ea40739562012e3138abc80671aa43588f8b00da181479387de800b192c414400380da000c02580a8800700140018033063a02140448087110e072440b87b90eee388c0c388ff0a9e156447d8e8b11ed0016019831d0112021c04582a3000a01cc13a86f5030e1df43df8db6800b00cc0e482a3010e022c00288b480e71d343de8db68067012c01988c9000622f4151808701162384002c65700ed000e0398005010a022404680d30006276c2a780bb0076026c3bc87750f4648f429785311d4a15c434e86a50da6144c01c84eb25d224aa04dc0730006001406989db0a9e012c4b5831d0112021c04d81868177276c025896b063a022404680870956202404dc1c91151000e069800501120234045809b107220dc3d988110196000c06d854f1c3202ec18e88f91d62192c50840bb810a012c05d896281b70014025808901160442001c00501a60214389809b106e204406587ed10721dfc41880330206012c06d896913d6000c5ce89a081b700140698085013620dc40880cb103e012c044808d0a9e386429886970176258c4e8831d0c96217204dc0850e260014044808d0116026c0658e770c8e0b942e989eb0a3a38644e840cb811202344f38e191346272a04dc08d011648f4065809b1cee17b204dc005009625dc4f38a0d063a153c04d8a2c8197204c3d9804b0112022c085808d0116191c06540d380e600cc046808b11a6034c407883111b639dc47040d3810a001401988cf0112023470c88cd0177159492a4073800a00cc044808d0176233c6f28073101e230c41880850066038446a8e1f11b502ee002804b0112023405d831d12d23794407883112ee012c046808b1c3e191c4b680cba7760b9205dc555000a012c044808d010e02ec4b48de510261dfc0c381cb112902ee71181cd0efa4972008c6c10b3500363608ede800b0014516800500960034044808b12a639844bd400d800a023404587af1062387c32382e527762842002c033011a022c002800d11b60404008400d811202340458555001a388c3bd877510624c9473b8e61129d0036025808d127e25dc18c82de800b023404580051cee20e441b88310efe1ecc3f6800d0022000c05d40118066012c044808b118e3984464400d801a02140198103009625845cf896a801b02340458e7710721ecc0428033020602247308059173e250a002c04b010a00cc08180890116236c4a7897713f639843d787b30fd621dc77582e52632265c0028b9f1361001604680870ab64d02001c64b002200340018089011a021c045831d0ab62a345f28e471d6206240c38483039200141bf40bb809600cc04280fd122625aa054c97b010a012c319895f001e189c4b640858066239c04285550ab202a45024085809625fc51c803311ce0c740448087011602ec48680a30f361df404240bb9466012c4bf8a390066239c18e808d0116192c05d8eb710b902ee025897f011a022c01988e7063a3ac450b86c30dd2275a042c187039222e2019c0850f2a207c019808d0116032c51c4085806602ec486804b12fe021c0458084817700cc06940a99346275a042c0a3147100ce02582dd006501ce044808d1bca4df49e04033a48601cc019808d010e0c94054808511de3f6c4a982a7258a458a042c03300e602a41928089011a021c0458e610f5e1ecc8598fdb1cf61d3443b818d206a436405d925301b6021205dc089011639843d88811011a15c405d892b1bca4ae449240bb8ae202240458e610f6220443d7874d0f5a1e8c0bb808d0d9e02ec47f8de5257223ea05dc2bb0176000c043808b0146041400d858909822bd2082c207145902a6044808d11e224fc4b58915062e4d743d887b3102221dc6f2925312d215c495c4073806602240398571248602a4478893f122a0c5c9ae8a6f24a502a692180730ae200cc0448087011602140548e6126f21ebc367874d01b7028c49a40858112022c08288ee80e7022c03980852486) (ReplayFast.packedGroup 6 0x18b403040a38ade1c4c05180d081d30054497802481a30c9407691f8819b009400a82d5065a189c316810700c202b46858375019902b628f80ad096a493a066c0150da24c5c69884170bb6342c38e85190df63ff454f88df064a13e48ca40c18cb6194c5c640b18a060182051c0af0cc63bf424b8404802b01b400a40998d9e494c9a9870d021e0b6a00ac0e9002a35149dd8086802b00545c78c351a86093c6a2866b062e02643098ce7054a028c24c844d0c86385442091ee81472e3c61a8d43049e026430980251d12165c015820b139a31fa00acd451a8619ac5c78c35062e1b0c34a8d0d002a03145f140999a8a4bfc69c80990722037204ccd430cd6009497f8d3903a62e3c32b865f0ade02642e486b10ba2173c5668faf028a343404b8c350a0e1b0c18b824f1072390c3ce801b0146482463f4099a5fe39f469c40858f720cc2019c3750bc202c2012c0fd15f203f40688103004a25243819308804b02640128033023a03f406881032632033408292dd003603045c381cd010a2e32082c11517b5032e69e93291a7500ce0668b210c4e2c92012c0fd01a2041498c834b023a00945928be118fa0444698402581a200b408580fd020a0d2c06893190066105c13180990242032c00d8653010a01744b28c77004a29da090c0fd01a2041498c801b0216194c1a586c101324f14574410581fa2be4081c10b0206042c082810b0c1e042c329811d0d8200cc07e80d101322c8c5ee82a92692478c4f685711dfa2ab208ec0fd06024b64068410b81fa03440668b2106ce0472019c0fd01a203340198b2119c2042c08ecbdb021204562f9834b015231e4088d07f12521edc2b891c30a3240247a8410b95f231e469b82a9021217cc90380a909e61aba084cd370c3634d2019c033020f189c082c6151a79040e30a8c7a806703f4068931904220d2c04c80331612318c6728cdf039a0212019c0d101fa4c6404c810300221f040828b1f1a6200cc54c410581fa040c313907f1649040e1a592dc804b1b0437c877f0e4e1ff43d18769039613e408f818527ae19a40a98151105a062c1bc836f0d4a12b43cc874325ca009417d822105b103f603680cd01d34bfc69c40d180c2033431680bb8c6634da04dc09b01750336068806101d203349dd86211a7903a606e80d1819a085c00940cd80da03340688b8f164e351474482a51a1a1b0c30d81451ea6339c13b80d38416004a068c00f019b034406680dd138d0336068802b000e018431982b1171a31f411f80cd211e0c9472b40d180da034406990b109a610d2069c0d101ba2bdc069856a81bb18cc03040d18056018406880d78c6631f2068c02b0562001c03680d701ba22bc06881c51ca503760308633120e342a06bc6c301ae2b145c6913b1e65035e361913b211d03465c782511a89033656c8b8c8133034404c80cd00da34e2068c06d25fe03360668b25013203343138b20819b2be404c831d018f4b7463c4099938a031c0368217019a0c645748099164d03365ff80991869031e0638ac506322d42063c317063e2b6a062ce89000d025630c862f0289024e33a866f1ab900f627c803c81230e1c27d40798ac6198c057840907061152037c04b00c2001c5768075064a3ce2030c06f05ba001c030403d8aea00f2030c02b018a01e462b809115ca2ecc0308bfb0ae6315437884b71ffa3c72048c079012a006c02e80791766315c03080d117f61b0c3678b5901ae051c32b93110172228c2b88155084e3152042c333001b1f040064079810a01e457d831d0126051c15492df196d01e60a38061010a024403c80c7211e03745b340c7812a006a048c06f0d86027401d408580f20184037809103a2033404280c7125e006c4f293bb1945031e04280930122074403080cd06621edc8e187b9028e4994580855501c6031a042c093065a02440e880cd06621edc8e18079028e499407481e9028e07441968b0116d6155454882a7010903a6049809103a2033419887b72386425c0a392650aea15c46068caf115a243a066c32d01ae03440304093828e018406e8092812b24bc0374093828e2d0c1538bbd00f2024484187b900de03a418d806f10521b0c04e8bba80f327fc03093bb1111018603c8093050202545e08cb500f2024c0158c5b00c2033436089ed00622bfa066c6c10d9e02540378b690636196c45189711959018600d80950056316c03c80930d820a0403083151815018603091e281831b0432d908e80f301bc03c870324aa0254037871518b6051c00d8ca50d8609440e98b6880f300ac0378f73012a316c0a38091012a3294361801b178201bc36986cf196a01e40e880c1132615c42ba8cad0892033457f83f9193503b60fa81d481d3006c497888080f301e433080c481c30aec2e3407980f20316062809280f300ac06b865f056203b403c8007005612740a38649064a395c8b280e123c631442428c5681c301bc26c892f003501e616e806f80da00ac62f806f062a3042037c007178a051c0158c5f05524b7c66640638492173202ec05d18a618cc639405d80da31d40078c6f0c4e31ca023c32b130d000e001812a804b000c38f4007825e361c0158025028e189c0498217056203b43c582130436001c1609249060203849ab40338ca61b0415480e8804b00cc023806f004a03f49244025804a)) (q (ReplayFast.packedGroup 6 0x26c00993bb00da00a2009c06d174a00ac0098b3f013e3a2469386c3009634046b480d308d9004e036809f009644d4009404b80da00ac7a98029810e35a2009c06d0056012c04f8e891a4e1b0c0148d55174a313418b8ee7146a340405186f110fe35a4136861b0ae205140098979112d028e03686c31aaa005478680c0814301b4313801c805300ac525806d217600a469386c300562e9462684971a022afc2ab815501721cac5fb409f80da026e981801c80bf017c5af4097860e456a045c213080101e62fe855d0afa43dc28a85bf1d1a02f2039c155283a0052035c6010029019e01a856f015e01e4035405f85522e4a027c05f0dfa013c147826900be1bf4027828926b60a7a027c6fd00be3bfc02793c3010a00847d9404f80be011c057826904f61dbc064826900e61d9435486b308361d8c3ee81f30de200543a9883b1122188c1138dc708261e4422c87cf02fa1e343ef835300ce163c027829901b20162042c6ff0dfa4f0c950819680bf017c37f81f104d2066a02fc2ed03aa0ce43c5933905fe4d2a023c05f0ad2011a02fc05f04d24eca02fc05f111e02240de802b13860a6c525802a80bf00ac018885700be1aa435893f100e62c449ac860280e71bc49478ac080bf0ab44e181e30ad2386c14181970f92242c0458f3c8063148441a401d803a00540188c8d0056310c0258073166e0c640ae80850a2a1cac5f786cf05764d743d687a305b6268c0948d1d09d215c402f4085803a00540398031191a036c0614073803a00c4646807301462952039c01d002a00c4646802b123a34742a586bf188601cc17f8bef0d9e021438b8515013e078c0248b9b16f20c5c988408598860aec367801d002a34742a58d4b01420212039c01d002a00c4646802b123a34742a5809b1a9601cc01e8096810b029c4c9813d0109026e28a879e810b1fe46f9401d8062323406193f318860aec36784b7003a2cdc0188c8d00561b5c300804b1a9621940e580850ae2404c27384f109e63474094811f0ed60b6a042c6cf014e264c0948a0680870b540218144806302140528b3700620cb45cd8085017e352a042c085002a026c62140a5910a012c0e48085002a153c18e80a514aa02d2052c9a30096072418e8d1d11d21ee41998d60810b310c0528b9b010a02a46a54085865a0212052c32d1886007459b80a91a9622947ee87b9015a23a40528d1c815b0cb462180a90e3241bc1c440a9815202b200ec01d191a032c6b082a9191a310c0548a7c8197007464680311a9600745cd80bf810a310a00ec02b003a247405f8d4b00e62ac205fc1e30a2a2c3a00ec6f11432027c6a58d61017e33dc30e804b1abe21fc050866b096e00740e089a70156031e9f88ab90e5100766b0801d1042470c75980c38e562fba05fc563015e066c378847f14320d1c015807902e502ee0aa824904ca223204fc02b013e358430d86010289027e04f80a3805615c45f3409f8052215c04bcd1d002a357c67b89e9017e37b46b040319a96028c04b803100361afc621838901d5025e018801b013e1b6c04b8d4b015e0b042358ab1014202ec061801508f61bc425b88f51d2a27cc0fe8aa0816b0cc44f28fcd0f6d027e5f78c43012e352c04f80150ac612dc05a85710a7e055401b890e816b028c84b409f9a96025c2ba8037212d025e18a8c4280e72e6c0398097166e439468e811f03960c7c2c380a10aa21afc05a80c70df200542b8877f204a471204bcc4321ca34742a886bf17360c5c423885d1062470c8728d610b0e357c26e866b1cee389c1fa857125722952039cb7919ee34742a886bf173601cc59b809f063e16ea039cd6101961afc6218d1d0aa22e6c2b8858714aa0c5c95c83f519ee028403988e3012e07044d340cb97361afc2c380a119ee310c18b826d1ac1031e18f82be818312ac2a8841e8177161c00d8d1d016a00f459b40ad94fa0aa46b040a99ac2357c3db91c30f724a345f88f84814b029401c8bee81470744558409b9abe0c546b088850cd60aa49bf912f0f721a4c002852d0a962cdc7f28d1c810b323418d82630b0e0a8c8d087b90f56026c12f82bd10522cdc00d891d010a259a04dcc8d0d3213748dc4085800e0c1a01bc1d1009500be10782c2804b158400ac01500c2009406b802b002b005428c8835004a02b40634025804a00bc0748d07013617cc00a80370152021419685191a6e0aa454d832503a213e486e927f22cd00de0308025017600be04d93bb015a01840178633171900be0568015013a028c042809b0b9e1b4401b8667005e1812056c00f0029028e042801501360b745ec8be127762d1c32b8bcd00361b0c94f8a5c8137021404d8be10c362f7204dc09b014602b40e98b88815b032c051c61b01462e3401b86751a81028e0e9809b8212009601280850c4e2f82042d2430029009605180850182005416a85db065a009433283250562026c72c8e35015a03345c6866b17150336360820d211e2734671824f1829028e04280a30d8200540428025125e0304917908f0ae2006c77e80d0815b021401b80a38c4e2e32042c627004a005419682d5019a33940518d31015e15bc13186cf0d8205dc6198325062a0aec06880ad0036342c28c80ed08d62a7c0e884f9010a03ac75f90dd1fbe1eac3268221044646e490087471e9d03b6162806a81a3) (q (ReplayFast.packedGroup 6 0x131a02ac05500f602a405680112652016c05a407b824a015619280550242016c09a82b1012d01be09c805b83a6028202ac0f300aa028c06c86c30c36014c01f801b0a9601ac06e405580aa016c00d830700f604742a5806e80f7006c2a6806f80de01ac021405b85760c5419280f302020c1c733882913ca1e840e080170d9e4ba40ba4055864a03cc02d8055026a0ac41fb4055862a074c00e803701c61ee402a405b8036016c33181d314ca0c1c0b9857f1451016e09a805b019a2134008405b862a4b7c008404182d203aa01cc497008100b608192230029002e04e800b003a00b4068400b813a00b401c81c5005a02744d18e790572002a016c5111d061bfc2578e851d1200b404e803927e21b5c2829307116100e606286db007212bc1608007261228dc37f805a805315bc01480ed0ade15a42b680890116023c043805d022201ec091408f811602242b480ed0ada15bc05c8059014a01ee361807b0181021e045808901da15b42b78547011a021c361869300961b24387408d823a043c3618052810f151c988869d010d022e044856901da15b42b785470aea048c085803b0d86022c37c87c126fe030a045c655018502262b480890ade03b404680b9011602b2046c569011215bc076831502220484045c83300210226091831500b1021e8ed801080f713e4080403783a600743608663024202b40a3807b0186226c01b80c9154a04bc2a48a6a80f702b40a380af0ade198c03d8101264a021c10a820f139207740f8832703aa16cc2fd89f30332044c5d7408793ea057c87788a680f71edc09080ad154a07044e4404982aa0412018c02b0a2a01ec274804900f600ac01889a3010e1cac0dc813b022e404c01f861b0095012603d802b0062268c043872b01b20404024808f06860224046872102ce0b4408b9013007e376c112932b029a3c5a044c7e3082a2eba024c07b005600c44d180870e5603643678717009216fc1a7811d08f60a7402586550c363d0401f86671ea101ee4d1802b0062021c03d859f0e56012c30d803f12ea0b4404580a080f715c404389a3005600c4044872b01b203d403c807b1c361924052831901de05749ae82550f6638aa047c975059d021e04786c3005600c4044872b0202047c0438107024e026c08482bb0d9e01e432b872726221e8c2b882db0252262a047c02b00620224080811f021205ac015803101124eec0b2801c80f700ac018808f01120a4c35a872b059e4e0444e813f1b2a03ec03d8adf26860d7209fd3810d6a0b3c0f8813e811f00ac134808f0d6a03ec167813f8676075207dc08905261d4c01886ff0e2e1d8c0bc807b0fbe4cfc14d93510b85022604487c903c61c5c07d834f2766242c0f18569032a06dc38b85c106be48240da883c81f74ecc48580fb0e2e15a40f185c1032a06dc02389c3064204fc24b81b524d904fe3cf8835038901861ef806082670f6c030407580ea0182098c62100c104661e88060822b0f64030410d89fa018200ac53f002904162a080148207150c00a40fd8a8a005207cc409002903be2be801481db158c00a40e98aba005206dc4b70029032637880148067196401940bf843626aa05ec54d02c1027e18a8da8812b1ad45184045a64e1a4c34f804480f301e44d1809e80f302f400e8095023201e47a980dc817b189c04ac04b0ab2042203cc09f017a04fc32f80950722125c03c4095812a018205ec4d3013f0324008866b0262006c6ce802b000e027c0a08951017a02fa064c1090aaa030a05ec555010d027e01580f880db277c0368149027a3b4c11c8ed480db03bc1228634802715d411b4011813e03b406e8011003a3a24036401181da004c08180c9054e0c6c19787b90f8202f408a806d1296004406d854d002a1894030851b1cfd02f60368d9d0192004c08180ed054e001c15881c51e0901b6036813302de01b6009810301fa01b408288e90f7205440768169066502660e3810080db01b407e86c30026040c04f80c902e203a405e810d0aa20a8c15d801302060c6c0bb832f0f721eec3db87ab0f46470c04c4171813e032407e86c302e202f4086c01302060c6c414810c82e3027c064806d002a006c076801302060c6c153832f0f6e470c775803f0c02001a04fc1d3013d05be076812f277605ae30d803e80db01b405e416983920402036c0fd0a961b0c009810301e6014c076404380da010a00ec06d003900de036803680df01b4037407b80da01ea079c06d01e505960368a0282c701b4842415b80da1ea20abc06d0e49054e03682cc82a301b4271414780da11020a2c06d25e5050603690ae827f01b421a406980da01a209cc06d094904de03684d0824f01b4093413580da22ba08cc06d023104ce03690ba826301b4851412f80da2212095c06d147504960368c04824701b4644412180da325a08ec06d19b904560368d00822301b4634410f80da340a085c06d19e104260368b40820f01b4564410580da2cfa081c06d192903f60368d2681db01b46b440e980da2fda06dc06d1aa903660368bd681af01b45c240cd80da2e9a065c06d16c903260368ba4818701b46ab40bf80da2faa05ec06d189902e60368c1e816b01b45ab40ad80da313a054c06d176102960368c2c814701b45fc409b80da2b8a043c06d15a9012e0368d28805301b4818401380da) (ReplayFast.packedGroup 6 0x4cc8b240bf815e00c403a8f4e817b3cd4030917680d329249bf806881770a8c1548b54808302cc028838f01ca010201cd27d0071017e08d9240804b009402f40b9804a2d2a001c5130005003e0078002816f009414640b5804a49fa059c025259102c60128b5a815f009452740ad804a4e3a055c02516ed02a601293aa814f009426440a5804a1b72051c0250d8d02860128842813b0094205409b804a255204cc02527b9025e012898881231c74001408f8a42000a046c6e70005022e389800281131b4c00140878da2000a041c025237d02060128aca80ff0094575407b804a320a02ec02500b901e60128af280ef00941924073804a322a038c025190101be01281e880d7009453c4069804a2902033c02514fd018e0128c9280b700945784055804a29ea028c0250561013e0128b60809b00945b1404b804a321a024c6e50005011e0128ad6808b009422b4043804a03da020c47f03361c1c0558a22807f001c58d403d800e2c5201cc0251ba900de28c800280670b740014031821a02c401d4007800e006c2a78030800f00cc0038037006a2f42002c0050d260eaa01bcd1b004a017418e82a925be3462003c003001e001c001800f003a00a406e802500ba0c745ea8c2b152a1b3c15d8f4b00ea43b43dc8d810f5620a46928637237100d6921800280670094360805d063a00cc32993c480670094360805d152a0724548864d1a4900c600180250a2e1b4c38980e901b603bc737402d929a4aa2015c0171db5008e1238ec0804303740688aae803f000c11889210d6e3cc2000c00300460084014801d1e7200b40158db900520074026801f24f60002016c061230100a60158324804f089430d8a62804b2be40014023a5b2001a010d2d90005007e79c90fb0482456a00ec0031202001c01583251b0e2e6403f808103ea39744e086d30042007c067822b02da0b4435d828727ca3ea47148a3d0027005c601401181ce2b7c51540098006146424340038016000c39580288007000c01f80090e5e0072001c61b0005002631380038012000c08483190159000e0148009025602b418b80cd009e000c0b9872b0146010c7fe9300800700a4095804b00121bdc0568317019a011c0618025021e0bfc080814f01460aec36780110aea004c05b86cb0596029c0e7847d06ee0db41108223000500460148009005602b418b80cd0256013c06d8011006a008c04880c6802300a400480ad062e033402380c302020bfc05180db01da1b3c15d814f0256012c37b8025009e0044781801d005a054c30a8a9d007e1b5c278857124a6029c4c9852b10dd00460148009015a0c5c06680470256012c37b80c3004a0d1c19e801104d202ac0e98101003a0ea40a98522804b013c015847f015e040401e8025002205ca012c0f9086d00461a3807080130024061801b0022012c361802901e602b401381090df220a442e87b3104648f45828025006205549ae80408063030c06d80150ae204040a79268804f02b4004801b0022012c361802901e61be43d98027009e02bc23f80310146424405d935c806304ac01582ff00ce05ca013c00900521cac03440098022159c01487170062012c015849700124fc401988bf00d6145452581c1015a152c2de8109115615c40ae90d0801300ac01380391ea609a40048b70806712ac0354011821e00440258033003a20941058029006e119c4f04037a7e200ce02586c301e6043c2ab8029006e011406680330056034c8ea404581e6012c361810f0aae1be439880292776085c01f846701464d340564037853a0044079804b0d86043c2ab86f90f6600a401b80cd015a124c020c72b014500ce0198010806f004407986612776085c01f800900c60a22019c24f015900a6079802900f200cc025812102121b0c02080ac806700dc019811102d6189c06e8f53003900de02286c3005201e4079803700a6026a01bc033008a0044361866b005201e40ab800510de3acc02480b9015200dc0034049805201e407986f90f66001443782df259a1c441fa869f0ae23dfc0aa815d011a00940824045808a0042019c011006601160a2805d005203d418e807901e60294154808300a500ce008802900f21b0c019804502ae026c00287b905520262022c1250067004407980290d8601e40ab800500ee2f9443787b3106219ac1d58f85017a1c4434f83f50ae201cc1874029806601bc02280490052014407980d7248a04d4361933a809300a4065804580b600ca014c04500ba014408885570d8600cc01480f3026e049403b8be510521ecc418886f002219ac12791d71c86190c71386a307ea15c40248312808b0c6c0198051002219ac0228055014a155c05c405580aa004418d803300a219ac022826300f6199438086fd005203cc05280b9000e0b04361807702023e0c3e0861b253e11ec6f3803f00b2070436c8e3b05f223cc29b897c80f70c6c01982a704c6014402a802901e600443358007008a0ac408080a50172189c03b801d0c361f0401f8de727061b6446e80bf016649ac0898ebc80a300cc02a816b000e3d4c050403782b6186c7a9803e8067012c090805501e6001c0568033021e00dc06680510416083474d801c80a301440084033815a051c08081210d86155c5f28863280a03ac41787ff02c6090c9b78217003a0dd401984c30296)))) (q (q (ReplayFast.packedGroup 5 0x8e00580b100a21e2c02e803b03a2002c00d80b100a2017401a8077014a459c72b91e3219e012432491b323ba01ba00cc00b00ba00d40448029003a012c0198f2f003600ec030804e802b12740164005800a037401140058066002c002805d002a13e401a8077006e40e200ac02300be186c03d93bb00e1001600280590016017c011803b0d86006c154861b002a12fc9dd89d9072233aa00ac00b00761b0c00d801900a50016005801b0046074400a800f0016018c18a8aa50f721edc07191c3000a3462031c00b0c4e309200ac4f903a200d4011803701221c0c523806301b600542b88f65104220ac8e187c124a61b345528bac8097002c279803101160232011c03500ee008c056829d009601ac01980a880d700d403b805f202a00cc005801b03a2074c02c834900325012025c00b006a0174019804b09f201ac0229039006e270403a8ec080d700d403b802280c7000c01b901880bf00d403b80510047008c00b9029202a090c0f8901c8047008c81440198032283a00ac089162e0052027c1d1075a392a026c66f009a19d401a8bf4809b013433a866f00c50136026866f0546185404f8131001e3102026c615012619d433781d31745000610080008093012400040199d9a1112003c0071585000e01a8003003216dc04b868504561a042eb85b4800700d4001402584d202640d581988007000400c8049012200640198097007239740268003004a1a0404a82d101aa00b2026c033016a00d401c8ab908d64804017822b033900b60168119022a3d32016d19300c23d1a012c033012e1a049054019806a021c046808b003200bc11580b500de026c00f80970e021a0404a860508d60b443d2818d025900660058018803f022c037870301410066016805d010e023400f808b00de026c0128019082200d401c804d009e019c03984f9041a0fb493d90fe809f021c046808b00720a94313806b09f2459a026c04f0c4e0132016c087011a007c045806f0136009420880350072006c0e0805f017a00b45bf8627170500b618d802d1a36195c72b89e480bf021c046801f011601bc04d8025003200d400d81c100be104418d803900fa13e452b862714a501f618a80bb22cd017e043808d0116026c0128b970d862792012c7030df61c0404390490b9e3e8403e82b500be25f200cc087011a022c01a801b038200ec36180c1014e02fc0128087011a022c00c9046804b2e4c012904d0d0e478a060c01f010e0234045804b001e01c63138070817f2fa45a4865723bd02f615193fe803f00d4043808d01161bec05e8f4308e6007c30340bd806a021c0468e5d00a2022c01c80bf017a) (q (ReplayFast.packedGroup 4 0x6402b8e710b3a04f40a4802a803300d403688b10275005602880ad016609a407f81e1016e02140208192802700d403b80190002004c0ce4001806a00541688ffd000100560058035000a18fc93c8033003e2a74050813b26aa15bc04892290029007e2ce8143048e04f40154019806a01dc0018019178e376c0ce401984d200740198022802300440028007023e00d4569807715c2020c04f8a7d209a400c59d87b90f6e199c2b88003006609e43d591c3165e02749ca93c1219e055406d80fd016647aa008c005000e047c01a8ad30d9e0a745708083057600cc04e8011043e3afa008c03500de0274601927d0021001e0058019053a001400381d300ba00d41548bd51a3601dc615801f029207440a5801700763d3c04780d0803f002c15d805d062a1b3c98e8ebf009a087c690800318050066005800703a600d400c8bd50c4e2f4200cc00b0066006402e803b03a20014003802f006a0cd43db91c3278203b400f80290006009401c822f033900a603b90ce803f028402280b902b202d42ce40198016001c0e9803f0c4e00f2003c0330112002c00380510162006400f8269004702ac04840078016017401d81d1003602c4028800700de00fc7018657253d007e005805d007607440588051006a001401184f3029a3e4c046801f1de9) (ReplayFast.packedGroup 3 0x186c02a4001804600cc0058011000a001c08f8003006213e4048807f000209a40554003800209a400e8017003100060008011000a001c08f80b5002a004c03c400180220014003811f006a067410f80030002020403c804701c2016a00cc091006e02ac03790dc8023004415480130032000c00f8023806a01da001c003006a08c200fc19d221a07c4032401980220aa40098005006a01dc8678149002e3cba009c005000e047c01a805103a600bc11580b5002a004c16886b90c36189c8968b32802700d4028802f0456074c02281e10066010c0f740118022004c05a8015806a0014028802f045602b403b89c9002a))) (q (ReplayFast.packedGroup 2 0x8c01a8a9d04d200740b381931f52003c01980a3149201a4521801b0019000e0018009806a07da003c2d10d7244b2001c003000a00040788009004100160e98050800700d403b819d003a002401a800101be000c18a8005004e2ad452f82a925be2aca002c03500ee000488680f103a602ba001c00100ce) (q (ReplayFast.packedGroup 1 0xc54e80230012003c003819d00a2001413f8033003602d40c98fa901462924034800d1485001e00780090002094c002800701e1003e00580010006) (ReplayFast.packedGroup 0 0x58001006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34471 : (runProg 6 (evenMask 217) (s34471,get4 s34471 0) p34471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h74 h76 h84 h87 h90 h93 h94 h99 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R Z7050 u74 74),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4663 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5514 u93 93),Z1895,Z1895⟩,⟨Z2657,Z6304,Z2657,Z2657⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3967,Z7267,(R (R Z192 u76 76) u84 84)⟩,⟨Z1115,(R Z4836 u76 76),Z1115,Z1115⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6588 u31 31),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4228,Z7553,(R u71 Z367 71)⟩,⟨(R u90 Z1424 90),(R Z4998 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2259,(R Z5748 u117 117),Z2259,Z2259⟩,⟨(R u126 Z3201 126),Z6789,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,Z4470,(R (R Z7736 u28 28) u31 31),Z663⟩,⟨Z1738,(R Z5273 u117 117),Z1738,Z1738⟩,⟨(R u107 Z2438 107),(R Z5993 u31 31),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3469,(R Z6893 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3758,(R (R Z7097 u28 28) u74 74),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R Z4698 u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1931,(R Z5543 u93 93),Z1931,Z1931⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6368 u31 31),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z268,(R Z4012 u76 76),(R Z7333 u28 28),Z268⟩,⟨Z1191,(R Z4883 u76 76),Z1191,Z1191⟩,⟨(R Z2079 u120 120),Z5665,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2945 57),(R Z6713 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4332,(R Z7594 u28 28),(R Z461 u26 26)⟩,⟨Z1585,Z5030,Z1585,Z1585⟩,⟨Z2285,(R Z5780 u120 120),Z2285,Z2285⟩,⟨Z3322,Z6814,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4523,(R Z7798 u99 99),(R u7 Z710 7)⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨Z2482,Z6057,Z2482,Z2482⟩,⟨Z3574,Z6926,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R (R Z7154 u74 74) u99 99),(R u1 Z38 1)⟩,⟨(R u20 Z982 20),(R Z4738 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1962,(R (R Z5574 u93 93) u120 120),Z1962,Z1962⟩,⟨(R Z2741 u61 61),Z6452,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4062,Z7412,(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4926,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,(R Z5695 u120 120),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6739 u31 31) u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z550,(R Z4374 u93 93),(R Z7633 u28 28),Z550⟩,⟨Z1642,(R Z5054 u120 120),Z1642,Z1642⟩,⟨Z2345,(R (R Z5832 u117 117) u120 120),Z2345,Z2345⟩,⟨Z3373,(R Z6844 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z758,Z4562,Z758,Z758⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨Z2503,(R Z6152 u74 74),Z2503,Z2503⟩,⟨Z3619,Z6965,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R Z7217 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4809 u76 76) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z5598,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6516,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4111 u120 120),Z7463,(R u7 Z335 7)⟩,⟨Z1370,(R (R Z4976 u93 93) u120 120),Z1370,Z1370⟩,⟨(R u107 Z2222 107),Z5726,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3104,Z6759,Z3104,Z3104⟩⟩,⟨⟨Z618,Z4427,(R (R Z7698 u31 31) u99 99),Z618⟩,⟨(R u65 Z1692 65),Z5241,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2382 126),(R Z5860 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z6865 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z798,Z4630,Z798,Z798⟩,⟨(R u52 Z1838 52),(R Z5485 u120 120),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2585,Z6236,Z2585,Z2585⟩,⟨Z3666,(R Z7009 u99 99),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R (R Z7059 u31 31) u74 74),(R u1 Z7 1)⟩,⟨Z859,Z4675,Z859,Z859⟩,⟨Z1902,(R Z5526 u93 93),Z1902,Z1902⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6316 u31 31),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3984 u76 76),(R Z7275 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z4845 u76 76) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2048,Z5636,Z2048,Z2048⟩,⟨(R u52 Z2884 52),Z6612,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z387,(R Z4243 u120 120),Z7577,Z387⟩,⟨Z1455,Z5004,Z1455,Z1455⟩,⟨(R Z2264 u43 43),(R Z5764 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u63 Z3228 63),(R Z6796 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z677,Z4484,(R (R Z7749 u28 28) u99 99),Z677⟩,⟨Z1743,Z5287,Z1743,Z1743⟩,⟨Z2458,Z6008,Z2458,Z2458⟩,⟨Z3475,(R Z6897 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7119 u31 31) u74 74),(R u65 Z26 65)⟩,⟨Z958,Z4703,Z958,Z958⟩,⟨Z1948,(R (R Z5547 u93 93) u117 117),Z1948,Z1948⟩,⟨(R u52 Z2680 52),Z6404,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z287,(R Z4023 u76 76),Z7342,Z287⟩,⟨(R u20 Z1200 20),(R Z4887 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z6719,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4342,(R Z7600 u31 31),Z493⟩,⟨(R (R Z1604 u87 87) u127 127),Z5036,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2310,(R Z5786 u120 120),Z2310,Z2310⟩,⟨Z3328,(R Z6822 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4530,Z7812,(R u7 Z723 7)⟩,⟨Z1763,(R Z5421 u93 93),Z1763,Z1763⟩,⟨Z2488,Z6072,Z2488,Z2488⟩,⟨Z3589,(R Z6937 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7176,(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4748 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1968,(R Z5579 u93 93),Z1968,Z1968⟩,⟨Z2772,(R Z6468 u99 99),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),Z4071,Z7418,(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z4935,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,Z5700,Z2159,Z2159⟩,⟨(R u57 Z3020 57),(R Z6743 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,(R Z4392 u93 93),(R Z7646 u28 28),Z557⟩,⟨Z1652,Z5215,Z1652,Z1652⟩,⟨(R u62 Z2351 62),(R Z5840 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R (R Z6849 u31 31) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z770,Z4571,Z770,Z770⟩,⟨(R u52 Z1826 52),Z5457,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3635,(R Z6973 u31 31),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,Z7222,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1080,(R (R Z4818 u76 76) u93 93),Z1080,Z1080⟩,⟨(R u7 Z1995 7),Z5606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R (R Z6536 u28 28) u31 31),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R Z7491 u28 28),(R u7 Z339 7)⟩,⟨Z1379,Z4983,Z1379,Z1379⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5732,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6767,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z629,Z4439,(R Z7702 u31 31),Z629⟩,⟨(R u65 Z1704 65),Z5253,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2390 126),(R (R Z5869 u117 117) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3434,Z6874,Z3434,Z3434⟩⟩,⟨⟨(R Z807 u76 76),(R Z4636 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1862,(R Z5491 u120 120),Z1862,Z1862⟩,⟨(R (R Z2607 u116 116) u122 122),Z6248,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3674,Z7023,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7070 u74 74),(R u1 Z14 1)⟩,⟨Z897,(R Z4683 u120 120),Z897,Z897⟩,⟨(R Z1921 u117 117),(R Z5530 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u52 Z2668 52),Z6332,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3996 u76 76) u93 93),(R Z7297 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4861 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,Z5645,Z2055,Z2055⟩,⟨(R Z2902 u64 64),(R Z6644 u99 99),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4315 u93 93),Z7584,(R u1 Z405 1)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5013,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u107 Z2270 107),Z5769,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6806,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,Z4494,(R Z7760 u28 28),Z693⟩,⟨Z1750,(R Z5294 u117 117),Z1750,Z1750⟩,⟨Z2469,Z6028,Z2469,Z2469⟩,⟨Z3519,Z6911,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R (R Z7133 u28 28) u74 74),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4714 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1953,(R (R Z5562 u93 93) u117 117),Z1953,Z1953⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6416 u31 31),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z294,(R (R Z4036 u76 76) u117 117),(R Z7359 u28 28),Z294⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z4892 u76 76),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5684 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),Z6723,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4356 u117 117),(R Z7612 u99 99),(R Z515 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5040,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2320 u61 61),(R Z5820 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,(R Z6832 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),(R Z4539 u117 117),Z7833,(R u71 Z740 71)⟩,⟨Z1788,(R Z5429 u93 93),Z1788,Z1788⟩,⟨Z2493,Z6088,Z2493,Z2493⟩,⟨Z3595,Z6945,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7191,(R u65 Z62 65)⟩,⟨Z1038,(R Z4772 u76 76),Z1038,Z1038⟩,⟨Z1973,Z5587,Z1973,Z1973⟩,⟨(R u62 Z2781 62),Z6492,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4092,(R (R Z7444 u28 28) u31 31),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z4959,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2173,Z5709,Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z6749,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4408 u93 93) u117 117),(R Z7657 u31 31),(R Z569 u28 28)⟩,⟨(R Z1658 u94 94),(R Z5227 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2360 62),Z5845,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z6855 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z777,(R Z4579 u120 120),Z777,Z777⟩,⟨(R u52 Z1830 52),Z5467,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2541 121),(R Z6200 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6988,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3883,(R (R Z7250 u28 28) u99 99),(R u20 Z157 20)⟩,⟨Z1098,(R (R (R Z4823 u76 76) u93 93) u120 120),Z1098,Z1098⟩,⟨(R u71 Z2012 71),(R Z5613 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2833 63),(R Z6552 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4203,Z7508,(R u7 Z343 7)⟩,⟨Z1387,(R Z4987 u117 117),Z1387,Z1387⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5736,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6779,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4451,(R Z7714 u99 99),(R Z649 u93 93)⟩,⟨Z1723,Z5258,Z1723,Z1723⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,⟨Z3445,(R Z6885 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z811,Z4643,Z811,Z811⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5500 u120 120),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6264,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3690,(R Z7039 u74 74),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,(R Z7078 u74 74),(R u1 Z18 1)⟩,⟨Z909,Z4688,Z909,Z909⟩,⟨Z1925,(R Z5537 u93 93),Z1925,Z1925⟩,⟨(R u52 Z2672 52),Z6352,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z261,(R Z4004 u76 76),Z7320,Z261⟩,⟨(R u7 Z1145 7),(R Z4876 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z5656,Z2071,Z2071⟩,⟨(R u57 Z2937 57),Z6664,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4324,(R (R Z7590 u28 28) u99 99),(R u65 Z430 65)⟩,⟨(R u62 Z1510 62),(R Z5017 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2276 107),(R Z5775 u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6810,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4500 u117 117),(R (R Z7778 u31 31) u99 99),(R (R Z703 u74 74) u94 94)⟩,⟨Z1755,(R Z5300 u120 120),Z1755,Z1755⟩,⟨(R Z2478 u64 64),Z6044,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,Z6920,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R (R Z7141 u31 31) u74 74),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4723 u120 120),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1957,(R Z5567 u93 93),Z1957,Z1957⟩,⟨Z2725,Z6432,Z2725,Z2725⟩⟩,⟨⟨Z298,(R Z4043 u76 76),(R Z7370 u99 99),Z298⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5690 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2962 121),(R Z6734 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4362,Z7622,(R u107 Z535 107)⟩,⟨Z1637,(R Z5047 u117 117),Z1637,Z1637⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,⟨Z3353,(R (R Z6839 u28 28) u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4547,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R Z5439 u117 117),Z1818,Z1818⟩,⟨Z2499,(R Z6120 u74 74),Z2499,Z2499⟩,⟨Z3615,Z6960,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7198,(R u65 Z68 65)⟩,⟨Z1047,(R Z4782 u76 76),Z1047,Z1047⟩,⟨Z1977,Z5592,Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R Z6500 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R Z7455 u31 31),(R u71 Z329 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z4968 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5713 u117 117),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z3059 121),(R Z6754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z603,(R Z4415 u93 93),Z7678,Z603⟩,⟨(R u1 Z1672 1),Z5235,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2367 62),(R Z5854 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z6859,Z3415,Z3415⟩⟩,⟨⟨Z782,Z4584,Z782,Z782⟩,⟨(R u52 Z1834 52),Z5481,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2556 u117 117),Z6216,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,(R Z6996 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3895 u76 76),(R Z7260 u31 31),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R Z4832 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5626,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2843 63),(R (R Z6576 u31 31) u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,Z7521,(R u71 Z363 71)⟩,⟨Z1391,Z4994,Z1391,Z1391⟩,⟨Z2255,(R Z5743 u117 117),Z2255,Z2255⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6784 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z653,(R Z4458 u120 120),Z7727,Z653⟩,⟨Z1732,Z5266,Z1732,Z1732⟩,⟨(R u63 Z2411 63),Z5980,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3454,(R Z6889 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5506 u120 120),Z1879,Z1879⟩,⟨(R u52 Z2623 52),Z6284,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3707,(R (R Z7044 u31 31) u74 74),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R Z7053 u74 74),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4666,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5518 u93 93) u120 120),Z1897,Z1897⟩,⟨(R (R Z2660 u99 99) u116 116),Z6305,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3974 u76 76),Z7268,(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,(R Z4839 u76 76),Z1118,Z1118⟩,⟨Z2042,Z5633,Z2042,Z2042⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6592 u31 31),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4234,(R Z7568 u28 28),(R u71 Z368 71)⟩,⟨Z1427,(R Z4999 u120 120),Z1427,Z1427⟩,⟨Z2260,(R Z5750 u120 120),Z2260,Z2260⟩,⟨(R u126 Z3202 126),Z6790,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z669,Z4471,(R (R Z7737 u28 28) u31 31),Z669⟩,⟨Z1739,(R Z5274 u120 120),Z1739,Z1739⟩,⟨(R u107 Z2440 107),(R Z5996 u31 31),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3470,(R (R Z6894 u74 74) u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,(R (R Z7098 u31 31) u74 74),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R Z4699 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1937,(R Z5544 u93 93),Z1937,Z1937⟩,⟨(R u52 Z2677 52),(R Z6376 u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z269,(R Z4018 u76 76),(R Z7334 u31 31),Z269⟩,⟨(R u20 Z1193 20),(R Z4884 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2080 u120 120),Z5666,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2946 57),Z6715,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,Z4338,(R Z7596 u28 28),Z462⟩,⟨(R (R Z1600 u87 87) u93 93),Z5031,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2294 u76 76),Z5781,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3323,Z6817,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4524,(R Z7799 u99 99),(R u7 Z714 7)⟩,⟨Z1760,(R (R Z5307 u117 117) u120 120),Z1760,Z1760⟩,⟨Z2485,Z6060,Z2485,Z2485⟩,⟨Z3575,Z6928,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z7155 u74 74) u99 99),(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4745 u76 76),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1963,(R Z5575 u93 93),Z1963,Z1963⟩,⟨(R Z2743 u61 61),(R Z6456 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4063,(R Z7413 u28 28),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4927,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2145,Z5696,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6740 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z551,(R Z4379 u93 93),(R Z7634 u31 31),Z551⟩,⟨Z1649,Z5210,Z1649,Z1649⟩,⟨Z2346,(R Z5833 u117 117),Z2346,Z2346⟩,⟨Z3375,(R Z6845 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z762,Z4564,Z762,Z762⟩,⟨Z1823,(R Z5451 u120 120),Z1823,Z1823⟩,⟨Z2504,Z6172,Z2504,Z2504⟩,⟨Z3620,Z6970,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R Z7218 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z4810 u76 76) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z6524,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4112 u120 120),Z7467,(R u7 Z336 7)⟩,⟨Z1372,(R Z4977 u93 93),Z1372,Z1372⟩,⟨(R u107 Z2225 107),(R Z5728 u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3107,Z6760,Z3107,Z3107⟩⟩,⟨⟨Z620,Z4431,(R Z7699 u31 31),Z620⟩,⟨(R u65 Z1694 65),(R Z5244 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2384 126),(R (R Z5863 u117 117) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,(R Z6866 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z800,Z4631,Z800,Z800⟩,⟨Z1855,Z5486,Z1855,Z1855⟩,⟨Z2593,Z6240,Z2593,Z2593⟩,⟨Z3668,Z7012,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R (R Z7061 u74 74) u99 99),(R u1 Z11 1)⟩,⟨Z864,Z4676,Z864,Z864⟩,⟨(R Z1918 u117 117),(R Z5527 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6320,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3990 u76 76),Z7278,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z4846 u76 76) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,(R Z5640 u120 120),Z2052,Z2052⟩,⟨(R u52 Z2885 52),(R Z6632 u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4244 u120 120),(R Z7578 u28 28),(R u1 Z389 1)⟩,⟨Z1464,Z5005,Z1464,Z1464⟩,⟨(R Z2266 u43 43),(R Z5765 u120 120),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6797 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z678,Z4486,(R (R Z7750 u28 28) u99 99),Z678⟩,⟨Z1744,(R Z5288 u117 117),Z1744,Z1744⟩,⟨Z2459,Z6012,Z2459,Z2459⟩,⟨Z3501,(R Z6898 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R (R (R Z7128 u28 28) u31 31) u74 74),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4704,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1949,(R (R Z5548 u93 93) u120 120),Z1949,Z1949⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6408,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨Z290,(R Z4026 u76 76),(R Z7356 u28 28),Z290⟩,⟨Z1202,(R Z4889 u76 76),Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z5681,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6720,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z496,Z4343,(R Z7601 u31 31),Z496⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5037,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2316 u61 61),Z5817,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3333,Z6825,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),Z4534,(R Z7822 u99 99),(R u71 Z733 71)⟩,⟨Z1764,(R Z5424 u93 93),Z1764,Z1764⟩,⟨Z2489,(R Z6076 u99 99),Z2489,Z2489⟩,⟨Z3591,(R Z6939 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7178 u28 28),(R u1 Z43 1)⟩,⟨Z1025,(R Z4749 u76 76),Z1025,Z1025⟩,⟨Z1969,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1969,Z1969⟩,⟨(R u62 Z2774 62),Z6472,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4080,Z7420,(R u71 Z318 71)⟩,⟨(R u90 Z1316 90),Z4953,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2161,(R (R Z5702 u117 117) u120 120),Z2161,Z2161⟩,⟨(R u57 Z3022 57),(R Z6744 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,(R Z4402 u93 93),(R Z7647 u28 28),Z559⟩,⟨(R Z1654 u94 94),(R Z5219 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2354 62),Z5841,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6850 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z771,(R Z4575 u117 117),Z771,Z771⟩,⟨Z1827,(R Z5461 u120 120),Z1827,Z1827⟩,⟨(R u57 Z2512 57),Z6188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,Z6976,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,Z7224,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z4819 u76 76) u93 93),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5609,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2827 63),(R (R Z6544 u28 28) u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4195,(R Z7492 u31 31),(R u7 Z340 7)⟩,⟨Z1381,Z4984,Z1381,Z1381⟩,⟨(R u107 Z2238 107),Z5733,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3120 u122 122),(R Z6769 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z632,Z4443,(R Z7705 u99 99),Z632⟩,⟨Z1712,(R Z5254 u117 117),Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z5886,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3437,Z6875,Z3437,Z3437⟩⟩,⟨⟨Z808,(R Z4639 u120 120),Z808,Z808⟩,⟨(R (R Z1865 u99 99) u116 116),Z5492,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6252,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3675,Z7024,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R (R Z7072 u28 28) u74 74),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R Z4684 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1922 u117 117),(R Z5532 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u52 Z2669 52),Z6336,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3998 u76 76),(R Z7298 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4863 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R (R Z5647 u117 117) u120 120),Z2058,Z2058⟩,⟨(R u57 Z2933 57),(R Z6652 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4318,Z7587,(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),Z5014,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2271 107),(R Z5770 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3302 126),Z6807,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4495,(R Z7771 u31 31),(R (R Z699 u74 74) u94 94)⟩,⟨Z1752,(R Z5295 u120 120),Z1752,Z1752⟩,⟨Z2472,(R Z6032 u74 74),Z2472,Z2472⟩,⟨Z3524,Z6912,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R (R Z7137 u31 31) u74 74),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),(R Z4715 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1954,(R (R Z5563 u93 93) u120 120),Z1954,Z1954⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6420,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z295,(R (R Z4038 u76 76) u120 120),(R Z7364 u31 31),Z295⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z4894 u76 76) u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2117 121),Z5687,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z6724 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4358 u120 120),(R Z7613 u99 99),(R Z517 u43 43)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5042,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨Z3341,Z6834,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R Z4540 u117 117),Z7843,(R u71 Z742 71)⟩,⟨(R Z1789 u43 43),Z5431,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2495,(R Z6104 u74 74),Z2495,Z2495⟩,⟨Z3596,(R Z6950 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7192 u28 28),(R u65 Z64 65)⟩,⟨Z1041,(R Z4778 u76 76),Z1041,Z1041⟩,⟨Z1974,Z5588,Z1974,Z1974⟩,⟨(R u62 Z2783 62),(R Z6493 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4095,(R Z7448 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z4963 u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5710,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6750,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4411 u93 93) u120 120),(R Z7659 u31 31),(R Z572 u28 28)⟩,⟨Z1659,(R Z5228 u93 93),Z1659,Z1659⟩,⟨(R u62 Z2362 62),(R (R Z5847 u117 117) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R Z6856 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z778,(R Z4580 u120 120),Z778,Z778⟩,⟨Z1831,(R Z5469 u117 117),Z1831,Z1831⟩,⟨(R u121 Z2542 121),Z6204,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6991,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3884,(R Z7252 u28 28),(R u20 Z158 20)⟩,⟨Z1099,(R (R Z4824 u76 76) u93 93),Z1099,Z1099⟩,⟨(R u71 Z2013 71),(R Z5614 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2834 63),(R Z6560 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4208,(R Z7512 u28 28),(R u7 Z344 7)⟩,⟨Z1388,(R Z4988 u120 120),Z1388,Z1388⟩,⟨Z2242,(R Z5739 u117 117),Z2242,Z2242⟩,⟨(R u62 Z3189 62),Z6780,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z650 u93 93),Z4452,(R Z7717 u99 99),(R Z650 u93 93)⟩,⟨Z1726,Z5261,Z1726,Z1726⟩,⟨Z2403,Z5968,Z2403,Z2403⟩,⟨Z3446,(R Z6886 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5501,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2613,(R Z6268 u99 99),Z2613,Z2613⟩,⟨Z3691,(R Z7040 u74 74),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R Z7079 u74 74),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R Z4694 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1927,(R (R Z5538 u93 93) u117 117),Z1927,Z1927⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6356,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z264,(R Z4006 u76 76),(R Z7322 u28 28),Z264⟩,⟨(R u7 Z1148 7),(R Z4877 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z5658,Z2074,Z2074⟩,⟨(R u57 Z2939 57),Z6672,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4326,(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),(R Z5018 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2279,(R Z5776 u120 120),Z2279,Z2279⟩,⟨Z3319,(R Z6811 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4502 u120 120),(R Z7787 u31 31),(R (R Z704 u74 74) u94 94)⟩,⟨Z1756,Z5301,Z1756,Z1756⟩,⟨(R Z2479 u64 64),Z6048,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3533,(R Z6922 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7145 u74 74) u99 99),Z35⟩,⟨(R u20 Z976 20),(R Z4724 u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1959,(R (R Z5568 u93 93) u117 117),Z1959,Z1959⟩,⟨Z2726,Z6436,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z302 7),(R Z4044 u76 76),(R Z7379 u99 99),(R u7 Z302 7)⟩,⟨(R u57 Z1248 57),(R (R Z4899 u76 76) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5691,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2963 121),(R Z6735 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4363,Z7623,(R Z540 u76 76)⟩,⟨Z1638,(R Z5048 u120 120),Z1638,Z1638⟩,⟨Z2339,(R Z5828 u117 117),Z2339,Z2339⟩,⟨Z3355,(R Z6840 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4548,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z5444,Z1819,Z1819⟩,⟨Z2500,(R Z6128 u74 74),Z2500,Z2500⟩,⟨Z3616,(R Z6961 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7199,(R u65 Z71 65)⟩,⟨Z1049,(R Z4801 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z5593,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z6504,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4107 u117 117),(R Z7456 u31 31),(R u71 Z331 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4971 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5714 u120 120),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6755 u31 31),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z606,(R Z4416 u93 93),(R (R Z7688 u28 28) u31 31),Z606⟩,⟨(R u1 Z1674 1),Z5237,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2368 62),Z5855,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,Z6862,Z3417,Z3417⟩⟩,⟨⟨Z783,Z4623,Z783,Z783⟩,⟨(R u52 Z1835 52),Z5482,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2560,Z6220,Z2560,Z2560⟩,⟨Z3661,(R Z7003 u31 31),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3898,(R Z7261 u31 31),(R Z189 u76 76)⟩,⟨Z1105,(R Z4833 u76 76),Z1105,Z1105⟩,⟨Z2030,Z5627,Z2030,Z2030⟩,⟨Z2848,(R Z6577 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R (R Z7522 u28 28) u31 31),(R u71 Z364 71)⟩,⟨Z1392,Z4995,Z1392,Z1392⟩,⟨Z2256,(R Z5744 u120 120),Z2256,Z2256⟩,⟨(R u126 Z3195 126),Z6785,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z654,(R Z4459 u120 120),(R (R Z7733 u28 28) u31 31),Z654⟩,⟨Z1734,Z5269,Z1734,Z1734⟩,⟨(R Z2423 u43 43),Z5984,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3455,(R Z6890 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z845 65),(R Z4659 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5509 u93 93),Z1888,Z1888⟩,⟨Z2630,Z6292,Z2630,Z2630⟩,⟨Z3708,(R (R Z7046 u74 74) u99 99),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R Z7056 u74 74),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4667,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z5519 u93 93),Z1898,Z1898⟩,⟨(R Z2661 u116 116),Z6308,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z194,(R Z3976 u76 76),Z7269,Z194⟩,⟨Z1121,(R Z4842 u76 76),Z1121,Z1121⟩,⟨Z2044,(R Z5634 u117 117),Z2044,Z2044⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6600 u31 31),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4235,(R Z7569 u31 31),(R u71 Z369 71)⟩,⟨(R u90 Z1433 90),Z5000,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2261,Z5761,Z2261,Z2261⟩,⟨(R u126 Z3207 126),Z6793,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z675,Z4474,(R (R Z7740 u28 28) u31 31),Z675⟩,⟨Z1740,Z5275,Z1740,Z1740⟩,⟨(R Z2451 u127 127),Z6000,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3471,(R Z6895 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7107 u74 74),(R u65 Z24 65)⟩,⟨(R u20 Z926 20),(R Z4700 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1943,(R Z5545 u93 93),Z1943,Z1943⟩,⟨(R u52 Z2678 52),Z6380,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z270,(R Z4020 u76 76),Z7337,Z270⟩,⟨(R u20 Z1195 20),(R (R Z4885 u76 76) u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2081 u120 120),Z5667,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2947 57),Z6716,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4339,(R Z7597 u31 31),(R Z464 u26 26)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5033 u120 120),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2295,(R (R Z5783 u117 117) u120 120),Z2295,Z2295⟩,⟨Z3324,(R Z6819 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),Z4527,Z7804,(R u7 Z716 7)⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨Z2486,(R Z6064 u28 28),Z2486,Z2486⟩,⟨Z3578,Z6934,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7158 u74 74),(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4746 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1965,(R (R Z5577 u93 93) u117 117),Z1965,Z1965⟩,⟨(R Z2744 u61 61),(R Z6460 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4064,(R Z7414 u31 31),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4929,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2151,(R Z5698 u117 117),Z2151,Z2151⟩,⟨Z3018,(R (R Z6741 u74 74) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z553,(R Z4382 u93 93),Z7639,Z553⟩,⟨Z1650,Z5212,Z1650,Z1650⟩,⟨Z2347,(R Z5835 u120 120),Z2347,Z2347⟩,⟨Z3376,(R Z6847 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨(R u52 Z1824 52),Z5452,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2505,Z6176,Z2505,Z2505⟩,⟨Z3632,Z6971,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,Z7219,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z4813 u76 76) u93 93),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5601,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6532,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R Z7469 u99 99),(R u7 Z337 7)⟩,⟨Z1373,Z4979,Z1373,Z1373⟩,⟨(R u107 Z2228 107),(R Z5729 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3116,Z6761,Z3116,Z3116⟩⟩,⟨⟨Z621,Z4437,(R Z7700 u31 31),Z621⟩,⟨(R u65 Z1695 65),Z5245,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2386 126),(R Z5864 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,(R Z6868 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z805 u76 76),Z4632,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1857,Z5488,Z1857,Z1857⟩,⟨Z2596,Z6244,Z2596,Z2596⟩,⟨Z3670,(R Z7016 u99 99),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7064 u74 74),(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R Z4679 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1919,(R (R Z5528 u93 93) u117 117),Z1919,Z1919⟩,⟨(R Z2665 u99 99),(R Z6324 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3992 u76 76),Z7283,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4847 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2053,Z5641,Z2053,Z2053⟩,⟨Z2888,(R Z6636 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R Z7579 u31 31),(R u1 Z392 1)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5009 u120 120),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2267 u43 43),Z5766,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6799 u99 99),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z4487,(R (R Z7753 u28 28) u99 99),Z680⟩,⟨Z1746,(R Z5289 u120 120),Z1746,Z1746⟩,⟨Z2461,Z6016,Z2461,Z2461⟩,⟨Z3503,(R Z6900 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R (R (R Z7130 u28 28) u74 74) u99 99),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4711 u117 117) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1951,(R Z5549 u93 93),Z1951,Z1951⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6409 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z291,(R Z4030 u76 76),(R Z7357 u28 28),Z291⟩,⟨Z1222,(R (R Z4890 u76 76) u117 117),Z1222,Z1222⟩,⟨(R u57 Z2093 57),Z5682,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z6721 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,Z4344,(R Z7605 u99 99),Z499⟩,⟨Z1606,(R Z5038 u117 117),Z1606,Z1606⟩,⟨(R Z2318 u61 61),Z5818,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3335,(R Z6829 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),Z4535,(R Z7823 u99 99),(R u71 Z736 71)⟩,⟨Z1771,(R Z5426 u93 93),Z1771,Z1771⟩,⟨Z2490,Z6080,Z2490,Z2490⟩,⟨Z3593,Z6940,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7179 u31 31),(R u1 Z44 1)⟩,⟨Z1027,(R (R Z4770 u76 76) u93 93),Z1027,Z1027⟩,⟨Z1971,(R (R Z5582 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u62 Z2777 62),Z6476,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4083,(R Z7434 u28 28),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4954,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2162,(R Z5703 u117 117),Z2162,Z2162⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6745 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z561,(R Z4403 u93 93),(R Z7651 u28 28),Z561⟩,⟨(R Z1655 u94 94),(R Z5223 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2356 62),(R Z5843 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6851 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z774,(R Z4576 u117 117),Z774,Z774⟩,⟨(R u52 Z1828 52),Z5465,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,Z6978,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R Z7239 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R Z4820 u76 76) u93 93),Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z5610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,(R Z6548 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z341 7),Z4196,Z7500,(R u7 Z341 7)⟩,⟨Z1384,Z4985,Z1384,Z1384⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5734 u117 117),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6770 u31 31),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z646 u93 93),Z4447,Z7708,(R Z646 u93 93)⟩,⟨Z1717,(R Z5255 u120 120),Z1717,Z1717⟩,⟨(R u126 Z2393 126),(R Z5918 u31 31),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z6878,Z3441,Z3441⟩⟩,⟨⟨(R Z809 u76 76),(R Z4640 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1866 u99 99),(R Z5496 u120 120),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6256 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3677,Z7026,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R (R Z7073 u31 31) u74 74),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),Z4686,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1923 u117 117),(R Z5534 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6340,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3999 u76 76),(R Z7300 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4865 u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z5648 u117 117),Z2061,Z2061⟩,⟨(R u57 Z2935 57),Z6656,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4319,(R (R Z7588 u28 28) u31 31),(R u65 Z427 65)⟩,⟨(R u62 Z1504 62),Z5015,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2273 107),(R Z5771 u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3303 126),(R Z6808 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4496,(R Z7772 u31 31),(R (R Z701 u74 74) u94 94)⟩,⟨Z1753,Z5296,Z1753,Z1753⟩,⟨(R Z2475 u64 64),Z6040,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3527,Z6913,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R (R Z7139 u31 31) u74 74),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R Z4716 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1955,(R Z5564 u93 93),Z1955,Z1955⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6424 u99 99),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z296,(R (R Z4039 u76 76) u120 120),(R Z7365 u31 31),Z296⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z4895 u76 76) u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2119 121),Z5688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6727,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4359 u120 120),(R Z7614 u99 99),(R Z518 u43 43)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5044 u120 120),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2332,Z5823,Z2332,Z2332⟩,⟨Z3351,Z6835,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R Z4543 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),Z5433,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2497,(R Z6108 u74 74),Z2497,Z2497⟩,⟨Z3613,Z6955,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R Z7193 u31 31),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4780 u76 76) u117 117),Z1044,Z1044⟩,⟨Z1975,Z5590,Z1975,Z1975⟩,⟨(R u62 Z2786 62),(R Z6496 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4099,(R Z7449 u28 28),(R u71 Z326 71)⟩,⟨Z1341,Z4964,Z1341,Z1341⟩,⟨(R (R Z2185 u74 74) u122 122),Z5711,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z3048 121),Z6751,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R (R Z4412 u93 93) u120 120),(R Z7672 u99 99),Z599⟩,⟨(R u1 Z1663 1),(R (R Z5232 u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),(R Z5848 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩,⟨⟨Z779,Z4582,Z779,Z779⟩,⟨(R u52 Z1832 52),(R Z5470 u120 120),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2547 121),(R Z6208 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R (R Z6992 u28 28) u31 31),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3885,(R Z7253 u28 28),(R u20 Z161 20)⟩,⟨Z1100,(R Z4826 u76 76),Z1100,Z1100⟩,⟨(R u71 Z2018 71),Z5615,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2836 63),(R Z6568 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4212,(R Z7513 u31 31),(R u71 Z361 71)⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨Z2253,(R Z5740 u120 120),Z2253,Z2253⟩,⟨(R u62 Z3191 62),Z6782,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4454 u117 117),Z7719,(R Z651 u93 93)⟩,⟨Z1729,(R Z5264 u117 117),Z1729,Z1729⟩,⟨(R u63 Z2404 63),Z5972,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3451,(R Z6887 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R (R Z5503 u117 117) u120 120),Z1871,Z1871⟩,⟨(R u52 Z2619 52),Z6272,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3692,(R Z7042 u74 74),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z7086 u31 31) u74 74),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z4695 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R (R Z5539 u93 93) u120 120),Z1928,Z1928⟩,⟨(R u52 Z2674 52),Z6360,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z265,(R Z4008 u76 76),(R Z7325 u99 99),Z265⟩,⟨Z1182,(R (R Z4879 u76 76) u117 117),Z1182,Z1182⟩,⟨(R Z2077 u120 120),(R Z5660 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2940 57),Z6680,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4328,(R Z7592 u28 28),(R Z436 u74 74)⟩,⟨(R u62 Z1516 62),Z5019,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2280,Z5777,Z2280,Z2280⟩,⟨Z3320,Z6812,Z3320,Z3320⟩⟩,⟨⟨Z705,(R Z4504 u120 120),(R Z7788 u31 31),Z705⟩,⟨Z1757,(R Z5303 u117 117),Z1757,Z1757⟩,⟨(R Z2480 u64 64),Z6052,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z6923 u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7147 u74 74),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4734 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1960,(R (R Z5569 u93 93) u120 120),Z1960,Z1960⟩,⟨Z2735,Z6440,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z4055,Z7398,(R u7 Z304 7)⟩,⟨(R u57 Z1253 57),(R (R Z4901 u76 76) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6737 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z547,Z4364,Z7626,Z547⟩,⟨Z1639,Z5049,Z1639,Z1639⟩,⟨Z2342,(R Z5829 u120 120),Z2342,Z2342⟩,⟨Z3359,(R (R Z6841 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),Z4558,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z5447,Z1820,Z1820⟩,⟨Z2501,(R (R Z6132 u28 28) u74 74),Z2501,Z2501⟩,⟨Z3617,(R Z6962 u31 31),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3873,(R Z7206 u31 31),(R Z87 u74 74)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4805 u76 76),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R Z5595 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),(R Z6508 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4108 u117 117),(R Z7457 u31 31),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z4972 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u107 Z2216 107),Z5715,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3071,Z6756,Z3071,Z3071⟩⟩,⟨⟨Z609,Z4422,(R Z7692 u28 28),Z609⟩,⟨(R u1 Z1677 1),Z5239,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2377 126),(R (R Z5857 u117 117) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,(R Z6863 u99 99),Z3420,Z3420⟩⟩,⟨⟨Z788,Z4624,Z788,Z788⟩,⟨Z1836,Z5483,Z1836,Z1836⟩,⟨(R u52 Z2572 52),Z6224,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3663,(R Z7004 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3914,(R Z7264 u31 31),(R Z190 u84 84)⟩,⟨Z1108,(R (R Z4834 u76 76) u117 117),Z1108,Z1108⟩,⟨Z2032,(R Z5629 u120 120),Z2032,Z2032⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6580 u31 31),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4224,(R Z7534 u31 31),(R u71 Z365 71)⟩,⟨Z1393,Z4996,Z1393,Z1393⟩,⟨Z2257,Z5745,Z2257,Z2257⟩,⟨(R u126 Z3197 126),(R Z6786 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z656,Z4462,(R (R (R Z7734 u28 28) u31 31) u99 99),Z656⟩,⟨Z1735,Z5270,Z1735,Z1735⟩,⟨(R u107 Z2428 107),Z5988,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3456,(R (R Z6891 u28 28) u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),(R Z4660 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5511 u93 93),Z1893,Z1893⟩,⟨Z2632,Z6296,Z2632,Z2632⟩,⟨Z3710,(R Z7048 u74 74),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R (R Z7058 u28 28) u74 74),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4668,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5525 u93 93),Z1899,Z1899⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6312 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3983 u76 76),(R Z7273 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4844 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2047,(R Z5635 u120 120),Z2047,Z2047⟩,⟨(R u52 Z2879 52),(R Z6604 u99 99),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4240 u117 117),(R Z7571 u99 99),(R u71 Z370 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5002,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,Z5762,Z2262,Z2262⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6795,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z676,Z4482,(R Z7743 u28 28),Z676⟩,⟨Z1741,Z5285,Z1741,Z1741⟩,⟨Z2454,(R Z6004 u99 99),Z2454,Z2454⟩,⟨Z3472,(R Z6896 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,(R (R Z7108 u28 28) u74 74),(R u65 Z25 65)⟩,⟨Z943,Z4702,Z943,Z943⟩,⟨Z1946,(R Z5546 u93 93),Z1946,Z1946⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6392,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z271,(R Z4022 u76 76),Z7338,Z271⟩,⟨Z1197,(R (R Z4886 u76 76) u120 120),Z1197,Z1197⟩,⟨(R Z2082 u120 120),(R Z5669 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6718,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z465 u26 26),Z4340,(R (R Z7598 u31 31) u99 99),(R Z465 u26 26)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5034,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2304,(R Z5784 u117 117),Z2304,Z2304⟩,⟨Z3327,(R Z6820 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),Z4528,Z7808,(R u7 Z720 7)⟩,⟨Z1762,(R Z5310 u120 120),Z1762,Z1762⟩,⟨Z2487,(R Z6068 u31 31),Z2487,Z2487⟩,⟨Z3579,(R Z6936 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7173,(R u1 Z41 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z4747 u76 76) u117 117),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1966,(R (R Z5578 u93 93) u120 120),Z1966,Z1966⟩,⟨(R Z2745 u61 61),Z6464,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4067 u93 93),(R Z7416 u99 99),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z4934 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,(R Z5699 u120 120),Z2157,Z2157⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6742 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z555,(R Z4391 u93 93),(R (R Z7643 u28 28) u31 31),Z555⟩,⟨Z1651,Z5214,Z1651,Z1651⟩,⟨Z2348,(R Z5839 u117 117),Z2348,Z2348⟩,⟨Z3378,(R Z6848 u31 31),Z3378,Z3378⟩⟩,⟨⟨Z768,Z4570,Z768,Z768⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨Z2506,Z6180,Z2506,Z2506⟩,⟨Z3633,(R Z6972 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R Z7220 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z4815 u76 76) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5605 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R (R Z6533 u28 28) u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4115,Z7490,(R u7 Z338 7)⟩,⟨Z1375,Z4981,Z1375,Z1375⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5730,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6764,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z625,Z4438,(R Z7701 u31 31),Z625⟩,⟨(R u65 Z1703 65),Z5251,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),(R Z5866 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z6870,Z3430,Z3430⟩⟩,⟨⟨(R Z806 u76 76),(R Z4635 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1859,(R Z5490 u117 117),Z1859,Z1859⟩,⟨Z2605,Z6245,Z2605,Z2605⟩,⟨Z3671,Z7022,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7069 u74 74),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R Z4682 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1920 u117 117),(R (R Z5529 u93 93) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u52 Z2667 52),Z6328,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3994 u76 76) u93 93),Z7295,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4857 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,(R Z5644 u120 120),Z2054,Z2054⟩,⟨(R u52 Z2897 52),(R Z6640 u99 99),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R Z7581 u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5010,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u107 Z2269 107),Z5768,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6805,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4490,(R Z7759 u28 28),Z687⟩,⟨Z1749,Z5290,Z1749,Z1749⟩,⟨Z2463,Z6020,Z2463,Z2463⟩,⟨Z3517,Z6909,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R (R Z7132 u28 28) u74 74),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z4712 u117 117) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1952,(R Z5559 u93 93),Z1952,Z1952⟩,⟨(R u52 Z2683 52),(R Z6412 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z293,(R Z4031 u76 76),(R Z7358 u28 28),Z293⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z4891 u76 76) u120 120),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5683 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2957 121),(R Z6722 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,(R Z4354 u117 117),Z7608,Z514⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5039 u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2319 u61 61),(R Z5819 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,(R Z6830 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),Z4536,(R Z7826 u99 99),(R u71 Z739 71)⟩,⟨(R Z1787 u43 43),(R (R Z5428 u93 93) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2491,Z6084,Z2491,Z2491⟩,⟨Z3594,Z6942,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7189,(R u1 Z45 1)⟩,⟨Z1032,(R Z4771 u76 76),Z1032,Z1032⟩,⟨Z1972,(R (R Z5584 u93 93) u120 120),Z1972,Z1972⟩,⟨(R u62 Z2780 62),Z6484,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4091,(R Z7435 u31 31),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z4956,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2164,(R Z5705 u120 120),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6747 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z564,(R (R Z4407 u93 93) u117 117),(R Z7654 u31 31),Z564⟩,⟨(R Z1656 u94 94),(R Z5225 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2358 62),(R Z5844 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z6852 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z776,(R Z4578 u120 120),Z776,Z776⟩,⟨Z1829,Z5466,Z1829,Z1829⟩,⟨(R u121 Z2535 121),(R Z6196 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z6983 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R Z7248 u28 28) u31 31),Z141⟩,⟨Z1088,(R (R (R Z4822 u76 76) u93 93) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5611,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2830 63),(R Z6549 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4199 u93 93),(R Z7503 u31 31),(R u7 Z342 7)⟩,⟨Z1386,Z4986,Z1386,Z1386⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5735 u120 120),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6772 u99 99),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z647,Z4450,(R Z7713 u99 99),Z647⟩,⟨Z1720,Z5256,Z1720,Z1720⟩,⟨(R u126 Z2394 126),(R Z5960 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z6884 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R Z810 u76 76),Z4642,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5497,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2611 u122 122),(R Z6260 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3689,Z7027,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,(R (R Z7075 u74 74) u99 99),(R u1 Z17 1)⟩,⟨(R u90 Z908 90),Z4687,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,(R Z5535 u93 93),Z1924,Z1924⟩,⟨(R u52 Z2671 52),Z6348,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z247,(R Z4002 u76 76),Z7303,Z247⟩,⟨(R u7 Z1141 7),(R Z4866 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,(R Z5650 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2936 57),Z6660,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),Z5016,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2274 107),Z5772,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3306 126),(R Z6809 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4499 u117 117),(R (R Z7777 u31 31) u99 99),(R Z702 u94 94)⟩,⟨Z1754,(R Z5299 u117 117),Z1754,Z1754⟩,⟨(R Z2477 u64 64),Z6041,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,Z6919,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R (R Z7140 u31 31) u74 74),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R Z4722 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1956,(R Z5566 u93 93),Z1956,Z1956⟩,⟨Z2723,Z6428,Z2723,Z2723⟩⟩,⟨⟨Z297,(R Z4042 u76 76),(R Z7366 u31 31),Z297⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z4896 u76 76),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5689 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2961 121),(R Z6733 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4360 u120 120),(R Z7617 u99 99),(R Z519 u43 43)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5045,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2334,(R Z5825 u120 120),Z2334,Z2334⟩,⟨Z3352,Z6838,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4546,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5436,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2498,(R Z6112 u74 74),Z2498,Z2498⟩,⟨Z3614,Z6959,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7194,(R u65 Z67 65)⟩,⟨Z1046,(R (R Z4781 u76 76) u120 120),Z1046,Z1046⟩,⟨Z1976,Z5591,Z1976,Z1976⟩,⟨(R u62 Z2787 62),(R Z6497 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R Z7453 u31 31),(R u71 Z327 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z4966 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5712,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6753,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z602,(R Z4414 u93 93),Z7674,Z602⟩,⟨(R u1 Z1666 1),(R Z5233 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),(R Z5850 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩,⟨⟨Z780,Z4583,Z780,Z780⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z6995 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3886,(R (R Z7258 u31 31) u99 99),Z163⟩,⟨Z1102,(R Z4830 u76 76),Z1102,Z1102⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2839 63),(R Z6572 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,Z7518,(R u71 Z362 71)⟩,⟨Z1390,Z4991,Z1390,Z1390⟩,⟨Z2254,Z5741,Z2254,Z2254⟩,⟨(R u62 Z3193 62),(R Z6783 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z652,(R Z4455 u117 117),Z7723,Z652⟩,⟨Z1730,(R Z5265 u120 120),Z1730,Z1730⟩,⟨(R u63 Z2409 63),Z5976,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3452,(R Z6888 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,(R Z5504 u117 117),Z1876,Z1876⟩,⟨(R u52 Z2620 52),Z6276,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3696,(R (R Z7043 u28 28) u74 74),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R Z7096 u74 74),(R u65 Z21 65)⟩,⟨Z917,(R Z4696 u117 117),Z917,Z917⟩,⟨Z1930,(R Z5540 u93 93),Z1930,Z1930⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6364 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z267,(R Z4010 u76 76),Z7332,Z267⟩,⟨(R u20 Z1187 20),(R (R Z4880 u76 76) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2078,Z5661,Z2078,Z2078⟩,⟨(R u57 Z2941 57),Z6688,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,Z4330,(R Z7593 u28 28),Z453⟩,⟨(R u62 Z1520 62),Z5029,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,(R Z5779 u117 117),Z2282,Z2282⟩,⟨Z3321,Z6813,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4506,(R Z7791 u31 31),(R u7 Z707 7)⟩,⟨Z1758,(R Z5304 u120 120),Z1758,Z1758⟩,⟨Z2481,Z6056,Z2481,Z2481⟩,⟨Z3572,(R Z6925 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R (R Z7153 u74 74) u99 99),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z4737 u76 76) u93 93),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1961,(R Z5570 u93 93),Z1961,Z1961⟩,⟨(R Z2740 u61 61),Z6448,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4056,Z7400,(R u7 Z305 7)⟩,⟨(R u57 Z1254 57),Z4925,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),(R Z5694 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6738 u28 28) u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z548,(R Z4371 u93 93),Z7627,Z548⟩,⟨Z1640,(R Z5052 u117 117),Z1640,Z1640⟩,⟨Z2344,Z5830,Z2344,Z2344⟩,⟨Z3372,(R Z6843 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z754,Z4560,Z754,Z754⟩,⟨(R u52 Z1821 52),Z5448,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2502,(R (R Z6136 u31 31) u74 74),Z2502,Z2502⟩,⟨Z3618,(R Z6964 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z7216,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4808 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),Z6512,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4110 u120 120),(R Z7458 u31 31),Z334⟩,⟨Z1369,(R (R Z4975 u93 93) u117 117),Z1369,Z1369⟩,⟨(R u107 Z2221 107),Z5725,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6757 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z615,Z4423,(R Z7697 u31 31),Z615⟩,⟨(R u1 Z1678 1),Z5240,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2380 126),(R Z5858 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R Z6864 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z794,Z4628,Z794,Z794⟩,⟨(R u52 Z1837 52),(R Z5484 u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2576 52),Z6232,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3665,(R Z7005 u31 31),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3966,Z7266,(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4835 u76 76) u120 120),Z1114,Z1114⟩,⟨Z2035,Z5630,Z2035,Z2035⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6584 u31 31),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4227,(R Z7535 u31 31),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),Z4997,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2258,(R (R Z5747 u117 117) u120 120),Z2258,Z2258⟩,⟨(R u126 Z3198 126),Z6788,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z657,Z4463,(R (R Z7735 u28 28) u31 31),Z657⟩,⟨Z1736,Z5271,Z1736,Z1736⟩,⟨(R u107 Z2434 107),(R Z5992 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,(R (R Z6892 u31 31) u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R Z4662 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5513 u93 93),Z1894,Z1894⟩,⟨Z2652,Z6300,Z2652,Z2652⟩,⟨Z3713,(R Z7049 u74 74),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34471 ok34471)
