import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112160655638556) (lf 155653) (lf 155653)) (node (lf 128655344124075) (lf 8781397851398063046664) (lf 128655344124075) (lf 128655344124075)) (lf 1062970472097415308) (lf 1974385)) (node (node (lf 3288473613) (lf 1736788) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 1044931880505704468) (lf 135802102669479) (lf 135802102669479)) (lf 122609976533143) (lf 2105581)) (node (node (lf 12416376981) (lf 136351925076026) (lf 12416376981) (lf 12416376981)) (node (lf 1441187619047702576) (lf 792721501253402656) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1008928926440472734) (lf 3244331)) (node (node (lf 14966579351) (lf 8855464092651374805076) (lf 14966579351) (lf 14966579351)) (node (lf 113812943986883) (lf 127556637884486) (lf 113812943986883) (lf 113812943986883)) (lf 136904835916005) (lf 3359083))) (node (node (node (lf 4630585349) (lf 9150638988642703196188) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 7453367386077380771848) (lf 12819243183) (lf 12819243183)) (lf 16040714439) (lf 974947)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 7010528442413815775254) (lf 136902151184567) (lf 136902151184567)) (lf 66526963769429) (lf 3514795)) (node (node (lf 1270046982769172498) (lf 7822338331533634011208) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 5033730115) (lf 828759099599880230) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3547567)) (node (node (lf 106113677893777) (lf 128657222615126) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 1044943978355015748) (lf 40136939708425) (lf 40136939708425)) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 9731907717) (lf 136351925076026) (lf 9731907717) (lf 9731907717)) (node (lf 132504104607889) (lf 7231790286609372577804) (lf 132504104607889) (lf 132504104607889)) (lf 14295916739) (lf 958549)) (node (node (lf 1243008891726479364) (lf 112162400469046) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911276699) (lf 7231979443291280621590) (lf 105015911276699) (lf 105015911276699)) (lf 122060556353690) (lf 3293455)) (node (node (lf 15944730714125) (lf 123158724870216) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 8781505956480817807402) (lf 55531042054213) (lf 55531042054213)) (lf 15638241477) (lf 3457357)) (node (node (lf 12013887651) (lf 131956697071716) (lf 12013887651) (lf 12013887651)) (lf 127556839309448) (lf 7315742797) (lf 109961632350236))) (node (node (node (lf 385041) (lf 1638472) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 828759097855049740) (lf 12550824083) (lf 12550824083)) (lf 120960574963908) (lf 206716307161204)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (node (lf 11732417495893667069982) (lf 720660608680460314) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101305037) (lf 3326235)) (node (node (lf 4228128799) (lf 123158993305676) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 127555160703024) (lf 125907571875973) (lf 125907571875973)) (lf 135805324288167) (lf 3162463)) (node (node (lf 126456052433063) (lf 127555160989744) (lf 126456052433063) (lf 126456052433063)) (lf 5167996941) (lf 13503521126143666798638) (lf 102265050841116)))) (node (node (node (node (lf 548883) (lf 8634031075386093895708) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 7231916385199915925512) (lf 3288719403) (lf 3288719403)) (lf 778319) (lf 141303419363561)) (node (node (lf 139273) (lf 1753174) (lf 139273) (lf 139273)) (node (lf 105015642742935) (lf 127553281654804) (lf 105015642742935) (lf 105015642742935)) (lf 999917328870719638) (lf 17249018097)) (node (node (lf 10805747849) (lf 8412634137495366893632) (lf 10805747849) (lf 10805747849)) (node (lf 106115691323553) (lf 101165807894560) (lf 106115691323553) (lf 106115691323553)) (lf 6510338081) (lf 3359031)) (node (node (lf 10625612834976808796176) (lf 8855473099850629562452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023060679) (lf 122058139484248) (lf 127008023060679) (lf 127008023060679)) (lf 136904835915977) (lf 3285391))) (node (node (node (lf 9463472261) (lf 112162400469046) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 1044943974328483848) (lf 16040452267) (lf 16040452267)) (lf 7583932489) (lf 811091)) (node (node (lf 10134659219) (lf 1917034) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 7231916392896497319958) (lf 2039993) (lf 2039993)) (lf 12691900403601495457864) (lf 3227913)) (node (node (lf 102814874558611) (lf 7896161336625625464904) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 909828290939273254) (lf 13624713411) (lf 13624713411)) (lf 15772475619) (lf 3342661)) (node (node (lf 15101075617) (lf 8855473106447699329120) (lf 15101075617) (lf 15101075617)) (node (lf 5973286981) (lf 127556637098054) (lf 5973286981) (lf 5973286981)) (lf 131407546245323) (lf 3187075))) (node (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 8191020978444014092300) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 14430134419) (lf 8121147447)) (node (node (lf 10537312403) (lf 8855401025763917086774) (lf 10537312403) (lf 10537312403)) (node (lf 104466155454618) (lf 8191210135125922136086) (lf 104466155454618) (lf 104466155454618)) (lf 1810525) (lf 3227925)) (node (node (lf 88521223397525) (lf 128656283091016) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115943860034904068) (lf 891813893100847152) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 56631493189671) (lf 3260753)) (node (node (lf 15302148228) (lf 136354877866086) (lf 15302148228) (lf 15302148228)) (lf 1486246156383649867) (lf 13429734148749317144652) (lf 123155772080156))) (node (node (node (lf 647215) (lf 125358016593996) (lf 647215) (lf 647215)) (node (lf 12349489300) (lf 101164465717260) (lf 12349489300) (lf 12349489300)) (lf 120960574849172) (lf 140754200477928)) (node (node (lf 1252047979033116695) (lf 8265096210403906191418) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 106115691372719) (lf 792718202718519322) (lf 106115691372719) (lf 106115691372719)) (lf 14832738461) (lf 3211553)) (node (node (lf 6375596059) (lf 9150639015030982262860) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 909831590682116158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 127008828350631) (lf 3318163)) (node (node (lf 19864535048) (lf 828739306377019400) (lf 19864535048) (lf 19864535048)) (lf 7315496973) (lf 132507192090831) (lf 8265006121918684200988)))) (node (node (node (node (lf 1597573) (lf 8265105201110486532124) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 882806691161735176) (lf 3154468903) (lf 3154468903)) (lf 7449731147) (lf 141303419314353)) (node (node (lf 9731940489) (lf 131956428636256) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 8191048005539336503318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798001593970114710) (lf 17248952513)) (node (node (lf 87970997764232) (lf 8265105220901695832128) (lf 87970997764232) (lf 87970997764232)) (node (lf 141300197695665) (lf 8191210140623480274976) (lf 141300197695665) (lf 141300197695665)) (lf 123709958095008) (lf 3440955)) (node (node (lf 10625756967207516225552) (lf 9150666041026793046100) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 963883583378350274) (lf 1071978769453793374) (lf 963883583378350274) (lf 963883583378350274)) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 10000375941) (lf 109963645616186) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 5534689831825006821388) (lf 1450033) (lf 1450033)) (lf 12396716463577138528272) (lf 2023635)) (node (node (lf 10403111059) (lf 7379562420672666271798) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1044931880639922198) (lf 34638576050203) (lf 34638576050203)) (lf 14967087259) (lf 3195149)) (node (node (lf 10671579283) (lf 116561655005256) (lf 10671579283) (lf 10671579283)) (node (lf 14161600707) (lf 1071957877524906022) (lf 14161600707) (lf 14161600707)) (lf 15772442787) (lf 3260743)) (node (node (lf 2886000675) (lf 9150666047623862812768) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 130857453863000) (lf 128106595147973) (lf 128106595147973)) (lf 1071986469458690250) (lf 3416479))) (node (node (node (lf 112709673787525) (lf 128655746220096) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499315) (lf 828747003226963980) (lf 1499315) (lf 1499315)) (lf 51132995625029) (lf 16712130775)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 1044946174291296278) (lf 4362575901) (lf 4362575901)) (lf 6241820749) (lf 3227927)) (node (node (lf 720662262378037388) (lf 8412670172889455689804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 127555698294832) (lf 117111747289283) (lf 117111747289283)) (lf 13208400238163494748198) (lf 3473749)) (node (node (lf 6912663591) (lf 136355548954736) (lf 6912663591) (lf 6912663591)) (lf 129206375243971) (lf 16175177957) (lf 131951865233436))) (node (node (node (lf 1695889) (lf 136353133035596) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 828747003763834900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 48934106488855) (lf 140754200363192)) (node (node (lf 14429642899) (lf 117660227125306) (lf 14429642899) (lf 14429642899)) (node (lf 864796144299327662) (lf 8781541976481743814682) (lf 864796144299327662) (lf 864796144299327662)) (lf 12913153249393488019486) (lf 3326241)) (node (node (lf 10805829787) (lf 8855401042256591503444) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 1071961177267748926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805189808295) (lf 3514795)) (node (node (lf 1342130966160039970) (lf 828744803935240200) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 121509793849485) (lf 131407411994831) (lf 7822320292945868685340)))) (node (node (node (node (lf 106663500726404) (lf 8634085118581622439964) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468967) (lf 127555697967112) (lf 7449468967) (lf 7449468967)) (lf 13893198023) (lf 1153054011731837104)) (node (node (lf 11879456905) (lf 131956697071716) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 720658409657204758) (lf 12953526455) (lf 12953526455)) (lf 53332287348809) (lf 3318163)) (node (node (lf 101165808386184) (lf 125357211287616) (lf 101165808386184) (lf 101165808386184)) (node (lf 1153027620231053472) (lf 999887084515426336) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1859683) (lf 3350935)) (node (node (lf 12953329823) (lf 8855446079352376918102) (lf 12953329823) (lf 12953329823)) (node (lf 1035945575865442498) (lf 1044943977952362558) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117024664621465800) (lf 3252619))) (node (node (node (lf 13221666949) (lf 123157785346106) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 6272559594774731063308) (lf 4362477585) (lf 4362477585)) (lf 1728595) (lf 1728691)) (node (node (lf 14161240211) (lf 8265042165009354391606) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 101165136805910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14967005339) (lf 3162383)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 891813892698193962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603345246266892356) (lf 3195211)) (node (node (lf 1859747) (lf 8855473108646722584676) (lf 1859747) (lf 1859747)) (lf 127556839325892) (lf 1071985919098699946) (lf 3539325))) (node (node (node (lf 918820095555379332) (lf 112163608428616) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550856883) (lf 7010483400919983849484) (lf 12550856883) (lf 12550856883)) (lf 102762974726248130400632852) (lf 16577650871)) (node (node (lf 14295408773) (lf 131953610063926) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211759) (lf 6493974574551758274586) (lf 35738356211759) (lf 35738356211759)) (lf 1810645) (lf 3162395)) (node (node (lf 990879889489035404) (lf 116561923440716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840344261) (lf 1044942877501194288) (lf 125907840344261) (lf 125907840344261)) (lf 135805726957799) (lf 3211609)) (node (node (lf 127005875364007) (lf 101166210785318) (lf 127005875364007) (lf 127005875364007)) (lf 15772246211) (lf 62129856929895) (lf 100066027552796))) (node (node (node (lf 113261375897744) (lf 125358553464916) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015777091751) (lf 7010483405318030360596) (lf 105015777091751) (lf 105015777091751)) (lf 122609976631495) (lf 893021)) (node (node (lf 118209782145171) (lf 9150620990736868098106) (lf 118209782145171) (lf 118209782145171)) (node (lf 860289795624386718) (lf 1044926383752790048) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101321423) (lf 3309863)) (node (node (lf 10671579287) (lf 8634085149367948017748) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 127556503666756) (lf 56630687883331) (lf 56630687883331)) (lf 9076843046387410583718) (lf 3457381)) (node (node (lf 129205167055019) (lf 7231871349203642138632) (lf 129205167055019) (lf 129205167055019)) (lf 990904631520952460) (lf 8855513644349823500462) (lf 7822338307344378200092))))) (node (node (node (node (node (lf 286725) (lf 7896161312436369653788) (lf 286725) (lf 286725)) (node (lf 128655344099490) (lf 828755799051681800) (lf 128655344099490) (lf 128655344099490)) (lf 1695823) (lf 7584210993)) (node (node (lf 139277) (lf 123159664394326) (lf 139277) (lf 139277)) (node (lf 135802102669463) (lf 855785094202769428) (lf 135802102669463) (lf 135802102669463)) (lf 135804653068439) (lf 2105565)) (node (node (lf 10805764233) (lf 109964048269376) (lf 10805764233) (lf 10805764233)) (node (lf 1441187619047702560) (lf 8781442900588476366880) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1843297) (lf 3260715)) (node (node (lf 14966841503) (lf 9150611997831264501844) (lf 14966841503) (lf 14966841503)) (node (lf 118210990497987) (lf 1071965575314260038) (lf 118210990497987) (lf 118210990497987)) (lf 128108608659657) (lf 3195245))) (node (node (node (lf 1409392645) (lf 128653330300956) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 882780299661443080) (lf 16040468655) (lf 16040468655)) (lf 16040845519) (lf 974931)) (node (node (lf 1812111379) (lf 1884262) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1044928582104989718) (lf 16711622839) (lf 16711622839)) (lf 66526426865737) (lf 3547567)) (node (node (lf 87421711769747) (lf 8265060189303468556360) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 855785095410728998) (lf 5033746499) (lf 5033746499)) (lf 15772459235) (lf 3178821)) (node (node (lf 123708011454621) (lf 9150666042126304673878) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286983) (lf 127556502880324) (lf 5973286983) (lf 5973286983)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 13490004101) (lf 1523770) (lf 13490004101) (lf 13490004101)) (node (lf 105564995960976) (lf 7305577262904345001996) (lf 105564995960976) (lf 105564995960976)) (lf 14295916691) (lf 2023543)) (node (node (lf 10182981046450943836164) (lf 8634031089679745056822) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911211163) (lf 7305766419586253045782) (lf 105015911211163) (lf 105015911211163)) (lf 122060556288154) (lf 3326223)) (node (node (lf 18143888187405) (lf 125357748158536) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 127554758049834) (lf 55531042086981) (lf 55531042086981)) (lf 15906676933) (lf 3178833)) (node (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 7584194661) (lf 112160655638556))) (node (node (node (lf 647185) (lf 116561923440716) (lf 647185) (lf 647185)) (node (lf 1515699) (lf 855785093665898508) (lf 1515699) (lf 1515699)) (lf 120960574963860) (lf 1693419988264583256)) (node (node (lf 1252030385236402194) (lf 8412634134196832010298) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106115691405495) (lf 8781370839695903424538) (lf 106115691405495) (lf 106115691405495)) (lf 15101304989) (lf 3391773)) (node (node (lf 6375612447) (lf 8486529206778466173004) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 1071953475720118320) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863) (lf 3211615)) (node (node (lf 1035927981531652258) (lf 5460866824533992112136) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 42336231399437) (lf 13503521126143398363182) (lf 7379562406379015110684)))) (node (node (node (node (lf 548899) (lf 8855392004271011168284) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 7305703361494888349704) (lf 3288719399) (lf 3288719399)) (lf 909391) (lf 132507192074417)) (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 5903651740395191353366) (lf 135802505322647) (lf 135802505322647)) (lf 1108007568553951382) (lf 17249018081)) (node (node (lf 12416360585) (lf 112163071557696) (lf 12416360585) (lf 12416360585)) (node (lf 141300197744817) (lf 127555698163744) (lf 141300197744817) (lf 141300197744817)) (lf 6510288929) (lf 3522871)) (node (node (lf 10625756950164884652048) (lf 126458065109076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118211393151171) (lf 15570763864) (lf 118211393151171) (lf 118211393151171)) (lf 136905372803301) (lf 3309935))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 909801897425715208) (lf 12819226791) (lf 12819226791)) (lf 7584096333) (lf 811059)) (node (node (lf 10403094675) (lf 1966192) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 7305703369191469744150) (lf 16711688377) (lf 16711688377)) (lf 12691900407449987498056) (lf 3260681)) (node (node (lf 10537361555) (lf 8265096218100487585864) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 101166210547750) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 3162439)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899512329) (lf 8781650087062056714310) (lf 4899512329) (lf 4899512329)) (lf 131407411962059) (lf 3219847))) (node (node (node (lf 1206980094371930116) (lf 123158187999296) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1080969475564880016) (lf 1044916486805815308) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1728707) (lf 7986798679)) (node (node (lf 1220755) (lf 117659958689846) (lf 1220755) (lf 1220755)) (node (lf 102816283967642) (lf 1044939577221431318) (lf 102816283967642) (lf 102816283967642)) (lf 6510321749) (lf 3326229)) (node (node (lf 88521223397517) (lf 131954818023496) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342723) (lf 909828291610361904) (lf 112713432342723) (lf 112713432342723)) (lf 61029808136231) (lf 3293521)) (node (node (lf 1368103) (lf 9150666053121420951658) (lf 1368103) (lf 1368103)) (lf 1486246156383641666) (lf 16175177963) (lf 125354795368476))) (node (node (node (lf 1216014783430770704) (lf 126457528238156) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1499191) (lf 127555697999884) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 1153058410315186360)) (node (node (lf 10256777044239291965458) (lf 8412670162993851039802) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 106115691372703) (lf 855785094605422618) (lf 106115691372703) (lf 106115691372703)) (lf 1826911) (lf 3244321)) (node (node (lf 4228112407) (lf 131955086458956) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 104465953390654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135805726941383) (lf 3342687)) (node (node (lf 19864616968) (lf 7231754255613330292744) (lf 19864616968) (lf 19864616968)) (lf 100344827939107644646129676) (lf 132507192090799) (lf 8412580074508629049372)))) (node (node (node (node (lf 1335443) (lf 9150548916650155622428) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 891813890416492552) (lf 4228243499) (lf 4228243499)) (lf 6375989319) (lf 1153054011731837160)) (node (node (lf 10805715085) (lf 136354475212896) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 1044919786011836438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287348821) (lf 17248821441)) (node (node (lf 101165808402580) (lf 117660629778496) (lf 101165808402580) (lf 101165808402580)) (node (lf 869299194036617376) (lf 1044939577892519968) (lf 869299194036617376) (lf 869299194036617376)) (lf 1153045214564941984) (lf 3522875)) (node (node (lf 10625756967207516209168) (lf 131955623329876) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035941177416278210) (lf 130857454469230) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1117024664621465828) (lf 3359091))) (node (node (node (lf 1155205) (lf 112162668904506) (lf 1155205) (lf 1155205)) (node (lf 4362477615) (lf 5682263784414951669772) (lf 4362477615) (lf 4362477615)) (lf 12396716473472877428752) (lf 2023603)) (node (node (lf 12013723795) (lf 7896071254737473241142) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 855785094336987158) (lf 32439015923739) (lf 32439015923739)) (lf 14832787659) (lf 3244301)) (node (node (lf 12550660251) (lf 8265105225299742343240) (lf 12550660251) (lf 12550660251)) (node (lf 15235342531) (lf 1044939578295173158) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 3293511)) (node (node (lf 1368227) (lf 131956428636256) (lf 1368227) (lf 1368227)) (lf 110514274869385) (lf 1071986469458690218) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532083) (lf 7010456379322219577356) (lf 1532083) (lf 1532083)) (lf 51133264076869) (lf 16712130743)) (node (node (lf 1286293) (lf 125356540198966) (lf 1286293) (lf 1286293)) (node (lf 1564735) (lf 999881586957287446) (lf 1564735) (lf 1564735)) (lf 6241820701) (lf 3277079)) (node (node (lf 990879889489084564) (lf 8486457149184428113996) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311491) (lf 1071957878195994672) (lf 125907840311491) (lf 125907840311491)) (lf 131407277777123) (lf 3490133)) (node (node (lf 10847144912193109418018) (lf 666609718516678668) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 15772262603) (lf 16175177933) (lf 136349911810076))) (node (node (node (lf 1433759) (lf 1671244) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 7010456383720266088468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 52232641470535) (lf 1007723)) (node (node (lf 12282224791) (lf 8412724206189379584058) (lf 12282224791) (lf 12282224791)) (node (lf 864796144299327646) (lf 999883785980543002) (lf 864796144299327646) (lf 864796144299327646)) (lf 1576312652513787934) (lf 3162407)) (node (node (lf 10805829783) (lf 9150548947436481200212) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 891820490707484740) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9076870068535266394310) (lf 3375461)) (node (node (lf 1342130966965370923) (lf 828750301493461000) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 121509793800333) (lf 131407411994799) (lf 8265042150715703230492)))) (node (node (node (node (lf 1089541) (lf 9150593952646429409308) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 1071957875511640072) (lf 7449600047) (lf 7449600047)) (lf 14966972619) (lf 1153054011731804336)) (node (node (lf 11879587985) (lf 136354743648356) (lf 11879587985) (lf 11879587985)) (node (lf 1515703) (lf 8191075027137100775446) (lf 1515703) (lf 1515703)) (lf 66526963769431) (lf 3350935)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (node (lf 1153027619828400288) (lf 127554086961184) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 6913040483) (lf 3408193)) (node (node (lf 10805813393) (lf 9150593984532266614870) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 999903577189843006) (lf 1646665) (lf 1646665)) (lf 1117024664621449416) (lf 3375481))) (node (node (node (lf 1613957) (lf 125356808634426) (lf 1613957) (lf 1613957)) (node (lf 7583834161) (lf 6493920523659648335884) (lf 7583834161) (lf 7583834161)) (lf 5839167571) (lf 135255098540210)) (node (node (lf 7748434236364146507923) (lf 8633977046484216512566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 999900282413105174) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14966939803) (lf 3211535)) (node (node (lf 18143888236565) (lf 8486511190180933402696) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 101166478983210) (lf 1613893) (lf 1613893)) (lf 15638241507) (lf 3244363)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 110514207752328) (lf 1941613) (lf 3383707))) (node (node (node (lf 112159850864772) (lf 123158724870216) (lf 112159850864772) (lf 112159850864772)) (node (lf 12282388643) (lf 720652912099065868) (lf 12282388643) (lf 12282388643)) (lf 102762974726246480931749908) (lf 1117028512710705334)) (node (node (lf 1745045) (lf 136351656640566) (lf 1745045) (lf 1745045)) (node (lf 35738356211743) (lf 828750302701420570) (lf 35738356211743) (lf 35738356211743)) (lf 1810637) (lf 3195163)) (node (node (lf 1302559) (lf 8412724216084984234060) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 8191246178216592326704) (lf 112713432342661) (lf 112713432342661)) (lf 131407277777095) (lf 3227993)) (node (node (lf 100067236438178) (lf 101166210834470) (lf 100067236438178) (lf 100067236438178)) (lf 1053955576194228418) (lf 62129856929839) (lf 7822257242551085383708))) (node (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 720657310145576980) (lf 105015777091735) (lf 105015777091735)) (lf 122609976631447) (lf 892989)) (node (node (lf 963870386419851410) (lf 126456320278586) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 828759099197227040) (lf 1581121) (lf 1581121)) (lf 15101321375) (lf 3326247)) (node (node (lf 12819095707) (lf 8855446078252865290324) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512367419458) (lf 1071964475802632260) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 9076870068535266164902) (lf 3506533)) (node (node (lf 129205167022243) (lf 7305658325498614562824) (lf 129205167022243) (lf 129205167022243)) (lf 1062962225558880396) (lf 1080995317913600174) (lf 8265060165114212745244))))) (node (node (node (node (node (lf 548869) (lf 8265096193911231774748) (lf 548869) (lf 548869)) (node (lf 1053944579064422562) (lf 765686709349597192) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 647243) (lf 1657386792662171696)) (node (node (lf 2214731785) (lf 128657222615126) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 127555698065428) (lf 105015642841239) (lf 105015642841239)) (lf 135804116066455) (lf 1941725)) (node (node (lf 12416458903) (lf 7822338327135587500096) (lf 12416458903) (lf 12416458903)) (node (lf 1441187618913386528) (lf 855785095008075808) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6510338137) (lf 3309867)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 111063023157322) (lf 127007083520195) (lf 127007083520195)) (lf 136905372803303) (lf 3162479))) (node (node (node (lf 4630618117) (lf 131951865233436) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 1044942874816839688) (lf 11745452199) (lf 11745452199)) (lf 1071978770998051014) (lf 1007715)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 828759098526138390) (lf 1581241) (lf 1581241)) (lf 66526963769417) (lf 3178761)) (node (node (lf 102815008792731) (lf 8486421118188385828936) (lf 102815008792731) (lf 102815008792731)) (node (lf 6644359235) (lf 882806693175001126) (lf 6644359235) (lf 6644359235)) (lf 15369789635) (lf 3195205)) (node (node (lf 12953329809) (lf 8486529217773582450784) (lf 12953329809) (lf 12953329809)) (node (lf 4899528713) (lf 1071964470836396100) (lf 4899528713) (lf 4899528713)) (lf 109412288176133265261609002) (lf 3506553))) (node (node (node (lf 13490069641) (lf 109964048269376) (lf 13490069641) (lf 13490069641)) (node (lf 131954281685166) (lf 7453151215494289850380) (lf 131954281685166) (lf 131954281685166)) (lf 1761491) (lf 8121147495)) (node (node (lf 1243039678052057092) (lf 116560447045686) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 102816351084699) (lf 7453340372176197894166) (lf 102816351084699) (lf 102816351084699)) (lf 120960373571738) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 8634112164368642523208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 855785096081817648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1062977070778040516) (lf 3211601)) (node (node (lf 1876131) (lf 128658296356966) (lf 1876131) (lf 1876131)) (lf 1486230763086635074) (lf 7584194637) (lf 116558702215196))) (node (node (node (lf 385055) (lf 117661435084876) (lf 385055) (lf 385055)) (node (lf 1466517) (lf 882806691430170636) (lf 1466517) (lf 1466517)) (lf 117112082825364) (lf 206716307144792)) (node (node (lf 1252047977422446610) (lf 9150503897146556252218) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 106115691405487) (lf 828753601236353050) (lf 106115691405487) (lf 106115691405487)) (lf 14832804045) (lf 3490077)) (node (node (lf 2080595991) (lf 125358016593996) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 882809992917844030) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 3244383)) (node (node (lf 3288653833) (lf 6124949611188743929864) (lf 3288653833) (lf 3288653833)) (lf 6241755205) (lf 13503516619794991923246) (lf 7527136358968959959068)))) (node (node (node (node (lf 1204357) (lf 9150539909450900865052) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 8781442887394336833544) (lf 4228259887) (lf 4228259887)) (lf 5302214727) (lf 141303419363505)) (node (node (lf 270353) (lf 126458870415456) (lf 270353) (lf 270353)) (node (lf 7010591510958326464662) (lf 828747003898052630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108003719927611542) (lf 17249018049)) (node (node (lf 12416458889) (lf 8265096213702441074752) (lf 12416458889) (lf 12416458889)) (node (lf 141300197744801) (lf 1071957877122252832) (lf 141300197744801) (lf 141300197744801)) (lf 12986944728738600517664) (lf 3359035)) (node (node (lf 10625756967207516225564) (lf 9150639019429028773972) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127008023044291) (lf 130854232637528) (lf 127008023044291) (lf 127008023044291)) (lf 132506789388489) (lf 3342703))) (node (node (node (lf 1122437) (lf 1490998) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 127552476348424) (lf 16040452263) (lf 16040452263)) (lf 7584096329) (lf 111830139851395718072385586)) (node (node (lf 12013707411) (lf 2031736) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 792716003695263766) (lf 1531963) (lf 1531963)) (lf 12691900407449987481672) (lf 3326217)) (node (node (lf 12550643867) (lf 8634031099575349706824) (lf 12550643867) (lf 12550643867)) (node (lf 15235326147) (lf 999900283486847014) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 3211591)) (node (node (lf 8265006124671624773776) (lf 9150639026026098540640) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166948361) (lf 1071984267951456326) (lf 48933166948361) (lf 48933166948361)) (lf 131407411962027) (lf 3375485))) (node (node (node (lf 9887797112474236461060) (lf 125357211287616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131954281685136) (lf 8781316788803793485836) (lf 131954281685136) (lf 131954281685136)) (lf 1728659) (lf 7986798647)) (node (node (lf 14295408787) (lf 8412724203990356328502) (lf 14295408787) (lf 14295408787)) (node (lf 4362575931) (lf 8781505945485701529622) (lf 4362575931) (lf 4362575931)) (lf 6510321741) (lf 3162391)) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 101166881636400) (lf 117111478853827) (lf 117111478853827)) (lf 65427854647335) (lf 3342673)) (node (node (lf 3691372583) (lf 131957099724906) (lf 3691372583) (lf 3691372583)) (lf 13893214411) (lf 15906726117) (lf 126454307012636))) (node (node (node (lf 1302673) (lf 128656551526476) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 999876089399148556) (lf 30239992635415) (lf 30239992635415)) (lf 52232775721031) (lf 140754200477880)) (node (node (lf 10671546515) (lf 9150539925943575281722) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309487) (lf 127555698114586) (lf 105015911309487) (lf 105015911309487)) (lf 53332690001951) (lf 3277089)) (node (node (lf 6375596055) (lf 8265105231896812109908) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 999903583229689918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135805726941351) (lf 3440993)) (node (node (lf 1400875) (lf 7453115184498247565320) (lf 1400875) (lf 1400875)) (lf 130305886871749) (lf 132507192058063) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 8412724189696705167388) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 909828288926007304) (lf 7449468971) (lf 7449468971)) (lf 7449731143) (lf 9445818464107210014896)) (node (node (lf 11879456909) (lf 1835104) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 828750302432985110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 48934106603593) (lf 1157561459784024256)) (node (node (lf 101165137297544) (lf 8486511185782886891584) (lf 101165137297544) (lf 101165137297544)) (node (lf 1153027620231119024) (lf 1044942876427452448) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140752589668512) (lf 3277119)) (node (node (lf 10805829789) (lf 136353669906516) (lf 10805829789) (lf 10805829789)) (node (lf 1035945575462789314) (lf 891817185730150462) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1080992019110461640) (lf 3391859))) (node (node (node (lf 13221601413) (lf 116560715481146) (lf 13221601413) (lf 13221601413)) (node (lf 7583703087) (lf 5903624713299868942348) (lf 7583703087) (lf 7583703087)) (lf 12396716473472877395984) (lf 1859795)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 882806692101259286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14832722075) (lf 3260685)) (node (node (lf 12550627475) (lf 8634040106774604464200) (lf 12550627475) (lf 12550627475)) (node (lf 14161633475) (lf 127554489614374) (lf 14161633475) (lf 14161633475)) (lf 13134604257418382426180) (lf 3342663)) (node (node (lf 1400995) (lf 136354475212896) (lf 1400995) (lf 1400995)) (lf 128106595147913) (lf 1071986469458493610) (lf 3473789))) (node (node (node (lf 112710479093893) (lf 136352327729216) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466531) (lf 693631314334793740) (lf 1466531) (lf 1466531)) (lf 48933972254741) (lf 16577781975)) (node (node (lf 14295474325) (lf 126456051843126) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244535) (lf 127553415872534) (lf 35738356244535) (lf 35738356244535)) (lf 6241755165) (lf 3293463)) (node (node (lf 990879889489084556) (lf 8634031101774372962380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 1044939578966261808) (lf 125908377182403) (lf 125908377182403)) (lf 128108608643271) (lf 3359063)) (node (node (lf 100617059360931) (lf 666609718919331852) (lf 100617059360931) (lf 100617059360931)) (lf 129206509461699) (lf 15906676941) (lf 1277980))) (node (node (node (lf 1695903) (lf 117661971955796) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 693635712381304852) (lf 101717107957927) (lf 101717107957927)) (lf 52232641372183) (lf 1007675)) (node (node (lf 14429708439) (lf 123157785346106) (lf 14429708439) (lf 14429708439)) (node (lf 864796144299262110) (lf 127553684307994) (lf 864796144299262110) (lf 864796144299262110)) (lf 12913153249393488019486) (lf 3211559)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 909834889216999492) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3391845)) (node (node (lf 10994736881380318601250) (lf 6272640657369000624136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 130305886822541) (lf 1080995317913796814) (lf 8855337961075482624028)))) (node (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1044939576281907208) (lf 11879702699) (lf 11879702699)) (lf 16040714443) (lf 1153054011597586608)) (node (node (lf 792721505079361672) (lf 1867876) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622839) (lf 1044923084546768918) (lf 16711622839) (lf 16711622839)) (lf 66526426882121) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 128655746220096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1597507) (lf 8781650066171335786528) (lf 1597507) (lf 1597507)) (lf 7181475939) (lf 3440961)) (node (node (lf 12953329821) (lf 123159664394326) (lf 12953329821) (lf 12953329821)) (node (lf 4899528773) (lf 127556100227134) (lf 4899528773) (lf 4899528773)) (lf 1925227) (lf 3408249))) (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678096) (lf 828743704692031500) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14430150867) (lf 991349)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 127555698081814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14161633435) (lf 3244303)) (node (node (lf 18143888236557) (lf 8634085142770878251080) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 127555698245674) (lf 46734412161093) (lf 46734412161093)) (lf 15369789637) (lf 3342667)) (node (node (lf 12013854883) (lf 9150639028225121796196) (lf 12013854883) (lf 12013854883)) (lf 1044945627757707400) (lf 7584194667) (lf 102265050841116))) (node (node (node (lf 112160656171140) (lf 128656283091016) (lf 112160656171140) (lf 112160656171140)) (node (lf 12282388627) (lf 828753600296828940) (lf 12282388627) (lf 12282388627)) (lf 102762974726248130400518164) (lf 2039929)) (node (node (lf 10537312389) (lf 7379562422871689527354) (lf 10537312389) (lf 10537312389)) (node (lf 34638576148527) (lf 7010483408616565243930) (lf 34638576148527) (lf 34638576148527)) (lf 1810589) (lf 3244315)) (node (node (lf 2214846491) (lf 8855446073854818779212) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 1044943977012838448) (lf 125908377215173) (lf 125908377215173)) (lf 131407277777063) (lf 3277145)) (node (node (lf 126455515504802) (lf 127554489901094) (lf 126455515504802) (lf 126455515504802)) (lf 1679437) (lf 61030076833839) (lf 8264979100320919928860))) (node (node (node (lf 1140957193) (lf 128657088397396) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 828753600833699860) (lf 135802505339063) (lf 135802505339063)) (lf 118211661586583) (lf 761917)) (node (node (lf 10805764245) (lf 128655343566906) (lf 10805764245) (lf 10805764245)) (node (lf 35738356162593) (lf 7231916398394055458848) (lf 35738356162593) (lf 35738356162593)) (lf 14967038159) (lf 3457321)) (node (node (lf 14966579355) (lf 9150593983432754987092) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347394) (lf 108863999901766) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9076870067985174806694) (lf 3359079)) (node (node (lf 102266259726498) (lf 7453232278088559411208) (lf 102266259726498) (lf 102266259726498)) (lf 1062970472097464460) (lf 1080995317645164718) (lf 8412634117704157593628))))) (node (node (node (node (node (lf 286739) (lf 8412670146501176623132) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 828759097586614280) (lf 1433647) (lf 1433647)) (lf 647239) (lf 132507192107185)) (node (node (lf 3288473609) (lf 131955757547606) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 1044939577087213588) (lf 100617327796375) (lf 100617327796375)) (lf 1108007568553951430) (lf 17181802716)) (node (node (lf 12416376969) (lf 8265060184905422045248) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389105) (lf 891813892027105312) (lf 106115691389105) (lf 106115691389105)) (lf 53332690018337) (lf 3309873)) (node (node (lf 53330676293661) (lf 8634112170965712289876) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211393167559) (lf 127556906319946) (lf 118211393167559) (lf 118211393167559)) (lf 132506789404873) (lf 3244399))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 891787498916200456) (lf 12819226795) (lf 12819226795)) (lf 6510190665) (lf 1007699)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 7010555464011580047382) (lf 16711688377) (lf 16711688377)) (lf 12691792317210438565960) (lf 3211529)) (node (node (lf 10671595675) (lf 112163608428616) (lf 10671595675) (lf 10671595675)) (node (lf 13356277955) (lf 891813892429758502) (lf 13356277955) (lf 13356277955)) (lf 15369789603) (lf 3227973)) (node (node (lf 15100813457) (lf 8634112177562782056544) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 8781560015069509140550) (lf 48933166964745) (lf 48933166964745)) (lf 109412288167125515646877738) (lf 3539321))) (node (node (node (lf 109960827576452) (lf 112163071557696) (lf 109960827576452) (lf 109960827576452)) (node (lf 131953275027600) (lf 666609716570521612) (lf 131953275027600) (lf 131953275027600)) (lf 14430134467) (lf 8121147479)) (node (node (lf 1243039678521843716) (lf 8265105215404137693238) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 104466155454634) (lf 855766398478565398) (lf 104466155454634) (lf 104466155454634)) (lf 122059885199514) (lf 3195157)) (node (node (lf 85837127663781805736280076) (lf 126457259802696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 882806693846089776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3244369)) (node (node (lf 1876101) (lf 131956831289446) (lf 1876101) (lf 1876101)) (lf 12175328513094859710530) (lf 7315693645) (lf 117658213859356))) (node (node (node (lf 647199) (lf 123158993305676) (lf 647199) (lf 647199)) (node (lf 1515669) (lf 909828289194442764) (lf 1515669) (lf 1515669)) (lf 990909030104334484) (lf 141303956300009)) (node (node (lf 1252047979033059346) (lf 112162668904506) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115691405471) (lf 7305703371390492999706) (lf 106115691405471) (lf 106115691405471)) (lf 14832803997) (lf 3178785)) (node (node (lf 4228112411) (lf 126457528238156) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 891817192172601406) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526567) (lf 3277151)) (node (node (lf 19864616998) (lf 6493884492663606050824) (lf 19864616998) (lf 19864616998)) (lf 5167947789) (lf 132507192090855) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 855785093397463048) (lf 7449485359) (lf 7449485359)) (lf 6375989323) (lf 132507057856689)) (node (node (lf 401425) (lf 128657893703776) (lf 401425) (lf 401425)) (node (lf 9076653869361651925158) (lf 7010456384819777716246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108007568553853078) (lf 17248952545)) (node (node (lf 828750302433935496) (lf 116561118134336) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288670369) (lf 855771896036704288) (lf 106115288670369) (lf 106115288670369)) (lf 140752589668572) (lf 3391803)) (node (node (lf 87046201075363972919820304) (lf 128657088397396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023109831) (lf 127558248497246) (lf 127008023109831) (lf 127008023109831)) (lf 136904835899593) (lf 3457393))) (node (node (node (lf 13221568645) (lf 105565599039546) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 1071931485487562760) (lf 16040583343) (lf 16040583343)) (lf 12396644405983100600336) (lf 2023651)) (node (node (lf 14161191059) (lf 102266795671606) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 8191147084731138834454) (lf 33539064422427) (lf 33539064422427)) (lf 14967087307) (lf 3178765)) (node (node (lf 102815008776339) (lf 9150539933640156676168) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 127555698212902) (lf 13624729795) (lf 13624729795)) (lf 15772442819) (lf 3227975)) (node (node (lf 1335331) (lf 128657893703776) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 127558247759960) (lf 5973286921) (lf 5973286921)) (lf 131407411765419) (lf 3391869))) (node (node (node (lf 1207006482650996740) (lf 126456722931776) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959873587) (lf 828744804203675660) (lf 3959873587) (lf 3959873587)) (lf 1744981) (lf 16712130791)) (node (node (lf 10537312403) (lf 8486511180285328752694) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 1044943975268007958) (lf 4094124061) (lf 4094124061)) (lf 6510321693) (lf 3211543)) (node (node (lf 88521223348365) (lf 8265096220299510841420) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 999900284157935664) (lf 125907571876035) (lf 125907571876035)) (lf 13208400242012121219110) (lf 3391829)) (node (node (lf 6912598055) (lf 136355146301546) (lf 6912598055) (lf 6912598055)) (lf 13758980291) (lf 15906726093) (lf 128653330300956))) (node (node (node (lf 1433745) (lf 131955086458956) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 127552744783884) (lf 34638307581975) (lf 34638307581975)) (lf 52232775720983) (lf 136905708339384)) (node (node (lf 12282159251) (lf 116560715481146) (lf 12282159251) (lf 12282159251)) (node (lf 7084410014100092207262) (lf 8191210137324945391642) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1576312652513853518) (lf 3293473)) (node (node (lf 6375858207) (lf 8634040113371674230868) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 127556101013566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407143297191) (lf 3490145)) (node (node (lf 1342104577880973346) (lf 6124994647185017716744) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 112713566560397) (lf 132507192058031) (lf 7527172387765978988572)))) (node (node (node (node (lf 1597603) (lf 8486511165991677591580) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 101164197281800) (lf 4228243495) (lf 4228243495)) (lf 7449862223) (lf 1085498367919587504)) (node (node (lf 10805715081) (lf 128658162139236) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 7010483406417541988374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66526426882133) (lf 3285391)) (node (node (lf 101165808402568) (lf 123158187999296) (lf 101165808402568) (lf 101165808402568)) (node (lf 1153027620231119008) (lf 1044943975939096608) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140752589652128) (lf 3309887)) (node (node (lf 123705863954589) (lf 8634085150467459645526) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575865450695) (lf 8191246185913173721150) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1117020816129425608) (lf 3506547))) (node (node (node (lf 1220741) (lf 117660227125306) (lf 1220741) (lf 1220741)) (node (lf 62126769446959) (lf 6124985642184786214924) (lf 62126769446959) (lf 62126769446959)) (lf 12396716473472743178256) (lf 1859763)) (node (node (lf 12013756563) (lf 7896107283534492270646) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 891813891356016662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967005387) (lf 3326221)) (node (node (lf 837756402579759250) (lf 9150548940839411433544) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235375299) (lf 828759099868315690) (lf 15235375299) (lf 15235375299)) (lf 1603345246266892386) (lf 3162443)) (node (node (lf 1466531) (lf 8634112179761805312100) (lf 1466531) (lf 1466531)) (lf 128106595131529) (lf 1062978719843958954) (lf 3506557))) (node (node (node (lf 85771571798148) (lf 1572928) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466515) (lf 828750301761896460) (lf 1466515) (lf 1466515)) (lf 102762974726248130400632900) (lf 16577781943)) (node (node (lf 1220741) (lf 128655075131446) (lf 1220741) (lf 1220741)) (node (lf 35738356244511) (lf 1071939182068957206) (lf 35738356244511) (lf 35738356244511)) (lf 1843421) (lf 3326231)) (node (node (lf 990878240020267148) (lf 9150539935839179931724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747322053) (lf 882802289893998640) (lf 117111747322053) (lf 117111747322053)) (lf 128108608643239) (lf 3178841)) (node (node (lf 127005875298467) (lf 792710508485935116) (lf 127005875298467) (lf 127005875298467)) (lf 15772278987) (lf 1957999) (lf 8264961085922410414108))) (node (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 828750302298767380) (lf 101717107957911) (lf 101717107957911)) (lf 103367511405016791359471638) (lf 1007725)) (node (node (lf 14429905047) (lf 125356808634426) (lf 14429905047) (lf 14429905047)) (node (lf 864796144030826654) (lf 828753601639006240) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101321431) (lf 3227943)) (node (node (lf 14966595743) (lf 8412724220483030745172) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 107764488273988) (lf 56630687899719) (lf 56630687899719)) (lf 8781695141208057757862) (lf 3424613)) (node (node (lf 102816082649251) (lf 828753600028393480) (lf 102816082649251) (lf 102816082649251)) (lf 1062970472097464516) (lf 1080995317913796782) (lf 109961632350236)))) (node (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 7305793433487435923464) (lf 11879702695) (lf 11879702695)) (lf 14966972615) (lf 1007735)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 828753600967917590) (lf 12953526455) (lf 12953526455)) (lf 53332287332425) (lf 3482023)) (node (node (lf 1270031589472165906) (lf 131954281152576) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4765294659) (lf 828755801064947750) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3522881)) (node (node (lf 15100813469) (lf 126458199326806) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 891820484265033796) (lf 48933166964805) (lf 48933166964805)) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 1188989885118226436) (lf 131953878499386) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 132504104607919) (lf 7010429357724455305228) (lf 132504104607919) (lf 132504104607919)) (lf 1745107) (lf 958565)) (node (node (lf 46731190509573) (lf 8265060179407863906358) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276715) (lf 1071957876451164182) (lf 105015911276715) (lf 105015911276715)) (lf 122060556353738) (lf 3260687)) (node (node (lf 51129505521691) (lf 9150593976835685220424) (lf 51129505521691) (lf 51129505521691)) (node (lf 55530505183301) (lf 1071957877793341482) (lf 55530505183301) (lf 55530505183301)) (lf 15906709733) (lf 3375437)) (node (node (lf 15235080355) (lf 128658162139236) (lf 15235080355) (lf 15235080355)) (lf 127556839325832) (lf 7315742821) (lf 105563585773596))) (node (node (node (lf 253969) (lf 131954818023496) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 1044926382410612748) (lf 12550824099) (lf 12550824099)) (lf 121510330785989) (lf 1693419988264583256)) (node (node (lf 14295474325) (lf 105565599039546) (lf 14295474325) (lf 14295474325)) (node (lf 11732417495893935505438) (lf 7305631313796454940698) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101305045) (lf 3277083)) (node (node (lf 2214846487) (lf 9150593979034708475980) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 8781541988576371720240) (lf 117111478853765) (lf 117111478853765)) (lf 135805324288199) (lf 3342681)) (node (node (lf 126456052375714) (lf 101166881923120) (lf 126456052375714) (lf 126456052375714)) (lf 5167996997) (lf 110620845065368920025317422) (lf 8412553052910864777244))) (node (node (node (lf 2214731789) (lf 131955623329876) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1044928581970771988) (lf 101717107859607) (lf 101717107859607)) (lf 135804653068487) (lf 14020074998952721350716)) (node (node (lf 10134659209) (lf 131953878499386) (lf 10134659209) (lf 10134659209)) (node (lf 35738221944865) (lf 7305703374689027883040) (lf 35738221944865) (lf 35738221944865)) (lf 14967038111) (lf 3195179)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854519879) (lf 999907981276201030) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 132506789404901) (lf 3457383)) (node (node (lf 128654538793122) (lf 8191102041038283653128) (lf 128654538793122) (lf 128654538793122)) (lf 8707854107422429315212) (lf 1076488969238724782) (lf 8633995046589074866204))))))
set_option maxRecDepth 524288 in
private def p26245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d415c42b78cea0ada332c63d0cc9115e32084568f132ed43e845398c7e14e229ac63f0a6914de31f85368f0b1ec43d746e38f621b8a3adc7990eb51b263cc86c88ee31ea465e47378f521e12390c7a90e6d1c7e390871e8e271c84389476f8ee21dba3a9c7710ea51b963b886e48eff1e443bf47418f221d023bcc7910ef11e0e3dd87828f031eec3c0477d8f761df238cc7190f191dae38c876a8ebf1c643af474d8e321d32394c7190e511da63b4878a8ecf1e243b3475d8f121d72376c7890dd917263d585c88e4b1eac392467f8f7219fa3d9c7b70cfd1ebe3d7867e8f2f1ed433f47938f6619fa316c7970c591e0e3c9862c8b931e0c2e44cfb814a31aa334c6890cd12f5601d8bd497db0cbc5f64bd7805a2f5a67cc52f003133de34a86868dbf15041b641f582421b7c0fa47038a02111426246df8e061b7a38bc7690e2d33d607f82688e7b1c6439e46d98f521b62679c17300f133c60d981c899df0e2424646ff8dfe07d2676c2290bfd1afe016804680d71afc0354297820e0a5a675c3b5008d31fe63f804e99d3026403c4ce78c0610c2672c2fd0311338e39586a499c331e46654ca19942064266fc32319811eb626a87ac99bb1cb439cc7ab0e711cbe10e80788d7b00d402c469980d61a6407246b980d61ae435e87a90f321a943978cdb807e00141bd4bd197a210d266cc21f00f1335e1d5842e99ab321c0c84cd382ce334a3f1c2fd0fc5334e0528cd184de3212667c1b50405333600e804e999710141918cc9874a0df2663c7430861331611482049987001401f46c38d8601aa660c5a307952f3e2848bce997f1aa43a348df8562237a65ec6b900d51e563d887950c5932ee14d82909973142421a4cb785f6092a38ac7890e29317e0358c5f032132d636886dc8e0b1da438247278f321c9a39ac7190e6932ce305824a98ff31fc03546bb8d7601aa5e7c06b086a2f3c35c4cb18446184a657c01f010a04ec01f86c7018132b664c8304995701f4025803f19531aa43594ca783ce329637e87a29947087c121470f8f621c3a650c6d10dd51c0e3c48702993f1d3438c86b6993b02541214c81812a320264dc1a90a2d32663cf871c8d371a6c3a64c97843e076a64ac661192719fc3ce87b10f5d1bf63c886fc992303f418b46a18d421d4a3d0c21f18991db63b6850c8f3f1e843cf46c18d8201aa647c0bd04d11d3e3d8874e991b034c1344c8b82f60be263dc31b18db024c63646c78d8e1eac3534c67812231ea37fc06b18ce1bfa644c1b10a96074a37bc7990ded321e37586a98f321aa2642c06b0d3203aa641c07505f11ac63d586b08f5b18b433f87ad0f25320601980568deb1bd43d586fe98ff1ae43d486ae98fb00d402d4c7b8052015a63cc7350d3701ac34d86c298ef1af40354c7580d60df435e8c738f321cba638c0a50d2d08f611e806a98df08ac13c8c4c8e0f1a6403546978d2e01aa368c7990da11a6636887990d791a5e34b86be847b1b0411e86990e0d31b60a78c548d9b1ea43664c5780d6315c35246d38f121b7a34bc6970da6038a635c16501c531a608482688de71ea437946db8f561b6a395c7a90e55319e3d586ba98cb0c2417a4c638dce062a630c06b18bf315c3734c5d80da090a62dc6e918b31eac36346f98d321be262bc7a90d713156018805698a701b4628c06f05f1313e1158c4d8366076a3c7c1b303b91a7e30282f38d3e1e3a178c2f300e60bc2625c07505e91c2e1ab84e508c11a8e351870a989306f40df863a8d431a843d24c4781ee0a4a622c6450cbd30760cd81588e1b3074386469d8f3e1a7438e8300988709441344bb78ca62eda150c6530d1a0a843364c4181ee123261fcbef003130f611d8898987706d401981c89873034c61947098f761c2261bc0770a0130d60c182f69867094c618c2a904d130be21e8c2d89ce03542314c2b888a136406d84629853094c06d8268984f136c3434c258ca2308e3468c21854e19b260fc037039130763dd879a9837026c12146698b2219a23aac7bb0ea93066120823f00f1305e11381fc8eef19fc3d9869d0eee14da60ac22503fd304e2e784db07a60fda3b6c79f0f421db2608c641092a10ec22b4c0f801a00541b541b7836e06d41654c0d85920b2c605c1b51813089c0ff4c07890211e405d4c058d1619c2601c3a3145130061c9865507212ffe0028001080e0e8c238837b01ca2ff63988bfb8f121b4a5fcc41917ef0e4c5fac5550abe18ea5f9c63f0a722fc633f87770f421eca5f7c1b7037218ea244c655091210641c94bed88320e425f5c6690c9e19441cc4be9884601e25f3c4e107f92f96317863509152f8e346867097c3193c3374bdf880a10ca3b0c7a90ec12f76270840097b701cc0d64bd98b361654327863a97af02640234bd5876e011a5e9c09b061e092a5e8c72b179f1ea43a14bcd844617f2247c48f0c6212225e5c44708922f1a5e4c67f06021ebc3d8871a978f071c0e28018978b13a434347ad8f761eb25e1c22904012f060dd81fc977f18f43308537177b1e743bac7b10ee92eee270868697731a2c5dbc2a30cd9266611681da92f72edc4bd849713312ede24d84a112e1198e31e86490cc52ed61688852918f11042218018856b19d412782d5059a0ad245bcbb5116e12944634bb58936127445c4bb383a2079a32fc63d0cbd) (q (ReplayFast.packedGroup 6 0xf6a740cb73142539fe2e885449cfb008401f83470e4a1a9a5b9c3a507562dca73dcd7d009939e621d84569aeb0c7c6ba4e778e4a0d1273ac44509192dfe5bf854b172139ce09681529ce313743434e6f8a4215e266dc6ab0e620e9466d4e6d89ba0562735c31f073e0dea734c40507be0f141a28e678e4e1cea732c4210725398e2b1878e9cc301c403785fe9cbf31240ed4e5d80ae2f1402d4e5b866e18ea30dc21103a5185e30b86810c35396605a847d01f5395e26d83cd1add39560b280a502763412729c091008d394664c86649c9f18ec726c41d0b560cdc1ed4e4b8f3a1dd429a4e49887a391e32c863a9c8b0a6c6214e4387a60ffa71bc5211c6d39062a2803b1b5938fe1a78361003138f601a805c9c772c7c59485a3166138e60e88b2e997b13843498cbc9c6f160c2a24e3583520c6a719c1a9062d38c63a984568c5b1d4c3164a778ba21a1a538ca7714e204f451e4e258c922efa677c65519dd388e26f8d94992b18f464a4a798a3a14da2a9c5530c751a7e34f879694b3388c5754a5394b2294a351c6490d4529667128a7902822962717c6931935294e5298adc8d4709cc32f86a30f4d38b65eb831a9c571d4c3d286629953007401f8ca9199938a635084589c4f194433647b38f66115a539c7750f0a189429b4a5394e6050c5294e25827604f451f4a5b8282296a711ca63027a2c12710c2250376077264bc09b038606cc64b8657043e090c184825104d203f414841c3843e1e3a0e0c1c1038618ea70fc63b03860b2a70ec2090d81386e195843d06e2160c1b54d4f864e353a70cc09b061e090a70bc54b06fd385605286989c270f6c26d8dbc9c23103c3b84e0f8a0a13d2706c09b1c1705d403c4e09813605dc03c4e0787562dda702c421072d380e10e8e01836a07f26ffca6b00462a126fec5c31b9137ee28e8bbe9bf314e45decbbd0cc137de223847f066618ea6fac51d0a6937ce1f083df148137c630282f30f4537be6b9837a9bdb12ac3af86ac9bd700741f0804c9bd31b4c35a804c823b0594052811c9bcf08841214d09804e34226f2c5a30bc1378e11380789bc3173c2d940c3875a1154061803e9bbf0b0417846c78142029451940c38d8e030a6eec03b0031376e2958dd98cae18ea6ebc07100de17ea6eac07700e2077400780469ba705e405880fa9ba3107c1cb4db1883236c2383c15f0e0e03a26e7c2c3182d093604a805a848b093403782449b9b0b8c12c82c69b97088417c4dc98a3614da6e3c43b092611626e2c2a9062d370e1548c8c9b83137c3434dbf89be11826dec445098136ee05581368e1710fc3854db9844e0bda6dbc43f08c136d62e586869b67108c2fe4db1865e0e4a1b9c5d10c390da61b4801106e536be01a83ef1b5b0ca41b547b38ea61eca6d5c68b0d0d36a626c843f08c5369e1e98d628c531d3c3ba85350c52115a6d2c33b1825368e2c685449b4304b40ab4d9f8cb20a426cec35d087a11926cdc6930a1d366634785169b2f18d42a2803b06560daa6cac43d08c5364e29185b09b23136c1e984be9b1b13746c64d8f8cb203dc2454d8d825a13026c5c6910d0d362629385250031361e21f84be993332641814c939926197a6c2c253058d360e0da81fe828f0b440c381469b031a4c3434c8b844e0b0c6454d7f812601e2577c4db09892a4654881651afd2a465488a8f02da2bba548c16b02ce05bc5484d7f82d2059c5644d7d8d621cb26bdc143009535e629485b09aef138c0ac4d7580420e841be8d7399c600fa6b8c02900b135be27e8445097d14560bc80b1026d144628a86830a2134a60258d29031535b605b8253026d35ae5f18c05035935a604c8bd49acf05ac13780e29acb15041b884d908c5358e22284d709ee12fa6b0c0ab02e2052409b4d5f839209541344d5d864e120468f4d5b810600941f3804e9a4717346914d598306140267cc53119f115ae2b2856b0c75355e19983310c751bfe10982b10dfd35565fc836a86230c443434d53848e1a4418b4d51883e0e626a7c3b10725353620487709a9705fc03c4d49803a0eac1f3803f1a8f32a40264d458c221a1a6a1c5cf0b6d350629185449a7f05fc110830704f60bba69ec2230c16091a69dc2e700f134e62e98bc49a6f060c5f44d358a1610ba699c31f06f534c62f480789a5f02a407d4d2d8a8e0e4a695c18b009a34a635886e89a4f2fe41b74d258846341a5f4c22f17d1348e29185b69a43172c2db4d1f883e0e4268ec53b0c75346e30085949a330f9c0264d178a16062a68ac3b10721344e037806d05e9344614c82f89a1f0c9c1b54d0d802e0db2685cbef0391318e3b88c62998f1dc46634d0988aa030a683c22f0bf934160728cb5996a047a681c327073134062358547073133fe2108327072533f618f837c99c3170c3c24cd7845e0bd2669c32707620dba664c743085d32f62e7868699732fc429a4caf864e0dba601c67f0e3e0c0a5fcc32d065618ea5dac03307ea016a3ddc1690ee11ee611782f68f6f1a243384295876a1afa146c28d0c660a523dac40d19c11226244848a8f630cbc5fc47af8112335a3d5c40919711ea610b8cd28f33028c657479182be03923c6c40719911e2e1d78c028b4f19cc2d345a58ce6169222ec64108b9116e320845a88b3190422c46618c7a198215ec67505790aee33a82ba8573) (ReplayFast.packedGroup 6 0x3dba7e2c4471bb53f0e2df88a69a731a4469c4e9d8ef23a72712c51d1c4907be10481ee9f8316fc43e4fbf8cbe1e7453cc77514f13ef614e8fbb8b122f82757c0dd00aa3aba7cccf99136530261308c089f730d044ac46698ca219a244bc8970b7a3ede2df88989f6b1aec7d9c7391d81169628e85a49c3f387c6044df58ce62fc46fa4fb18a3e19342ec854f83a2153a4a7c10502a51fee3fd894e9f5f355c1cc4f3f8c7e3cfa7d6c22d1cbd3eae03885009f5304b41298c0c9f4f111c5e34fa5847621127d1c253054a32327d0c4470c753e7e62c872c9f3b0a7462142ab85562f8a7cdce3f0a8936e61658db905913e662ec89aa9f2f19cc4e74f9588360f6a7c9c33d18213d162908f449b4717446d14f85836a3e127a2c3891e893e4643185c110f937660a981570126016a5d7c00f002e0daa3d9c6230f65266e2908dd892e7223c2e08866926f21f42de887e925f25fc25289309257106c2804929925624dc494892e88bb132c22e496d963614245d7493f9f120b1a495c92b12e624fa495c96d12fa12744954973892e128c499493f927e12544cd492f92e612644974f8f8c92191446a4f8d8d0215127c5cf8905912c46282850b16212c3e587850917353e2612f8261003122ce324864711653e1e03b8071048d3e1610e81fe8a4f097c293863a9f0722a42e088729f0322a42de88aa914b22942e085bd10dd3dfe2c0866e9efb16f44484f7b8af215d47bcc42107213c9e2ea8f26914b22942e2886c912f22942e188969e0f133c7834f778cae14b431d4c09859630241644f7584b239227b9c63d19253dc62e885210afe15127b7c6550c753db62df87ca9ed7096417682c692b7256c26684cf0ff91f963f2890709aa1fa23f2c4cd099e1f924adc95b09aa20527b4cf6912c2135440e4f69899a133c4004f6789b210fc01d803708cd3d962e085bf12a12ef62df8bbd1be938c66fa8e310ef53d8e0ed857c9ec30d0c3144f598d123d627afc6510c753d7620e86129eb713842874f598b2219c23bec77d0f353d5e28d8645177d32c6658861c9eab195c14947b38c821eca7a9c0950c2d3d46322866080bb00cc02e4e5b866a396a7a7c57f0aee185c76b87a08ff716fc3fd4f4d84b20b8c164494f912e171c43647fb8b8221a23fcc7fb129e1fe42668804929f133c26a894e8ff7134426584d30ff53d2e01980589807061c6014f49883a18627a3c44d026a13027a2c6550ae53d0e197841907b53d0624b88109e7f19cc28e85bf0eed3cf607e848e9e77193c2be4f398caa15f279bc07505ed3cd60bd82f49e67111c00c4cad995a197a798c19500f13c96339851f0c8a1e547924f2f88b63cb63a9877a9e570cdc19485449e53112400c4f2786b238da792c79d0cc13c8e3c2879d0cc93c86328848695f72bec2848b4e9253126c25289289e3f00641308f1d889218ea78dc6290f393c660478cc69c0f381c50b445d8942117278bcd2f022d37ee2df8dfa9e2b17644c54f1380761002788c49f092624d2787cc990cc53c360b880789e171e7432f4f098452185a783c187028925be24c896e926f127c2508493126d3c160b881ac9acb00ec6b24d2980fe34a237fc1670dfd031601380c49da702247694eb588263ad266dc08919b539a61908e689b1f11146c74f03810a062a707c4091c1d1ed604487b488ef191c23b4f0182d20482721c4db1c85385e20a8e169a33020c68c4e0d844238326bdc0231af53bd6347861c9a93020c6a447ab811a1eaa660c4111981337e2068cde991308546444cab803a32aa775c4dd1de906f60de8eea9d9f00ec7674ec1880a3b0277fc0951d6d3a860118ea09dfb060c3dc4dc78996371a77dc09919d5333603e8ccc9b2717346c94ef98d16389a77bc0d31c89394e0148e52978308945e04ef5825a130a779c4231de308a403c4eef8f3e1982776c21f03c1031622a80c49dd709d40ef4ee98366077a773c6370af13b9631c82929dc71a9401f4ee184a60b22697cd2f02312b8620e82290b5e17e230dc1b10c35296e5c38b930b462cf223bc497087611da52aca5514b62b8276fc4df08c5192e325864713913b7604d85109db7196432b83949d270e947494ed9928e17644a44ed78cae14842b94e8f8132092a3c5ce8f0f1628b2747c3a51d1d3b5632c848105252fa60488be89da70ebc28584349ae302446b84ed18f861f2c1a187c49d9f1504766c1b503913b2e21f84c09d9305f46dd4ec78c762fe4762c52d00313b0e34886189d830c841ef83c49d7f0b2c17c4ebd8ab6399260ac1bb18293aee13d8c8a8a5f173c29783d10b6117de0bf82f68beb17d403b85f69d73087c0ee4eb7806a015a75ac46d02d231e47354eb38b8e14d2725c6450a36392c3304eb18b8e2efa757c4e902b13ab60a580588d3b1a74332470582be022c34c41ef83de1c1470e4eab860e0bda52ac14302762952754c16d1d4f11d40724ea59b520daa751c4db07f93a860a1807f009928a6514839d14493a7e1ce8a109d3b1e8c3324e9b8d3610ca74bce970d853a6636b8e978ed613d274ac6470cbd3a4e5d083ad17512bd6537813d15e93a460af81909d1f0ebc5d44e8d8a3a16fc29b457b8c6a18bc24645778af618bc2bb4e8b89ca3652744c3d30b611c1e13782170e0d3a1e19183c49c2b059470a4e8589b21a1a741c5d30b96))) (q (ReplayFast.packedGroup 6 0xd9c068432b86aa1104233419b8bce16ca091c1231159055632a8f1c824f049c4be84cd12ad049e26584d112bd048e26e81230ba20ffc0e381c51b5e034c1fe85d107fe365c0aa832b038e39747d481270c6e09442a28617192617bc7634127824613740aa83ff038e05640cd85d1024e3dc42a28525145a39247498860824f048c26e815506560ffc0e385d11b2e071472e8daf1f5214f4607863b1ff2049c32a8fa719253d3e73086169b5f17448258e410a4a36ba1ffc32b1f52397426e81230ba215fc7f5854107fe3e0c7a7825119253d3e72e812301a617442a083ff0a76055c7a780b909723fe65e3844b1ff13fd606981589fd739742bf832b1f52137409185d1038e150429d81c51fd609442008c929fd710047d48f831b5e0cd47a7c961204e18ec7fa86430cea402a4b0d00912fe13444b04dafa0920062195c52309ba048c2e8832b1b5e15140e381c5203241244a74daf89ba174434381230c123d3a195c4dd0ba2148c0918daf038e3fac2a281c5129e0cac00c4feb838e048c26e8daf0ba21a1c29186090b66364c0fd83d9003130760698c1c9e9f41247f58bc69c8f060c1644daf8252033c0ab4d459666391a0aac4dd1cba048c2e881551f463514343861107fa36bc3068f711e9e303c816c327178d36be62e83fd1b2e3ea47d18daf0a4a3fe4280902d192536be0e381c51b5e2f1a6a2c5d11a8a4114825d04b0a4a0d4c2a2504b978e4126067812b02ad41161ed85251c8135162e88d44a08715dc7f68bec840308741004e47888a391a7d1c0771f45055626e8e5d024617442919043208e306c1fe83d102aa41140ac5047843a088c2d9504581562f1a821c5230ba21a1c308860d208339046c9503f8076151262ec07318b940f61668842a077344c6f34fa380e2090a68cc0251a31397634885d11ce134461298268929f0ca400c431981420392091c94f0246067401986910ba21a1c34884e900b601bc0368071012a3f4c6888318929f3e8c091c123129e139c06f844388ce11042218bc6929f048c4a78e5d20753e9e7d3902ca07717442a285231f5139764a7812d129e094c7708e5d02ea3bdc6dc4fa7a0363e9a72ec5d1129e3ea477081c72076182481e8e5ca07707140e3903b00b640f677b8fe2a07713a4297901102a540e650b8b4d03ca2caa4a7c5d11fae253a6cfc0f7188e367c80ac22b03b924ae49584c4929f405426e8033178e403c067812b089a253c1345037845e17fa81ac41f072540ce5168b6103ca2cd24a7c94f017540c623a8e14a05f123c4944f238c7a3c8a80cc5230ba240646c9501582463dc42e885250a8a137434386091fd640944979014a05b094472350279216245c2138902a04b0f3c1fb50159dee324a7f5c3d91b25392673286169b5f1374226812b1b5e3e542624daf89ba130409580189947152c6ba412382460d541b18ca30ba23f5c01a8fa918fa148c03680711f12139c096843f098236e47248500824736bc65185d11f52148c6c985e90bd616dc1298541204a1a0c6468fa903f600d41338feb06d6014c0914feb9b5e0cae1958fe69947174480a857f204e00d48168ca29d8f18cc128900f1cbe0c9c2bc4ca3806a4054763836b09d240bc29081c500a615fc5e3900f019e3fac3188f7b2062328c30b503189d217bc2f681229fd7033c134899b1fd6052c08280baa05f148432a8bc7201e3c72763cdaf202a00d47298015064e0d4c1958f4f18fa17b403680931d8e14047fc4ec79d8e098c1328118a05b0d54068c1c501a1408e5e3900f204540ae32b8b330c7540a6807863aa04f1a3c812c61d19623272811c0cf04d140860af8698a03f0c9c80750138ba2080c8098d92a03b0a4c05a863aa02f2ccc1475015806a394c80b809500b6090c1a980770726405401a9017012a016c2e886111789406e32c8f1ca02f00d42e885410c3a1a0c80b8daf06520fbc06f8bc70256376280cc5b7036a404a80bc5410ba2185c01a8e53038a14f48098e6100b60d4c73290158f162182809c5b70bd607f2808c0cf0031403e12a82570031324e4218895115a215c7c18675059a402431e8f8f19252cce12d8b329e4b060408b4b558c7a3c92599c25d003128765aa8a1d03ca2cca806c22d03b9049e26e84c5024e14042118616832b142c5824123803201e40ca812302a5402e1668f72a013132c26689589e1f0b541668f0ea00f28645a8900383ca2cba4cac6590892097431d40d189ce231c00c80d108c524be4ca9003125d3fd67fa88f4988f196462350058c720a3a4cac94d132a127c4da5003894612844a05001918a23bc15a890e9fff02b4057863a8337066c0234ffd82ee1402798c19b1e613fee0ba82f49ff3137425f4ff785460a3a7fac8e1084e239a37fc1b10dfd3fce3238645133d3fc6111824a9a770b9469d4fef89c636027ecc68f09c63f62739c4e3033e034c7394fed8caa15d27f5c0d302a6011c7f4cdd302213f9e09684c49fcb180c74d4fe380de01b417b4fe1864e0e527efc19f0a213f767c7865e9fb7195c2ba4fd9833e145a7ebc68f09c61a1a7eac7390e893f4e3488c1906353f4632a863b1d8b14ac7624fcf9eee00627e6c01703913b1e32a8ec69f971d343784fc98b7e2efa74ece9d0a6d21d624d84a110e93efe2df8fbe9c4b16fc7124fc78ba610027b7c4470a56) (q (ReplayFast.packedGroup 6 0x9e451e511386460c845218a4122230ecc868510f821a28f23a0c54b082a023c30181e513c628f40868a47146a439c1d1874718e60df41bf8323064a11b452287411491443651a809d02c234dc51f510b8ab6292a3cbc46b01c91d060ae84bb14651cfe20d815b097628cc0b3815d02ca28fc51a8a3104560a2403c81a50bed169e6b98a3c864b083c301808f080e1b0c663874d0e3210d419285e087d7388451c4325899a0c8c18f83250016023c20389d313aa17041f5873f0e821e043cb85a7047a0b340f7510985fa28fa883c7690bc5429e51e8ebb820e278c1d38a469ae744040ae816302c228cc5248a3f1ba611ec2418d73214e28da6b9cdd309023aec51c8a43020e278c52383a708d635cc5268efd060e44160f28a3a9ae7441470b80051ae5441620a854b04320df40f2873318e61cd451d86f90d5a3224135910318ee04146ba803f146a290400d815d02c605845198a49147e02c46e9848308f60c1c5f78ddf17f20062881c0852203041451a4559820e28f22a9c5590aa543fe1d88ebc94470e741d28a22a1fb171c4394a718942222a415c4a1105529465288a7091ab246c47d82d511a943ee469891905aa23da87cc85721ef20b416a8842a1eb11e423f8c48a1e7141454d50f1915a22542508880a1df121431d50ed881231fa875c3e707be29127f3c4211fce15bc00b8398a1d3057c23880e8a1cf101c28583a3086943960088392a1c7102c86f4ca980fa32a2870c3df20d6168c3a28739078d41ae1ef906aa1bf02241d78435197e00fa076c0ed0175379610a8de498f31a6463c90dd80120dea86dc2cb02f60b1a86cc0b7026d244e46288ef05aa243a478c8f111960b5448950d78b96411c2f58614a1ab115c3a887791d651f0616887c0a1a70264868c02f008d370621d849708b11c36331870d0569295e3478dc094ab295452b4e8b81b63a2a867c2a920d1433626b8686a19718cc31b85729dcf18cc77350c9855219c2863c5011403135c26249f593ea168c50050c5827a062a861cc7306f9430639a8a7a91d3111426347dd8baa15123edc8e90fba132c3ed48e9899e134c47450bf802a112c5778d179a2e12fa85ec4cf0996201a85dc019026a3e2a85cc6730b7a3dca34fc63d0d3d42de68880370c9942d634286128c0b170c30250b38142039a6fcc5c31bf1338e671904ea1631ac475050af8e561c8a73dc083209e0f8473d50ad82d60c62824c0891ff537d62df8df49933192464c4fed804e412279ccfed1e720e242cd50ab8a5216ca326c1fb0391153e326854ea0db41b47768614a1533cac1ed47119dde1c42853c22b1cbd42965778ec9097d18a63148f0a9a1b003c68650a389ca0d8c2304daf9b5e006272ec4231cb93bae1e98eea9c8f05f472350a18a12063a620c6591881399e19083c71cce0d1a649c0291925426671184df0072118284ac6490cc12b6e2119094833714a40cd4a51a1322b6c528509f8c162b8284ec0ab015e130284dc5e71af142660a18a50a00b18c48024a7b82c2023436142718c9a0744138446989ca11a253ac64109a61e1252bca4714ea04f453d4a5194ae04ec5284adb82822b6a84bc2670635425611785faa12702940725091814a047a847c1c103f942360dd855d03b9422e0e08c16a11319742cd5087841a317a842c5570c752a3e0b08a8ea1071bb40c85081864610341be507f803a00fa83ec0b501f50ade12782b69a2f05f409b4ca182be328407147298e521ada588c68b0a2d2c3e0468d16902f2c4458747d78fae074440b507b837608940ed507988320cbc1cc507799e241d61288299006e09a269ac3a31a6941ce1948f94a04f17348135071882e1792837c3d315dd41b611681e09d2b03dc08b46a18d423a52835c405086141a6328866ea0cb403c8328018a0cf1a3c2875065819609a21b3c29b04a20d9c6cf446581b6119219bc6350982131419b8f94a0c718e4319848a9e933d242f485b0a0c30f6425f505f8532310a82ec2cf0f09416e01d894e9b3f0a6c6cf505982e204da673c08f19cd31960ba8c64a0af158c6a7505582da11bc18c5053882639aa828c40708e239aa827c40d06460dea826c0a302ba047a825c50702c63c0a061c01f01850c361868686a0930c7c1cf904588aa0d12813c5230b653b2e26c8ecaa0472cac1378b6aa03713343c2500b96e2152c5b34c458b5e0f6a0c4c0850312321c01f4bf197e23aca3b6c4a50eda3112714ce290cbd09c612782d504e10d761ae8e369fcf15bc8064f0785a23c1a66dc40719b5066e2e5819a9c8713747f345a58b7e16925f4c18317d136de2e78e429af701fc6bd4bb989b236da1fdc65317710fe61fd868507f140260af83189ff70eac010803e9bdf336c1d28bfb0f2200240008dee9ff300b461f4feba01e370a539c63f14e53e863ba8538979308ec5e44f9389a23e4a78ec03906d53b1e07d825704d1326664c86609cbb088c7044ddb830e133c2864daf9666406a6cbc6310c6602ea649c09100b5303e29283550a8925f631b862f052115b62b6863a92bf060c17a49579ff6043a47ec6570af114f600c81291f15110e32c8fa08883071c81143ff9dc205d46dc43678366311a091c2511bb503460688fd9125e048a06ac0d51b51048e09185d11fad048e0688122865719d433988fc81a3137406f84430656) (ReplayFast.packedGroup 6 0x44063528771147a438e51f816b1462058488050c38a12058c52184072296291a5e9ca4114860c7c203839b0e0e03d420d8bd3149a438c51a9109013233a466c872f044228dc51c8a3f0a9605848618ddca2132f4c5268a431482278c88485472291442620387071ae9438e521840714821c1c07a910f0136278c66c8ca3146d2f4e20d8a43148203d41118ce9077a182c8718bd31469438e30580f50836088c67489e3080e1c1c87185471ae9438e203870715c2349451c8a3f02c2084c75350878ed61cd4520839b0a161c1c8718a43080e439c18f8e6b0c02180c1be846d149a151c5248d25147e058417e9086a1c70e6c28590e3149210240b187ab0c06292c526855b22a641e2871ca410a16292c1da910913c62934010860321c5442628581850e0e108411883b50ab6353c4f1809d14823fec35586ed221a34dc8848190a2b71c1c52290eb080a10ba8acc42101ea088c674515788de058c204850b0e0e082c74b515388d613c28a7c0f51d55330e042803e97a30e9420a8cc302de05b40b18a3f146228d4110911b229e151c5e8514f84420e9420a914f17a3026c383824b0c02291c236850517a20dfa8a7c54b146e0a247764cc3882a08548a78cc32293152c8a44cc3842a105438386c30e6a1dc435283a51985453e38386c30e6a1dc435283a50a8e330e661878ca293070c51b469f8d3e292c891c0111df628ec8878a3501160cbc5228327148243ac2028a470a160ea47d9c42f1acf3ecc3a2469fa06a1a7c628ca370d8f158c525469f883e0e442408a3108f211ac81a854701ea1a7c3838a4b0aaa156c5fb8a4d043238548988a33147e00b416080472056314234fc40b149a3af452540f58d3e278c07a839b00da291c86883a914811a7e07a8437875e291a0b8cffb148103d65239149146e03d42048a49030628fc0c08a3104de05dc51a817d0d8e1a7c5218405148a0cbc2058a4d0e0e142c6b38ca10dae453c3a68601086e0f747a185e709fe450a07ac15b01ea28fc0bf817b030628c43638a49148e11bc07286d70ed6383a07ac70701ea05c451a9149146e056c10b806b0dda448c5188181149214245e786010322453e036807305f60bf41258a3aa247452451b870702b6085c63b86f704de074c00386968f5311bc52341718e0e452451b815b02e605c40ba87a914611c1e044808d229d03d62a3869f1486448c4f19137221e28d434f8a43229228dc03a8393072e36c4198846b01ea28c43838a3f02f6060c2635123a24645240e78a36a247151c34f8a4300ea448c5208d4f1495448e0ad8ea798ae3fea699c03f000a0df234fcea70d3d24ce1ce8d328d3f1a7c5188173146a06045248509148e14441d1846d01ea24ca753c4070d3e28c40ad9149146e05cc51a808d02fe28fc10b8c7718e60604524807500e60e6c5e78601148e11b41bf8e170a8e448a3d4ca3f0d8e085c13786968d3f291c2039149146e11c434f8a35221e05c40ba89e3146628fc04487a88d3f11c41d18407229228dc0ad89d5011a142c75386d70da21cd43a6875f0dd6385c21790e7094e12ac58781910b8a13441688c7704161a7a753d149146e43a47539152a2ab15644f141c1838208128a9c26f147d45461568120a29f28d488789e29d4f056c0bf817b030628c43638ea7149145362b181dca29711b482984f50ece1cc28a4c073228f3914626514584d6076a8a1c421073145060bf80faa27f05ac6ee513d9aae15a400c844d0c7533ce04d8cf2a277101489cc321078d44de1da8a4aa26b0c8c1be513385620482898c16b04de31dc64286f7000e074a897c22b225b1d0451b512b85f63f8a77ec3071df92f3e2048bcea18f060c2d790c6a25331bc51e51278b3a0812892c3b50ac637541c951218a8e17f43058a4aa23b28d4021803d00f6046413f827b146e28fc10b81610ee1405e0b0820d0ee137761098c768087010c6ee8dd7820a28f2021c10701ee101c202840b14862914526832f20f22fb46eb86570ade010c80b4ddd81ee100c08c828304ee292c203840b148629342ad8fae9baf100c20384090816290c5248a4d065e0e440228d36996728f413f8a368e772fe46ee45db8e7e023419184050bb628ec84691210e761d1c63b816102c628fc5248cb321ce291a659c4050c02180c5268d371bae17762ce83ca8bb702341918405013235a46f9911d1492176c0b0815f02ba28fc5188a33148e34dc69a8a4d0e8e31cc827837d08d6152c6e98289146d176e88e8a491ad237cc520808d064610142ee837d0e5a31cc39c874718ee0f1c83582070b3a18042ed8a4d084617ea2eecd691be60264523808d064610142858d350e8a1d0c3a487390ee21bb41e382070322177417d8cb3149944766b48df3011a1014284842f0e8e31cc88e51238bfa2932890d12102be15645185121a11a101404687710e860c8c639837d0a8e02342028a471a6a439c6f986010c060edc8688a4d223f01bc03885fca11b081c104820b041e28e451b908d14994476827846d148d446e1838a3ca23303ec5184e1d881629325e9cbd314791e1e1878a3c8e7f0e8c52343258e8228dc0d9808f0e6e1d0c3c38c730ed210541d28435064a151c710878f147208ac70e8a3f02d628c40ef84ed84fe28f2192c3a5082a1e34665837f064a2914276873f1491445e10e8242a22b)))) (q (q (ReplayFast.packedGroup 6 0x4552157c2af016a02cc03082c30592292c1be8bf514850df620a87070d750b2616182af00c2105c35d8559147a440c4f142c3816228cc03482c31476088451f821d14720ac4157809f0db60482161c2c3146e004c05980b5149628f413f81df0ac24212161c06900de00340f2874113c6290c6758a4a856744dc1c942af80d201dc0588a3302ba059c51a8a3f221e383411589e3147609ee0f28a3680d303d40348079059228fc1618a37016a02cc00a8a4b055e290c5fb83b513c6079413d42af81ea01a403c82c9147e0b0c51b82af149a1d0413dca3b147a09ec1838fe2855f0b0c51b8069149602d40598553055e28e42fe85ff0c1616bc51d8a4503ca278c88785db14690abe05880b3059228fc0f680f51d7e07d613d8a3c80d30b2451f82c3146e02c451980b300c2027c4e989d508061c1c0348a3903ea290c2d08a4d084610745248a4502d21cfc191806b18ee1b0c3698c730e7a3c0408f837d209e0f2c1e282af056615242a684728b431d0451d8a3d059634fa0fac2c3146e1c1c0348a390362100c03882c9147e02c45198061013e107c20c84211492291452681690b461b0c0fa873d055a330488989e303ca28f469f8a3a88e711cc2d087ac80d30b2451f8069147a16ae13d8d7280d3100c03882c9147e0b0c51b80b11466018403586c10d861b4c3b4873d00d229342d584191486152c3a08a3b0bba16742ef86012236092a2eec01303fd0df6201837c8b5702c4519806108060b0c51b806b0da61b0c39e8069149a31dc639809f002629142d58205055a3c04524841f1486152c191837da14e0df22d5ca4508060184361873d0b3a364c2018015001a0f2c1e4832306420f745218a4106da0ec452540698806027c0098421084610745218a49148a3c041918068859302c451980b300c2027c00982d302ce17943838c070da60b242018421084610743618a431492291439e8f0106460ac436e83ca8593179405a80b30592154c52542c9980e1b4c2f28707016228cc0b382d3058628dc05a80b3013e005400985ab0bba291437f82c9226628e22eec0150bca3a9c6508a430e0e02c4519806102ce02cc05a85ab0d861cf419185dd0bfd3a9e2f28707016228cc0308167058628dc00a80b3016a16ac361873d180e1b4c169809f002629247538a451e020ac451c82c90b5a167431d83cb0646290c24291429d4f28cc37f8e5987b6136c26046ff8b3a16bc37f8a388b5739645248413081e290c52291430b5643ba72ccca11c27101c5214ca18902450a603c5e50e0e02c45198167016a02cc030806b08122924203840514862914240856b20f1179638385e48dbb16741648a388bcb29342f280f1016228cc0308167058628dc20b86c30e7a1b043b48015180e292436e854b1486292c83c8395148a0ec47608a408dbb0184838859d0db9301e20b80151aa2290c51e82c3146e152c0588a3300c2059c63b86a918e6041c75d8d3313c5105e05980b1082e10542088a491486291460390788bcb293405886dd081616742a38a4d1466059c03086c10ed2179236ec0b11466059c16980b300c2027c00982c914720ac4205806b0da60482164c2c904090b0e27682c28adb15a42b8863a80d30f2c156912680c3081c009806103b615b4526806104ba1b7422680688dbb0184103801303b915b603082070026076c10d8a3f222a0182161c01303b501a62b3856c80c3081c0098a37042228e40ff8a37042228e410b8a3f19420b0c00a800d1f12018410c8a4d002616b40348a490dba112478f848301751b7622690c680d328dc1088a39043229342d78a450b3a085c51f8ca1058628cc156820b147603d4103806119d2278c7068a3500d2019404f80150a123c0436e86e10d521cf43b583cb09e20014191846b14863de41cd8cc2994328dc10b8a3f042228e40098c1680c328dc1088a39041628ec10b8a3f043229340308207013e004c07a84231492384c17c8c6505ea0814135825d146a0bec18385ad0a1240741458ca11461384e10c8a4d083a29142108a430646108c52482111472085c51f8069013e005400682ad1f120b0c5198f010dc21cf41e5859d181916ae20e85ab1c2537ce0b78d7304f628fa379cdb113c61414204870714960ec45208ffb042a1a943b084f0842b05b40b18a311bae28d20dfc4090e0e3a9a0ddc6f321ea29240df8a47149a06ec51c821508161c1c00b800f1be60e4c82b83b51482278c2228c49090a28c40b68ea69be7293451c807108320e1c52285b90b4637cc02389e29be70ebc4a446f3802e0e6483c9143072a2914526841f1492100c3798a4a98a3058c5e746f3876a0ec452389e3148237cc28283210f5e1d1439c83c7036a168c51c445f8bae06bc00b800f0a8e14b4628826b04b63ddc32b81d708fa15d451b8efb0432074c4f186f30d4a1c1c7fd8a410a820ec4686836f07222fb422f807700e20ff4307824698a3004c07a8c51146203ec72c865517dd31462a38c511fce08642058707035e03d463b86f703a609bc51e8a3f04423aaa7f3c16d02be05ac5248a35147e107c70643eb82d61c1c88691490d4a1aa439586cd01d2038c2358009221229347f38a43080e1e346ee854707d545263838437886e00fa886c16b0e0e001400080e30dae1b440e187350a8e1e34521856f149a4426205821b18ed) (q (ReplayFast.packedGroup 6 0x6ec4f18a39042a29046a78077048508562d1841100420eac87583211cce43842998d1a84030e6c1be8a37149601a416f8a4d04320ec4520821504010b7e3058ff0840303d40dd89e300421c1c20580790442440401f406986fa28dc2a38a4b01ea01a4300860b047e293410c854b1486080403c8215883e06fc52442018e0e03d420582fb00f236c420f8a451492446c51f816f00d61b0c38a871905be17846f282ad0b3a080451c406986fa28dc2a38a4b0376278c69e8247149a01dc1038221043a152c51c8a431a9e290401080690b2a0e4c6d88d23063a291420881bb13c61c1c1d58ed921c101a60dd89e307361c1c2059101198601a20dfc3b1148206ec4f18215037d0df62a381bb04f6278a161cc4903b906ee0dd8a4a8567011c6ea90e483bf083c63b41bb837629340ef8a43076a448c75e41df858628ec84685591462443c51a8707148e06f6203815f074611c463c41bb858628ec8468707221e28d42ac8a3102be102c30181bb1486291c34d90e683770ed415985d7147a06ec51b82c314761564518910f146a455c52341bb876a158c8928dd5037a06ec19983970886077a161c0990d7e35a4520910f146a0ed452190c30bb629245e98a4485671a7c52442af880e0e7467e427f837645320b8c27b083e28ec13f839908d6120487a8a3102e21a9436681df03ba09ac11580e902d628fa13fca47075e1c1c00b831d064e0cbc5208a45080a38848068a39149a180c870427b9dda09e651e826b04fe09e451883eb147d087e52383a718de3ba451f827f1462078e238816b18f1038e19390fe80d31e1c51a406382c63842030c0631486101c13d8a4d01c628dc0f18a4900c228d48878e5d220a278a030c707043e01a45188061013e408213dc707043e01a45188061013e09ec8108a3484f709ec0f18a49055e28ec10f80691462038c51b870700c2018c521854b226228fc70483091f450abe0318a4301c644b213dc21f01c628dc0318a4300d228c4030870704f629342a59131147e08848978a3a84f7087c0718a3700d228c4030809f045e28fc0b58cd0843f018c521806904f628c2071c2af03c629241128a39045a2934030821f1476023c0348a31045628fc0b586c30e7a038c5198063148612ec66f8a44855f038c51980b9002a003400981db03ba40ac2ab8a4a83c701a4518816d00c6290c23a8061013e1c1c34c40e78b5e3312071c0631486101c0738a3f03c628ec15780f5011e01a4518816500c2027c35d86db01c609ac8a882f881c701a4518816503c628ec04780e284f711c452340e783c628ec0738a3700d228c4137827a83c7078c52680e7146e01a4518816500c6290c030809f0e0e101c51e90310d2e2924135826f1dfa28fa13dc08f04f6018c70942af811e078c52680e7146e01a45188063148608bc51f826f080e09ea0f1c0e7146e018c52182b303c6039c51b80691462088451f826f0e0e0aba0f1c70700c6290c0738a3703c60ace3a08a3a83c701a451880e7146e0abc51e826f147e078c8a742af80c60acc52141e380c6290c20a806914620594030809f04d61c1c34b40e78026039c0f1808f1d7228ea0f1c11b01ce078c00982af04f5078e0318a4300d2004c20a8a4d045a078c12e80bb889a02ea073c01301ce08ac88a81da81cf1c1c51f8a4b0aba039c0318a43149a0ace20a827b80d228c40b280e281cf018c5218a4d082a01a4518816500c2027c13582c31476023c83d86bb14721b6c899406380d228c403180e7146e28f41378a3f04f6278c13580f505660df47558a3a86fb09ec164c1e513c50ace110910481cf1b1c073427ba26e01a400a800d0d3e011c03883911802112424540eb99b228da073c01501ce0e4c1cd806914621c1c13d8a490566278c075806702be05ac0b28a35147e28cc7068a3b14960ec45208ffb0d5a1d341648431097643aa164c6010c06349452640eb802a039c1cc80690566278c383846b1462027c07280eb17f6102c3558a4d1ff6290487f8a4a8567005407382b284f71c1c0348a3102da1024075c01501ce0e6423580691462018404f869881cf01a45188061013e100c20f8a4902da1c1c34c80691462107c3d48a4880c7018c20f8a4900d228c4201816d0e0e038e04f80610d2d018e00a80630726151c1c880610e0e038c5248a470d3e278c13d80e7075e28ec36a8bfb01d61be43558a37007e000c0e9427b802a018c1c880e717f61aac0b8827a81c71c1c00a8063072211ac0348a3100c2027c0b684091909018e0718bfb0d560df44f18063146e03ac51d8171811e3fec5209057149503ae00980eb043e0b22031c37d13c6038c5fd86ab03ca05c451d806301d50df607186d70e9a0e6c88783b3146a2904523850b22b6421c51d80eb22b238720b8ca4b076205c2071c06914620f2c51f80e300ce057c0758a351476443c4f1837d04f5039e0348a31013e11ac073437d84560df2071c0691462027c07143cb80d228c404f816b01c503ae0348a3100c2027c00a83cb043e088410e8a37147e28e40b580eb0e0e31da1e5c0691462018404f80f500f201ec04d8a3502be1a5a1bec0691462004c0b68165149228cc25c80b70ada0772164c40b149a15bc0ee42c3843e004c8a240eb8da21bdc0758d010c350abe13581de80d301a41578a4d044628ec1168a3703ca) (ReplayFast.packedGroup 6 0x17866769037058d177612885db82463f3a2d5c0930b4f00c402c45a19aae0e522aec44d08962f1a2acc68f1b6915362e78e888407005c0fe8203045214ba2a4c4a11ee513d6298821e89db281c1d58b4688e737a408f445f802600340e444498ba61a3c5dd44378cc208ec65344318ca619ba20bc661194a07a21f5c5eb1a610e261a18eb286fb18945df43758d061002192c2511f4d0c3e295838d0ae50c1e01b802d02290b26128829b188d0a1e1c48e6e850309442908fa684ff094414c8315062e325c147427b8c6218e41484279a01a16ca13bca230756289a13ac43d2145033e00680cf1bb1090e00c82258a6207ec10fc3d31a85085602b806f182607fa0fac6830d020fda0efc40902de1dc20e7c22f1c15073604581de837f102404183e1023e1b84369873d0d6a0f14002804c837702346a6417189b61002034c5f50bfa10742db40438b9e35e200dc3ef18f9001e003801b146e082c10c82171476293451f8a4b147a0c1c30582448037001c0dd89e3225228fc1068a3b04f21e82003c043147606ec4f181e5146e006c0034043800e101c521806900e2102c5268a4b0ab6182c5e6401b836601a403781dd08162934203856f1485001e003801b225228da00dc01b146201a403d80710376278c0f28a3b1496026c51a815f0ee231dc3528c731ff6010c520800500021a5c34c81d108d61e3452183271a29010e034807b037610dc4f14007803628c4034807b00e206ec4f18a3f02d6010c51b826f000d010e02181b300d2018603781da808728fc0218a37003628c40b5806900f601bc63b8c7300c229045258e630f1e290c2a382ae80c3018451e8275050206cc39d404384d6006c5188a3f02d601a403d80710376278c003ca4b0ee231dc34b86a50dee00040038ffb007e074c52083a50a8e353c521401b808603dc00d40f58a1213d200dc01b01ea28da00dc069043e026c51a804302e2290c2408a4902c61024523850b0376278c1d78edd003601ec0df81cf0712073445c41cf919e07360e68770837f01a410f809b146a010c0b88a43148e1204524801b08d601ec0dd85470de629140e7806282e3006c3958069043e026c021846b00f606ec4f183a5080e385c827837f149a29142a38a4b213e28e410886b91ae6046207ac7a1043d006e02180690376278c10f801b146e09ec32a86a500f601847fd8a410f4206cc143873a80371d5c3528069043e026c51a804308d601ec0dd89e3149628f452383af0a16330c7fd84a7003629042278ecf0a8228e466982111486101c35c85ab21c5010e03080f501f632cc02181711475010e03080f501f6010c0fa8a3e808701a40df8a4300c203d407d804304d601c40378215146e08942a5912114990896034807b0376278c04d8a3502c235d45208a4b1d9e105c51c421580c203d427680fa837f018407a80fb00d201c40dd8215149a06fc51d809b02320a0c13b910b1f5d085610a821f837e28ea10ac1bb13c6291c1d7806101ea03ec034807b00e2026c08c828304ee44747d78d570d4a117c00c801b007d06fe0dd80690462375c04e40eb864e0e42034c06901d628dc0b8c1bb059103ae03481bb13c603ac103822d149a102c301817114860c940df85470bc506fe0dd89e300d2023c0758207045a29340b88a430816087c51e417182e203ac1128a39045a293403b8069011e06ec4f18a4b20ae158c5208db1042a29120b8c0eb040e06cc0308a4b147a05c4521830f04fe158412141718376278c2b181bf02e22922187c1bb06ea0eea16fc7370bc109fe0308a3d03663ba4140824384c61cea075ca4b00d206ec4f180eb1486101c3c785470aba29341078603064a178a075c56304fe03d4210807880d306ec4f18a3b149603ac0348a370ac609ea034ca3b01ea0b7c034840b089101a651d8069048628e41088707061e31dc37b861b04d61b0c3b582df01d6018407a8079044228fc1378a3101f611ac2408a471c1e2922187c2df147a28ec07a90e3044201e216fc2431472084451e8707147603ac03480770806107c20c84211492291452682df1be605b451842df8b461b0c38c85df0c02091a121c1bb13c628f43838a3b01d6292c07a872f0796445c767841f084218041878307148229245268a35147e0eac10c8161179d03ae12180f501d61cbc51c40eb948601a40dd89e305be291466587330df21c1c075837d146e084430d84310f6a09ac2d38a3086fb090c07a8cd881d70b7c5228a43048603d407580690376278c10887b5147a379c87142df9486101c0dd89e3074a1c1c12180691496018407a8cd9146e0df41f584731472092c16f8a3d0442293451f90e31bba31cc37b837f191211ac135826f223111ce07a872e87d7090c07a8cd9146e290c1f58449949a088c03c4431880e1c1c51e8307147e438c13784179bba1bdc30d43eb880e06ec4f183a50e0e01a410c8a3d061e0c1c51a8a3f02c20f2c51c91011bba31cc69943cb843a091a1bec24301ea290c60c8a4b0c16293430786110d0e06ec4f1911714722f442578a488487290c0348077149634f41238a4d0c023e8c1218201146d090e0dd89e3074a100c10c8a3d061e0c1c51a8a3f02c21ed4522841b14921eac883874a8403070c3d0857f20ed01a603491170e0e292c03482df149a0df451b854b1486151c1008db1148a))) (q (q (ReplayFast.packedGroup 6 0x3ae47748e2103ba40545438073154204240858ef71b760c4c5658aa315262a6c46f4aa18ad22a767228ee895372a7456582fd15612a668658385201d15a611e810d0ad20ee220ac41518e915a60d9802d0ae215a41c2900f162d24460d98eb9201a185a170c657152904360d98add1dd20774039807705c2140c4888a990c661964280810d16862a6c2858ad2953324440d98add202a3ba454ac25119750a8e15182510521244656e87179dd21bbe07f8e4485c32b747748e4503662b740ee82071dd209ac80690151c423ae4159823d0736042407f810b19a6244455b8a9505c22acc17e8aa485c3023420382e1154e2b345608aa11592180c1bf831f0e8643843b88ac509762a2a170c08d02c20644377871705c124461cd84eb0a222a6455b831308da244454a8163082611b40468c7718a231cc11d8e6b15512a6654c8ad7158e2ab40468161179f180c5e74bad88da2ada5a1c4eb1686141c8794ba784a22c5a091c123119d2e660d9802d16bf15841288557162d2d761328b169687142454c4b178c762ba62268ae8962733bc2238f2895d3112c00c4add805a2b462c18cf0959f12ec0a94a97971a180c5a64123866a048a11ec3b704792a1e0d990151c4236122b9c657036615cc29588ce95030a94189410d821a31a253fc407081610145d349b1837a2d7a4d1cbe108623ba211ec9b114fe26c47228a8107360ecc4d8823d13463ba454383b3219609a24bdcb5117262e2c301897a950f3ba42a381b303b6081c6278407021a041c54e8ad11596430489a4a81936206cc0168a7f152e41ec0ed807719e20ca41ac902707b529fe116914693472b3c0838b8086ff102c3018434847b26c41d9839b047a2a5c83d87a1189e3ba41bf8b17021a2e021bfc547080e2b74574847106fe31cc5898a7f1502268c5434b13a15a2c4c0868b6e95d32c6c0868b8a95bb101c36b86d10e6a2b74238837e95bb2d845a18b9d1347023c89f423d87662a5c046815f03661e840ed8c4f040e08b44d18add17522e745d8840705fa180c11e4add811a057c28581bd17322eb417e840b18c23a4254bce451363032c01681b31c7e33c24d1cb5d037a2d820d3c52319be1ea204ec1a70139264633a890092f725ec4d889a3092626420d8c1b1042207c2547c1bd15d12a2e545816502be05ac56e4a8b951605740b38a9695172a3c5454d3f8b1e41a2622c41d1889332609a80ba85670ed48928563002e0acc03781dc92c724cc6be8d5a80c7101404680631991254e0bd82c121b10d0649289530682258a3f6c7ed0fc125b6282896c80c301840234d33826213fc6de4d31888a122a68dc07300da05fc0b98d5318b9345e6888c4305e134561a58b9e9a032ff45214cfd841231da66ecc5b19ba413a1fec68f09c218741fe809507ed2b0e236846f15850fde1fe8eb707ed21c644d85c710e133b67e1889a80870f4c0214ceb8c7e37d2673c0970d7d334e32c8cd299bf17cc6bc4cd3891a09ee13d822b143d332e01d854119a51fb666587ec99b310f46df4c03899e300a668c07f009d0ade16a82b699970b543ec4489888a122212ec63704ba3e6a244c489097d331627b8a3899833edc4e64213842e084c58f4489888a36f428a8488996718cc24641c18c6618e40e04ca581664502650cec920b2144264bcd170989036632488ca819b033406c8018948b05745224a218b8e2882308c0210c2106f604681bc9913057c0744c87811a439a642c3cf217d31be2058ce698cb172c7a44147899e051a62dc40d1d0d31361ef913a940f1a345034431854610c2499c40712650c3e32a830e989301f483f4c478442319261fc46d20a5308609d904c89b313646c345ab829e16aa603c5cd1a812f4e2e5909a97a310f484c4bc984ba40725ddc5bf1c612e7e26d902494df138428b4a4d8b6216dc2108ef09497024c35e4a4981263ab2523c037187d291603f90c4948705948494a41881e0f7c2848ec11faa1eba51fc17b1bc50c2e1858686947b08a4511c5af1b05287e3188ee484ef09dc1d18a2284ef09dc1d483af143d09de13b8b9e947713842ea835907ed28e63478f5a8c5313341a184a10c5128de06d8d94946b3c6c3324a33845a3132518c3fb01f511861a68460944f37c43304a2189a23d82503c64f1841153e28d854e93c70b445e449d586763dc24e9c43f1ece342a4e4c9c913a217644e748cf8536419406b8c428f7f148c06887ad86b2368a3d4c5b70b6208a42fe4195832a2daa316c43b0c5a371a161c291052608ac16147418d12389a39fd07b1b0a0b2c115817b05ed1cf639e87410e7e220415487a90f5a162443047ad91461804713868d048a0d9c41681d11dd22c823d4c49311111e5606981188e8322043a0873e8f0f19d412787948e83124c444823b184a215a39fc50321e11cf624f88808e5300941a2872900991cee10f863520dd1cce67c8d208e331a446da47158876191c714470789ba3fd237fc4071bdd1be60af818a8c0f183430386868def10fc1e990a508cd0856291821f1b6e06d401982148de71a346e246dd8f7e0b343de46d585a2212a363c3e114411b066ab83908d7319d482e469f854a3442312c2d51205031e22a80c68c230eb48258c87198517fe5878c5b1a11055e01b803302ad17963c986250a69178e5378ba31a9228b2057c0af1e65) (ReplayFast.packedGroup 6 0x230426888c4988f244c26888c112160b544734c279a360c5c0c18490905720ac4684c19950e403c1344959a07a215a400c959101e1344400495989a613544ac47fd89a613443fe4bf18d222a9a5f0c2d10fa92f6e0e2906497a300dc00c49778686242a484cfc110f10a1e32a82868fd7242426a87ea902b42f440a8976913f170444f44df89be28da5e7c8590b822172159c5210caa10f45e88cd906aa0aca097c0ab1b7103b609780ec90bf21a4266888a90a7214c166883e8c4f217c2de885c88af189c22b4bc589a62076265881c97770b3441d4bab9d8a15d2173c2a505ce34ec0d28fd297531a4418a8317033230623eec3530fb92e9e0eb828e973700cc01b815897330d8c3ee4b9785c60c4a5cacae9097d2dd633989cc95e7231c5794b63802a233a5afc6850d02326a5aec5210cae09440e281c7162d2c665fc8b0095e7033476f49958a462652536ca6d15e604f458c42799c4209e20ffc1ff043a3c222f7c6570bde07642ba4b5b9ffe04525a1c97309423e4258ecf4110092c0e02b8c811e9d2c060e288ce95ff0b443e54afd95c60fda56bc5c7203520be57484c68dbb1b7456b82cf105d2bc600b80110391254626a895095cf03f41464ae380da3eaa56fc5cb0bce184a14bc297051d0bb6147829305da352a1fec5d307f92b761938f7895b3136c75184bf00a22ba256bc2d10db906ae0d5807895a7135c28b4ad183ae23f205dc12b01752b361758078902b42f4269881495970b4453a4ac9888e3f42563cd3b127d2b1626b8d80958313dc69849258d1e29ba470c6951789237683d9042917b1a4c71a47f791c20b3c3fb48b18be217cc03c4625917a22c445e862511b922f647082d511791e060e8892489cf133c64a419389ce064a3b9c29b155916963b987810b492ac64638462955b036c6214a6794ce1354267892294cf1fcc26687ee94cb01bc5ed49ed93da0f841ef8a6493db2dd41f38a668d8f1b1c1ef83e713d92a7654e8830882f098c20b4aa9848a2d420d5c1ab0a2d21163e08844954f174c613462984a21b02311c4d1068618a4310862321a928865108f0a9547192464a4aa188762eea54ec2cd1089090e1b2824295370144751425f84be2a660fd82c6924f108c381436d9282252c215892681bb1374096836d1b1a03743264a9395d2418400c436d825a3bac0ab8dd884870db4837813504852a3e2e78c269517172c30c4485890a195c1cc496388ea258a543c0dd202127ae0eb8fda8d8f1b1c4f54a7f854a1a4c7194a798d220dca530cb7d1656152c5c64a298c7232ca0c9cdb51f5106360c9805f0319272626b855890eb101c1bd46458c8a16f42ec8a268ad315a4564445d894238ac22e46298b8e18a2350c4970d42134c43a49b18b8e146c5f842b7859a0ada4d1c2d50605260e0b1818a92fb408c55c497b8c9e19b2488c5bf14f1237e2a686351b2121d624b8e788d2f15a4563464d8c722ba40fd82ca8af318ec162908e8ae715042cd456797ae311c08745618c6e18cc31c85791f5a432a2abc59b0af1149e06d8da8882f00ec6af430f8b6216dc114908e8383089c0e042e19d2628a2159c5271e3d0a8e43a8883092e21da13dc02b008d08f62d18b4a83bb020c0478a60821b24a45c5410b94d6050c5854061805a06cc085804700c201bc3c7810d0cae09446ab88ce8397301c32641c397460e745d4410d821600b402381c300de1e3c2b381b3021a01820e1c02d0366042c023806f0f1e01845af8572821b195c5d3410b805a0c3c488810b040e0a8c3c7410b861e06cc016891102160a8c80a410b821a038408582e11c41042e488830f005a06cc2ab891105660434085816d061e042411e839b03663ae477481dd201a09ac03981c30812072c23a8c7901d2023c04686d7160226c457e41cb8396023c20b41cb881205b46388af112f62f3c56f41c381a636146dd410b82162444187802d0366155c774410b8396070c48882b3061e042c084810d01c208f401681b30546077480a900d04f6237c5c6808f04d6042c2b0869709762c740de8baa8d2f023c0708a8b0d2e101c5c146978d2e31dc05286d115e243a45714561821603844be826b067229fc00c809f01562a2c34b45578ac2155c5ae48df91be2d8a0e1c91103862e643d04417811a2bfa0e5c30f005a24440e582a384ca155c2b081b3162d072e488802d0396163467841cb836604340708ee9202a072c32982a283970c3c0858ee9021a038448882b3036607746698e210396105c2c9497b95ce2a3c56c44178bae409c4e48ff3007a105c4e440638a12018a488c10d061e042c4d1898303663ae480681dd047a3ba407080db01a609946cf80cb00e62a1c09b8911077241e413d8a0112f524464c1891093631cd461f4983805a0c3c0d9823d019600641c283b88af71964246857b0c72110a187c30f153915c631f86411305036632380d885c30b8483d4467880a0f842178c9f009d10564638466863f0c7c20a430f805a06cc11e89b1061e098c1dc85712279110e2218dae93630c3c0d9802d04c6155c2b08b1691bf26c4581471788e211bc5ad430f805a2b4418745698ad211d42378b948ad32e5c2388b9a861f06cc016826904a2076c1168a98821b06cc016810d0ad203fc083871704d202cc12881db20ca01cc116830f01f515a608681b30ad2)) (q (ReplayFast.packedGroup 6 0x9864408497111104fe0cf84e301a631fc6bb4049827e012413084d30fa90986293888080930b6c09f80490a4e192442b86610f3a1d3c387826d06f213842ea8a150a3e16f449b8627110e1f446088dc1067602f4130883f04a61a1c60681f51ba631d41e78bc68a3f19cc3248be119290de63248673114a0de464a851f0f12091411d8b610c8a160c3e6426d85b604fc024852710ae317422486490cc21e6c3aa87a30efe1e743a7867306f2147c2e08bcf10ca3044136833b1ee221aa28fc6490cc21e743a78c9515961f0c3e08f930f8d0de67c88a6719290b6e09f864910ae147c44b855106f2149c16d45518ce6192464a8e2515fd147e0248449027e149c28f86491f7e1ff228fc13f0092149c3248857089219cc3fd88b286f3134c7df881e85b719247df8984827f01240cf84e301a6054c09f8b9f0fb104fe42b86490cc201240cf80d309c6054c6e985270f4e1c7c339865d027e361c06888a505b60de433e8d9f0476311c18043798c9219843ce874f106e325455088e71f262a7216dc049027e067c0698d77038e016c0378d831fc6361209fc8570c9219843ce870f0092067c06984e302a6046c15b8527027e0b6c7df88ea85b7215c32486610f3a1c3c024819f01a6138c0a9811b056e04fc28f85270ce60b6c1bc8c948a3f16fc2e088e286f3201c51088e685b719243398f6511de325209fce730093149c32488570cc21e74387896100921b741bc87db056e3c3c16d813f10390de632486610f3a19cc64a82db0a3e15444418379107115460c38f0f1085147e3de87c706f310ec2cf42db906a1f1451d88768093149c4b08049178a2202024c25310ae149c38689611a6a17541ee86490cc21e743a7867310a2325485c8881181a046c16d8e7906f20cec3e880491ef90b6e32486610f4a1dbc3ce86e30f8e220c78381871bb6051c05f8e51195a102404082db17b90de632485d50a660f74330879b0eaa1e8c3bf86fd0f3a1d3c73c833b1ee21f54024888d0a3e07441368bb30aa207a411c83791cf9012632486610f3a1b8c0a3804902e1353609f87c49a6b389444e459f8c9218f42cf49618e1a19743ec85d511c202ee06883590f5a25442c681c7017520c679388308fb335f444e470d8a4e215c339864912c21fe43ec86dd0e1a32523ecc8570a4e35344b087f90c9219843ce874f0ce61f647c18c948fb3094c1688a670f861f243e38d351f260cec3ec81c7181a04d46c48da308561f424b0c52710ae19cc7d48da10e1a1e1e4b08aa28e1b1924330879d0c7a17047c88865106610ec2cfc70d0b3e1e1a6d0c857059a3ea44214d4d8a4e215c33986490ff6217c3fc88b39b4222cc64a485f8ff619cc3248d7d10be35326d0c7fb15fe325263fc15319263fa25eec2d918fd1f7e3ef8f6d111620ec51dc1871e1d1f7e3398aa30fbe19cc31e82d51116300c3e54925833e249250ac5d51e4e0d6451d8bdd20f2319c1dd4a03942a286c2d18a029b3f21fc268886e99d3022401f4cb193aa39e262ec5d10d1e163477a8c5d196238645694c5d8ba21a3c2c68ef5196231747d18c1b19d23c5a6cac85119292e7e0958d8d0a822e7a6c6c571178d361e06984e3033e054c6c38158973f17540958b9f178d361e0888c93147612ec2884d81923235f63248fbe86a717541a98b9e83b7160c0ed4d798b1a03426b9c1e51689098613082b69ad310b44334d538b82211a6a6c8f3192909b621d864904d934d633e82d11cf21f1a41bcf23059a20da5aac4cd1545299e16887c484db147c5aa83770aa209b423b47d9908a299c5e787d890d71124435426182763c3a076c26101d9188e250862286ff023c1bf437d8c3e0df207ac40901e92c760468b1c9007023440146ff810a1bfa143c583050d27ae29689ea990b13746d047dd89b632122b8c5250fb90afe31e857083830afc0e04ca5850a32922f2c63f0bc92e9620290e08a93132c2a440c7804e031a1bec67706f91bde26d86f696af022c80b41bb82c606ea07ac16301e92c762038d349007058c850449b963a128424d880295e71f141678834954323bc42447e98daa1fa2459ca75154222cc5108848954314cc33e82d10f8e3b4455087c494eb211c3e1c2d10f8521465f088568f9f214416887ce91cf0b3447348ef859a23ba460c6550c6e29d480748b796ae180c5d247d99ee62a8c45b434d869a36fa3c1c8c109aa1f62228c63d0a3a2ef42288782893b127449c8497126129d61c6857c92eb11147e8480992f2133c404449d893a128c4ba435f94ea208a1a6c35f069a2bca6a0c8c71dbd336641d82cf0f95334e7d4885291e73ea440347df8fbe133c4794999850e26647a2422d822e118c8a041db9e8a0a1c11681c503b533264b584d5104932ee3498a6f835229ba4aac33b0d411ffe4aa880909a21ffa4aac4d309aa2552659c1a90231118e08c80a9022d1186463846308c2033264fcd8521b60bda0dfcb6916da2bac0df8a62993704cc64d84c30c72391a64dc13309892eee7238db8907b213c166883c91d723ac26888e2900f2eec42647fd8ffa201a4a8c63704aa095c083ce3f1b4502ee6c480c9191a0f0408380ba900f25444034c7995fe21323e6c7cd05a2213a604c135181131d61308cc8913f227c4354b0380662c0a638c4451b7a12fc28a8f43091d31a66dd826898c3) (ReplayFast.packedGroup 6 0x71c0e282750dc6206613b894883b709d417d865d03b520567e6836e90130a9428947f9a282159a371c26501961b8a3c4c7a1189e0c52384cba3075628b213ac2750f121c243f4c2a50cba1f965eb810d917a0432384c27521121e24152865d005a2f5c03085410d7e071445e8e5319ce1664037806d00e224a4540870920ca140417c801504a603ec37187db95722e245348b7d12c62dda3dec2a5045a2a023c4c2750f7a1f0415287888f7b1f6c13a865d0fca06643de85990a82071c0e282a520ca005407d811504ca1b8c13b88608fcb0a943ed87df845a198c18947db8f7a09d432e87d996ba16623e6c2e10b3f167c5c947c98cae2c5a3e3c1a902191f160d489290f870a945c547bd8f7a1f0626b8e2e8f7b0a9413a90890f1319740864787a0be094432b80ff05251c36037806d01320be45404709a0be09444cd80ff143d1b8e2af86a39aae0062331c1171a363c5a313d05b065207141b745f58d1a17966738e2c821f09a4652810e8b7b1a341848bb70459001e00f801d000d168e5028a2f0b4628aa2cfced9129515464fa89fc8a3f02140c8451394320eac5bc44999762180c5b0445d88ea2e0a216ca19074a2e0213ac275115a0a9445e83fb17ae117213ac275129a26d421689d084eb0a943468c23140e18cc2fa826904ea12647cc8b8d143625041d683a716f63f845c14499854a281c2fa8be3093210b476c873d17191266152868d184618cc1348275140e2f8c4a582a50932381c2a085948933127c24c897088cb0cc426343cb9d022dcc74f42db80ee320a0edc91d03b60b6a118c2230bf1076e0ed89cf04620a946118633054230940d488bd14fe1174110804507962c4428884b103063afa118c9af0a4e30944c784931341076e4e782a50d1a30947dd8bb703b622f453f845d0442011412341db854a1a34336863304d22edc7748b2b184a149c0ed82a50d1a19b43198269176e0c5c5b580fd157209bc46b41db83b63ba45958465017a17d44e6823108b210ec4d04231952e1d4437e8231061208b401e81ea88cb230c0e8898685b7247416d89cf0a4e0a943468c2518460a84319826904ea1174228c451126a24b4249893c88bb0a940d4822d14fd11462288f11092a265a228c96f12f10b6e4e782a517c61a341528a07184618cc13485950a8209d4703894884eb042471642738cb203dc5604049809220b2138c86d10fa22147c9885c83b7202426584d3103102ee32480ba8093012445440bf8cc21e743cf87750bc902ee1be8c94814f04d416540498c9219cc02481db10ae19843ce80bf04ea029c44080bb0b7a2b2c3ea414789ee144205dc04910ae02ec05f81db04ea029c44086490cc21e7433988251f022b2a053c04908ca076c02480bf04ea02ec324885708d619cc7d48881014e16f413986490cc21e8c3bf82cd08ba3ec421688311079029e7d481390c9219843cd87090f3a09c47be883f0942029a05fc8570176225c22886490cc22f8405f879d028e0b6c7df44518092119402488570c9202ec7d48c2f112e19cc440903d04e7152444a42718c9219cc669887f0a9222420a3c6731596207a05fc1db00921924330879d0eea3a2c13840bb8c92215c33087a70e3e076c024846b08a209d405f80bb0dba33140a390f71932225432486610f361c243ce8673094215240c380a70f79051e3e28877106a061c4d140bb83b6114432e80ba814f1c3c16a82b71e1e05743878649049e0adc2cf8273014e341205fc45103b6215c0248fa9198a144c42888950c92094c33087a70e3e1e943b7879d0dc60f742508c0d02361f540c38ddb1e0e051c181816f017e020c16c90ec8a2709d444044df9ca627da228c85703b60124339864909be144c66286dd1d16114464a85bf121229c43ef44518c9219843ce870f0f3619cc40a87db049e0b5415b84511a9a3262289c51303b6249432486730a3e389447985491115147e0248c2f1101137e7d48cc509be144e2df889c89bf3a2c3398e2515fe2054551443d9ada31a21bcc5831331076e02481db08ca10f41bc88a50ce619246ca446589ee3f7a21ec1db00921a3c7ec84d709ee31c426b8d6309ee3d0c289848f1e7a0414688437989be2002138ce8d1309076e024867303b609c41bc843d16861fe4551443d887a12944b98aa3099228da21ec0db146e132455187fb1b3a2f3a1bcc64906f20b4433087c90f3a129425087750f82299c06d8d9d1d1a2bfa1bcc7e9094a12844228849087a036c2328d9d06762ef463c427183b601247d48c2f099a09c443b837910cd09c6250827110c5133655084a108bb212c166883884e319cc2e08b5483b70124339864903b6214461587f91f063dca0edc1db009219cc7d48c2f10be147c3c381db1f520124617885f0a3e1334331879b0e1211ac4b98f91114a20cc12782710aa2227c4ea845c899b19cc2e083791546133443b451f8cba0b3447388390856147c42945518cc61e74387883305aa0adc7878e550d450de633985c109a22a8a0edc6730c92354c0ed87e510a23dca0edcd53009219cc3248c2f0cbe1e740ed8f7306f22414266890c83b719247d480491b02197c3d1877f0cba211c28f8cd31f6220f40ed84291539147e06881db0b1a20f40e88ee916690de631e87850a92134448342db8ce616fc5de845319290126024826d8a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x5545648018893336c47328d9288c7165c0d444178e120ea41d78a24821b043406982a5082e043482f826917ae095c0ce83132282044a20bc10d08030a940ce879487ab03441b4410d8a4e04321cec6850d22184a1a0c5e717a623740cd424797da38146c94217848e27da100cc8118f5076e21688608333144c430410d821a09c40cc41cf854a17920ccc10d03321f0c15287e4833304343e1859b039e043415285e5005a1afc0e286830d26419457180151525043e5be839d16ed0436086810f0402032c06b81cf0b96085c0d2819907d6076a10bc10d021e080406580d7054a1a440e785cb06360c5c0ed85e90bce0e5c1a082170c4e06a21a0c2e71c05085e6908d230a6207220edc2db1d9a33e46c69040821f073c08681db054a1a442e5810f034a066410b803701960aac18a83410b2e14ec1f585b318ca378a1a0c5cb0bce3b0a155c2a50b96182c16d81b51d9a1cbc1559064821f0a9434885cb021e0c6c18b80370196182c16d81b51c063b3483282e705570f546c941db8b160a9434885cb03b606940cc866d0c5e0fac2d990b71c063b0a0edc58b0d22172c0ed810f0c1600dc06582899d9a0b6a123c3a5164d04361558289021a105c0e782a51a2200dc0658cf905560d040e28c070c4e348c0fc8401048d105e1528b970f790d0608681cf054a42dc6c28dcd045901a603485b2848f173460382470c4e01c43d442ab854a0aaa19acbed0ab6364a155c3410b320aac29f853b038e07140868253039e419419a81f9082e06940cc80790be20f542d84417821a0aac0e281c70a760d042cc84018fbe094c3e44341839e0434155853b0a7e16041a081f90d1a15040e381c520ca10040d281990cda01e431883d5149a0ce2200c6f30b7a076a1a0cd85204e0b9403442ab8b36281c2ca42298d1a25ea091c22903f90436086812305130aac3e2410d854a048c155810d022e145423181230556073c6408e030512148c2e68d8d06810a267018119006e118c3ef8cf1102a072400b853105121004823806905b510065af89290bc62bd458d43419c82348a16dccf90b650a2632b8f7a83530b844304123854a048c16d859b038e07140e78599051206640d49065042e24a41328335178240e219acd23204e0c7e19a855285b7048c14481cf054e1a3418a8175054219b431886330c5e193c16d82f917b2341c113853f0b650a260e7809b1c060a242cd809b140e1654144cd3d204d076e153868d0635048e0e782a503b60c6c540868d0b3616643de81c505d2048c0fe8d2283b70a940e78e0303b6166c2cc8d23038a048c3ef41db854a16f437941cf83b6073c138c2a50d2217920e7c1db039e08061528691021e066410b410f854a043c18b41cf854a073c10081a5033235ac3e3420184ca032c01b81cf054a076c3489097062e1edc08b87df04022e2c4948271206e108c28842718f6e24a434890b51c5d08061458289047e090410085ed1a9508062bb89eb0d45073e15281db0d22179415281db0d22080418d8199039e085e6218830839f073c1528201117a24a40ed8691062a00dc81c81b3202a15fc0e44201854a076c34882011886344413482570ff20c5c0cc88308403085c0ed803703c608fc6c1860b039e0a94348827101fa0c5c3ef828b04022fb4314841f0a2224a44a485a317122ddc5c28a41161108060ed8271054a03f43ef8691062e0a2c06581cf04ca080430582750c6a15f42ae859684eb00dc5f7863b148e14940e4427183b6085c10081cf054a09c40d4830912520a3413a421783b600dc0f1860f039e085c6c54271854a045a10bc2a509ae08464948e0683c7150440a41dd80fe317a0e7c1cf03b6162c2c282a503ba30c46af841700220e541e5894883bb076c0e7858b0b0a00dc0e48815002e0e5440c41cf83b6162c2c282a50d22180418f8bb718461e243198c31006e078c18d8315034a03f40e488151d9a31b400b839504ee085c69b81cf080610741fc827103ba0794363885883bb077459b8b47154a2d2c5a7906b042205b434d42178b16161410b823d1d86174c7418403080207945098a1b14220d044f44401880202245a38b4919462d4a200ca09141628344f3834187ce152c1a0423d847a0794501423d966e08f45a94217842e3b0c2e98f9504e309c45928a5d07ce32a2138c9f913ca27fc4fd896313dd085e2a88b2514ba2ca41f18ca883c7308c3198c31006e0a943488bb70f12162c2c2860b0cc6320418481c9102a3b3407e8ba91b0a005c6b0839504ee209c0f182170802106c548827104de2ad45278abb151a2adc75a807d13e110061fc89ed0f01078e13b84031646297454f89f7164e084c03e81e2863f076c2c58585054a1a445db8c230f1218cc61880370fbe072440a80fd002e0e5481c830904ee09d64be882684e32dc45318b67141e2d9403e854b063d085e1088219042e2d020edc1db054a09c45eb88bc84e3076c13a845104e21f0c5eb86bf0fd201bc03889cb0bf61262138c1db0f86166c2cc85211ca609d422882a5005a2f5c0308ce70d7e17940e2853f0a821e1c03780710e1a1a0c42e84010bf63444371857d139a190c45b87d90cbe1e743a782708fb3263419e89688f870a942fa41db8f8209d40ed84510f85076e0ed82a50b361f643ef8199103a20c67638114903b076c2cd85990a82) (q (ReplayFast.packedGroup 6 0x1714455453d86c20d3c29e437791e218941bb88d48eef195478f40f181e2196a397c119022a05cc07d470d8c3e3bba384c3d30a9a447c1fb445788ae1e120acc68702b2067c34a46f583ee2b1a307c60f10591bce34790cc8c333e8c30c46e38b8e20a2167c2cf108502ee05d867505570aac64a40bb817622ba167c2cf0fa90cde34183368d8f04241df41b18dea06c234dc2d11805198e0658bd08b4b1694746412b89ba04ac067431b81a60674152831b1cda1906019824c8c17182c47c462784c640e219ac5830669183e84a877d1f61182e1a189b0820f07146c481068beb206c406849310250a2622f82888bdb208426789ac8bcb3cb46e345bd8fa6133c44945b7845e15b22cfc36d003116164538ceb11350d561aa80cc86db2ba41b6457ba1fa22722b6cf3512be13022b3c01907b21cca155c62105550c5628c83148ac3108c3d442b5856e0ad40f6811b0e750e2e1c588548aaf36c426c90351bee37421c4c3431e5e0e2206ec12d177603722a4cc950b8622aa27ecd83193d12462948cdf1c0216da247c5c30fa1118e57484c0837f2a445598aeb014a06fa225c12d09ba109622583d90989100603b8f3687a3111c7af42cd90820b3442a439d8c6218bc19c42d591ea245c16a88d0871f264c78a898e87170b443e941c383860ea41d18ba0870321e42e3886286db0f6419c434d865e0e043d4431789ee122218ac5cf1a86048c2d843098d0619b2173ca6710910b8626084c70d0a3d7472c4255918e0d32101c253201e080c12a42ab8c7e1dda12ac63704aa403a13fc7dd003109d60fe806884e32b9c189425587a2350a120c63f0c82260211fc5d9137508f649584c0839f19d447b4199833217142e18868833322642e3886e821b3e3c33040af815e043434981ce821b0a94057810d033206a603082c88333066413880ae833302bc08681990bea149c0168ce70d7e0714386906504a600545648599125e2e2a0ccc0af021a00b42fa81c915e2011c2cd852704aa01c440a823f10c20e4c49781c2815f100405782a5117a02bc0cc83090d262b4a0ccca7f015f0434612810d015e0d9c05781a9021902be0cc8bf1015d080611e8e3a815f02bc2938199054a09046d882011a2209a424883f900661f748074201854a00dc6d88201064e2f6c6574201854a0fe40fa8200848302bc152810d071a09d413482570922090213ac10d04ea0a9413f4275815e0664152827504d2320412b849107f20cbc120cbc70b36090213ac199015e09d46d88c8107f20c9c7c3839284eb043413281e3806e19540f1823f88be25d2057c19917e202ba118c5410b2d078e1328bcb019609d2057c0af0b320a940ed40af83322fc40868655054a078c1348037015e07140dc81b30aad078e0cc825704a615842cd87dd178d02be13280af01963f420ccc199021a0d9c08681990353094483a905f1f8a0b2406581b3003106660868c25033206a41528527055608fc688826904ae078c15282690922166412041e39c063bb42cc82e7038e3e1c17086271a4608c40f18a5b128a38e445d42e19f0e166460382e1179a167a11fc199055606a42cc8527054a00dc18a8db11f0e08fc5e685851b26167a18ac0370b32032c1738f87179a0c543138d9303c6167a18ac2e70b32301c3e642e786d2118a155c19903520a940868655055609a43d0863705ce15d42b0822308420454679811885cf0a94134810d19021e842cd8541038e23042ad8d3d00da06946b683cb14a21fbc3f9842b0fe90aae08682ab0a4200dc13281c50a610aae29381a90b3621841b48808847f3e1c247419983520a940cc82e683c716642164199821a0a9415582690352149c0cc81c7201e0e3411f81e307960db20ccc59b06d20662155c1a905560a94173c5991dd2401a155c1a9054a043413fc0cb01ae09947628fd10a622f2c0d9859b200d08fe1c68560835304346128691054a043417381a90cb209fc1848e9483530a940868527035208fc1c7838b055609a412b8491178e165c0cc42ab81ae032c78e8019038a165c120c41710c108fe0d48691054a08fc18b810d09fa3cf413486390c66121a11fc1a900ea0b9c08682a51b96344411f838f083210841c580cb178e165c1ce8d6e847f04340d484fd054a0b9c0d4823f189e0c24212860b0bda1e2c120896d171d090649d8e39117108fe15282e7021a06a403a8dcb1a2208fc01b8253189e0c242938691083610740658627062a090475f84b514ee165c1708b8f12da216a120c24118160aac0e543158caa3b142be41a985ce090411f82a500f2346c0d48ba91a22159a0d4c2a5175206a4173823f048201e40868d3b030605ec18a88e8891f2bc41c94315888a0cbc2478c01211506a6173823f048201e429382a5021a2ea40c1817b11d20a940868691047e090403c8445062a00dc321862f1a76032c31381a906560f2c5e787f7129a25042a489308353380c2e585b30c1606a2248c03b203d123e7a1819b1b610c5668d8c271c121242173c691054a043418a82e720be41d412880f705d215b2173c2a505ce1a4418d831502ea0be41158527125e40e2173c69106360c5408682e71a22032c07e848f071e10841c58617178e165a247c4fd091d15b632c8293036615ec0578e631aae15b472445a3807620522c2c78b1a1e105a2a8c5290a63) (ReplayFast.packedGroup 6 0x72c07841fd893617d20e5c5d11e5618d42918f95066e0b82078c1cb0c1a1744795841d07b62b7c7428e410c0e12cc73f803b178e004c814895101e2198c6cb40f1815209a414182a901e1072e2e88f2b0c26072c0f6c6911f45072e1ed8523180e16cc01d8f8b1c05064e2e886f282af380c30a40b78c762fbc05b905a82a302a45fc8a46824f1a041ba40e79116061c42640cf862a012202ac1b50326033c2e980551d9a1eb42c6852303fd033e0c981ed019e3b3401b803303fa161c2c883d5039613746428f6702ae1c6408d8ef7024e201c87d80e702a20ae47c78710824f049c7c7821d099a0af4073871105750af67c7862b01ce2efc12786e2843b049c10e80e70c56093c3718e9c824f0afc0938991059a0544472860b11d908767ee879d01ce1c3c87c82bc83fb07f40678ecd006e00cc64241fd836a07f47018f0881cf039c48041518cea0afc0938871059a19fc38982bb049e236a073c0e711ee3d5c47d40e7a1fa20ea067c1930b1a072c60381b5019e14f470180e70c2d033e0e581930b1a17440da8c071c7e0d3c6e7821d0bd2033c341861d0c8238345438150819f163460380cf1c7d08763098683019d064e38480d109ba08740e581930e123b3401d802d006e00cc7b38c851c062f040ab859717a612f44308717191a24bc313471784c61ec413b421d8e120344271821c8bc711e45fb419383260f56271868f14ee0876766819f1735072e7d48cce8327064c38485d3036a07fc02a87bf1d99064e0da81ff032617ac10e8616832706d40ff81930d061c240688ecd17361a4460d86170bd23cc20c9c70902721c5c7d4819307aa301c0e5802d187624bc2f14717836a07f47018ccf0bd6172c30a47098e1202bc34481b5222e30e40fe8ccf0bd62a2a384c06f1872380210fc21f01750ff626d85cf0e11087e26e83d3043e3bac64d863507f9069e69181a71c011bde23d848317dd09e66b3867c8103020467e41d59c42075413c467d880a0f7c3d744138d9a1cac23a841321ba3aa233cc717155e11b4555467780e619da2b4cac30ad119de036824a8cbf0b1c1108c9e8c43026c125461f80da35b230cc619084e10a444846199ad221ba292cc43006e071429283248b3f160433542b5856a167a2f7c1c7019636242a281c50b5a167a2d8c3971c0a18622d6c58320f2163415a91431b25149631a852501f3196459980f9003115f62ea85230e1115862e68fee81cf2f0c2d680e72025153e2c784308a9b06cc13c45498cae13942c385ee8a6b324414644e7815e41d427383668a5f18fc56b451d8cea210a28cc6530d1219b219fc33f1f710f962e78d9107a60f92273c0f719de2c4c0eb8a1e89972254265888084b309642ed44e580ee08bc1c8857c868314a41a044e1862a01242e780510a66015476684f50391032627480c8893b00bc1b7405589d2015478943fd8b9e2f9c2d88d4300a63bca1f2c5610b6102ee10f86350175032675780c904bd0c6e3488db509d20c6a1adc2b506d90c562998051062a0d3606982a5033a0c6c6af868317350c5602885330253034c152819d1d5e357a064c1290192054a15ac3850699097e2978de103f6006210fc3d31c8502ee27483d30a9a3bac0968c9b124d0146272825f07ca0d6c05d865d0092094c12285290b9e136c1e9854d043e2a3c66f8c9b0be21ee483d81fb0d2a2f9c03c8da718ce014429390bb15d234542a9849d206502ee27384e504be19843ce870f0eea0f94024835b0a52087c0f686dd0a920c54800882d10ae0ad43f084d301750d6e12f865d07ca1394024835b0d2a2a3a1adc4e504be3e3c1f2804909c219843ce87750b9e1c2442885490a32369429a425f89ca01241f283d317a60ff41f284e50092173c68a8c1306b6136c1e98f8f0cc21e7438783f71fc620b431082b51086097c85d43fd905a139402483e507a614cc32e8bd30b2e0ff47c786610f461dfc3108861112a228c272804907ca187c33c87d50a9e061c2eb851d0ed9188627288568c3f369472542438486304a28ec4eb11bd13962738dfb09c9139e324882c89cb149c45483e50cba1474272867d110219ec8788da51469139628e84e50a920df464a8bc5101e139c4bf45498cee19e42a444e597e20f9218ac4e5087e0f4c37b8c970676004c18a85348a3b32ec1f2c53310e60f9428e85c71ed22144155451d87ca147429385c70c3e1884330879d0eea14e41a18993085625fa30fc5c71d623a74324882a8a3b187c32f89d30c863ac428e88a88cbf0f943ca8e251059187e34885cb1d0a1c6426485c707ca19747ab82ab0c3e43c432f461f95e621ec0cd82a5216d0f9643987c10c3e171c42882ab19921e0c32483e48c3f1f0402485cb14ae1f0440088510c3d1c6e1a18fa088b70d0c22d470d8c7a1c6c38e870d0f090f961f28df88c3f171c15540bf8c7a02fc310861f1971069e2e681a68f67023462847a186422e920d3c077034d09760558ca084b7096c12e4795935e188c4c747898b8e170c4b547879c8e1402155c37d0555197e3118a210c92234219fc343067e24c222bc20f1fc90276022809c867b1344251833d08ad189631288728587253c5ca40f981f20b0a233c08308cd13e627c83d709b1115e31e84570f3a197c30f87b288af1d3c22b478180ee312a3bec683097d07560ea80688c4b))) (q (q (ReplayFast.packedGroup 6 0x2645908b2b00c601ec2fc83e1165212ec572813d02ba01ac610811f14fa02942d2406b880e142c37086d30db21d3403586e7190e08dc0c745f9880e025c57b809114ba2cac0318615163a1d1c3a28c730e721ac47508a7d039a00141bd85ef88e2169607f8a9e839b024452e8097039a2bda259c3e1089b2b941a3c4bb1651073603d804d18b618320e0c09315ee0254590809113ee2c9c203861500f601c40378021068e35d401f85470d4a1ab435487210e9a07043008603166234942fc8b230b3a05846ee8c4d163e16bc59441c181262bdc04a8b21080e185403d906b165212ec572815d16ae073467e8b231662070458f434781220c7e04a900680c72cb403181f18a0a2caa031cb2d0b4a2c9c0318a5d063e2bdc04b800b0c4e2ca2005c09713ee0d1c204861500f6002c21787450d623332005c09b1642025c4fb84090c2a01c41ee83e70c962c9458f832907b61674005808189661c02005c209065207c40d7800b20b611342f7808102d205b457280b1153d17be639837b200611d46b285e981fa2a7a18fc4090c2a01ec0b1831f037631dc3a185ef085e27dc1ee83e107ce2ca4592802f165e0edc303431f868e10242f489f701322c841048b1f063e1d1439c865f16520c8c1f083c48cbf01bc511464b87ba0f9c622832916490c7e30a807b085e10d41ee83e10c022cbc18f8b288bd3058c2f4434796620d1c590809b15ee058c04c85e913ed17be30a84b28bd71a9462443478c2a083c301837f0f661d1c57b86a9012e17aa031c5a5164e2cb430a809501262c8457b85ef00c62cc410786030f65018e594832301262bdc04a8b21012227dc59686150bae018c3258b2480c7008433e83df0e8e1d1403187270e7208241a3464b9652024c57b8163012a2c8404889f70c2a197c58f82090f6a192c3d9465f806a3b342a08b2e8c97151c300911e8bdf024c57b8163012a2c84204861500f617bc35286ad0d521cac3a68cfd0c9610bc1bf8b1f063a0f746228b308bdf024c57b8163012a2c84204861500f617bc217843506fe0f743008b2f16620c7c58f8cfd0cbe31cc325431f988a0c7c570465f81262bdc04889f70c2a196e0028cc28c97185404a8b2106fe2cc4204807b086a180404889f70f1a151c88f45ef81262bdc2f7863a8b4b2cb432585a51652196c52e85ef812a2c8410782090bde2cc232dcb2d0812185432d86b30d6e1aa43a68635164202642f5465b965a192c2d28b29065e196c4fb8099012e2c8457b820f04122cc458f8c4507ba3a8426d8a7d213a06d45e8465b80ca17a620485e90d4a13ce3b084f28bd3185462445a58812185432d87470e8a1aa439387390d6216945908095013217ac52e45a5841e08245988b1f0b4a29741f081b51d822c94071803b200627dc04b865f0bd22bda32fc071064e0ecc00c8393180215947ff45a5812227dc5978b310c2a038c592802107be0c841a3cc4d0b4a0d1a32dc61500f610bc1f083df14ba2c9404a8b21041e18aa325cb2d0812013c52e809501262c8431a8af70c7706ec3a146358c2a01ec21a837f0c022cc4597855b223d013e596840900f6013c54f816d0d861dac278860b88de2caa027c07100de182c57b809719e6013a315cb3101c62cba027c9f7003a2c8430a807b2006312435386ad0d621d34027837f07ce2cc40718b248c4f27dc00e861508cd182e59684090c1611ac0dd861500f61a943a1842f07ce0f845928b2917da0ecc83f89f68c2b01c41cd8b2b075e0ea41d189f7164a2c9c5978099012e0c9c0718b2115ee0e44598850b08d6083c30a860b965a058c305461596560ebc4fb809916420e8c5938b2f07522c940718b31041e102c1cd809715ee142c0488a5d0c0601ec6ae8a9f02be3a6c63183e10c1b17d4594460b881201ec74b42f980da01bc7c48b3305f107062d781c1096e154c730460786521b7a2fac13d09762b922f7ca3d163d17ae62489f68bd33a8453e45b38e861b9c043850b032208ec76941a787a6069a05dc0bb1f51167e3298ff6837f29640df4567826a159a2b4c1351b190b8e17082e31b9a417c14c8e211f0a09c222ecb9108ba2afa2a6cf27215110a621488728a7b2db45b3846d16d51336129865e89671aa4624449b8ad21a5a1eac46d07a912266ff8b8708ce29aa1eac39f187e1cc43ae84aa86eb2fa438343738dd21b6c8484337827a29aa170cdcd053242dc6e681fb0b9a148c7a680af20be0c940558e3f0bdd0b36345866c857f193c7bf42bd8c9e165215dc2a915590ae6327859e850724e43258947128625244a6851b1f910876271855883db18e461841cb987a2132078c5d11e5603c430b841d1c9a0f6c2f3854d0ba203c430b8e4d1cfe00ec795841d07b6179c1b98689039607b410e843f1d9607148148bc7019a196c2418d96843b07b40e585d11e5603c430b8e4d083a0f6c2f585e71cfe00ec1b583730d121a0c2ae9029178e130432d8d3308fe01e402283be83db17447958b00839717447958b0101e20dcc34186890396034430b85d11e5610741ed85e71c9a39fc25e80b70cb6311401d893f097612220e5c0f10c2e1744795841d07b6393473f8c45007624fc53c8bc702620fac02290f91439001e003803e81e303c425a84bb0ba23cac0e58f47178d072e2e88f2b1c0603c425a8607204e0f6c0f6868681e3) (ReplayFast.packedGroup 6 0x2cc57280311a3206241048a5c8063011452e80e915ee02cc572813b14fa00c40318003164a008c0e089f720921a943908ec116520cbc80740b380062c9401189f720921a9439081a0808b000c59280e9004627dc82486a50e422bdc2fa8166804707bc0748af700c601b40488a5d0046000c592809114ba07bc031802f01d22bdc0e68d190d5e1b640228ca512a62a7c8488ae4808b02640f780e90c2a011405941ef80062c94031802f01d22bdc0e6861500f604e40f781f315ca04e40018b2500c600bc0748af7039a18544fb904900423524352818914ba1b64104c09516420bf45918ca5023e029454f41f38272000c5928063005e03a457b81cd0c6e18cc31c807b00de07cc4fb90491a921aa452e8095164215e425d8b1f1652101467e41f38272000c5928063005e03a457b81cd0c2a01ec0f7c09901222c8452e83e71a321ad435b86ed0e9a31bc598837519ca2c8a001c003165502ce5908af716460c4c3f14023827a35b45724003816627dc0488a5d01322c84031802f01d22bdc0e6861500f601b42858023027204f42fa8ae5165243642028467055a0b1400181ef163d008e05989f701222974031802f01d22bdc0e68b0f0de21d340f98023064e0ca45938b2907c22c720f9c0e915ee018c01781cd0a1602cc4fb80911a5229720e6c16102be2c8c6528a9e8047024452e80630c6618e40118a7d015a3fe2059c0e9007a02cc08b41a58f322b92059c063005e01b4059825101f503a60748b2500e201bc0368d7f14ba025c4fb80630c6618e430a81f307c22ca419484bb15ca32ac0a08a7d015a291a074c06d00de01c46bf8a5d07ce025c104402f88d600bc59280e913ee4124352872b0d9a1c844998b2709022a7c5218ae5034312ec0b3cec1165103a60178b2508d6018c03d806d0122025c0748a5d15ee2c9c2408b2b153e142c6ad86b30d6a1b443768a430df22b9409c8d6c81d300bc592809114ba00941f3846b12661cb439c86b1039902064fb861518920c7c52e402f805e101c593840b0c5500be595808101d2018c3198639005e059c246832705f1059e04b8af701222974017846b00c618541428481164e03fc53e8143004639ec59483291f12314a074c08108d6018c4fb80e915ee059c54f828509022c9c66d86ed0342057457282c118a50686285807b225606420b3c0e915ee142c169846b0c2a01ec4ec89db02be059c36b86d10e9a1d7c3758ed3085e129c0c88b0f0b8a13444f1416781d22bdc0af846b00c6185403d8c890f22290c135800115ca377c17d806a81d311ac031861500e201b40378d7f14ba312435286cd01d22a7c5218ae512a60b040d08f3481d3018c14281a51fc5020623580630c6e18cc31c861500e201bc591808114ba03a457b80971c1227dc590820d03ba059c0b58ae5153e12045938c490d4a1cac82780b7165107764fb861500f61dc42f5415184ca29f2074cb23165603a44fb809916420bf410681610102297428581dc81d305840408a5d08d6018c30a807b003a2cac285806b19861a9435586cd0ee21bb410982d9148a3c0c0748ae502722a7c16285148103024404a809313ee2c8457b85a9165501ae2858cd51985018e30a807b00c62cac03589f70102297404a809316422bdc28582b1164a0a2c23c815108f6330c59186ab05fa058484144798816101c2028b31164e2ca423c847f07de393a23dc28b010229741588b25006a2cac03589f701262bdc28580951642018c30a807b02a2330c86f86ad0c02180c3a68b31165e10bc69283dd1c36154a0a8c28b08d60ac4592808114ba024c57b806b13ee018c00f8a7d095e2cc425b8b270dfe2a7c241847b02a112de1588b250102297404a806b01c6401a257c001000a0a2c2358b2b010229740498af70a16025459080630c2a083c1bf87050e8e2a7c639848106f62c9a145c2b1164a2cac03589f7010229740498af70a16025459080630c2a01ec03684af164e101c25b8b31041e180c1bf81bd21be1d0c54f801f16ae1dc46978a7d16460574054828b15ca2fe425c8a46896f12bc5938407010229741588b25006a2cac03589f701262bdc04a8b2100c601c480185a91646356425b84d71b3116a60b08b570b6512de038806d1ab2341c56d84d70a2e154c3498cd709721932257c2b1164a01c4193839105bf0ec459742b1965601ac4fb808114ba024c57b850b012a2c8403186150676070482486ab0d5a1bb43a6837f0cfa2cc4594832f0c6a019c28f82fb05fa2c8c7f18ed517da35442ad83c081030204035820993ee07ce30a8ca8831f1014594408180e2018c037818f15ee3824590806b13ee18541ee83e107ce2ca459290730b3a0204598840b041e180c62482df0d4902061ee806307c22ca41f38b2509762b94839859d096e12bc038806f031e2bdc7048b2100d627dc30a864b0b522c7c10482b1010207ca158c2ad05622c8c18685b6831f01ac4fb801d1656018c30a850b19861a9c35586ad0d621bb43a68a4515ca063c1f08346831f185403d804d085e1014306406b9656018c30a807b0122025c52e8af70a1601ac59283e7031e17d42f1cb29080a3eca0c7c09114ba01ac59283e71656025c57b850b0c2a01ec68c86b50d6e1bb43a6842f00ce2c3a035c06b164e018c038832707660e442f18b2e80d7024452e809715ee)) (q (ReplayFast.packedGroup 6 0x12e09c800b0a062fec3768a430df22b940a48af6808b312403e8d4680631b9c1198190803b081c03c400b9656002c2858af701fa2a7c595800b0a162bdc00e8b2d01ea2c94022839b02d62c9c23881ad076e27dc66d8bfb14862b9425d8b2919ba00c41ee804a835b2a7c595816b008a002c28586c715ed05ae02280f5164a002c595850b15ee06b400e8b2d083e07342358ffc801703d45928045001603f454f816b035b101c090416b803a2cb40058b2b02d611ac2388b27083e3ff20b5c00b003a2cb407a8b25008a0e6c00181cd164e06b40b5816516462b940a48f05096212ec1868b29176a33740eec3e114b9073600e8b2d02ee03d45928039008a000c19383b3083e27dc0448079040e385457280ab0292358478286f5003106b6595804507362ffc0aa86a5035a33a44fb41ad8212002e07a8b25008a01ac00541679d1e2c820aac72b0d9a0dec00480e480172bdc046801d165a01141cd89f701a603a452e8c4901021ab43a685f51652101400540e980063152040c08d18921a9c35586b10dda37ac522844c803b03d45928b2b008a0e6c2828409003a04e40408a9f01fe27dc044815515ee412c07486eb0de211b4354874d164e312421783b114ba0f74320900682ab02042f440e9a0961bb466d812081032cac07a8b25008a03a404089f681d3007409c80f5164a01141cd83b3164e03a4017401d965603d45928045003a2bdc07e8a9f02ce02061cd808102430b7c5934081811205b45ff84131dc5007607a8b25008a00740c2811700d70edc597401d82c602342048b2b0a0a03d459280450736000c07f89f702421eac217860107ba1af452e801d189201ac35282fb010206ea090c1630e8e1d2431d86a90dda312428f8a5d0466077a07acb2b008a0e6c0908b2d0a0a10240d68af701ea2a7c07f89f72092184435681390e9a026c3d740f58812141423780f5011a1d9c3b587490de210bc0aa86f8835b048459681a188122cac28280fd153e11bc0b684f102121d944fb86a92091059e08489f68243048457b810902422bdc07e8a9f13ee412435286cd0e4206845728a4308d602b2090c33b008a048454f818101fe0eec20f84810a010486595850b011a01141cd81ad0136048457284bb0bc50486022816713ee07742358121039907760ee8b2b0a16291452e808d1d2206b404d804502ce27dc1cd81f10e8e10bc2058b3117d207ba0f8c1ad03ba2cac2858a4514ba02347488c7320a22c9c20f8d5903df2c8c17e81df99022c820eec04502ce27dc59586eb18e641440e6cb2703830ed459741ad82be2cac09c8b0f0dd21ac468c8a5d029a0dcc572416781c2061401e811682ab04e404d41219a0224ca074c08d0a12104c37386f88137000c1ee85a707ce2972040c207046e092c590404581b601144978b2a808b011459280030102026c13d80ad93ee412435287211d822ca420d8ffd1e4a140204dc0810cba2cac0228b25000611ac713868d0752026c4fb90490d4a1aac39586cd0eba24cc2558b270a16120457b8a9f02ee290c0d6814915c9020632e8003165a020432880ad04f627da056cb2b165a11ac0228b2500420eb40568af701fa34c2056c5071bda330a040c65d1656011459280ad01022bda056c10901fa27dc54f83ad08de24e2040c045164a141c1ea8b2717da2ca40408a4113ed02060228b2501fe2a7c23783a9127101160228b2b015a2c9c1d1893908e22a7c07e8af70a162502022c46b015a2c9c595812113ee01141ee8cdb17f6055457b800301d202020aac407074e2c743a38c730d52196c1bd4045815a2c9c1d380db00063c741948b29008a413c52e87310b561af40a686ed15ee04e4572815d161d048601c8003008d02b601c80db195e0c9c1b583dd02ce2b940c48013013e02b40548a9f024214840aa8fff0c9e24a4595412182ca0c9c6d88395072633fc24c8b2908d601dc2018a430d9e1b6c39c812107920ab41028e3a831300e48168cae82cf036c01c8caf015640b20a8d0d1022d03a60a480af1e0902ce235846f0722107c5964063a0921ab43a686ab0eba129c33e846b00c5026e001827a812b03fc4fb409381fa2bda048cc490d561ab4376874d012211b42388b2d153e03f457b850b148a12cc58e409199b601145fd875d1652129c285850515ee2cb425d808195ca03f45218a9e80cb319c1fc406397da2ca2027d04907be0c8473b86a6809716ac52e4045874e00c66718c48805f042457b402387ce1ca2005c3e1085d000e031800300162b940118a5d02820542011c06300162b94001809315ee04ec0a8400b80c6000c09c861e8007000c59681f1005e2bdc04b802314ba000c596803100ca013c3138b2700162ca2018c07b00062cb4204802314ba00bc57b809713ee026c590804500c613c42358031153e3294591820d03b9011600e87630d62012a018c0030c162cb2017c003165a058c284807b0316000c59681630a12102427986e68047000c596840900c601ec04a809316422bdc2848023005e2c8c17e820d1006077c373402f82c6329423584f10ed61bc40c5402380062cb40498af70a120254590809113ee185403d8071153e1be437586e70de21aa4209874d20920204593837f164a353c2ad8b308007018c30a802f01d22bdc0e68003164a008c4fb904900421a9435386d90d62) (ReplayFast.packedGroup 6 0x25208cc32f08322fb460084bb1a6103d6001911081d341545fe8c3e81032c9c595800b14fa00240a08ae502062a7c25d8b2d0a0a101c0b68080818b002c53e80b18286002203ec9f700fa018e5958b29001629f44fb801f00060ebc2828409007e1a9435586ad0e561b3439b875d0e9a41542178a9f07ba03940588b2508aa30fc2538b2708d63d0c03190790b3a0f042a3855b018a2cc403c820720e103963b084090a0a2ca420c80e481632cac28289f7075e10240058a7d003e00fc356874d085e0f7435286cd20aa2a7c0018da9018a01e410387bb15ca02c40748baf20b503a64fb8b2b075e002c53e801f007e1a943b0850508120b7c072cb2708da13ba062c00b14fa05cc0bc81a515ed024e671803e801300244fb809319550026004800317aa2cba059c3291d49008e0818af680132c9400483a916550026592800b14fa2cac68c86b30d92020c22a8d090012008a00dc0030035026e25d8b2c812b002c53e8003014205b434c8319040e1b3c78686b11d422bda048c48117d9020605084751d323aa2035cc3f1f3e3422033c46d165500be5978ccb005d01961ee83e106d600d452e4039864e0b7c1c8841f08062fb459489f70112002c53e801f0a06000c5958511075e00fc356874d085e0f741f0819f0d7a2972017c00b14fa2c940138b2b08aa0ea40178a9f0142019457b851102be17fc09d803915c901960058a7d005e2a7c0508b25165601944fb90490d4e31640624065833e07045928b2b0752002c53e845517da2ca41ef8065124100be0178103007b2c9459583a9001629f422a850313ee412403186ad07821d3433e8b2920f2156c2c38b3106fe32cc1228b20805f2c9459583a9001629f422a80270a2200bc2718153007312ec7348b28805f144457b8b2516560ea40058a7d08aa046401781c10fe100be0058a7d0006050c09d8a5d15ca00a402c84bb00c9002e001802f00722c940058a9f013603fc033400b807a2b940b2806b15ee00e4592802f0016140c001809b011a315452e8025027a34aa035c039164a00bc001809b0212019e4fb80b300cd00f601c8b25007a2cb40d0803d0a22002a01ec03d164e00e45928003083e05f425d80791652081c0358af702be10140468fb480d700e4592800b0a06042413c89f680430084661403d805e000c01e806798aa297201ecb2b00722c941cf802f0016140c203809b010600f421789f70e8e03fc6399051153d00e600584d70071012e1d18b2a8073012c5938b2b005e000c20383a300721d1c3a186a901022ca40338a5d189227dc07f8109153e2bdc238815f02a9019e1f785a68073012c593806b00ce2cac1d184070072002c281809113ee022421783dd1e3a0dc42a083be8123012c5938b2b0746101c005850301fe042454f8e2f15ee145c23881bd02be0234643868f040e05543738e91046e059a033cb2b0746101c017800306522ca4040874700ce27dc868810906962bdc35e81dd1639019e00585030112019c0ee842e81032cac1d1802f18e61aa482785ef13ee31240748a5c80d7113c5938b2b074600bc00585030006020403589f701221d1c354875b165e31242568a5d0cba169c2a083570892166a048cb2b0746019c0488a5c80d72c9c59583a30bde01ac49c4081801613dc79e85108097012c04089f68097025452e804b064e00e4017800b01660f741f08b290832253c59783b11a9e0624686839105660c5a059cb2b075e32a204ac02f01d1020601c80030766011a025c3271656000c04f80a901562a7c57281650096297416f80b301ca1b5c3a6806721a227da033c02f0006169c595800b0a0602241d7804480970c9c16f80a9153e02ac5728165013e2cac0058503016603943688bfb0dd61aac5228af7021227dc1d78c48807b00bc00585030136412465f87ae805f00f4592802f14ba053c57b814d15ca05740058503027202340c586eb0d5241244fb86e90db642442d2403d805e29740a78af7029a2b940ae81390016140c046818b0de21d3401e8b27080e318c0258217008a10d411a86411641012e01e8b27080e00bc52e814f15ee002c2818139011a2cac1d18066807b000c01e911113ed00f60178a5d029e2bdc0a68ae502ba002c2818139011a062c378874d09c6000c01e804d176a3f5c6d580450c82401c1d88572808b0f741f7818f085d00be00581390a0600bc4fb804515ee013403e8c4901021aac59686ed130501160178045164a04e40058149032e068c572804b0bd1024e02689f6809702940b289f700fa2cbc04986cd00960394203840508d62c9c59483b117d9024e4fb86a5189201361d78b2a8097059436686d90ee233ec08e820705ba09ac15682ef164500be017800b008a2c940258003165604e428181850a22013459383a3080e019e2d2815f0df211c40aa86e6809b0ecc6ae8150809701fc0cf8af6808b011403e807f005e27da022cb2b00962a7c022809515ca002c28183ad18921aac3768a45012501160258a9f02720134593839f07ce00940228094809b052457b80250272002c281800307ce013435786b50e421bb40c5806702c605845968b23083e12ec51f8d37165238ec89c404b804a04e40058503009611bc59680f502922bdc37c86e90d6201341f1834681eb2b940528165004a04e41f38472809704e402586b51a31)))) (q (q (ReplayFast.packedGroup 6 0x2c014801b0072000a014ce231995006e04080038036000c593802315ee0024594800b14fa040c4fb8217003e0224049401b964e2cac001802315ee00a408189f7074e0024594800b14fa007c044803f0d4a1c8400d8b25006a297452583dd18b500d6593800916520f8462d402f80462bdc0048b29001629f400f808904f200fc59286ad0e9a10bc1ee83e114962972014c02908d6002c01a800d005e1cba01ac46b00462bdc0018173005e03ec0098015183100be0058c428053008c57b810300072c9c54f8029005e2a7c0048b29164e000c025904e8007002c53e80a100122ca4191840d00061cb4398873917f60f1c8598ea9148642b41358b2d15ca2c8c69b8c8b1c75006e004801b165100be54f83dd00122ca40118af707c20f7c52e8b25006a292c524813915ca05940058a7d014232d40b2800b14fa2c9c18c802988e22caa011c0c514ba00f4592800300460f7463e40238046142404680091652103c0b1802918c604e400180c514ba00f475b8b248053031452e803d164a00d401780230a1202340048b29081e058c0228a9f00b200a402f8b31041e2c840318eff0c0204e42198fcb031500a6593804b00122ca4191802880bf0c9c67f8f790caa159423e902880b3031452e803d164a00d40118509011a058c00186eb031604e402b4045840e008c284808d02c6000c0228b2100be18040318b3100b21b443758cb7032101660058a7d014200f4592802f00b2008a031c207018a297401e8b25006a000c10d8b23049a0fd41f9830b0491017e0058a7d0046142404680091652103c21987470da241545954045801629f4050803d164a00bc0118509011a0024594840f02c6115c598804508661d1c3688059a0123aa42358add164d01160058a7d014200f459280230a1202340b18237165e064407186eb164e1b44754403d805e031452e80230a120024594827909bd00be0118509011a0024594840f001629f41cd802f164a009c19083df085e1d1c3939045165500be090839b018a29740118509011a058c0048b2900060c8c0178b25165611b443a873118e61bb43a3803d161d00be0048b290646008c284808d081e0f7c2178747005300a463988748053019c011c009165210140148b3100462c8c59681850016000c046802f04263bcc0c08112805f2cb40148b310846008c59181611656002c53e80030ee21b9c017813b15ca05f403c822316420bf42858190805f05843b886e7161d00a601480c514b900a65968185005e00a459280231646086c5958161000602342858a7b18c61d3401ec139008a1af2014c00916522cac0118b2302c2086c01089f7001629f4014803d14ba01fc1f190b10d7500f61cd8e5280532cac0118b23011a00245948161043600844fb8321001629f422a802718ee1c9c1a283dd07c6324c52e4021875a021462b802080472cac59680091652002c53e8003018a02342858a5d1a6e2cc401189f7003e09e41d78cc321be2c9435686030e9a2c8402286408047031452e8b2b0a160234596818500122ca40058a7d005e00a45938023164a0f7c03e803c80472cbc1db8022807b0f7c7f64023818a008a014c0031a6e2cc40c180091652107c01480791bc6081c1108b1f16420dfc301874b0f421da459285df064e0ecc696402f9656002c1cd83a907462c945938d5d022500a6004800317d2060c6f18e3a8047394c52e401d93ee006e82486a50e423b02004c00b0012297402f80290036007459283ef076602ca00ec02f0272017c00e8ae5007a2cb40b4800b14fa028c5958d090d8a1b3482a8a9f0bfe008a017c01b0012297402f8029007a2cb400e8ae51656002c53e800300b20fbc2348b250752141422a8063094e12b4235846f0cba00bc54f81fd020604ec57b4063801629f405187590eae31643668d0920aa04ec041401b8012297402f8029007a2cb4595800b14fa000c593846d003601641ee83ef164a24cc8578fec803700f45968b2b164e002c53e801d15ca028c0048a5d027201ac00d8b2480bf00f459683c300c500f60058a7d00122974595805f07ba0fbc592808f13ee412435387251fda2c9c08a8481007a02b2047c05f001229741f78b2507ba2cac0058a7d01022c9c7f687230e4e1cac3a39051163a020e0118a9e8103000c14a8b2e80bf002452e803301022c940058a7d003a2b94051800914ba2cac00180590272342436286d901062bdc08f805f02ca030c54f810313ed020e0058a7d1656007457280a302ba17fa040c0090036297200ec01d013501f63938747163900760048a5d1656002c53e850500fa02040a58af702c602340c586eb0da2415454f8179011a14140b1818b0dce0f0c00180e5003a06ea040c07d001229741e1806300522cac28284eb001629f46b883ef07e22c942348455100a14446cd8a3902061f9c4058a9f047603a45908b2f1df62c9a03ec00914ba0f0c031802916561414204800b14fa000c09c8d7107ba0fbc592802708aa0ea403e842f0e8e31cc36887270eb630fc82a8345069212b45938a9f063a014420c8515090a2ccc176407d8012297409c808f03bd018e4fb808900c500260058a7d001202c457b4009801629f403e8ae50282002203ec3c3010201f404d4081810203d459284191656002c53e800907ce05045728103153e026c041840908de) (q (ReplayFast.packedGroup 6 0x1afc01880971616394c542810b022629ac5428d7b0d6a1bb45c5850b161e058c5c78d5d01222de41d4848880632e0435f8407012e2c2c04c8b5100f6394c5c5850b074604cc07f8abd08e206f40af8155006104ce585850b16a229ac542810b1af61ad435b86ed0e9a063411d8c86825b26940e888cc81eb01cc175878f051901562e8812d1f52112c02b8523207e015407a412188962f1a08fc68b2199037612980dc823b17543df88e0820f041c06a8050820f041c27080d90cc21e7443980ad1101041e083811d023e234431188c4823f171c32486610f3a1c6c440411d985e0142083c4e110e50406129873e81eb3e2416540e9913a1f5402885c709aa0aac36a86230ee60b9a073c2e9159900b601d802d0775025668f841f1aa216245f5407f97da0fe201cc2a70071018e3c58fe1082d00e634686710072164405740398f8208a41508ee9012a018c01c88d080c71a3433880af0b1e08a41508ee9012a03a43468229054201fc04a80e71c4e37f43bd80630ea6232c6e38527118903a601c88d280ff03a404a80e70d1a19c403f80af0a4e041c2c7851b020233044c985e50a6d01fe08380f501d20254073868d0cda18bc3198631045214cc28d85270f8242dc16383e505ca01a42dd85370ef61d4c08e897f087601fc4ae411d9b8e264a07ac0f5020f1a3433880af0b1e270207ac527012a146c346866d01d2039c32182a101ea04063e089b281eb18fc46c88ff132619d4127862c81d3025434682291c4e0a8403188c8812b1a34336863304d2025411480db1315025634682291c4e267c34682290ce2039c05785910b1e19b4318862f01d210ec4e389bb1356170c07a877b0ea60254537896681eb14e47468343138a32f44b340e99b8e1d443bc89c71376170c29c8e8d068627141f2896681cf1a343368633191d0396323888881c71d7c36540c59f4a252a061cad51716040454440bb9f32269a059cc05057a0b32058c63f19c1012e0258d930d220bc407840ad8b8e1c6a051c2810a49026e10f8fa8812b134422d40938a5a2b42047c6930355023600b836c810b125c38a40839dee04fa040c1c7020d01fe268838880fb3bdc270406b853a1462033c57f068101961a78e3680870f4c2e7849109b6010c0e382030aba154c2b484c480c73ba401c405f85521eda02cc58f219d015e2c58d78809f2bb419b8b0a809b35cc507404b8b96055c813403d807a2a9c34780bb09b6012c02681f507a61a441298fc700ae01bc27e404d807a136c0198fc68097012c0078011119d012e129803d154e07d41e9805f154e1a4426d868f017600f40fa83d3008a0f3c00c804d1f8e3274633804b079a094c34485dd0bc2185c6c78bc720f20eec2cb403d954e1a3c05d86910d120cec01e843f06c60d441b283570486011402785dd00920e2c7cb8ced00b2270c1c585bd19d501662f68bf31379013e553803d06ca0d4421f836306ae090c02280191f121a4434485970aae013c26c83cd0bc2185c869805900c61e2c141406383723dd202ccecd0999013e01e8aa709b61a3c1b280bb0d22174c0258a3715f901360fb8f6a808b004c604403d80762a9c022868f09960cec05d84db0d221a2401e8f4700b20b0c00b804f037215046a280490099013e01e8059008a2a9c34780bb0d221a2426d8f470586005c19d81b50a82013a02fc4bd181900f60228aa70d1e1a442e9805f154e1a3c26d86910096326c2e980bb07ee01c4381813515c6111403786090d12005c1a9832706960cb42cb803d04b23d8a02fc4db0096326c05d83f700e21c0c09a8ae3088a3e2400c8fd100be06d449f405f8176136c1fb80711a9e11146208fe280970f341e784bb00ca017a022c03b04a6011400b8571039101162e98aa70d221a3c0258063088a019457781350032019c0fd804480cf136c553868f0ba61a440258063088a0194577813512ea395c05d85e107ee174c7a98ea280cb111427f83d3079e12ec7c48e1f0cb236e2031c0bb15c600ec02b8ea3079a0f3c25d805f9ab23e2a025c4db1e8e012c01d81b30585012e02c84db1e8e2a9c348804b088a395c25f805f20b6094c00789750bc2185c16484cc80bf01640da81fe80b3136c2e983d3008a237c64d81fb15b20faa025c04b154e1a3c19d80bb0d221a2401d8af11d9a013e49f82d30996013415186650f3a1dd40278c790f9621340738e50809f3a34454404d87161612025c4db1e8e3632022c5d307a61cec27a85b50ace04cc54d83ea807b19543288596807307440014035a22e1332017ca1b03ca2d4a014cf7d111d008e01182870a49008e011852103660c941bc40238a4a3ba200ed02b1cbd006e152800b802a004c83240098cc609a2001c01d0006002416f8b2480132cac00e839b001629f400d89f7003e00245948455009d00760048b2900462c9400d801c8047002c53e801b13ee007c001802315ee0c9c014846b07223de403b8403083e2cc45968b2b075e141401790df0c02180c0ce8621164100a601e8035005200245948003165e038c5988411064e006c4fb8b2b075e00e45968505124600bc61780648073006c01a8003001600e201ec035003627dc04480091652000c59780e3166210440058a7d003e0f7459583af007e1ab43a6842f0a0a2cb401cc481022900d600d89f7009a24e2014c003165e) (ReplayFast.packedGroup 6 0x15602a809e809717346c9902700960f5c07881f900fe184a064c4a10a1902fe24a8860816b083c10c81e680cf09dc1dd886080a700240004043853e039c138401d866a091a000c01d008600042a08bb88003218400e80b5008600042918b99180e071c0e283551a821862021c01d016a010c0e385cd0a4602fc31c863304a6403c1ec830e8087019c00e8053016a071c1018c8d0086148c1fe40a3847621ba029c01d016a071c0e2826301a202bc43080bf00ce003c42b86610f461e6c3d386fd0eaa1c7c0298851060207ac0f38881105a1f540e8826f1146028c44486a1074211da029c65d038e071413180d10cc21e7438782670b9a13a408e8159033e014c0a980c9115503467c780a301b1032608d8523086e20b415b81d11086228c06481251161019e00e80b50cba034403380010462085205fc01d10c202fc312819310e6109c44a40bf817e0074057886101aa015c4288881067a21ca06ac861085222aa05fc01d038e02d42e68523015e301c0008e411aaa18940078d930c86175c51388aa803b197444e8051020e035400e859b09c21e2406f8369027a067c0698d77162a14e4320877916b21e8c17f8661017e1924630413d867e218206ac89d00a20354430889d015e243c251813d09c22884485413d8c9222d206fc89d00a2037c44e810700a2138c616819f02a612e4288413b89f604c4231407f8a46173481f8ae90d06301c34881930ada01fc09a8f891c8e36e44ca850081c3173451980e082672a6485d411987962182087c58f0b9a1512086c58d0ba21eb479383590a462c0c0b8410b8812331a075c051113903967de800881c341ec85540db937e17644e040cd936e08fc4dc40c58af61e12061c22d1dc102e612981e3186502d60578009009100a61068f188003002405783410001005e01484a1126d0006000819300be174400b8683016a3ba459a88a303a220b205ac1c7038a24bc60780cd1561005e0c980010ba241b405c80171236245c48188b503a2129459a401780be034405a852321ae00042e8906d0326228c41687d5112a07440c3801715f102e602f88ac816b017c00080491159017e2c5805e813f0bc4078901881273b9c2bb84230f0d01fe7a382c280c304d4417403b80260432011c1b10c35007600480cf0b9600247eb8050802f306c30e40138026039433040138ee6199432e827321e100462908583002623f403080171702024c00880230779005e00b80138026004600885830a42195c2ba8ed713d6076401d83850a42160c2ba85cd207e2ba400e403b8b060e1429085751e4e3d0c03f83b3007501fe2c18b871e4e14842a28b79182a1a041ef8a5b057225a201dc5210b0615d41e08361003a38fc05a8b5a8047160c2a18023170e10742a640238b060e6c2a390810e622fec12d8583133638fc135809f016a02e455e8c6b15d9005e2c185210126195c2e68c0704b638fc7ff82688023008c00840138a42195c1c2856f023100462c1826d1715003e455823b10ad002600788608003000414d800f015e09140628b508003003c000836708620a6c3b98b8b1252064c4e4828280030a6c5c5800104a209a406580370ee6195c218801100123b14494819319e22bc47bd40118cae003c12880af002233c44a682611ede2f1a008d00720760a3a007c29b001d002612882c906ce06cc0048f6f0eed003e008800f079600440078251015e1afc03080170026310c07f8f550386165c0c98598802f0944329859f0526344c07f8d1080271afc03082c915c60944008800f04d203fc06d902f021d0046009829b00220384007825100761bbc72280bd01b6349c32986570b2e005a009c0110536094467a801105360384007825100262c045fc865304d202f41188017970228641d380c28027094432b8b18802300443298657053608c4000829b001e10b2008c29b04a20a4c5fc81b3119d003e12880af00220c9c76d800f002e004c03f829b152a0a4c115866312ad01fe0098011064e3b6c12880ef00761a8a009c0110026003c1938edb04a202bc14d80f701d63f843c08ba6802f003c1938edb04a202bc35f80611a260a5a009c327002e003c1938edb015e1e0454a400f864e233c1938013001e0a6c6148bc706dd005e1c9839103ae0b22008c07f06660cc41978011002a005c12880af0536355c22185db0ca637441cb80710d7e144c08585970a7e1df42d8407f853601fa051c5310a42072203fc07f0d7e01c40d4839080ff0944057851300fe01ac0518bf50aaa158c8028a1f02fe11f468f854905ea30a468880fd0a220842051c06b0146165a03fc51300fe1654051c0a3072901fe09985131d7a3b6c12880af0b022fd42aa8563179240147aa817f08fa18a45f684e51462370c15d80711f0e0bd426584ed1a22072c01b8ecd18aa16e470389ed00fe114453a8f3e8267144c76d85990b3614842b1811997922f1a085c6530abe1662004c6370a56002204cc4dd1839024622383831e41013e48c8977121d00c62008d58804b0bc47f1803480371a0c338400d801a006a002c3110489000672986bf00e201ec04c809716a200c404880ff16162af40af8b8b0a1629ac000804f02322e1c20283e1000a1ba43a286bb1d2208dc5ef40058e721ac41e2800519a100060af8d290df2000401286eb16f21b443cb80ea8123))) (q (q (ReplayFast.packedGroup 6 0x39e41f389d680770b8414c905f0d2609d417485348067001400080070022008c2e6852303aa071401982e120be09d40378077208e010a019c0110046003400080070a460c940e281c70b9a004c3cf825100a618f4122802910a2003c7b48793162e19d44ef89e104fa16b42a08843011a04ca014c011001a1892011c0290022001432e85930046001c009879d0c7a00cc01d8245039631e44f08784807700440068198806700a400880050cba164c00680230fd600ec61e8267155100a6011800d000e004c3cf80010c7a0b840e780290b761a1466c879312b61ff453f84f905d60ba404740298046001c00082e1039e004400680130f3e18f40cc8cd90f262b144ad401581fe40e2008c029001a00cc0088007002a014a019c0010b96001c02982e11b1613240198015838a00544674033801a001c009879d004618f466c81cf0189005600a808115e100a64e48000801b00cc22480330c02014c38583dd000e004c1cd8001004604344c2881f112a00a448c9075001a0f4c766873280670014000802309b615f444e4019914208ec4274007905a00640758005000e064c00788a303a2329c7a8400781d60064428800500023ba40e281c70a463e3c029839b0b3a008c019804503a23d4400187a304ce1bf40f381e9001e021c3008da3021a163471e89dd14be001c64a86a707d21722022c0051145006607581c5038e000429185cd00a6003400c80811c7e0ad201dcda90ff9004601180e912c9001603e81c7000217340298065038a006480785830aa22d74070855d007615ac02280a71a4617cc2f88f27025601742948b1706ba004400280490546003400c906505e2099c6cb810514aa1fb45ce40498b9a019400c84d7158a04ec122809d00f1001602980ab026212d413480790d0e001404e865d001a1a52022c1230b5e04d4500809300c100ee0298f270002071c2e68065038a0064095900f16ba03842a88e370676160c1ae8011204e15dc1d9800d0aba071c80781c5048a401c1338051182e287448988f10d421fb2008c0010b9a14a42bf8f710336179c5e9903f036a0ca400c80531e4e2d7402540018a4e004403e80010106014c793801790e610ac44a40118002004404184cb00fa014c0e2837904da19943ce874f1156220465888888003228c0008011009201f40228d39009d000600080110106012403e80170ba21a4445484cb108621cc2e0803b0f3a18f435c8e710fa90116455860f115100060088001002f22a4455860f11450006008807d008a0002008cef70092014c03e829900220b8c195905f017a07140e38083010a004c3ce874f099618f41678785114a005c49b845908721f7426d827f01f202ac05480f504790216024807d00a6003404040498092004c3ce808300fa18f40e381c5010a16ec34285d10a8614fc12280a3001e2d444f082670f0a10542654085809201f404284c909b602b47c180a3013d02b626d84c90092004c3ce863d114a028c3c286731151028e4ac8fa910a1021603e8083010a014c0e2804916c6020204fc05300261e7431e8785065601160228080810b197467b4083810601f40c98b5d0f82003c45488ab0c8a228a041c7c1009101f6011889c80af04a41a640559f5204ac0904051978e1a7c09a80ed1b71013e0868000807b0124291800100ae1eb402a403389921184265402985a21e9c38f87a50ede12840c38ddb06060c14204816f0051008e011803d006622a42e5831500261e743ba853300a6417c83a82991b160a2405e84c90bce228c2738dc9111215ec042870b110100f60198315002624443ce402380660c54009879d0eea3a3401e85c300660c54009879d0eea09ac299865d20ea0a6483b81c91d9a37f429c8003035e06e40118b3d0b26149c02786fb0e6a01442eb8f3916761f041514051967a2cfc157855b1671013e009879d0eea37f43d182f30dfa09ac0e98235016a181201ec033062a417c05e82991dee1f44293887f09a6139c04288868067014401e80330cba18f4029851d013e013c281810700261e743d287a70a5e1dbc38f885710e61c2c26580b10f0a028c2dd88e1091d013e027889500fa020a04fc03d1085014601e8843013e1f5404f804f0a0614cc074805300a2004c3d3871f0f4a1dbc300803310ae028e267839b030e21cc18283030e1608cc11c82d71102042c064409f9dee033c10e81068107013c0cf81470105013e44a805100a6013c38590fd0146004a027c7d500a2013c2698880809f00f428e80130f3a00cc299863d0f0a16fc440857b1152369c4448955182500f604f804f00a200f4019853305361dcc6218af10cc608941c088010555027e027805100261e743ba803d0ee63a3443e403d807a013e77b80dd019d00f6299805100260a6c3ce8c4315e202b406b86631d9a24fc169803d21fa00cc227805100261e7404f877514e614e426484cb0ab2013a04fc7751d1a14cc3fd87ff14e500f602880130f3a1dd4746853306fa00cc112803d112e0d7a019c533013e00cc009879d0eea3bdc36e82e715e202b474688cf14ea08943e7403380a2041c29984e101a6067c0418d771926044401981c90dee144204fc09f0cf61984051cbb90f3a0cec7d0409f8c8e21446178888809f113c2998199009e028c04f869d08a61c3204fc0a3060101fe1a7812b178d) (ReplayFast.packedGroup 6 0xedc317845d0046097c7a580190cf21f6a011c0050045009e4cf80050d021a0c16d802d0c6212fc83c8026805b267c0028faf004f1174011c0bb071e124c54b89c6801f001c006803905e2344406b8651088a0164685400d815e003c1784001800e0044002802b00022994582800d1b0a344400781b51f76307c5b58d3f004d0036008800d003f008c5b5400d800e004401580050002299458280731f762dac013846b1c4e111400f8683141e045c21e84c109022d9c0ca800d0eba336a013c073002200140228b6d0a0e2674237846d15662d9c6e9907d20f2131a00fc00700222dac29380050ca241a422283b5076e12340ca8b6501fe25fc22a8a828003001c0378011000a034c6e184dd0c7218cc31b825700022db4022906916d6008c00f8295076e3fe4514833902062b3a00fc005008a00445b5802308d6034c5418a0f022a007c2408b67000e101c044802d007e3fac352831d0e56010a011c0110016008c5074001800e370c31b86330c72137400884eb097e130405b8b6500023eec0058033141d000600880d31506009c27581390002374c83c8ab30142030462c8b670d9e3aa2000c0071b8618cc31c801101a62a0c09c846b16d6121c22a80c71b62038c0004029800e00ac29380111f76003c00582f1141e00cc01e8b6500522dba015c039000d004600380390021009615080068023001c00880091f76001c008825105a6194c1488005051e38846c280f71dee03cc0778137176e1a0c0d9878f1f3a01143318e5b09850076003854f0011004687c80071a2200dc1698d85036a3b84055800f002238fc2c78d891f1a19c2008c2d300490016003800505a60074602858f002200966c280531a21004600880050f8243e200ec007000a00443e0800f1df223c40058527059a244c32780bf06ee285c5be8fe100662dda002c0070f82004477c82cd0c9e0014007800b05e20072002c007059a18cc00284d7162204246184005800e30142c78005000e0b343278ef920f2149c008868b09ae2bc422f872f006e1a1c03383ed06e100160038005180a163c16686331b8618c40088ef909ae13146e98115060e09747668d84800b001c3e08c050b1e3d6400882cd0c9e3ba43198dc30c5e149c77c868b004a0bc42008d07186602f401b84d70d0e2c442dd8ecd030a04241ff811b0a1e12ec2dc8003005e08041c780051046134c01585390ef61b940a282d1123900ae003868b0676019c57880948053332c5b3401d941e005e5b5803b00522d9c7f08b6480230fec003400b8092394c00580990d7d002e35f80070022149c7298009015e003c178806f00da01c404b80410016194477c8e270d021a0c21e801700560b5400e80ff20c639d42458d5717963af424e8289024e0f6c0df401d800e3be4328800903da09a472f8487201e0e3401a4017800e003c036843d0e823be432880971ca602bc038806f00121c0c2228e5f003a39d407f82690c6e403c21285fb1e7600d402389130fda005c52a4047801202bc00782f1032900d600480af001e0bc416a8a530fae000a00ec32f201e1ec2005c007012e002c57184d71621002e04b806d0a4e394c00480af001e0bc4288800b01fe36ec01582d5003a2fb40df402b801202bc00782f1102e244c3f6801714da1424584401d801202bc00782f105aa126c52c88108017025c020806d0012044c00580fa8023001c60290690022007431c86330cd61a0c35f806d15c635b4260401d9862001a008c00720d23014007802b0196011c864866f00da2b8c3418631026e1302007c007001e007401a82a91a22149c0658d8d0b46004201ac007001e433c003801d001e0aa46888037006a149c02586bf15c6432433780110d0618c46d684be8097001c154801d001e076a01ac007001e301200ec0070552001c0079069000e094c6888037001e02bc0048101003a193c1cb80710d7e00d4803401d9aae16843608f7900ea04bc5d5400f800e094c004800f05520142007c00704a602bc00482a9186230e4065805500be0afc5e385410a7e14ec1e88057009613f400e805b0d0e199c72d87a900e21afc007405b800e1a0c33683d90739015e08f800680ab015426b80070a4e0aa4059844906d21a2c77c825318622c44833810915e2025408c4055800e094c61882a9001202bc61c804b193e014e06b8ecc80a3013c3288741017216542228d1c809f344407f80fd1ba6030a025c06f14ca1afc08b40498552001a007c00f0a82019a022c073186d00fe1cd803e80030e6c000400d87360032021c39b06f500f61d2886080770e9c430403387562182014c3ad10c1008e1d78860802f127c43040138a46043a008c3b903862182007c06310c1000600084a8801b00042554007800222b2002c0db0199000603e800f000e0004002831b034e001c0008005063622ac0038001000a158400b40058026001c00884e3000a0004006803d0a461734007865d00a6071c0e2807f04ea01bc02d802306b61102011c26702b1004e000800d000e00f400781a6802319740068007007a1a5400085cd1ce1003e007800701360152007c00f00ae001a007c00d000e0374000400d9dee001e0008023038e00340e280530066095440080290022001400385cd0a460c940ea803b048a3fcc02e80130f3a1d3c428800f10e622241308881192a)) (q (ReplayFast.packedGroup 5 0x24008854f000e01ac5ba802504823bdc48f882519821a6a000c007001a3d640038003001a002c000852700563eec2fb8fe308020bdc1788c35049617f40bd8d1104a6436c0db80cb0cc602444cf8023001e001c85b8e3f0025003e00280bb071e124c00c8b4c8007001c0068f590052002c001899f0002004400b802b0a4e2dac0078493168a243c11d8988802f001c014800b007200144d48011122a08ec1228b448007000401481e10006003400580051356001c3349069184a0044007804d076a06540818109145230c2007c0110c420652006c011001a007a005c0110a8e003c005800d141e005c007800d001602bc000854703c2000c008801b048a013200dc741000d003e00380010a8e07840018011001e11ac61290690cd2006c61a80211b662dc48058219070e0ed46a7848100f2283c5b28ab300f641242058e150d4a2bac39084bb1d822da2010c547002201d40ad817d030205dc33b85fd15d62acc5828b4516e20294045820b08161a6200dc007001e309432880010122006c2fb82f705e2345c5f2817b036e00dc78f401b800e151c007801b20d201647138c25185600040f08003002200145b5900b16da0e1c1da8d4f16ca14144bf812d068601340e88c9d024e22fa00dc0070cd2194400085fd070e1114243400f800e151c0008011001e00e47ac801b0bfa100421184210a79006e0038039001e00042a381e100060044002801b20f2009c018841f0a023ff45b88b6b16d2340c0ad8b05043210445b2802116de0ed45074027800e151c007801b20f2009c6e984c7098618c41844027801e006c2a38011004e2dac559846f16d9009e003800120f200e420082f7073205ec2324023957e2e442378b8c8037001c01c80010a8e07840018011000a402c2fb8031004d003e2a3800f000e0004008800500723d642fe899d0802108c016400f801e001c000854703c2000c0088005007200c44ce900b083e3ff40ca400f800a003c4ce801b0a12142c5c4401b800e3d6401c80010a8e0784001801100360ed4011802d96da14145b54023800e00e40008fe305ee092c0ba8afb03ca27ca00dc00100222dbc585817505ed003e000854703c2000c008800516fe26748058007000600e4530850705ee05d4583854b16190006003800500e601dc0008c4f045e000c00680391f760bc461c8a65001e01140278f170046006c5308b7f004e14144ce401b800e0e641989079076a006c25f4027800629845bf846f1759008e0038001001a00e400282f118722994039822704a636e40078f17009e011468880d7026a149c7dd8f59045e088403b806f133e009c338866d076a) (ReplayFast.packedGroup 2 0x70552000400288948003000c003800101ca228a001c0070002009403582510ca6151c0048bb70d02000c7ce8037019633e40ea8293051e05fc144822f19ae42dc0344009803a0002001c007000200240018f9d006e153c218806b0a4e00941288653048a33c4149873d0029000e00380010a4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26245 : (runProg 6 (evenMask 217) (s26245,get4 s26245 0) p26245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h40 h52 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h108 h109 h127
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4249 u22 22) u63 63) u86 86) u127 127)
  have u67 := (R (R (R (R Z4250 u22 22) u63 63) u86 86) u127 127)
  have u5 := (R (R (R (R Z4251 u22 22) u63 63) u86 86) u127 127)
  have u20 := (R (R (R (R (R Z5072 u22 22) u63 63) u84 84) u86 86) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5011 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u69 69) u86 86),Z6817,(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,(R Z1976 u104 104),Z2878⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5276 u22 22) u63 63) u86 86) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,(R Z7126 u52 52),Z1376,Z1376⟩,Z2233,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z575 76),(R (R Z5586 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7440 u108 108),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2452 u127 127),Z3521⟩,⟨⟨(R u71 Z749 71),Z5776,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1792,(R (R Z7752 u28 28) u52 52),Z1792,Z1792⟩,Z2694,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z6857,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2022 71),(R u57 Z2939 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5304 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z7229,Z1427,Z1427⟩,Z2254,Z3337⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z5653,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨(R u1 Z1666 1),(R Z7578 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3620⟩,⟨⟨Z798,(R (R Z5813 u63 63) u127 127),Z798,Z798⟩,⟨Z1822,(R Z7801 u52 52),Z1822,Z1822⟩,Z2729,Z3861⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5233 u22 22) u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1228,Z6893,Z1228,Z1228⟩,(R u121 Z2117 121),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5463 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1485,Z7257,Z1485,Z1485⟩,(R (R u109 Z2344 109) u125 125),Z3388⟩,⟨⟨Z657,(R (R Z5692 u63 63) u127 127),Z657,Z657⟩,⟨Z1726,Z7659,Z1726,Z1726⟩,(R u82 Z2602 82),Z3675⟩,⟨⟨(R u65 Z854 65),(R (R Z5861 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1870 u104 104) u108 108),(R u62 Z2780 62),(R (R Z4925 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R (R Z5257 u22 22) u63 63) u86 86) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z6982 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2183 u108 108) u122 122),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z493,(R (R Z5531 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1578 u63 63),(R Z7303 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u126 Z2388 126),Z3449⟩,⟨⟨(R u7 Z713 7),(R (R Z5737 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R (R Z7728 u52 52) u108 108),Z1754,Z1754⟩,Z2648,Z3750⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6527 u52 52),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u40 Z1928 40),(R Z2849 u63 63),(R (R Z4978 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5017,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),Z6831,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u40 (R u7 Z1986 7) 40),Z2909⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R (R Z5284 u22 22) u63 63) u86 86) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1384,(R (R Z7168 u52 52) u108 108),Z1384,Z1384⟩,(R Z2237 u108 108),(R u126 Z3301 126)⟩,⟨⟨(R u76 Z583 76),Z5602,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1640,(R (R Z7449 u28 28) u108 108),Z1640,Z1640⟩,(R u40 Z2463 40),Z3572⟩,⟨⟨(R Z779 u12 12),Z5780,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1799,(R (R Z7763 u28 28) u108 108),Z1799,Z1799⟩,Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5211 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R Z6867 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u40 Z2042 40),(R u57 Z2945 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5309 u22 22) u63 63) u86 86) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z7240,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R Z2266 u12 12),Z3353⟩,⟨⟨Z631,Z5663,Z631,Z631⟩,⟨(R u65 Z1692 65),(R Z7591 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2544 121),Z3641⟩,⟨⟨(R u76 Z803 76),Z5844,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u40 Z1829 40),(R (R Z7828 u52 52) u108 108),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2748,Z3866⟩⟩,⟨⟨⟨Z247,(R (R Z5237 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1232 u86 86),Z6898,(R Z1232 u86 86),(R Z1232 u86 86)⟩,(R u121 Z2125 121),(R u57 Z3022 57)⟩,⟨⟨(R u76 Z467 76),Z5478,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7262,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2348,Z3415⟩,⟨⟨Z679,(R (R Z5704 u63 63) u127 127),Z679,Z679⟩,⟨Z1738,(R Z7690 u28 28),Z1738,Z1738⟩,Z2629,Z3692⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u86 86),(R (R Z5868 u63 63) u127 127),(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,(R (R Z1895 u5 5) u45 45),(R Z2795 u22 22),(R (R Z4930 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5262 u22 22) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z6997 u28 28) u108 108),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R (R Z2188 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5544,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1584,(R Z7349 u108 108),Z1584,Z1584⟩,(R u126 Z2394 126),Z3470⟩,⟨⟨(R u7 Z720 7),Z5748,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z7735 u28 28),Z1759,Z1759⟩,Z2655,Z3756⟩,⟨⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R Z6721 u28 28),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,(R u40 Z1940 40),Z2854,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z6840 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1993 7),Z2922⟩,⟨⟨(R u71 Z361 71),(R (R Z5295 u22 22) u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z7185,Z1390,Z1390⟩,Z2241,(R u126 Z3305 126)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5618,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1650,Z7458,Z1650,Z1650⟩,(R (R Z2502 u104 104) u108 108),Z3593⟩,⟨⟨(R Z783 u12 12),Z5786,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1813 u67 67),(R Z7767 u28 28),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2709,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5223 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z6884,Z1182,Z1182⟩,(R u40 Z2053 40),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),Z5431,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z7246 u52 52),Z1461,Z1461⟩,(R u109 Z2325 109),Z3373⟩,⟨⟨(R u109 Z638 109),(R (R Z5671 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1700 65),(R Z7596 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2551 121),Z3647⟩,⟨⟨(R u1 Z823 1),Z5850,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,(R (R Z7851 u52 52) u108 108),Z1847,Z1847⟩,(R Z2766 u125 125),Z3875⟩⟩,⟨⟨⟨Z286,(R (R Z5243 u22 22) u86 86),Z286,Z286⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6922 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2141,(R u121 Z3047 121)⟩,⟨⟨Z473,(R (R Z5493 u63 63) u127 127),Z473,Z473⟩,⟨(R u62 Z1516 62),(R Z7281 u52 52),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u62 Z2365 62),Z3425⟩,⟨⟨(R Z699 u94 94),Z5711,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,(R (R Z7695 u28 28) u52 52),Z1743,Z1743⟩,(R Z2637 u52 52),Z3712⟩,⟨⟨(R u20 Z926 20),(R (R Z5872 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,Z1903,(R u126 Z2809 126),(R (R Z4934 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5266 u22 22) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R Z7058 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2198,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u76 Z523 76),(R (R Z5558 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1601 u127 127),Z7382,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2423 u45 45),Z3475⟩,⟨⟨(R u71 Z733 71),Z5758,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R Z7740 u28 28),Z1763,Z1763⟩,Z2659,Z3763⟩,⟨⟨(R (R Z1046 u5 5) u22 22),(R Z6754 u28 28),(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z1959,Z2863,Z4992⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5038,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u71 Z2016 71),(R Z2928 u104 104)⟩,⟨⟨(R u71 Z366 71),(R (R Z5300 u22 22) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),(R Z7198 u108 108),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2247,Z3326⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5642 u63 63) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1656 u94 94),(R Z7483 u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2507,Z3613⟩,⟨⟨(R u76 Z790 76),Z5799,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1817 u67 67),(R Z7780 u52 52),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2717 u84 84),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5228 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1199 20),Z6889,(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2083,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),Z5447,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R (R Z7253 u28 28) u108 108),Z1471,Z1471⟩,(R u109 Z2334 109),Z3382⟩,⟨⟨Z652,(R (R Z5679 u63 63) u127 127),Z652,Z652⟩,⟨Z1706,(R Z7645 u28 28),Z1706,Z1706⟩,(R (R Z2586 u18 18) u52 52),Z3663⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5854,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R (R Z1865 u104 104) u108 108),(R Z2771 u125 125),Z3879⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5247 u22 22) u86 86),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1274 121),Z6937,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2159,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z481 76),(R (R Z5507 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1558,Z7296,Z1558,Z1558⟩,(R u126 (R u109 Z2380 109) 126),Z3441⟩,⟨⟨(R Z704 u94 94),(R (R Z5716 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1750,(R Z7710 u52 52),Z1750,Z1750⟩,Z2644,Z3726⟩,⟨⟨Z961,(R Z6409 u28 28),Z961,Z961⟩,(R u109 Z1914 109),Z2826,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5271 u22 22) u86 86),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1372,Z7073,Z1372,Z1372⟩,Z2226,(R u62 Z3191 62)⟩,⟨⟨Z535,Z5579,Z535,Z535⟩,⟨(R Z1605 u127 127),(R Z7421 u52 52),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u109 Z2429 109),Z3505⟩,⟨⟨(R u71 Z742 71),Z5770,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R (R Z7746 u28 28) u52 52),Z1779,Z1779⟩,Z2663,Z3780⟩,⟨⟨Z1064,Z6810,Z1064,Z1064⟩,(R Z1972 u104 104),Z2874,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5012,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1074 u69 69) u86 86),(R Z6819 u28 28),(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,Z1977,(R u40 Z2888 40)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5278 u22 22) u86 86),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1377,(R Z7128 u28 28),Z1377,Z1377⟩,Z2234,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z577 76),(R (R Z5597 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z7443,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2454,Z3522⟩,⟨⟨(R u71 Z751 71),Z5777,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1793,(R Z7753 u28 28),Z1793,Z1793⟩,Z2695,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5053 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),(R Z6859 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2023 71),(R u57 Z2940 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5306 u22 22) u63 63) u86 86) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z7236 u52 52),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2256,Z3339⟩,⟨⟨Z626,Z5656,Z626,Z626⟩,⟨(R u1 Z1672 1),(R Z7588 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2538 121),Z3632⟩,⟨⟨Z800,Z5814,Z800,Z800⟩,⟨(R u40 Z1823 40),(R (R Z7813 u52 52) u108 108),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2735,Z3862⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R (R Z5234 u22 22) u63 63) u86 86) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1229 u84 84) u86 86),Z6894,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R u121 Z2119 121),Z3018⟩,⟨⟨(R Z462 u12 12),Z5469,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1487,Z7258,Z1487,Z1487⟩,(R (R u109 Z2345 109) u125 125),Z3390⟩,⟨⟨Z663,(R (R Z5697 u63 63) u127 127),Z663,Z663⟩,⟨Z1729,(R (R Z7683 u52 52) u108 108),Z1729,Z1729⟩,(R u82 Z2605 82),Z3689⟩,⟨⟨(R u65 Z856 65),(R (R Z5862 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,(R u62 Z2783 62),(R (R Z4926 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5258 u22 22) u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z6992 u28 28),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R (R Z2185 u108 108) u122 122),(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5536,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1580,Z7306,Z1580,Z1580⟩,(R u126 Z2390 126),Z3452⟩,⟨⟨(R u7 Z714 7),Z5738,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z7729 u108 108),Z1755,Z1755⟩,Z2649,Z3752⟩,⟨⟨(R Z969 u67 67),Z6713,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1931,(R Z2850 u63 63),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5018,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),Z6832,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u40 (R u7 Z1987 7) 40),Z2911⟩,⟨⟨(R u7 Z342 7),(R (R Z5292 u22 22) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,Z7173,Z1386,Z1386⟩,(R Z2238 u108 108),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z586 76),(R (R Z5607 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1641,(R (R Z7451 u28 28) u52 52),Z1641,Z1641⟩,(R u40 Z2472 40),Z3579⟩,⟨⟨(R Z780 u12 12),(R (R Z5782 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1802,(R (R (R Z7764 u28 28) u52 52) u108 108),Z1802,Z1802⟩,Z2703,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5212 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),(R Z6870 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u40 Z2044 40),(R u57 Z2946 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5311 u22 22) u63 63) u86 86) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),Z7241,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2267 u12 12),Z3355⟩,⟨⟨(R u109 Z632 109),Z5665,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1694 65),(R (R Z7593 u28 28) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z3642⟩,⟨⟨Z804,(R (R Z5846 u63 63) u127 127),Z804,Z804⟩,⟨(R u40 Z1831 40),Z7831,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2757,Z3868⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u22 22),(R (R Z5240 u22 22) u86 86),(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,⟨(R Z1233 u84 84),(R Z6899 u52 52),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u121 (R u109 Z2126 109) 121),(R u57 Z3032 57)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z5480 u63 63) u127 127),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7263 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 Z2360 62),Z3420⟩,⟨⟨Z680,(R (R Z5706 u63 63) u127 127),Z680,Z680⟩,⟨Z1739,(R Z7691 u28 28),Z1739,Z1739⟩,Z2632,Z3694⟩,⟨⟨Z917,Z5869,Z917,Z917⟩,(R (R Z1897 u5 5) u45 45),(R u126 Z2800 126),(R (R Z4931 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5263 u22 22) u86 86),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1341,(R (R Z6999 u28 28) u52 52),Z1341,Z1341⟩,Z2189,(R Z3119 u122 122)⟩,⟨⟨(R Z519 u3 3),Z5545,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1585,(R Z7353 u28 28),Z1585,Z1585⟩,Z2401,Z3471⟩,⟨⟨(R u7 Z722 7),(R (R Z5751 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R (R Z7737 u28 28) u108 108),Z1760,Z1760⟩,Z2656,Z3757⟩,⟨⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z6723,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,Z1949,Z2855,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5027,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z6841 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1995 7),(R Z2925 u104 104)⟩,⟨⟨(R u71 Z362 71),(R (R Z5296 u22 22) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R Z7186 u52 52),Z1391,Z1391⟩,Z2243,(R u126 Z3306 126)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5624 u63 63) u127 127),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1653 u94 94),(R Z7459 u52 52),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2503 u108 108),Z3596⟩,⟨⟨(R Z784 u12 12),(R (R Z5787 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1814 u67 67),(R (R Z7768 u28 28) u52 52),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2714 u84 84),Z3833⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5224 u22 22) u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u20 Z1187 20),Z6885,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u40 Z2054 40),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),Z5434,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z7248 u28 28),Z1464,Z1464⟩,(R u109 Z2326 109),Z3375⟩,⟨⟨(R u109 Z641 109),Z5673,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1701 65),(R Z7603 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,Z3649⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5851 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z1848,(R Z2767 u125 125),Z3876⟩⟩,⟨⟨⟨Z288,(R (R Z5244 u22 22) u86 86),Z288,Z288⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6923,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2147,(R u121 Z3048 121)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5498 u63 63) u127 127),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1553,(R Z7287 u108 108),Z1553,Z1553⟩,(R u62 Z2367 62),Z3427⟩,⟨⟨(R Z701 u94 94),Z5712,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1744,(R Z7696 u28 28),Z1744,Z1744⟩,Z2640,Z3713⟩,⟨⟨(R Z943 u3 3),Z6029,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u109 Z1905 109),(R u126 Z2812 126),(R (R Z4935 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R (R Z5267 u22 22) u63 63) u86 86) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z7059,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2200,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z525 76),Z5566,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1602 u127 127),(R Z7392 u108 108),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R Z2425 u45 45) u63 63),Z3498⟩,⟨⟨(R u71 Z736 71),Z5759,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,(R Z7741 u28 28),Z1764,Z1764⟩,Z2660,Z3775⟩,⟨⟨(R (R Z1047 u5 5) u22 22),(R Z6783 u28 28),(R (R Z1047 u5 5) u22 22),(R (R Z1047 u5 5) u22 22)⟩,Z1968,Z2864,Z4995⟩⟩⟩,⟨⟨⟨⟨Z35,Z5040,Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z6847 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u71 Z2018 71),(R Z2929 u104 104)⟩,⟨⟨(R u71 Z368 71),(R (R Z5301 u22 22) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z7199,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,Z2248,Z3328⟩,⟨⟨Z599,(R (R Z5646 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1658 u94 94),(R (R Z7484 u52 52) u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 Z2509 57),Z3615⟩,⟨⟨(R u76 Z795 76),Z5800,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1818,(R Z7791 u108 108),Z1818,Z1818⟩,(R Z2718 u84 84),Z3858⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5229 u22 22) u86 86),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u20 Z1200 20),Z6890,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u57 Z2086 57),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z436,Z5450,Z436,Z436⟩,⟨Z1472,(R Z7254 u28 28),Z1472,Z1472⟩,(R u109 Z2336 109),Z3384⟩,⟨⟨Z653,Z5688,Z653,Z653⟩,⟨Z1712,(R (R Z7648 u28 28) u108 108),Z1712,Z1712⟩,(R u82 Z2590 82),Z3665⟩,⟨⟨(R u65 Z849 65),(R (R Z5856 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1866 u104 104) u108 108),Z2772,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R (R Z5251 u22 22) u86 86),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u121 Z1276 121),(R Z6942 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2161,(R Z3069 u127 127)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5508 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1559,(R Z7297 u28 28),Z1559,Z1559⟩,(R u126 (R u109 Z2382 109) 126),Z3443⟩,⟨⟨Z705,Z5732,Z705,Z705⟩,⟨Z1751,Z7715,Z1751,Z1751⟩,Z2645,Z3727⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6411 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z1920 u69 69),Z2829,Z4969⟩⟩,⟨⟨⟨Z334,(R (R Z5272 u22 22) u86 86),Z334,Z334⟩,⟨Z1373,(R Z7078 u108 108),Z1373,Z1373⟩,Z2228,(R u62 Z3192 62)⟩,⟨⟨(R Z545 u67 67),(R (R Z5580 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1606,(R Z7434 u28 28),Z1606,Z1606⟩,(R u109 Z2431 109),Z3506⟩,⟨⟨(R u71 Z745 71),Z5771,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u3 3),(R Z7747 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2664,Z3782⟩,⟨⟨Z1067,Z6811,Z1067,Z1067⟩,(R Z1973 u104 104),(R Z2875 u127 127),Z5005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5014,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1075 u69 69),(R Z6825 u108 108),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u40 (R u7 Z1981 7) 40),(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z5281 u22 22) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R (R Z7135 u28 28) u52 52),Z1379,Z1379⟩,Z2235,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z578 76),Z5598,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7444 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u40 Z2459 40),Z3524⟩,⟨⟨Z758,(R (R Z5778 u63 63) u127 127),Z758,Z758⟩,⟨Z1794,(R (R Z7755 u28 28) u108 108),Z1794,Z1794⟩,Z2697,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5055 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R Z6861 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2024 u104 104),(R u57 Z2942 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5307 u22 22) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z7238 u28 28),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2259,Z3351⟩,⟨⟨Z628,Z5658,Z628,Z628⟩,⟨(R u1 Z1675 1),(R Z7589 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2541 121),Z3633⟩,⟨⟨(R u76 Z801 76),Z5838,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u40 Z1825 40),(R Z7814 u108 108),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2741,Z3863⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5235 u22 22) u86 86),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1230 u84 84) u86 86),Z6895,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,(R u121 (R u109 Z2121 109) 121),(R u57 Z3020 57)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5472 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1490,Z7259,Z1490,Z1490⟩,(R (R u109 Z2346 109) u125 125),Z3412⟩,⟨⟨Z675,Z5698,Z675,Z675⟩,⟨Z1734,(R Z7688 u28 28),Z1734,Z1734⟩,(R Z2607 u122 122),Z3690⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5865 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R (R Z1893 u5 5) u45 45),(R u62 Z2786 62),(R (R Z4927 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5259 u22 22) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z6993 u28 28),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R (R Z2186 u108 108) u122 122),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5540,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1581,(R Z7322 u28 28),Z1581,Z1581⟩,(R u126 Z2391 126),Z3456⟩,⟨⟨(R u7 Z716 7),(R (R Z5742 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z7733 u28 28),Z1756,Z1756⟩,Z2651,Z3753⟩,⟨⟨(R u20 Z976 20),Z6718,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u40 Z1935 40),(R Z2851 u63 63),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5019,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z6838,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1990 7),Z2913⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5293 u22 22) u86 86),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1388,(R Z7178 u28 28),Z1388,Z1388⟩,(R Z2239 u108 108),(R u126 Z3303 126)⟩,⟨⟨(R u76 Z589 76),Z5610,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1642,(R Z7452 u28 28),Z1642,Z1642⟩,(R Z2477 u64 64),Z3589⟩,⟨⟨(R Z781 u12 12),Z5784,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1805,(R (R Z7765 u28 28) u108 108),Z1805,Z1805⟩,Z2704,Z3825⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R (R Z5221 u22 22) u63 63) u86 86) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1174 71),(R (R Z6879 u52 52) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u40 Z2047 40),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5312 u22 22) u63 63) u86 86) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z7244 u108 108),Z1447,Z1447⟩,(R Z2268 u12 12),Z3359⟩,⟨⟨(R u109 Z635 109),Z5668,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1695 65),(R Z7594 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z3644⟩,⟨⟨Z808,Z5848,Z808,Z808⟩,⟨Z1833,(R Z7832 u52 52),Z1833,Z1833⟩,Z2758,Z3873⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5241 u22 22) u86 86),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1234 u84 84) u86 86),Z6900,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,(R u121 (R u109 Z2128 109) 121),(R u57 Z3033 57)⟩,⟨⟨(R u76 Z470 76),Z5488,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1504 62),Z7264,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u62 Z2362 62),Z3422⟩,⟨⟨Z683,(R (R Z5707 u63 63) u127 127),Z683,Z683⟩,⟨Z1740,(R (R Z7693 u28 28) u108 108),Z1740,Z1740⟩,Z2633,Z3696⟩,⟨⟨(R u20 Z922 20),(R (R Z5870 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u109 Z1899 109),(R u126 Z2803 126),(R (R Z4932 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5264 u22 22) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,(R Z7031 u108 108),Z1355,Z1355⟩,Z2194,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u76 Z520 76),Z5549,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1590,(R (R Z7360 u28 28) u52 52),Z1590,Z1590⟩,Z2408,Z3472⟩,⟨⟨(R u7 Z723 7),Z5754,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R Z7738 u28 28),Z1761,Z1761⟩,Z2657,Z3760⟩,⟨⟨Z1023,Z6725,Z1023,Z1023⟩,Z1956,Z2857,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z6842 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1996 7),Z2926⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5297 u22 22) u63 63) u86 86) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z7192 u28 28),Z1392,Z1392⟩,Z2244,(R Z3315 u127 127)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5633,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1654 u94 94),(R Z7466 u52 52),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2505 u104 104) u108 108),Z3610⟩,⟨⟨(R u76 Z785 76),(R (R Z5788 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1815 u67 67),(R Z7778 u108 108),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R Z2715 u84 84),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5225 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1189 20),Z6886,(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u40 Z2055 40),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5442 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R Z7249 u28 28),Z1469,Z1469⟩,(R u109 Z2330 109),Z3376⟩,⟨⟨(R u109 Z644 109),Z5676,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1703 65),(R (R Z7628 u52 52) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2581 u52 52),Z3651⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5852 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z1854,(R Z2769 u125 125),Z3877⟩⟩,⟨⟨⟨Z291,(R (R Z5245 u22 22) u86 86),Z291,Z291⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6928 u108 108),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2151,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z479 76),(R (R Z5502 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1554,(R (R Z7288 u52 52) u108 108),Z1554,Z1554⟩,(R u62 Z2368 62),Z3428⟩,⟨⟨(R Z702 u94 94),Z5713,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,(R Z7703 u52 52),Z1746,Z1746⟩,Z2642,Z3716⟩,⟨⟨Z954,Z6031,Z954,Z954⟩,Z1909,(R u126 Z2815 126),(R (R (R (R Z4936 u22 22) u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5268 u22 22) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R Z7064 u108 108),Z1369,Z1369⟩,Z2207,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z526 76),(R (R Z5571 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1603 u127 127),(R (R Z7393 u52 52) u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2426 u63 63),Z3500⟩,⟨⟨(R u71 Z739 71),(R (R Z5760 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z7742 u28 28),Z1765,Z1765⟩,Z2661,Z3776⟩,⟨⟨(R Z1049 u5 5),Z6806,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1969,(R Z2872 u127 127),Z4999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5041 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R Z6854 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u71 Z2019 71),(R Z2930 u104 104)⟩,⟨⟨(R Z386 u104 104),(R (R (R (R Z5302 u22 22) u63 63) u86 86) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u90 Z1424 90),(R Z7200 u52 52),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2250,Z3333⟩,⟨⟨(R Z620 u5 5),(R (R Z5649 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1659,Z7487,Z1659,Z1659⟩,(R u57 Z2512 57),Z3616⟩,⟨⟨(R u76 Z796 76),(R (R Z5801 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u40 Z1819 40),(R (R Z7792 u52 52) u108 108),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2719,Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z5230 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1206 u22 22),(R Z6891 u28 28),(R Z1206 u22 22),(R Z1206 u22 22)⟩,(R u121 Z2112 121),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z440,(R (R Z5453 u63 63) u127 127),Z440,Z440⟩,⟨Z1473,(R (R Z7255 u28 28) u52 52),Z1473,Z1473⟩,(R u109 Z2339 109),Z3385⟩,⟨⟨Z654,Z5689,Z654,Z654⟩,⟨Z1723,(R (R Z7650 u28 28) u52 52),Z1723,Z1723⟩,(R u82 Z2596 82),Z3670⟩,⟨⟨(R u65 Z851 65),Z5858,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1867 u104 104),(R u62 Z2774 62),(R (R Z4923 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z5254 u22 22) u86 86),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u121 Z1277 121),(R Z6961 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2162,Z3071⟩,⟨⟨(R u90 Z483 90),Z5509,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1564,Z7298,Z1564,Z1564⟩,(R u126 (R u109 Z2384 109) 126),Z3445⟩,⟨⟨(R u7 Z707 7),Z5735,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R Z7716 u52 52),Z1752,Z1752⟩,Z2646,Z3729⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6443 u52 52),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1924,Z2838,Z4972⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5273 u22 22) u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1374,(R Z7097 u28 28),Z1374,Z1374⟩,Z2230,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z573 76),(R (R Z5583 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1614,Z7436,Z1614,Z1614⟩,(R u109 Z2438 109),Z3512⟩,⟨⟨(R u71 Z746 71),Z5772,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u3 3),(R (R Z7750 u28 28) u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2665,Z3784⟩,⟨⟨(R (R Z1070 u69 69) u86 86),Z6812,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,(R Z1974 u104 104),(R Z2876 u127 127),Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5015,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z6829 u28 28),Z1129,Z1129⟩,(R u40 (R u7 Z1984 7) 40),Z2908⟩,⟨⟨(R u7 Z340 7),(R (R Z5282 u22 22) u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z7143 u52 52),Z1381,Z1381⟩,(R Z2236 u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z580 76),Z5601,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1637,(R Z7446 u28 28),Z1637,Z1637⟩,Z2461,Z3550⟩,⟨⟨Z774,Z5779,Z774,Z774⟩,⟨Z1796,(R (R Z7757 u28 28) u52 52),Z1796,Z1796⟩,Z2698,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5210 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z6865 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u40 Z2041 40),(R u57 Z2943 57)⟩,⟨⟨(R u1 Z405 1),(R (R Z5308 u22 22) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1433 90),Z7239,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2264 u12 12),Z3352⟩,⟨⟨(R u109 Z629 109),(R (R Z5662 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1689 65),(R Z7590 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121),Z3635⟩,⟨⟨(R u76 Z802 76),Z5843,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1827,Z7822,Z1827,Z1827⟩,Z2744,Z3864⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5236 u22 22) u86 86),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z6897 u108 108),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R u121 Z2123 121),(R u57 Z3021 57)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5474,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7261 u108 108),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R u109 Z2347 109) u125 125),Z3413⟩,⟨⟨Z676,(R (R Z5701 u63 63) u127 127),Z676,Z676⟩,⟨Z1735,(R Z7689 u28 28),Z1735,Z1735⟩,Z2613,Z3691⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5867 u63 63) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R Z1894 u5 5),(R u62 Z2789 62),(R (R Z4928 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5261 u22 22) u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6995 u28 28),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R Z2187 u122 122),Z3102⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5541 u63 63) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1582,Z7346,Z1582,Z1582⟩,(R u126 Z2393 126),Z3469⟩,⟨⟨(R u7 Z719 7),(R (R Z5746 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z7734 u28 28),Z1758,Z1758⟩,Z2652,Z3754⟩,⟨⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),Z6720,(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,(R u40 Z1937 40),Z2852,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5020 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R Z6839 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1992 7),Z2917⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5294 u22 22) u86 86),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1389,Z7179,Z1389,Z1389⟩,(R Z2240 u108 108),(R u126 Z3304 126)⟩,⟨⟨(R u76 Z593 76),(R (R Z5616 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1649,(R Z7457 u108 108),Z1649,Z1649⟩,(R (R Z2501 u104 104) u108 108),Z3591⟩,⟨⟨Z782,(R (R Z5785 u63 63) u127 127),Z782,Z782⟩,⟨Z1808,(R (R Z7766 u28 28) u52 52),Z1808,Z1808⟩,Z2706,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5222 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R Z6880 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u40 Z2052 40),(R u121 Z2955 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5430 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z7245,Z1455,Z1455⟩,(R u109 Z2323 109),Z3372⟩,⟨⟨Z637,Z5670,Z637,Z637⟩,⟨(R u65 Z1698 65),(R (R Z7595 u28 28) u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2550 121),Z3645⟩,⟨⟨Z811,(R (R Z5849 u63 63) u127 127),Z811,Z811⟩,⟨(R u40 Z1836 40),(R (R Z7849 u52 52) u108 108),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2761,Z3874⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z5242 u22 22) u86 86),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R u57 Z1248 57),(R Z6907 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2136,(R u121 Z3046 121)⟩,⟨⟨(R u90 Z472 90),Z5489,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),(R Z7276 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u62 Z2364 62),Z3424⟩,⟨⟨Z689,Z5710,Z689,Z689⟩,⟨Z1741,(R Z7694 u28 28),Z1741,Z1741⟩,(R Z2635 u52 52),Z3708⟩,⟨⟨(R u20 Z924 20),(R (R Z5871 u63 63) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,(R u109 Z1902 109),(R u126 Z2806 126),(R (R Z4933 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5265 u22 22) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z7032 u52 52) u108 108),Z1358,Z1358⟩,Z2196,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u76 Z522 76),(R (R Z5550 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1600,Z7367,Z1600,Z1600⟩,(R (R Z2422 u45 45) u63 63),Z3473⟩,⟨⟨(R u7 Z725 7),Z5757,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z7739 u28 28) u52 52),Z1762,Z1762⟩,Z2658,Z3762⟩,⟨⟨(R (R Z1044 u5 5) u22 22),Z6751,(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,Z1957,Z2858,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5037,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1997 7),(R Z2927 u104 104)⟩,⟨⟨(R u71 Z365 71),(R (R Z5299 u22 22) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1393,Z7193,Z1393,Z1393⟩,Z2245,Z3324⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5637 u63 63) u127 127),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1655 u94 94),(R Z7472 u52 52),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2506 u104 104) u108 108),Z3611⟩,⟨⟨Z788,Z5798,Z788,Z788⟩,⟨(R Z1816 u67 67),Z7779,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R Z2716 u84 84),Z3840⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5226 u22 22) u86 86),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1191,Z6888,Z1191,Z1191⟩,(R u40 Z2056 40),(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),Z5445,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,(R Z7250 u28 28),Z1470,Z1470⟩,(R u109 Z2332 109),Z3380⟩,⟨⟨(R Z646 u69 69),Z5678,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1704 65),(R Z7633 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2582 u18 18) u52 52),Z3661⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5853,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1860,(R Z2770 u125 125),Z3878⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R (R (R (R Z5246 u22 22) u63 63) u86 86) u127 127),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6936 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2157,(R u121 Z3059 121)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5505 u63 63) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1556,(R Z7289 u108 108),Z1556,Z1556⟩,(R u126 (R u109 Z2377 109) 126),Z3430⟩,⟨⟨(R Z703 u94 94),Z5715,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1749,(R Z7708 u108 108),Z1749,Z1749⟩,Z2643,Z3725⟩,⟨⟨Z958,Z6059,Z958,Z958⟩,(R u109 Z1911 109),Z2825,Z4959⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5270 u22 22) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,(R Z7072 u28 28),Z1370,Z1370⟩,Z2213,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z529 76),(R (R Z5576 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1604 u127 127),(R Z7413 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u109 Z2428 109),Z3501⟩,⟨⟨(R u71 Z740 71),Z5768,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R (R Z7744 u28 28) u108 108),Z1773,Z1773⟩,Z2662,Z3778⟩,⟨⟨Z1060,(R Z6808 u28 28),Z1060,Z1060⟩,(R Z1971 u104 104),(R Z2873 u127 127),(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5046 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z6856,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u71 Z2021 71),(R u57 Z2938 57)⟩,⟨⟨Z387,(R (R Z5303 u22 22) u86 86),Z387,Z387⟩,⟨(R u76 Z1426 76),(R Z7217 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2253,Z3335⟩,⟨⟨(R (R Z621 u5 5) u45 45),(R (R Z5651 u63 63) u127 127),(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨(R u1 Z1663 1),(R Z7568 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3619⟩,⟨⟨(R u76 Z797 76),(R (R Z5810 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1820,(R Z7799 u108 108),Z1820,Z1820⟩,Z2726,Z3860⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5232 u22 22) u86 86),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1217,Z6892,Z1217,Z1217⟩,(R u121 (R u109 Z2115 109) 121),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z458,Z5457,Z458,Z458⟩,⟨Z1484,(R Z7256 u28 28),Z1484,Z1484⟩,(R (R u109 Z2342 109) u125 125),Z3386⟩,⟨⟨Z656,Z5691,Z656,Z656⟩,⟨Z1724,(R Z7651 u28 28),Z1724,Z1724⟩,(R u82 Z2599 82),Z3671⟩,⟨⟨(R u65 Z853 65),(R (R Z5859 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1869 u104 104) u108 108),(R u62 Z2777 62),(R (R Z4924 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5255 u22 22) u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z6969 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2167,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u90 Z485 90),(R (R Z5520 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1577 u63 63),Z7300,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2386 126),Z3446⟩,⟨⟨(R u7 Z710 7),Z5736,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,Z7717,Z1753,Z1753⟩,Z2647,Z3732⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6495 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u40 Z1925 40),Z2848,Z4973⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5274 u22 22) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z7116 u52 52),Z1375,Z1375⟩,Z2232,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u76 Z574 76),(R (R Z5585 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1620,Z7437,Z1620,Z1620⟩,(R u109 Z2440 109),Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z5773 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u3 3),(R Z7751 u28 28),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2693,Z3789⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z6815,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,Z1975,(R Z2877 u127 127),Z5008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26245 ok26245)
