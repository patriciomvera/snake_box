import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026919677798285319) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 1008923976355463220) (lf 11611185315) (lf 11611185315)) (node (lf 14430052547) (lf 15034171518) (lf 14430052547) (lf 14430052547)) (node (lf 1153054011597390000) (lf 666607517547266056) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 352267) (lf 6715389545532692463640) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 123157517156406) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 1130511267736879112) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563640414) (lf 104463537471508) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161191059) (lf 1080987066072694808) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 8412616123096857378880) (lf 16174686353) (lf 16174686353)) (node (lf 69825364418639) (lf 1130494776270176282) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 828746454143238280) (lf 1035947772606201900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 9150620998433449492552) (lf 16711688377) (lf 16711688377)) (node (lf 1621361843396968520) (lf 1103496269324222506) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3506533))) (node (node (node (lf 1597573) (lf 1138746) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 1026919679543509044) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 1117018066946818148) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056419) (lf 7674728314962298044424) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 810731504266543128) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 123158187737146) (lf 103915460010125) (lf 103915460010125)) (node (lf 712787) (lf 1130500272888872972) (lf 712787) (lf 712787)) (node (lf 3285391) (lf 855777398694952996) (lf 3285391) (lf 3285391))) (node (node (lf 12147957909) (lf 810742494819418156) (lf 12147957909) (lf 12147957909)) (node (lf 169328347856932) (lf 1026943873228505152) (lf 169328347856932) (lf 169328347856932)) (node (lf 1153045214564843680) (lf 1130500274231050272) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260721)) (node (node (lf 103364428988556) (lf 1035922480751755308) (lf 103364428988556) (lf 103364428988556)) (node (lf 105565935550638) (lf 15436824678) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224444022773874507946) (lf 134701986283568) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539315))) (node (node (node (lf 2483200005) (lf 123158724673543) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 1053942375476838454) (lf 11208532105) (lf 11208532105)) (node (lf 1486246156383641610) (lf 1053967665586847844) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 8523800663) (lf 8191020978444014092300) (lf 8523800663) (lf 8523800663))) (node (node (lf 113261375783050) (lf 105563317338136) (lf 113261375783050) (lf 113261375783050)) (node (lf 11879702695) (lf 16643981370) (lf 11879702695) (lf 11879702695)) (node (lf 565269) (lf 1130500273425743892) (lf 565269) (lf 565269)) (node (lf 3244301) (lf 104464745431078) (lf 3244301) (lf 3244301))) (node (node (lf 118209782161559) (lf 119858310627372) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396180759362289686) (lf 117661166649416) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8634112179769926238370) (lf 1130500274499485732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 15100813465) (lf 900818886352912436) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744801) (lf 128658296356966) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291535) (lf 134703329296452) (lf 69826438291535) (lf 69826438291535)) (lf 3506559))) (node (node (node (lf 1122313) (lf 131956025982983) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 117659958689846) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1103464381204840456) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284664) (lf 104463000600588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 125354526933016) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1080989262411497530) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901719) (lf 1103475377260806166) (lf 8120901719) (lf 8120901719)) (node (lf 3326231) (lf 936845485422542896) (lf 3326231) (lf 3326231))) (node (node (lf 48929945329673) (lf 900814491930394668) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 1035947774485250120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007335) (lf 138001461329958) (lf 15504007335) (lf 15504007335)) (lf 3293521)) (node (node (lf 12013838499) (lf 981894682009731124) (lf 12013838499) (lf 12013838499)) (node (lf 1728707) (lf 8486529212276024311894) (lf 1728707) (lf 1728707)) (node (lf 1076488969238724782) (lf 1130525565817438282) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 94567328596012)))) (node (node (node (node (lf 548869) (lf 100059450884107) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 123159933517876) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909065) (lf 125358956331108) (lf 15503909065) (lf 15503909065)) (node (lf 811059) (lf 675614716802023432) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 1008900884731887640) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 9150611981338590085174) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 134699301928968) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018081) (lf 720658409657204758) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 8855464059666025971736) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 117660629778496) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 138001058578458) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 10404224882845061103626) (lf 119858311184428) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 172627285393450) (lf 1053952272424058952) (lf 172627285393450) (lf 172627285393450)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459)) (lf 3342697))) (node (node (node (lf 1335443) (lf 125351036928011) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1035926878798266420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973352521) (lf 126458870612070) (lf 5973352521) (lf 5973352521)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 647179) (lf 1008906382290108440) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 1116998268757737530) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 1130514566540247052) (lf 14430134467) (lf 14430134467)) (node (lf 3449251) (lf 104464611213348) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 981883686356418604) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 8486529200181396406336) (lf 101716973740181) (lf 101716973740181)) (node (lf 7181475939) (lf 1103489671583268896) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 6375612447) (lf 9150666019036560490540) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 1785982) (lf 12819284142) (lf 12819284142)) (node (lf 16175177957) (lf 1103512762401538096) (lf 16175177957) (lf 16175177957)) (lf 3424633))) (node (node (node (lf 11074084997) (lf 15435874315) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 105565330604086) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 8855491124144743727206) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 738667310608580620) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 8486367048604578218008) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 1080981565829988410) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1103489670777962516) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 101166478983210) (lf 3211535) (lf 3211535))) (node (node (lf 963870386017198226) (lf 1008911881190506540) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091735) (lf 126457259802696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1603336999258325028) (lf 138001461313572) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440961)) (node (node (lf 123705863905425) (lf 1026919677798334516) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545760) (lf 131957099724906) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192090855) (lf 138002669486160) (lf 132507192090855) (lf 132507192090855)) (lf 864774695634010123))) (node (node (node (lf 9740205143286557491204) (lf 136354475212807) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 126456051843126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1130491476527284232) (lf 14966989007) (lf 14966989007)) (node (lf 2056427) (lf 6493929535256949604372) (lf 2056427) (lf 2056427))) (node (node (lf 14027071633) (lf 136349643374616) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 1080990361923141690) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 134702523662358) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 122058542874718) (lf 3195163) (lf 3195163))) (node (node (lf 84122774184073) (lf 125355869110316) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 1035951073020133448) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108016365720846502) (lf 1130517866820010022) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359063)) (node (node (lf 15235080355) (lf 8855337974269622157364) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1026938371241181270) (lf 1613893) (lf 1613893)) (node (lf 62129856716849) (lf 1103512764549021776) (lf 62129856716849) (lf 62129856716849)) (lf 119858311290924)))) (node (node (node (node (lf 286731) (lf 123157516566539) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 119858848055348) (lf 12148056197) (lf 12148056197)) (node (lf 117661570236610) (lf 1080992568060018794) (lf 117661570236610) (lf 117661570236610)) (node (lf 2056437) (lf 828753600028393480) (lf 2056437) (lf 2056437))) (node (node (lf 1206973497100812292) (lf 774702707247513624) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1351106279510409228) (lf 1035927978309894198) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353681) (lf 1130534357481406472) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248821441) (lf 101165136805910) (lf 17248821441) (lf 17248821441))) (node (node (lf 3556941843) (lf 9150620972045170425880) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 126456722931776) (lf 12282405043) (lf 12282405043)) (node (lf 123160269373654) (lf 1130525562596212762) (lf 123160269373654) (lf 123160269373654)) (lf 3326251)) (node (node (lf 10805797013) (lf 8486529189186280128556) (lf 10805797013) (lf 10805797013)) (node (lf 1414162721943142426) (lf 15034138710) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407411962059) (lf 138001058758704) (lf 131407411962059) (lf 131407411962059)) (lf 3244399))) (node (node (node (lf 1089541) (lf 136348770959418) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 1080962875072053300) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 131956428750960) (lf 14027399365) (lf 14027399365)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269))) (node (node (lf 647215) (lf 10201022488) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1035937872303685690) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1103464382010146836) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3178761) (lf 855780697364103206) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 100067101294636) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 1026926276613275712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15772459235) (lf 137999447425056) (lf 15772459235) (lf 15772459235)) (lf 3359031)) (node (node (lf 1318945) (lf 7379517383576880857140) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 16107962480) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 134703329247300) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 119861129429003) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 8633941017687197483062) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1053962173398212746) (lf 1080990362862747750) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 7896107267041817853976) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 14630764602) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557713788950) (lf 1103512760522489876) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326223) (lf 882798991359115306) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 9150449846254446313516) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 13422805064) (lf 105015642841239) (lf 105015642841239)) (node (lf 1099004218327990436) (lf 1103512761596231716) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227973)) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 16644030584) (lf 1597507) (lf 1597507)) (node (lf 132507192058031) (lf 134706147868782) (lf 132507192058031) (lf 132507192058031)) (lf 1026904284635267083))) (node (node (node (lf 13490004101) (lf 1080989262411497479) (lf 13490004101) (lf 13490004101)) (node (lf 129204361732267) (lf 12214845494) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1130496974085505032) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 6493974571253223391252) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 8412679151501408124952) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 128651317035066) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 1130514567211335702) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 114361558040656) (lf 3211553) (lf 3211553))) (node (node (lf 101715094462601) (lf 11543756844) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 123158725115976) (lf 12416639129) (lf 12416639129)) (node (lf 8121098343) (lf 1130534359494672422) (lf 8121098343) (lf 8121098343)) (lf 3211615)) (node (node (lf 1351717) (lf 14631206964) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 1053959969005453398) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507191877809) (lf 138004682096728) (lf 132507191877809) (lf 132507191877809)) (lf 1080958476085460999)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064014286859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 123157382938676) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200178882) (lf 131956026097776) (lf 126458200178882) (lf 126458200178882)) (node (lf 2056439) (lf 882806691161735176) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 1008905282778464280) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 9150666024534118629430) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 1130493675819008012) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3195139) (lf 828753601639006240) (lf 3195139) (lf 3195139))) (node (node (lf 10268876947) (lf 9150666008041444212760) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 8412679173491640680512) (lf 12282388627) (lf 12282388627)) (node (lf 123710025113761) (lf 1130494776672829472) (lf 123710025113761) (lf 123710025113761)) (lf 3457325)) (node (node (lf 10805747853) (lf 1026915281496997932) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 136353804124246) (lf 12685058221) (lf 12685058221)) (node (lf 9224444023324234498250) (lf 1103492971191943216) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 12886040640) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 119858981716022) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362699776136) (lf 9150621013826612281444) (lf 114362699776136) (lf 114362699776136)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 1053925882802421784) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1835066) (lf 3154468903) (lf 3154468903)) (node (lf 5570600981) (lf 1103472078591655956) (lf 5570600981) (lf 5570600981)) (node (lf 3293449) (lf 936849888703545382) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 8855256905078282829868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 9150639008433912496192) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 1297071879269629968) (lf 8412535051706494795828) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691389105) (lf 128658162139236) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826572574799) (lf 16443179096) (lf 69826572574799) (lf 69826572574799)) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 15034171531) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882275464) (lf 8486403093894271664182) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 1117021358905032810) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 792710506137124876) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 9150485864056349065240) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 136354475212858) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038103) (lf 1130491477466808342) (lf 14967038103) (lf 14967038103)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233367) (lf 8412616112101741101100) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 8855401035659521736776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024039) (lf 1130500274633703462) (lf 6913024039) (lf 6913024039)) (lf 3178833)) (node (node (lf 2886000675) (lf 8633941016587685855284) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1053965472469172310) (lf 13624713411) (lf 13624713411)) (node (lf 1080995317913796782) (lf 1103512763743715396) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1116976278524854283))) (node (node (node (lf 13490135177) (lf 1080992560946429959) (lf 13490135177) (lf 13490135177)) (node (lf 8633859947400709554314) (lf 119858982273078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 138001058430984) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 855780696156143636) (lf 2007277) (lf 2007277))) (node (node (lf 5570224147) (lf 963853891597418520) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868826) (lf 1103512760656707606) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195173) (lf 114361960693840) (lf 3195173) (lf 3195173))) (node (node (lf 101715631349897) (lf 8855401020266358947884) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184565) (lf 9150611991234194735176) (lf 136902151184565) (lf 136902151184565)) (node (lf 7584129097) (lf 134702926479402) (lf 7584129097) (lf 7584129097)) (lf 3342687)) (node (node (lf 55528894275589) (lf 128654940913716) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026930679425286276) (lf 126458871365734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153054011731837104) (lf 5903624711100845686792) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 819754091852234763))))) (node (node (node (node (node (lf 90117) (lf 1026919677798285323) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 8412679166894570913844) (lf 12148056227) (lf 12148056227)) (node (lf 15503794371) (lf 1035953273251348580) (lf 15503794371) (lf 15503794371)) (node (lf 974947) (lf 5903633718300100444168) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 94568200896536) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513271052884049936) (lf 1130514566271811592) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 210015244697710) (lf 936830092259754004) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10403111059) (lf 1117015863091724312) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 8486403099391829803072) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364418591) (lf 1130496975293464602) (lf 69825364418591) (lf 69825364418591)) (lf 3260711)) (node (node (lf 828750302635278472) (lf 1053962171115716652) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1035937873914544200) (lf 16711622809) (lf 16711622809)) (node (lf 1621361844068073544) (lf 1130517867088445482) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3539301))) (node (node (node (lf 1204363) (lf 15032860679) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8634112153373526245428) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 125359358984292) (lf 5973286981) (lf 5973286981)) (node (lf 2056403) (lf 882780299661443080) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 7379517368183718068248) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 1026926274868150330) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 134702523580428) (lf 5839151171) (lf 5839151171)) (node (lf 3293443) (lf 765702102512386084) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190661) (lf 7379508371979579588652) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 1035951072483262528) (lf 169328347856916) (lf 169328347856916)) (node (lf 140752589553824) (lf 134702523744288) (lf 140752589553824) (lf 140752589553824)) (lf 3309873)) (node (node (lf 103364831641740) (lf 8855491092258906521644) (lf 103364831641740) (lf 103364831641740)) (node (lf 12886466742) (lf 15705260138) (lf 12886466742) (lf 12886466742)) (node (lf 16175177963) (lf 138000521166896) (lf 16175177963) (lf 16175177963)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 14362435670) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 1080963973643714614) (lf 12416589991) (lf 12416589991)) (node (lf 12175328513094792527882) (lf 9150666049822886068324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 7896071238244798824472) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1032250) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257321074708) (lf 134702523645972) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3260685) (lf 855780697632538666) (lf 3260685) (lf 3260685))) (node (node (lf 118209782145171) (lf 1053936877918699564) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 14631370824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 134702523777060) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 12953329809) (lf 12080070708) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 131956831289446) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438291503) (lf 138001864179780) (lf 69826438291503) (lf 69826438291503)) (lf 3539327))) (node (node (node (lf 9739988966106397196292) (lf 14630871166) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 14631223350) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1130485978969063432) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 8781559983183671934988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456905) (lf 126454038577176) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 1117018059967332410) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973401625) (lf 1130496975025029142) (lf 5973401625) (lf 5973401625)) (node (lf 3408153) (lf 1071953475720118320) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233353) (lf 117659287601196) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719541) (lf 1080983770759037000) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577847527) (lf 1103489671985922086) (lf 16577847527) (lf 16577847527)) (lf 3342673)) (node (node (lf 15235063971) (lf 1008916279773954100) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 8634103164865969160278) (lf 1859779) (lf 1859779)) (node (lf 1974385) (lf 1130534361910591562) (lf 1974385) (lf 1974385)) (lf 900814488306286603)))) (node (node (node (node (lf 286727) (lf 12214951990) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 1026940573888315444) (lf 12148121765) (lf 12148121765)) (node (lf 15503843523) (lf 1053968771272491110) (lf 15503843523) (lf 15503843523)) (node (lf 679987) (lf 6493974564656153624584) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 8412490000317058220056) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458404) (lf 1026920779055136822) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353737) (lf 137997836812296) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018049) (lf 828753600967917590) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 9150611964845915668504) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 14631305280) (lf 3959873587) (lf 3959873587)) (node (lf 123710025162959) (lf 138001461231642) (lf 123710025162959) (lf 123710025162959)) (lf 3195179)) (node (node (lf 1270031589404983306) (lf 1026943871886327852) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 172627285393434) (lf 9150666034429723279432) (lf 172627285393434) (lf 172627285393434)) (node (lf 58830516477995) (lf 1103512761998884906) (lf 58830516477995) (lf 58830516477995)) (lf 3391851))) (node (node (node (lf 1597587) (lf 128649974464519) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8855491096656953032756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 1080992568462671978) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 253959) (lf 8412535036313332006936) (lf 253959) (lf 253959)) (node (lf 8707709976289488486540) (lf 13422362682) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 1130517865075179532) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795))) (node (node (lf 30238247673875) (lf 8412526040109193527340) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 8634103152771341254720) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (lf 3473717)) (node (node (lf 2080595991) (lf 1080958477025542188) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 15302656100) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 1130534360165761072) (lf 16175177901) (lf 16175177901)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 16643981319) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 1008911881861595190) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 9150639029324633423974) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 8855301930079440338968) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 117656200593466) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 1130514567077117972) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 104465013866538) (lf 3244303) (lf 3244303))) (node (node (lf 117659959230615) (lf 8412580083304722071596) (lf 117659959230615) (lf 117659959230615)) (node (lf 135802505339063) (lf 128656283091016) (lf 135802505339063) (lf 135802505339063)) (node (lf 125909316706469) (lf 1103489671851704356) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 123708011454617) (lf 1080962874132086836) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 136355146301546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192090831) (lf 16443228248) (lf 132507192090831) (lf 132507192090831)) (lf 10200743943))) (node (node (node (lf 9740205143287027277830) (lf 136354475212811) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 128655075131446) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1103472077786349576) (lf 16040730831) (lf 16040730831)) (node (lf 2056411) (lf 828744804740546580) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 10201579544) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 126452293746746) (lf 12953460911) (lf 12953460911)) (node (lf 8120901705) (lf 138001058545686) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 130854635896942) (lf 3244315) (lf 3244315))) (node (node (lf 101715094462613) (lf 126455380754476) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 1053965471529648200) (lf 12953526455) (lf 12953526455)) (node (lf 7584145509) (lf 134701315194918) (lf 7584145509) (lf 7584145509)) (lf 3408215)) (node (node (lf 12013887651) (lf 9150485879449511854132) (lf 12013887651) (lf 12013887651)) (node (lf 6778593349) (lf 8855473100950141190230) (lf 6778593349) (lf 6778593349)) (node (lf 7583965233) (lf 1130534362313244752) (lf 7583965233) (lf 7583965233)) (lf 1026915279751708679)))) (node (node (node (node (lf 286739) (lf 1026920777309929479) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 1026943872423198772) (lf 15369412773) (lf 15369412773)) (node (lf 126457663258818) (lf 1117021365079048298) (lf 126457663258818) (lf 126457663258818)) (node (lf 2007267) (lf 7453250292487068925960) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 7379508360984463310872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 8855491097756464660534) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670280) (lf 1103463281961631756) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1157561459784024256) (lf 104463671689238) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3556974613) (lf 1035911485635477528) (lf 3556974613) (lf 3556974613)) (node (lf 12148170915) (lf 131954281152576) (lf 12148170915) (lf 12148170915)) (node (lf 123160269373646) (lf 1130534358689366042) (lf 123160269373646) (lf 123160269373646)) (lf 3375405)) (node (node (lf 10805797005) (lf 8634103141776224976940) (lf 10805797005) (lf 10805797005)) (node (lf 12953559221) (lf 126458199326806) (lf 12953559221) (lf 12953559221)) (node (lf 131407411962027) (lf 134702926528560) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 872488965) (lf 8456192011) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 1116991672091082804) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 136354475262072) (lf 13490495625) (lf 13490495625)) (node (lf 2007221) (lf 6493920523659648335884) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 119856968450072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1080973869248479290) (lf 3288719403) (lf 3288719403)) (node (lf 729171) (lf 1130485979774369812) (lf 729171) (lf 729171)) (node (lf 3211529) (lf 104465954029606) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 981884785868062764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 8634112159970596012096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789635) (lf 1130525562998865952) (lf 15369789635) (lf 15369789635)) (lf 3408183)) (node (node (lf 35736342700049) (lf 100067638165556) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926222913568) (lf 16644833400) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856929895) (lf 138002266783818) (lf 62129856929895) (lf 62129856929895)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 123159664746582) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 9150449851752004452406) (lf 101166882275492) (lf 101166882275492)) (node (lf 1053962173196812426) (lf 1117019159881777254) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781943) (lf 765688908372852748) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 1008916277894905880) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 125359358771258) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967038163) (lf 1130534358286712852) (lf 14967038163) (lf 14967038163)) (node (lf 3178773) (lf 909820589123387434) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 109962706092076) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1008923977697640520) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003074083391570215076) (lf 1130534359360454692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443)) (node (node (lf 2617548835) (lf 1008911881727377460) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 1026940576170016854) (lf 5033730115) (lf 5033730115)) (node (lf 131407411994831) (lf 138004682752110) (lf 131407411994831) (lf 131407411994831)) (lf 1035911486507892760))) (node (node (node (lf 10268844169) (lf 1080989262411497483) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498147) (lf 9150548930943806783542) (lf 129204227498147) (lf 129204227498147)) (node (lf 1827023) (lf 1103478674856214536) (lf 1827023) (lf 1827023)) (node (lf 2105589) (lf 720657310145576980) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 8486466127796380549144) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 1117024657037197370) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 134700241453078) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 1071971072872398928) (lf 3244321) (lf 3244321))) (node (node (lf 88520954912905) (lf 1008923975818592300) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 8486529204579442917448) (lf 16711622839) (lf 16711622839)) (node (lf 7584145481) (lf 1103478677137915946) (lf 7584145481) (lf 7584145481)) (lf 3244383)) (node (node (lf 55528894275619) (lf 15033860148) (lf 55528894275619) (lf 55528894275619)) (node (lf 125357748953282) (lf 9150666042126304673878) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507057660081) (lf 1130534363252768862) (lf 132507057660081) (lf 132507057660081)) (lf 1080958476085461003)))) (node (node (node (node (lf 1138821) (lf 100064887291958) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 8486529193584326639668) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1035953273654001764) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 936849886690279432) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 8412526029114077249560) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 1080963974583681078) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906933904) (lf 1103475376589717516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3219847) (lf 7453250305681208459296) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190675) (lf 1080947481909264408) (lf 99516071190675) (lf 99516071190675)) (node (lf 819754100241744018) (lf 9150548936441364922432) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 140752589668560) (lf 1103475377931894816) (lf 140752589668560) (lf 140752589668560)) (lf 3178801)) (node (node (lf 87971266199692) (lf 8634112148975479734316) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548469) (lf 14362329174) (lf 1548469) (lf 1548469)) (node (lf 9224444023324234498218) (lf 1130514568956166192) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 1026926277485690944) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 123157516599350) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1035953267077333092) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 1080947480969297944) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 15301640250) (lf 7449468971) (lf 7449468971)) (node (lf 729157) (lf 1103473178103300116) (lf 729157) (lf 729157)) (node (lf 3326217) (lf 101166210547750) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 9150404810258172526636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 9150666030031676768320) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 10625612834976808763408) (lf 8633895980591412068404) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 131956697071716) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438324327) (lf 16845832280) (lf 69826438324327) (lf 69826438324327)) (lf 3408255))) (node (node (node (lf 73735) (lf 125358956118023) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 8855337975369133785142) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 1117024657439916144) (lf 6376005711) (lf 6376005711)) (node (lf 8121147481) (lf 104465953816588) (lf 8121147481) (lf 8121147481))) (node (node (lf 10805715085) (lf 900803496814116888) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 15033417786) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577650839) (lf 1103472078725873686) (lf 16577650839) (lf 16577650839)) (node (lf 3227927) (lf 101166881636400) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 8486403088396713525292) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 9150548940839411433544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449927719) (lf 134702523793446) (lf 7449927719) (lf 7449927719)) (lf 3211601)) (node (node (lf 3422871587) (lf 8855301945472603127860) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1080987070233444438) (lf 14161584323) (lf 14161584323)) (node (lf 8855513644349823500462) (lf 1130534361507938372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 83572212875288))) (node (node (node (lf 900803498022609028) (lf 1117021359777448042) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053937981860438154) (lf 1026943872557416502) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62127843434569) (lf 134702926200840) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007229) (lf 792714904183635988) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 1080983767537811480) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 7896107289032050409536) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331803290) (lf 1130534358420930582) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227941) (lf 130854635290712) (lf 3227941) (lf 3227941))) (node (node (lf 6789122479188201341064) (lf 9150548925446248644652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 1026930674659786824) (lf 12416622745) (lf 12416622745)) (node (lf 8121000009) (lf 138001461362730) (lf 8121000009) (lf 8121000009)) (lf 3514795)) (node (node (lf 10773132750418740527108) (lf 131953475846196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125357547602052) (lf 128657894621290) (lf 125357547602052) (lf 125357547602052)) (node (lf 1085498367919390896) (lf 6493920521460625080328) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 98959939239947))))) (node (node (node (node (node (lf 155653) (lf 1080962874132037643) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 8855401024664405458996) (lf 15369281699) (lf 15369281699)) (node (lf 14430101705) (lf 1080989269525135460) (lf 14430101705) (lf 14430101705)) (node (lf 974931) (lf 6493929528659879837704) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 7895981166252251250712) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8634103147273783115830) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 1103496267042521096) (lf 123709085573321) (lf 123709085573321)) (node (lf 210015244697694) (lf 6493974572352735019030) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 12013723795) (lf 123155503890456) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 8855337980866691924032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1576312102153994270) (lf 1130500273828397082) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3309863)) (node (node (lf 828750302635262088) (lf 1080983768879988780) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 8855491107652069310536) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1621361844068057160) (lf 134701583630378) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3228009))) (node (node (node (lf 1335435) (lf 15032860683) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 8855473082258443518004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 1080990369439416422) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056371) (lf 936823495189987336) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 100065759117336) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 1053947873035026490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 138001058463756) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 855780697229885476) (lf 3318163) (lf 3318163))) (node (node (lf 12147925125) (lf 98967589650476) (lf 12147925125) (lf 12147925125)) (node (lf 169328347742228) (lf 1117015865776078912) (lf 169328347742228) (lf 169328347742228)) (node (lf 1859683) (lf 138001058627616) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 2214846491) (lf 9150638997438796218412) (lf 2214846491) (lf 2214846491)) (node (lf 12886466734) (lf 16107913328) (lf 12886466734) (lf 12886466734)) (node (lf 15906726117) (lf 1103503966308384816) (lf 15906726117) (lf 15906726117)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 1785995) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 1116992771199549494) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 1080989263351119972) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1008911879848329240) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 123159664312378) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 138001058529300) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 792726998811541546) (lf 3326221) (lf 3326221))) (node (node (lf 100065759912082) (lf 1080958476085575724) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015777091763) (lf 15034024008) (lf 105015777091763) (lf 105015777091763)) (node (lf 6778806309) (lf 138001058660388) (lf 6778806309) (lf 6778806309)) (lf 3375425)) (node (node (lf 15100813457) (lf 963869282075623476) (lf 15100813457) (lf 15100813457)) (node (lf 7121298999747529801888) (lf 136354877866086) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332567834670) (lf 138002266832970) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 774702701744422923))) (node (node (node (lf 79791760533807327459983364) (lf 125359358771207) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 15033876534) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130488177992351752) (lf 14027448523) (lf 14027448523)) (node (lf 136905708437688) (lf 1071933684510818316) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14026940553) (lf 128653061865496) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 125352782102586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 1103478675795738646) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522841) (lf 107764891713604) (lf 3522841) (lf 3522841))) (node (node (lf 10330573015638421438472) (lf 14631141420) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416639157) (lf 119860190232648) (lf 12416639157) (lf 12416639157)) (node (lf 16040911015) (lf 1130514568285077542) (lf 16040911015) (lf 16040911015)) (lf 3391829)) (node (node (lf 11476983971) (lf 8412616116499787612212) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 8855464093750886432854) (lf 14161633475) (lf 14161633475)) (node (lf 7584211025) (lf 134704133767248) (lf 7584211025) (lf 7584211025)) (lf 11543863340)))) (node (node (node (node (lf 548871) (lf 119858981683211) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 1035947773143072820) (lf 11611185285) (lf 11611185285)) (node (lf 15503909059) (lf 1080990369036763238) (lf 15503909059) (lf 15503909059)) (node (lf 1666396739890462770) (lf 828750301493461000) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155085) (lf 8855211858086892765208) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 8855473083357955145782) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085524113) (lf 1103503963624030216) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952545) (lf 855780696290361366) (lf 17248952545) (lf 17248952545))) (node (node (lf 7748434236364146507923) (lf 1026904286380720152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 15033958464) (lf 3959840803) (lf 3959840803)) (node (lf 122610245099727) (lf 1130514567479771162) (lf 122610245099727) (lf 122610245099727)) (lf 3244331)) (node (node (lf 14698111123) (lf 1080987067414872108) (lf 14698111123) (lf 14698111123)) (node (lf 172627285327898) (lf 1080973870188331080) (lf 172627285327898) (lf 172627285327898)) (node (lf 1630363545429098538) (lf 1130534359763107882) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457387))) (node (node (node (lf 1597603) (lf 128649974464523) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1053941277307781172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 1117021365481701482) (lf 5436416009) (lf 5436416009)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385055) (lf 9150404799263056248856) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 123158724673594) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 134699570364428) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 8781415882289246978086) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 9150395803058917769260) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 8855464081656258527296) (lf 101716973625493) (lf 101716973625493)) (node (lf 6913024067) (lf 1130517866417356832) (lf 6913024067) (lf 6913024067)) (lf 3506485)) (node (node (lf 6375596059) (lf 1116987274044571692) (lf 6375596059) (lf 6375596059)) (node (lf 21475369008) (lf 15436873830) (lf 21475369008) (lf 21475369008)) (node (lf 15906676909) (lf 16443228344) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 16643981323) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 8412580088802280210486) (lf 12416491657) (lf 12416491657)) (node (lf 981897982089117834) (lf 1053968765098475622) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130775) (lf 7453232280287582666764) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 9150449835259330035736) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 15034171450) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315822162) (lf 1103496267847827476) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3260687) (lf 1071961176328224810) (lf 3260687) (lf 3260687))) (node (node (lf 117659959222418) (lf 8633941012189639344172) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099008066820260036) (lf 1103496268921569316) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567)) (node (node (lf 123708011454609) (lf 1116991671687921716) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 136355548954736) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192090799) (lf 16845881432) (lf 132507192090799) (lf 132507192090799)) (lf 119856969113624))) (node (node (node (lf 10268778629) (lf 136354475368568) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 131953610063926) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 1103473177297993736) (lf 1695947) (lf 1695947)) (node (lf 2105595) (lf 855766402504769556) (lf 2105595) (lf 2105595))) (node (node (lf 7674638256168252833928) (lf 981902376712192024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 1080992560946430010) (lf 16174686383) (lf 16174686383)) (node (lf 5973286937) (lf 138001461198870) (lf 5973286937) (lf 5973286937)) (node (lf 3277083) (lf 936856486981271620) (lf 3277083) (lf 3277083))) (node (node (lf 88520954929289) (lf 131952938975276) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719513) (lf 1080987069293920328) (lf 106115288719513) (lf 106115288719513)) (node (lf 8121016421) (lf 1130525563401519142) (lf 8121016421) (lf 8121016421)) (lf 3424599)) (node (node (lf 15235113123) (lf 900818889976905780) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 1035945570495938646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192107217) (lf 134705073340504) (lf 132507192107217) (lf 132507192107217)) (lf 1035922481624170540)))) (node (node (node (node (lf 548883) (lf 1026920777309929483) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 1035951071677956148) (lf 15369281669) (lf 15369281669)) (node (lf 126458200129730) (lf 128657491214442) (lf 126458200129730) (lf 126458200129730)) (node (lf 2007251) (lf 855780695350837256) (lf 2007251) (lf 2007251))) (node (node (lf 11611021453) (lf 98966247473176) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 9150639002936354357302) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 1130484879725854732) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 3556941829) (lf 8855491081263790243864) (lf 3556941829) (lf 3556941829)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 123160269340878) (lf 1103472079396962336) (lf 123160269340878) (lf 123160269340878)) (lf 3391789)) (node (node (lf 12684894363) (lf 8855464070661142249516) (lf 12684894363) (lf 12684894363)) (node (lf 12953559213) (lf 128657222615126) (lf 12953559213) (lf 12953559213)) (node (lf 131407411765419) (lf 138001461411888) (lf 131407411765419) (lf 131407411765419)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 9329164346) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 900819985864540214) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 8634112179761805312100) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 828743704692031500) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 123155503333400) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 109959619084346) (lf 3288719399) (lf 3288719399)) (node (lf 680005) (lf 1103469879568367636) (lf 680005) (lf 680005)) (node (lf 3227913) (lf 882806693175001126) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 8412535047308448284716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 8855473088855513284672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 10625612834976808763408) (lf 7896026217641687826484) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421873) (lf 1835134) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826572574827) (lf 134704134553680) (lf 69826572574827) (lf 69826572574827)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 1026938369496236043) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 109963377180726) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058124478159274122) (lf 9150666053121420951658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577650871) (lf 855780695619272716) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 8412616101106624823320) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 126458870415418) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1130488178931875862) (lf 14430134423) (lf 14430134423)) (node (lf 3195157) (lf 1071950177185234986) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 7896107278036934131756) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322647) (lf 8412679177889687191624) (lf 135802505322647) (lf 135802505322647)) (node (lf 1099008066820014244) (lf 1103475378334548006) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195211)) (node (node (lf 2885984291) (lf 8412580087702768582708) (lf 2885984291) (lf 2885984291)) (node (lf 6644342851) (lf 119861129756758) (lf 6644342851) (lf 6644342851)) (node (lf 131407411994799) (lf 1103496271069052996) (lf 131407411994799) (lf 131407411994799)) (lf 1080947480969019403))) (node (node (node (lf 110511187435657) (lf 125352782102539) (lf 110511187435657) (lf 110511187435657)) (node (lf 129204361715875) (lf 963870384271835190) (lf 129204361715875) (lf 129204361715875)) (node (lf 1958095) (lf 1130500272620437512) (lf 1958095) (lf 1958095)) (node (lf 2105581) (lf 828753600833699860) (lf 2105581) (lf 2105581))) (node (node (lf 5570207763) (lf 8855401009271242670104) (lf 5570207763) (lf 5570207763)) (node (lf 16174686381) (lf 131949851967546) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 137998776336406) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 130854232637528) (lf 3277089) (lf 3277089))) (node (node (lf 101715631349909) (lf 8412679162496524402732) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 8634103157169387765832) (lf 12953526453) (lf 12953526453)) (node (lf 8121016393) (lf 1130500274902138922) (lf 8121016393) (lf 8121016393)) (lf 3277151)) (node (node (lf 29140078338053) (lf 125356405981236) (lf 29140078338053) (lf 29140078338053)) (node (lf 109964384813188) (lf 1080981566769725526) (lf 109964384813188) (lf 109964384813188)) (node (lf 141303419117745) (lf 5460866824533992112136) (lf 141303419117745) (lf 141303419117745)) (lf 1116987274916986924)))) (node (node (node (node (lf 1204357) (lf 109955995090955) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8855464075059188760628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1053967672163516516) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 101164197281800) (lf 2023635) (lf 2023635))) (node (node (lf 139271) (lf 8486313005409049673752) (lf 139271) (lf 139271)) (node (lf 130303739125901) (lf 1116992771602710582) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898621072) (lf 1130496974353940492) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3227907) (lf 101165807894560) (lf 3227907) (lf 3227907))) (node (node (lf 12147925139) (lf 1116976278928293912) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1026940574693621824) (lf 1482805) (lf 1482805)) (node (lf 123709957996704) (lf 1130496975696117792) (lf 123709957996704) (lf 123709957996704)) (lf 3211569)) (node (node (lf 103364831690900) (lf 8855473077860397006892) (lf 103364831690900) (lf 103364831690900)) (node (lf 1548461) (lf 1835226) (lf 1548461) (lf 1548461)) (node (lf 9224444023324234301610) (lf 1103496269726875696) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391859))) (node (node (node (lf 2483134469) (lf 105562445430848) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 1026920777309962294) (lf 11879637157) (lf 11879637157)) (node (lf 58829174300739) (lf 8855491123045232099428) (lf 58829174300739) (lf 58829174300739)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 1116976278525132824) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 15435874362) (lf 7449468967) (lf 7449468967)) (node (lf 729109) (lf 1103475377126588436) (lf 729109) (lf 729109)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834835) (lf 819749698637578284) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 1080969472141819968) (lf 65424633159703) (lf 65424633159703)) (node (lf 15772442819) (lf 1130496975964553252) (lf 15772442819) (lf 15772442819)) (lf 3440955)) (node (node (lf 10805780625) (lf 8855256909476329340980) (lf 10805780625) (lf 10805780625)) (node (lf 106115691323553) (lf 136354743648356) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438324303) (lf 134706147819630) (lf 69826438324303) (lf 69826438324303)) (lf 3441023))) (node (node (node (lf 188423) (lf 125358956118027) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 9150485880549023481910) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103458883646619656) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 101164465717260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 117657945423896) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1035953265466703930) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1103473178237517846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 1071957878195994672) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 8855337969871575646252) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 963880279876485192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (lf 3244369)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1117015867252473942) (lf 15235326147) (lf 15235326147)) (node (lf 1080995317913600174) (lf 1130517869235929162) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 810742494416699403))) (node (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 1053936882281627786) (lf 1035951071812173878) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1513254010252492816) (lf 138001461084168) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941693) (lf 104465953882132) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1026943870544150552) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 981894682815037504) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 1130491477735243802) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 936856480538820676) (lf 3162407) (lf 3162407))) (node (node (lf 720660063086346376) (lf 963864886713696300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622837) (lf 8634112164368642523208) (lf 16711622837) (lf 16711622837)) (node (lf 8121098313) (lf 1103489672254357546) (lf 8121098313) (lf 8121098313)) (lf 3391845)) (node (node (lf 10773348923200854310916) (lf 136351522422836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125357748953220) (lf 131956429504624) (lf 125357748953220) (lf 125357748953220)) (node (lf 9445818464107209818288) (lf 828743704423596040) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 12080021515))))) (node (node (node (node (node (lf 286725) (lf 98964502642699) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 963869284760207412) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843529) (lf 1117018066544164964) (lf 15503843529) (lf 15503843529)) (node (lf 974899) (lf 828744803935240200) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 981879286967664664) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 8855464076158700388406) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 1130517864806744072) (lf 132505178595529) (lf 132505178595529)) (node (lf 17249018097) (lf 828750302432985110) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 8486529178191163850776) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 900825487046672448) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195735) (lf 134702523695130) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 1269787) (lf 1117012565899018284) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 9150639012831959007304) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925227) (lf 1103503965905731626) (lf 1925227) (lf 1925227)) (lf 3309929))) (node (node (node (lf 1597579) (lf 125351036928007) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 9150620987438333214772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 1117019166458445926) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 7896026202248525037592) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 1080969471201902650) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 138001461116940) (lf 14698602707) (lf 14698602707)) (node (lf 3416479) (lf 792723700276658212) (lf 3416479) (lf 3416479))) (node (node (lf 810731505810817156) (lf 7896017206044386557996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 123158188245056) (lf 101716973740197) (lf 101716973740197)) (node (lf 6913040483) (lf 138001461280800) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 2214846487) (lf 1053936879261270060) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 16644784248) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906726061) (lf 1130525564072607792) (lf 15906726061) (lf 15906726061)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 1835147) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 100064014319670) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 1117018060370149476) (lf 129206509461699) (lf 129206509461699)) (node (lf 7986798647) (lf 855774098549407756) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 8412580072309605793816) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1026938369496236090) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587159) (lf 138001461182484) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162383) (lf 104465954062378) (lf 3162383) (lf 3162383))) (node (node (lf 117657945956498) (lf 105564659515436) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778560549) (lf 134702926430244) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 15101075617) (lf 119858847498292) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595545776) (lf 15436071014) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110620845065368920025317422) (lf 134704134602832) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83566776221707))) (node (node (node (lf 9740205138888510980100) (lf 125359358771211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 125356540198966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 1103469878763061256) (lf 1712335) (lf 1712335)) (node (lf 140754200461496) (lf 5903633724897170210836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11879587985) (lf 131951596797976) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 1053968763756265530) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106505241) (lf 1130500273559961622) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 12752191576) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929301) (lf 15033794604) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107974297) (lf 1026943873765376072) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577781927) (lf 1103496269055787046) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 12013854883) (lf 8486403092794760036404) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 9150611998930776129622) (lf 15235375299) (lf 15235375299)) (node (lf 7584210993) (lf 1130525566220091472) (lf 7584210993) (lf 7584210993)) (lf 119858310512647)))) (node (node (node (node (lf 155659) (lf 123157516566535) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1080983769416859700) (lf 15369347237) (lf 15369347237)) (node (lf 15503909071) (lf 126458467958886) (lf 15503909071) (lf 15503909071)) (node (lf 2023669) (lf 720650713075810312) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 9150359763266782461976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351104630041640972) (lf 9150620988537844842550) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178546321) (lf 1103512759717183496) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952513) (lf 104465953898518) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 8855473066865280729112) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 125357211287616) (lf 3959840787) (lf 3959840787)) (node (lf 1008928926708973774) (lf 1130517866014703642) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260715)) (node (node (lf 119857170497674) (lf 1117015864433901612) (lf 119857170497674) (lf 119857170497674)) (node (lf 1414162721943142426) (lf 1117002667207360584) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407546245323) (lf 134702523875376) (lf 131407546245323) (lf 131407546245323)) (lf 3162479))) (node (node (node (lf 873787397950750852) (lf 131948912001035) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282290339) (lf 9150666023434607001652) (lf 12282290339) (lf 12282290339)) (node (lf 5973286921) (lf 1117024664016584816) (lf 5973286921) (lf 5973286921)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 900803493190123544) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 1026930672914726970) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1130534357749841932) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 810742499382820908) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 9150611986836148224064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15504023779) (lf 134700912541728) (lf 15504023779) (lf 15504023779)) (lf 3522869)) (node (node (lf 6375596055) (lf 7084369478396991160372) (lf 6375596055) (lf 6375596055)) (node (lf 21475368992) (lf 15705309290) (lf 21475368992) (lf 21475368992)) (node (lf 1080994218402152620) (lf 16845881528) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 8486367065097252634678) (lf 12416589961) (lf 12416589961)) (node (lf 1053955576127045770) (lf 9150666050922397696102) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130743) (lf 855777397084340236) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 125358956118074) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 134700107235348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7453367404769078444074) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 8855301941074556616748) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 136352864600136) (lf 105015642841255) (lf 105015642841255)) (node (lf 1099008066820260004) (lf 134701180977188) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195205)) (node (node (lf 1008911880453030032) (lf 7379562419573154644020) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602263833815416992) (lf 16107159664) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192058063) (lf 138003609010270) (lf 132507192058063) (lf 132507192058063)) (lf 1026904284635267079))) (node (node (node (lf 110511187370117) (lf 1035953265466703879) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218878664867) (lf 136351656640566) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 1130494775062216712) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 675621313871790100) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 1008923974476415000) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 1117021358502264890) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901657) (lf 1103489670912180246) (lf 8120901657) (lf 8120901657)) (node (lf 3178785) (lf 107764488273988) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349911) (lf 136350985551916) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184567) (lf 1117015866312949832) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040457) (lf 1103512761730449446) (lf 6913040457) (lf 6913040457)) (lf 3490135)) (node (node (lf 8338730055520019054755) (lf 117659824472116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 8855491115348650704982) (lf 125907571876035) (lf 125907571876035)) (node (lf 132507192107185) (lf 134706147213400) (lf 132507192107185) (lf 132507192107185)) (lf 1053936880133685292)))) (node (node (node (node (lf 548899) (lf 1080963973643681803) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1080987067951743028) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200178888) (lf 1117024663613931632) (lf 126458200178888) (lf 126458200178888)) (node (lf 2007219) (lf 104465953783816) (lf 2007219) (lf 2007219))) (node (node (lf 11610988677) (lf 7896017195049270280216) (lf 11610988677) (lf 11610988677)) (node (lf 130304007577771) (lf 1053942376819408950) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080978823360086160) (lf 1103472078054785036) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075))) (node (node (lf 10182836929063844724740) (lf 9150638986443679940632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 1008923977160769600) (lf 12282388643) (lf 12282388643)) (node (lf 122610177982670) (lf 1103473178908606496) (lf 122610177982670) (lf 122610177982670)) (lf 3440941)) (node (node (lf 10403094669) (lf 9150611975841031946284) (lf 10403094669) (lf 10403094669)) (node (lf 1581245) (lf 131955757547606) (lf 1581245) (lf 1581245)) (node (lf 129207851638955) (lf 1103489672657010736) (lf 129207851638955) (lf 129207851638955)) (lf 3342703))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 12214288438) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 8855473108646722584676) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523817079) (lf 855765302456254476) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 1026904284635545624) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 14362001466) (lf 7449485359) (lf 7449485359)) (node (lf 679957) (lf 1130491477332590612) (lf 679957) (lf 679957)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546404981246148614) (lf 8633895976193365557292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 8855491103254022799424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15772475619) (lf 1103473179177041956) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 1297054836638023696) (lf 981884786404933684) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691421857) (lf 126459138850916) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826572574823) (lf 138002669437008) (lf 69826572574823) (lf 69826572574823)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 117657073336406) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 8412616117599299239990) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 1080992561886003306) (lf 1695823) (lf 1695823)) (node (lf 1117028512710705334) (lf 7453277316283856453644) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436219409) (lf 8855337958876459368472) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 128657893703738) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716439) (lf 1103469879702585366) (lf 16577716439) (lf 16577716439)) (node (lf 3162391) (lf 104465954111536) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 1008916279237083180) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 8634040106774604464200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 6644080675) (lf 8486367063997741006900) (lf 6644080675) (lf 6644080675)) (node (lf 1614019) (lf 1026943874704900182) (lf 1614019) (lf 1614019)) (node (lf 1080995317913796814) (lf 134703328460868) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1116976278524854279))) (node (node (node (lf 13490069641) (lf 1080990361923141639) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 1026940574022533174) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 134702523547656) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 7453250299084138692628) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 9150548914451132366872) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 136347898544186) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868874) (lf 1130525562327777302) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326241) (lf 107764890927172) (lf 3326241) (lf 3326241))) (node (node (lf 101715094446217) (lf 8486466138791496826924) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 8855464086054305038408) (lf 106115288703129) (lf 106115288703129)) (node (lf 8121098341) (lf 138001058709546) (lf 8121098341) (lf 8121098341)) (lf 3318163)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 125359359737956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153054011731837136) (lf 5534689829625983565832) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 94567329153068)))) (node (node (node (node (lf 1335429) (lf 475147) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9150611980239078457396) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1080989269927788644) (lf 5436416069) (lf 5436416069)) (node (lf 2023603) (lf 104462732165128) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 8855247886883911794712) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 119859652853818) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1103478675124649996) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 10268876933) (lf 6715425585324827770924) (lf 10268876933) (lf 10268876933)) (node (lf 29140480991253) (lf 1035947773948379200) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589668512) (lf 1103478676466827296) (lf 140752589668512) (lf 140752589668512)) (lf 3244337)) (node (node (lf 103364831690892) (lf 9150620983040286703660) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115691372719) (lf 15302606948) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224435015574619766954) (lf 1130517867491098672) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3424627))) (node (node (node (lf 4630618117) (lf 13422911560) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 1035927976698921014) (lf 12416508069) (lf 12416508069)) (node (lf 1486230763019452426) (lf 9150639028225121796196) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800679) (lf 666609716570521612) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 7379562404179991855128) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 16107044922) (lf 11879702699) (lf 11879702699)) (node (lf 5973254165) (lf 1103478675661520916) (lf 5973254165) (lf 5973254165)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 118207768879251) (lf 11543199788) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396180759362289702) (lf 1116998269160849472) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15772442787) (lf 1103478676735262756) (lf 15772442787) (lf 15772442787)) (lf 3473723)) (node (node (lf 12953329817) (lf 9150404814656219037748) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744817) (lf 15301853284) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324271) (lf 138004682702958) (lf 69826438324271) (lf 69826438324271)) (lf 3473791))) (node (node (node (lf 319495) (lf 128657491320938) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 900819989488533558) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1103463281693196296) (lf 6375989323) (lf 6375989323)) (node (lf 140754200477940) (lf 909831587729326092) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14026940557) (lf 14630977560) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 1053967664244621370) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973401673) (lf 1130494776001740822) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 104465416519728) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233365) (lf 9150485875051465343020) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651826838) (lf 1026940575230492744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911075) (lf 134702926446630) (lf 16040911075) (lf 16040911075)) (lf 3260753)) (node (node (lf 11476967587) (lf 7896107282434980642868) (lf 11476967587) (lf 11476967587)) (node (lf 1663171) (lf 123159664640086) (lf 1663171) (lf 1663171)) (node (lf 1080995317645164718) (lf 134703731114058) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94561892663307))) (node (node (node (lf 221195) (lf 136348771008632) (lf 221195) (lf 221195)) (node (lf 1053937981793255562) (lf 1117015865104990262) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226540187664) (lf 1103489669972656136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1153058959936815292) (lf 101165002588180) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013707411) (lf 1035951069798907928) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 1008916280579260480) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 1130493676758532122) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 1071971067906162768) (lf 3211559) (lf 3211559))) (node (node (lf 828750302635278484) (lf 1026940573351444524) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 8855473093253559795784) (lf 12953526425) (lf 12953526425)) (node (lf 1621357445350457416) (lf 1130514568553513002) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3457381)) (node (node (lf 10773348927598900822020) (lf 12080627764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893181635) (lf 136354476015736) (lf 13893181635) (lf 13893181635)) (node (lf 1153054011731607728) (lf 855765302187819016) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 12080734260))))))
set_option maxRecDepth 524288 in
private def p33700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354c64886fd006e03340ab8faf8d2e1ac4031447b87760e92055cfdf1b1a02ac1418d53128234d4126847b19213e9e0598df38d8e376e34b86ef036d11ee159808107520e941a48347075633ec6b8815703b211ea4a0c0ab1fbe363404082b1059a0b0c6b88dab03b20a0c6a9894107460eac1dd8d35195e09346484caf88f6053c0ae815719a633ec390c0fb028911ee0698fcd00be06d437786f30dea1a5c34f86a10d8e1bf435a87210166089c035806305ce155c23d80391bd63cac6ed49419fbe363405582c31b560a0c6a98285195e0b346b881d905620ce41a48cfb049a32444c38d35032606644a0498780be089437e86970d62033c7e6898702ae0014031498780be055c099822513071b743c987029283344c07b81ab00be334c1268c9102a600d406788878266018c3f4c6d70fcf1ec435841b98f661b52055c1b907463e9c335898903720e9416683a301563f7c6c686250c3233ec1ae8faf06e60dc43208987110e1a0c7878f0a83730eac7ef8d8d0cd62504334898304ca1f9c05580810fd23f6c05b82c31b563f040dc8deb1a6a3ca46f98fbd1f9203240678caf19223e96022816d12ab10d403d47e992aa3e94338866d0cd6189430c8fe707520dac1ae823713021fa41e782ff0ad626123f4cfe707563f7c6c6866b128219a44c182650fd21f9c0558081077a36ac7e08deb01d23fa623380c09fcf0eac7ef8d8d0cd62504334898304ca02ac1618dab03723f9669a8fe3877636fa7f0c3b91b7d3f7e3348fd381123f4a7eec085010e067a7ecc04501313ebe7ec80ef01ee3eba7edc3a906d636fa7ecc05d07460e9419c82b1059a04ec6b886df03b208947ebc6a50e093eee33586691f751e2e3da878a9fab1c1405986a50d9d3f2e3358fca9fa70b2413d40ab9f9a34d40558d13035633ec6df8fd186923f3e1dd83a281573f3469a80a5013e06440c98cd3195e00ec04786bf0d361c747e68d35015a027c05583a507560ef41708daa9f9b19ac0d281a71a2633ec7dfc0871f9537c60ec8224815702b4055866b017602fc16682c91f9a35c46c68df303b2145c28984c51f9e0e8c19c82250e061a8436e8fbf1a26063c077810301fa33ec669813702aa37c27dfc1ab1f633e9c67d49558cd625541d18fb91f7e02ec05f82b1059a0b0c1648d711b56363402f80811f623f346f985131f9f3f3c68981a5038e34d27e7c66b031e071c0818d35034e33ea7e6c66b035e06b467d8d131f97040c0c74fb1875619ac0dc8d351f8237ac7948df31f7a3f2406480cf195e32447d880989f930b847e3c0b31f8b1c6c7e1c7b10d8d3f06335866901ae0b8438d86970d8e02cc22c8fba8373034c17087210d421bd40dc4fbf92aa0ea27dec66b0cd2117c7ddcf611bc53ee605b83a89f6f13fc2904fb5816e038c7d9c3cf07493ec633786210c22012402585529f5b188430c8fb092ab25547d64fb1846e15a27d7cfa91a253eb6336866b0c32184432f898692ab3e9c4aa4fab84263d7a7d4c66b1e5f021c0c749559f5237c4337866d0cd6189431186210c32184467d835d0a9e15342b4895509ba11cc79585131e5e37ac2fb83bb074a0b0c6d585eb12d925563358955099237cc239851692ab19bc33689770aea15c44aa8979086209242fe4fa9868e36fa7d3c3491b7d3e96335897e9efb0b441d247378cde19b4334839f05fe17e4300846b0bc11ab635687368f5b3df439c41e983ce07a431646ab8d561eb27d1cf850d5f1abc3db4fa182820d727cfc6370d093dce7b987389f3b0c247cdc65d06463e663d38f978f6a1c9a7c8c6331f213e5624780c09f271d241d646af8d5e1e9432e4f9186220cc21b7c64f0c5e1a2c1b786629f1f18bc34386609f1b18bc343865e9f1718dc32e4f8983c600ba7c3c6af0e893e1632186849f071abc3a283ae9f030ebc1a087318e8a1ca63dc87308d531ca41d786a90e913dfe3db8f7d8f721c927bdc30706453de609783408f3f1e7c3064f7782163dd6084862c9ee71ee43d24f718c5e197a7b7c1c70a453db6354873506811da63dc876886071eac39442ef86060bbc0604f6b805200ac2a04f69859209da24ec2c704f1124e24980b909393d9e321833e9ecb007401583f49ec71364269810c9e630f7c7984f61811611b41ef84549ebf18cc1ba8393065d3d5e7ab8f599eb23d762b58f5b8aee2f127accbcd0ada2f0a7abcbbd177615c45db4f5595762b042bb8abe8ccf1a243334f5385ca3d4637e87b10e353d3e1ca867e9e9b104c328841082e703840b9807a9e971e4c36e4f49817a00ba0f1c1e103c618b27a3c46d08213d162fb8601058a3d0e23b80c09e83186c31384dc9e7f1a2c3334f3d8c96199279dc62f0ccd3ce6234849a95e319a45784f3781ce0c1279ac7b10eb13cce16285de9e63022c236844c9e5f19b42914f2d8c66084c2aa4f2381160f647914f2b88ce10c41eb84129e3f119c78f4f298a3211a42894f2788ce10d42094f2581ca10dc03d4f2388ca1132790c467086a104278fc4350935082610d8209005d3c761cb867e9e370b2c13d4f1983ca09da3bec7b50ef93c5e315861d06e208dc1ae4f158aca3c02789c485091a0302788c6831e1f1e94786c7b90f6d3c2e31d84e90cb93c262708bda9e0f18f432e4f058cba181c1904f0386160e22780c1e5058e08ea145c2dd0515) (ReplayFast.packedGroup 6 0x4c0c54da38cd20224164827b04fe0ea41008da29953020402f81d912ee09a437f8c838f661c2a0c4c0ab0e4614440c48c830b1219ac33486210c32302e2b48c0a9907020465286690cd63d846608d0d1aca37840d681d908c632bc06180d301ae033c0648d2b1bba320c7d28ca88313179c0c44c87990e1c02665c1c7079d1e46042804f0133037c04c4189831216243c847f780be25da3c8c66f0cda17e43358669182106261428081194a19a43358f6119820adc6548d0d1aca378402f897708c606b437f87010d361a7c37486cb0f2202cc2e380d704c63774334866b1ec2330468682b708ce1fdc6f08463035a02cc0c480d301e634ac0cc8cca9ff3013c04c4ff7811611427e5c6711f9601ec0b6816903393f2e3388fc9808a011c0d04fb3811611942284d2188ca34826f5c6cb0165368e1a482529a831a94172497783b2089a288c723015614444bb8d751ab2156c33586690c4218647b08d9b0ad216246054d21810a19ac334845092ef021433482c904f60a641d283a906d6094a350c02904fd188e0c98d208a2302ac7fb87231ab20af402f866b1bd632847ef807d1aea14441d186230d4202cc1d480bb017e3504690897719ce06bc6d381c70a2535060d281a71a0a3f2c67349778cd6330468281ad0fda369a350c1d9057a017c365869f0e02156c11346238a220e8c65080c71a420eec6c845118e4602ac31086190ad23ecc6cf8d591bd63f7c6ba81d9057a017c19c82250e061a8436e87010d3e1b2c650807d1fee19ac31286230c32144405980c7018a348463a8f291f92369c1ae8ce7049a3504143855b1b46137426489769fef19ac33484611ec2366a7e4cca100fa19ac7948da708c602cc0628c75198219c40d08fc1808e10d40b945118cd614446608d05035a06946d38f291a413ece6ac8deb1fbe35d40ec82bd00be0ce411287030d421b74380869f0d96328403e80cb08ba02cc2888cc11a0a06b46528da69983021c7e54ca588e61fde33587ed89b2145a288c3391ab2017c6738fc1034e06bc7d48d211b4e03bc07e85111982131409b81551b451c8e05582cd0e4637ac7fc87f7074a0ea41b58353046e36443368671079e0eac04f82bb010219ac65282850fda0b8438d871d0d2e1a6c38486bf1f663ca40748fd901820644232808f000e00ec134858919953ece337866d0bfa179c334899d1fee268a3fbc0ab1ff21c8c6f58fdf059a3ecc23d83a507520d4c11b8d91194a0eac33582851f92115c22e84630fda030407481cd0a26379a3f6c6690fee1fbc2dd87ec9fef16ec4d54fb3859a19c43368fb3059a3fda7e4c081050a03247e44ff98e4637ac7ef82cd1aee3fde1a383a89feb3d846864fef80c600140994fe5811e0b847f1c6bf1fc31ecc38e4c7981161194060472398f208fc3914987930e02ca7e1c7a30db52cf63348b3d166e16ec59a4d718db6321e3d186ca930f1b347a581328e470b346b88c79010a261c05586710cda0e941d480c107560f3c1a981931f860a0464346a58d4a1c8a643cc8708e63f667ec8d11035e33527ecc1ab035a33da643cd911f9a115c7e484670482321a7e4c2b70cd619a41708fc90e36002c02e869719c61c247b082690b1233c27e6c07f0102340a643c0d7019e321a7e1c04f1a8b021404c4c79859a02144c380ab0ce219bc33682a7074a0ea41d5834706a635c41e780c1032635146bb8ceb1b22342415d81ab00fe115c042805d1f92033c7ec8c789f8334140d58ce69a8b36446a282831aed3ec63d886d69bc701747d34dbf80ba00dc06681571b57018c0598fc30d611bb63c986ec9ae319c433680db1f65261e3348d70815719c4337866901563f04042898719a60b347f082a71ae3079413f4d5388620fda69ac3b9068e0e8a669c9871aa635c40e9805f01560a04338866f19a6027c0568fcd1a6a3f9c6d582a705920ea41d28d8d86720eac7f94cd38156334c6d582c319f70bc41d24cd3930e354c6b881d31f82021405582810ce219bc33482d5054e0b2413f80291f52344c03f8cd3195e034c69a847b1b7d334e1648fc1010a378c22b80c0995f0ad402f80b31f921b2c1d5869f07461c0419c82248fcf1f9c37e4c91859a0d724c3ccaf06723f04055829f1b563fd464880cf00b6261c69a82991b1a0acc7d883a5059a06646b88cd31be200d437e86970d62018c6df8153069233ea7d8c9871fc932be4c38d351fc60e8a4c3c9871fea32424c3cfc101560a646c68fef059a35c40ec829f1b560acc040898707460eac65749879f8202ac14f8dab053236340ec82b30672261c7d84ff5849a36fa7f9c2e11ea208927f8c7b10df93fbe0d88fc101560a7c338866d07520e941b583ce9fc30b0c7f083a49fdb1ecc3744fc1815637ac16183a501563f846f5c6710cde19a415582af01120b246f54de3815619c43378669016a02dc1d282f71bc60aac1578deb83be09fa6f1c0ab016e0e9417b8dab07563ee405c80b5050219c4336866b0cd2037c06d80d908a237ac69a83cf1922378c7e6834700b6020c6b882b51f81144633585170a2202fc0e383a49fd71ecc3644fe785863f6e1de83a4815702ac6df4fb58ce219b47da4941874a03041d58457036a02cc7e186ee81573f7c6c6894108f634d40558dab07720e8c19c8349068e33ec6b8805d03b20ae4124824f044a)) (q (ReplayFast.packedGroup 6 0x184431286210c3219bc334824304920d842a78a4115be11ec552838105fe2bbc2bb8aec88f70a048188cc1075a33b46bd8d610e8e0ae419d8f971b7d09b612f847b0da6365433486710cda09b455283cb038e2b5a35acf99064109b66d782db05ae0a048188cc10cd220b44158ced1af6409c14182851ac2352465381d9049a065c1368c7d198e1c3481981530f461ad403146d384be342c23dc2810cd23f7c511830f1a06342468c847b203633fc45c8cfd0a2333540ab8c64861f288c80e8fe11b21097e33886110c4a1864334830f0e721ee4389872504be288c36986d5198240dc80c835d06620e9411b85110e6e0622288d037046e288c1d2901d203219c430886210cde19a47f3823d05fe068c2a785d9011a02ac4dd8511207607dc61a85b7187926ee3348a2d188207dc14846d59a121b4e12f8a231fc1097e81c830f0e721ee43a2825f1b2a36bc1248d49075a26ea12fd0391a1633046768281206235ec12f86d5061e1ce43dc872505060a146538197198e03c4369903b86120c8281cc30f0e721ee4392828106720c2c81c9037206235ec12f8dbf1ac236bc813c23f048635241418d949b7f0ce481b8281206235ec0408daf204e0a0c1438d95194e093c63e80dd198233b4043866b0cd2063c0c9802b1a4e069c6df84570182115416290359b8a11846e95031810e19a481850279b5e021c14086691a920c84126824918fa36548138ca7050a35ec0ef827ca04f033c8198cc119da065c66380f102a61a5c8139034a0730ce4685903794460ea2818c27d152f00a47d44a2b83a209f24ecc4270072019a4ddc6110c4219bc334854f13b2294454281f7137527661b5836513b207dc59546d58c22189431086190cde19a454b835b06c20dcc11f823718b2153c626856d18810c3e33886110c4a19a41c5838d061e0c2c184825f0da62a5c5168365066240646858a2314551b4e36a86d30a2231946848cff849e0934682828319fd1b4e6858c7d198233b48188ca7032e064c6638d2702a2330467681931a4e069c0cb8cc700ba04cc36b86dd0f621e4c3698703206a37c40208d6104823522818c287050a35241258d948dab19ac8188d0b010e330467690371a4e063c0c980fd194e331c06281530da940de6608ced019a055c36ad03300b6018c35886b30f621ecc37e86d51be2358481a8ca7050e0a146a4823d1b2940d60cb8117198d40ce0198035194e065c663503194461444515c3a50cd234244ddc36b06ea26ea288ca230ce2406480e8fe1074a144404681a31fce3642511c2d105860622288ccc1203219c430886250c3219a428882ff05d60ee41d4833106ba08dc51585d9144640be2db80aa8a2319c4336851119420b440c9902d9fc20f3a80eccc10c4a186433482d503120b447f083a9074a40741ae502b86160e2a814c15702a632dc0c98c948f6f1ee43db8f9ea04f1b543d986b2a03f340c2c48d0c9f6b03847da50178c0217724aac2d503120b441d49017203e0b540c482d10ce2189430c866d0cde19a41ae83a5079e11d42ee825904a61804070816d00922552812c46b0181408e15982b51aad408616a8258a03f0b540c482d10cd23df41d4901d846e1cde39b85d89acb117c6b2501b86920ea280cc0fd1f51405e80a82d11fc1405616a818899e334ac0d38cf0a0270d240a250038612400a637cc6f19aa069466c4d3d9a3a06940d38d031982338a64ec7b10e111a9e69e86a71939404633586691ec235fa657c089059219a413d827f05020744657500f87560b9a806c7a30e0134f614482851a79402e37990098f461ad234bc05f0d2d401e0ab81b4993301740598d7102750626391866b0cd2062464c8d659ec23592802c0d70165400e19087ad071540063dc87389fc33f841d24fff886601ea7fec2c907493f861b583a89a7319ac3348ff69a330dfc1b883a28313062464cc0ab0a221c8c337866d0cd6188430c85f90ad2179c2ad8c0c98df069c0d58cfc967b1c2c393cfe105c91a9e1418c9882e7011c0b941898e4606246ae4697806a018a0c4c0ab0e4614440c48ffd1aae162434b8d1907760e8c1b983650cde19b433486210c3218442fc85690bce31245768c5514562cf42b68309075e30f43a3854f0d4e07c439383208d2f02ac391851103123ff46ab858919be01742308083056e19bc336866901a6069c05986c70d2e1c6c2fc85e71f8e0b9c14183ab1a720e8c126837118de055c48a4ffd99be01742308083056e19a404482c904f609fc14080291f5234040d5869b1a323fee0698da38bce3f1a34dc6250c3211ec1ae83a883131c8c6d187230d3606247d28d649f9b1ecc35f4fc79f8e0b927d2c6690cd63d820c4c0ab0ab6062234fc3391be1026604280988d3702ac34d8589031219bc336866b0cd21a7a638cca51bcd1a7e60a85b70bf2304234dccc11f9a06240558511056e1c8c33586691aae340c02f8f61194a31c46bf8d8908c206b405986c70d921b2c34b869b0d3e1c6c37487011ff6089419c83a307560b9c2db85b31829062666080ab0a220adc391866b0cd23d8465281891b46355c6c48d031afe118c7e54c718186034c06b80cf019234746c18c711f4a32727e5cca51b1206b4041805f19823ff405980c301ae033c6c18c71086a3f2a7fec08300be1b24365869b0d3e1ba438082271ff7) (ReplayFast.packedGroup 6 0x372282dc4570cd619a416285dd1ec217c46f3845f1bb9412e0b181b6907f03ac04940098012412c22b845d08b220fc7dd504b801201fc02d866b08e6145c41f84c51f0e416a573c7b30ea9024e04482bf0181002603f805b0cd619a40048f831b9e35840d68f611b8a024c7c380b30d8e1b243d887b30d621d5421f83d1002e412c20d8ae6812719a416285dd0bc2024c2ab8d7b085a0ae417d4f838cd619a422d84591f05407e07380c095cf407c20942fb80b602cc36387b10d62019c0038f34812719a4044827b05f60302004c07f00b619ac33480bd017e115c6e781ad1ec211d46e28f871ba602cc36386c90f621ecc35e8755087e00240498d7b0883162422040938cd22b9c13d8ca70502024a00ac015031541966538ae71af5418e23480c0a0c303dc7fd50359ec240d282fd017205b374c16883a50cd619c43368f292059376e6ed86d6a0bb19ac289866d1fce148a82dcca519da373407b81ab02b635c60598d710269405e336866f0cd20b4480b483f8cd6145c33482c520921784204842d107d41663358dc91e52349a82bc187034a31bc693905586a60ea222ac08b08a9414e16080c0a0a30b3c80b504f884211f2826c05b203d412e02d800900cd4126335866d08e6144c06080eb208f039c2915045859e334a821c66d0cde19a416585dd204e1802573c2bf15cd410619c83a8a07f022c23280eb0181374e0558dd2a05300cc0494d2b819a033c8148d2aa07b4024386503988e234e281bc2e71ea237c2650c0cf018a3282817c66d0cde1802814cfe71b35409e338866f0cd2022413d827f0182077c06f82aea03f155c79a46d18da202ca80dd0110576334c6e95011952a35ea805cd7b0576374a7fdc05b02ae04d2689c25f203e344a7f7c58908853fae804875c99a719a4669495582ae25527f0c2831af53f5636380b299ab33546bd4fc59f8e35ec1418d489f7b02cc7e282e69f5f19ac334845f1f333d846e24f879ba60af46b04f839ec2378279acfd5044d36fe2c48d7a9b471ed43ce860c9a33016c68c4d91a0121c7a6b2c3d7082134c6066806b80b601aa68cc03700c533fe0ab80cd056a221a67dc0810106404267ac05b1b5533561598d9498c7016c6314cd38aca1782659c05b0072109c0324c878cd619a46b2488780b6321c3bb8705044a004c0038886990f016c35c86df1fdd31a62318fbc98cb321c1154c639f5e1b1a599c2c307512bc67e186ea8d3300640598feb0d312bbe16285e08ea31e8c3a84aed81f6404a573c0850cd20a5413d4ad78166120479a86c6954b0b142fb4a9581121fba520c82b07651f0680581b48f531f043d449bb80b603144dd4a2d82a633124ddc08f00ca402436049a781ee04ca4d2c2c30749099e04082668fdf19a43f749a3998240640bd499b8f76264e3da873a92ab016c06681a7036a04cc4a6cfc30de5250e3388fa901fa068c0468cc1205232cc0ae8cd8926f1d8c3a186c491733f9c682482d8396148a415c7650e911fbe0f282c704fd1a8e3bb86a28f831f0466c816318c51f060ad815918d11ea667a8d3102ae322a3b7c5f10bb91aae35587668e733e0c39c47658f561ea2393c6cf01651c2e6858cc119d91c26675866199823422288c76f0ef61f0223dc7b50ec911460a88322861f0c24191425f84be11ec1878661198233b43848d27034e01746ca85110ce219ac334818f005200ac07e81a308a235ec38587271ba61fbc22b846108aa37123f7c2b301023fea393c4750cda19bc33480c10bba037c300470b9b2a35ec159808101a614443358669017e11546e287ef059e358465481d90aae09a42eb870b0bc61c9a3f7cd951af60acc04080d30fde374a228ccc119da069c069805d0cd619a413f80bf05620b2c2288dd31b8a020c3f7c4611b451c262888cc119da01746ca866b0cd2063c0c98029005603f46538cc700fa032401d808f0d7e1af43d987b10d921c7438487ef04fe02fc15882cb08aa0b946e98dc50bd211846e480b31e5206bc6e747ef994e01f46ca8d7b056609a40ec81d51ac2352411f8dae8e6f3654338866b0cda19a41d583cb031e064c01480fd194e331c03e80c90076023c35f87b30e3a0b8415882b304fe35ea330c30f1a151446338866f0cd2022404282ab0fdd0c3e23d830f12aa341223dc25f0c4a1864334847b144614443308cc1206e3f841d2835d05e20bfc11b89a30bb240bc4cd466184be11ec33083a30e270ee4684466184be144423d8a230c22186433686690e260bc41dc82ff1fbe268c6818737046e19844cd857113491cde3348d01057232a42ab85b70bb2334a389c25f08f61b4e51183a48a2311ec511866919f6269a23dcd0b0c4218446d782490cde153c66086250c32090c1b0866d0cd211ec2888937150a0bd454985771ee22a52288c51105aa0c2c36a838a88f719a43108611049219bc2a786d3048618644a68b2b05ea0ba459b856b08f62cca36ac3ad1f0e1ce2369c2f107020bfc4d189930aee2692288c66912860bd417882e9074a36bc3348aed0c22188430c866f048609242a78adf0ad62b9c23dc56904db11d42ee425f8c4a1864334825f15e209b423d8a230a22330481b8fe1074a0d7417f823715da2b9c2ec902e8a2311ec136825f1a123f9c67e8a230cd23464127901b0a2222e223dc26d04be342c6d78cc105aa))) (q (q (ReplayFast.packedGroup 6 0x3a437ec0df0345188e06680cf0c463282350c00904be19ac33486fd1ba61a842c48f988d431a8415f8d7a93b30bcc06047ed8ce219ac3f649a78012344a3f7cce312aa347237ec0090ce219ac1628d0b010e063c07e84750df91fb6043818f01fa1bf637e80c08edf002406680c501a234b465581931a1d1bf606e80e703451b76235876e8d43002433586691a1635ec04386a08d93002433586691a1a35fc350c6a1031d002600480c3019e034436486dd1942367c04281890dd30b4481246dd8d92002406690688d9300240678d95001203443648dc90dba0b042338c708dbb1b7400480c501a21b246e480c30cd6188430c8669194e374c0428d211b8a162460a846701820bb460885b718151b7600480cf1b2a002406290648d93002406786c908d61dbc6ca46c98012034406280cf0186367c65582c5010a005623a80c08013002436e81890dba005422b87ed001219a42d882d1074a0ea42f085dd07560ce42f186c90dd240e411b80b1205a1bf43d48c871ad91ea602d90368dfb366c22f8da68dd3002400a86dd0cd2115c168902f0bb91b262d884570dd21bf436490391afe117c8168d888dbb005436e866b0cd240d236ec01508ae41146bb87ef002a02bc05884570fda016c030866b1f5e35846e7851720b23ca426c84c519da1ea407b8ffb0dae1b743d887930d621c0c03189770072155c6db47ef802a19ac3348d5920691d561b883588dfb115c82146e99b3e35d4367c2cb204d005600480150d9e0622364cd8305921b22367c0150fda002433482d107521b3c37e846b0bc208dc334801505a200243f68a2b0dd20acc36786fd08d617742f183a5075616c403f805b205a35b40d68fbc8dfb36fc6b446cf94561ba4159801505a20ea419c83a507561fb403f805b0cd237c438286fd0eee1ec4367871b01660b9c0d685e3134e1772374c01505a228ac3f686c908d6334c51580090fda005416886c908d6349433485e10aae40e46bf83a9067216c403f818700b6355c816902318ca3f2c7ec46c987520ce41d283ab00b619a46c180890fde3f7c13f8d690502074415a8ff2802b1fb4004807f00b619ac3348d3913b22a5466a80b30d921ecc37487551bba379c6e98f61002a37126f3d01113b137763f689d91b9211ac8224db79e56370a4ecc7ed1a7201fc02d8db71f0e02cc36387b10d6237244ec86210c3215a24eccf2b13b2370a6bbc7ed1b91356623a8009208635ea69cc1a520b231a2515c0091aee28ac0c44d258592409a515cd770fda00246cf807f00b619a42d8846b05a2409c1d485e11aea0ce42ab8cd31ab240b415c8da7035a31923f6c0090cd619a423c87ed08ae117422c8fbb202e3e623f6c0091bba062423c80090cda19bc6ee85fd1aee3e0c6f3866b0fda37747c38d7708f20024336866f0bfa01fc02d86691ba6358469285e91a7202242ab8fc71e6a0a045154de79aee11e4004866d0cde37742fe8de71f072a54692c66b0cd2374c6bd85e91ec234926f3c47318d219a43358ddd08f20024336866f0bfa35dc7b08f87017e02f403f805b1ba637142f48c111f8e1624140827b1af5377623c8ddd0012378623a90169bbb11e40048db71b7f11d469a4db78cd611d46db87ed83561fb26dbcd7708ea002403f805b0cd2358482182b51af6076482685e10bae02ec05b85e31f8e0a041428283194e3fe46a44d778012365269cc5e919d534d6336866f0cd24142692cdc50b123042675c66b0cd2306460885bb1819217e81182b91ab1110630085d8801319ac33480090582110422b8ceb19a6374c2308d2501d6030443185bd10bd349669c8ddc99d7115c22e8459208a3eea638cdc91ba603ac81f8ceb0181269e23b846b1bcd110600482c10cd631c422081ab20ae3f9c3f6cc690fda33b2220c44100120b041d48353067234d47f38c71152a269c8228dd299d736fc6e2444180fe016c63880090582406c05986c90f661d5454a866b0cd211046389045001131c600482c1152a31c47f383a91a6a415c19c835308ea02ac4d3c07f00b635dc15d80b30d961e8c36d8ceb134e055c6924db3929a06ea638cc7108e631a2638c009152a11d4805807f00b619ac33480b30d921ecc3aa84419af6374c7b084411b8931a60d68dce8013189430c800905860e941d483b906ba36cc6db8c69194a416a634c2c3015631a42308c71207e32946f04db788ae11e482e8f829b670024824906120ce02ac16183a5077219ac3348db71ec203ac6d980c10112217c2c48d76a0cf0b0c1d283b90ede36da830d04900120b0c1d28fe70cd619b4334847920ba14846008bfb10b20bbc2ee8bfd0b6a02aa824d04900120b0c1d283b908ce36da824c0bd00120b0c7f3906720924182833c00908ea02ac05e82c3074a0ee46ae82c3209211e416183a906723f9c336852120cd41a616183a507723f9c692506780fe016c15e866b0cd230045fd85bb18cb31940595061835a06946994fef857237c2004c66b0cd200246e48fef08ae1dbc81a4fef8012372403f805b0cd63fbc6e7905908d206943b785171f0e131405986cb194a1e8c67686db20c13fbe0048dc901d601fc02d866b0cd206b4833876f1f0e374c05986c90f661ba43aa8f611b8a36fc06082bf1af6005600a8fee9b7f19ac33480891b7e217a3b7c669058a1dba833c00908ce) (ReplayFast.packedGroup 6 0x18cc19843378c660cda197c633065d199631786648cc718bc33146db82d62bb236bc64b1f191b3e1ef8f468013002464546cd80123202363c00918e91a9e37981b68d47059c390465f8a7a00ba30cc28f0e5618463cc87188b170e54153443d8c9a197a1e6c5130a2a129c27e43c5879a19dc1e242658e861d5a113c7b10dcd02ce6d782650166089c6e2425f80fa0324144803d011d089e66080870ce2184431286190cde0624123824d06c2089c0c98179055e064481883351b2a1a9c39b86110c3219b432f8384844f33043638189030e1c2c6b08d271b2a35240d380d31f52074c15a8083030e097c01580ef01fa331c020858b1e6a089c21e86a28b17020c2ab855b1ba611d4793858b1b911a8e00c86a30e091a6e06980831be61a6a365c0870c451b2616280148d8f017402f8cde84db11d42f040b38166002413646bf869a05121c3c02d07f509b663e82471b5d02ce0598d0a84c3022478d40b384ca37140598261036235846ca800918fa0e1c82c826d1a9209346d7426d88ee01fc2c581ab04d9162e0e980d708b20ad402f86690d363cd436385570f62175c2f0871b0bc60b2c7f082e4870f358403f8c691b9e117c6d7800918fa038430886210cde19a40bc824d070e11046e185530b160224165827f086a007c03d458b9a923654338866b0cde35ec15382830a8e25fa220c04b1e490e1e6ca800918fa09346a481d3056a017c336866f0cd2372406b8f350aae0e1c1658440870f365406b8d491af60a0c2f58fc6816709946e280b304c3374c6ca86210c3219b433785f90ad2179c67540b39b5e36546938d6100be02cc23b8260861b0b2c2f0426181a606943358517194a37342628ced01ee05646ed81348167349c0d2807f1b9e117c130846b0d9e002463e846b1b2a034c02f82b501661b2c3d187011af60c341268fc4861b0ad402f86690bc6175c2ab897684c3349c0d2807f1b2a034c02f82b51b9e117c05986cd0f261dd436587a30e0216c4336866b0a4209845668c010a0a190434187bb0f6a1cec3ce838707123c0c1868224870f162c1c384a10c191a8602f82268d3f1b34059469b88b2401234bc04501b23512330c0eb1fd1188e075906284db32946764265801231f41278dae84c319ac33686690a422fea0dac2eb0181063e17680c0831331f4004c697036a062416683a507520eac19c8353001209847f38c6f031e11bc3f6426180120624130869680131a5c132901d03121a5c004872304ca021c16683a50cda19c41d48347079e070c060847706a606d467381af1b4d0026132869703120b341d4835306720e941d58a951fce1fb4004818f08ee02aa132c69703120b341d48353152a06d43358c6f1fb2269c7f386d683133e9413286610d2e09b40c44009836a002412f8d3d0b1233c2136c697198219842d882d1074a0ea434d83ab0672063c23b905e831f19ac043818f01de33040da826d12aa06bc699426d99b206a467b42658cc206d404f80ad0d2e002402d86691a02341413280891fbe0b2413f8281074a0ea40e88d8c84cb00240da809f015a1a5c33489a71a060b441d283a907560ce43d485e304d9098681c8722836b3e9434b800904be19ac0da8a95059a0e941d483ab06720d4c130876f1a561a7c043818f0c4603bc7f386dd0fde162405542618d2e06d416683a906a60d1c1d28a950ce219b43508261010e099439183cf03861ba46f0869684cb19ac1308087031e03bc34b83a906720e941d5800904be01847f3894313461fbc13288b284c31a5c1d2800904be19a44d38d03056609941308d0508ea177417782f90fc11a8634b81b5059a0ea41a383a500b619c4335866d0d42021c0c7901901de1afc1e781c30182115c36d80b30102020c36446db8d2e0b341d483470672016c36587a30db61bbc51681328ddf1a5c16683a9068e002438446bf8cd6021c0c780ef0d2e406416683a906a60ce41d283ab152a016c7f387ed12861fbc05c8457010225040598cb7006a318a350c697036a0b341d48347001234220dac6970c4a18640da869f1982188c4d28b3307720d7234fc0cf019a1a5c00488b919f906d634b866b0c4a186433481b505620e941d483ab06721a7c0438cc1031e1a6c1ae802901de0ee413f885f0fdd1a7e34b82b1074a002468082b50e2634120dac6610d2e06240da84570d3e021c34b90190cc20b440608a2b202d06d634b869f144619ac043818f01de00a4660869700b619a41d283a90d3609fc1d5833912861fbc04080b30d8e1b2c3d887a30dde1b6c0da813319b11a7e3308697001234146868d010d3e117c23084591a2240b4687469f80123434041869700b602cc65786cb134e340c3d182d10e021a7c1d446618d2e0024312861905860e941d483b90cc20d7234bc0090cd619a46858087031e00ac34b84531b891a5e004870b1a1619ac043818f01fa331c0a986a10c4640cc12f80830d2e358454a8d7b19aa16246e986bf19ea06bc0d38dcf1a4e1b5e23b8f291a691afe22b90448d2f020c004870b1a1619ac043818f01fa331c0a986a10c4640cc34b86b30f661afc36b81a71a4e064c0488ca68daf1a846ca80090e16342c3358087031e03f466381530c461a5c35887b10dae1b1c15a808301de016c059813508ae117c26285171b9d30462f4847e9817122c3004a2b8ce2)) (q (ReplayFast.packedGroup 6 0x3c163a387491f2e1d947825067809201ea832c57b0aee2dfa830c5710aea15b45bb505f8f6e1e9282ec5290a91416e4158f06a0b338fc0ad8e26a0af11342d0505181d2036c71e504f8b122552756c2b71d591c463a18710a09b159411d504981120b24060504581e203dc714504386723f3a81ec1091e5d40e605b83a69ae301746b850378c9a40d63448f70a06714e4329862ca06302e405b85dca05f0acc0ea828304d13f8e7f182e4a05b040c0a6502988e6105a7f7c46d1fdd409e188839b06610e8616483a0a04703746a2501d86061d22766c2630b6a3b3280dc3cf19ee148a80bc2f1079d40461c086e8a017048419850058d1619fa7fdc4a709f13fe62da86829fe7168c33f4fef87be104a7f2c6870cfd0ff62d4860087e70fcc01083fc9fc30f641fa4fdf9ee2186c2a74fd98e5e0c827eac21706693f2e32a835a9f8b1a3c17f85f89f7b0e4c10983369f771a4428d4faf8d1a19fa7d4c07903093e96346848b0a453e6618383409f0f189c2a7854d00ae0f6c1fa4f83872619fa7b4c31106653d1e27f8f9e9e8b070428e4f438e7a0c0c1874f3f8caa05041ad4f3d8a62166279ac1c707913ca633e86770bed3c9603c84389e3f1a3c17f83ce9e371e9c32e4f198a6a14cc0174df39be21482415c82b075d37c60e280c0851b0b741464de784260cba6f1c5310a9d3786184838e9bbb077c13c4ddb8eca19726e7c4691b9b1244060439186160e426e4c2c90751371604280db0181143e23984d309e607142874dc381d2418a6dfc039019e109c0334db78a6e16626cac0c91b2914362868daf894e13da6d3c0b9016e26ec29b85dc99cf023c67381b69b3f129c28384f69b3706140a24cc787ae13646634d95807e023a66ac5a519a9255614181d512a936360288d449b130ef40e7465f806e019a29fc53f0cbd360e01580ff020210646bfc55f0ac618b26bdc0fb09b2051a6bbc2c3060935d61f183e10c5935b61cd832e9ad31f9c3504d6180a235663da83f49aaf119c2094d499e8a146a69ec339028934e60e98d190fce089269ac61b0cc534ce188832e9a5b11cc20c4d2b88b61d9a693c033012134960268d449a4314640e74d1d80661084689ccc100c9344635d8d0f8e461202686c7310759342e1dc83a09a1314c42a64d058bea17cc33f4d038a4e1522680c2bb1bd533fe06e804f053e351267ec2c30cc133de16186228e1b0754134870d03f9328665085de99eb14dc2cf4cf18b960302676c7430e0d33ae2ab841299cf3f343784ce388ee26ea66fc2b50ab6179c2e34cd985a23d0a66ac5310b3d334e4c1822a998f11cc20847eda0123f0c3f6806499831acc65bcfcd012132be18483888e1f40ec3d683888ddb09a438786ed031532ae233841099530c84653cf970e8e0eb2652c467092932862ee855f0b3d2cf659e86a0991713f428b42a3816e0e92150c2a3054219fa643c3d707e9320601683f698fb10bc0354c75a006045a4a6c4c9036e253409a4c71856a156c2f38c6f9ea61a82634c0290439319608e8203005d318e1bf83a695e304d4578818a98030f5c20c4779819e0a143bc4bfb86720e8259ec4c50aae1062576c1e304392b3680480668f63033c21587b0952b06ac516c0f7031528ae319862f0709288e34e872493770b442ef49a788ce10624d1c5a7054d25de1688014855300ec04742a5855219f4152495585662cf4134494381b635124a0c029020a0cc410e48b985a20302459c3ab07410fe61eb83f890bf037c24b47ef8dea06da3f6c4df02691f8681e80668f731d2c1d747b587ba0f6c31647b3835a1d9a3d8c5e908ba11fa3d5c2d1074d1ea619f87a38e521c923d0c6871e751c3637d870c8f3f03a424a479d86be051a3cdc32d0f33014c0934797844e062a1afc65506b10d5e1ab861f06bd1e560d68de28f2701f47f2478f80be3cd23c6c05f18c91e2602381268f0f0344827478580fa26ea3bfc1a71ff51dee0d38cfe8ef301f48144777857232a2033c05b00cd018e02d806280d3016c034406580b60192112c05f044909a60408268831701fc0c5408f80fa023a114c05f045108b602f822c8457017c115413b80ba04ea09ac05d026904de02e81368273017409c413380ba04ca21fc083087d024603e80908887020c221426b810209aa21ec62f08791dd63d5879e8edb1eac3b647358f561cd238ac7b50e2900663d180188edf1e8c3c246fb8f461bea3b3c7b11fa91a563d886948ea71ec43c7474d8f621d4a3a5c74d0e951d063a687408e5f1d3439746e58e9a1b923b1c77b0ecd1d5e3cc878c8e9f1e643bf469d8f721a723a1c7430f2d1cee3a187888e6f1d0c3bc47238e861d8a38cc7770f291c4e3bb87868e171e4c3ba46f58f261bd2384c7b30e9d1be63d986f88c1b1e84306469d8f36183200cc69d00311a5634a80188e0b017c7f7449d81121272380c0891ed1199e31786668ddf18bc79e46e98c5e3cfa373c0e51e3d1136045844c8a9f18c42a743338c660cca19ac6330669113e045844e88a7022c229459b8cd2166a13fc08904fd09de044827684f3022413c427b811209ea36ec0891e3109f6044827c89f319ac27c459f8cd2167a27dc66b09f513f633584fc89ef19ac27b454d8c6215322aac6310aa9154631885508aa718c42a9459d8cd216722d0c6690b41166633485988663) (q (ReplayFast.packedGroup 6 0x10428eac3d908a52dd68ea85770afa2dd28eacc3d0af62e128e9c2dd03ee32a28e8c7af1e0d473e2d885f8a39b0c1c7cd51cb8a6a08142a751c98b5242fa8e3c32520b94716118853b03dd470e06990fca3830ebc8738f849e373c347c247b58ca61ed2340c5bb0c7e1a024bec3071b463c6a49ec93d12fa04bc44851bf891617ea8d1c6752345427e17f83c6864b427c1924aa5954a18028ded0e922f52bbe5778600a377194c1ae4f8d8c9a3e328dcc1f70d6b1ad478351b7860203023bec65d0f4e1df47cb905d09820c928dac687218546ce2758f06831f0c040c751b185fe302a8d7c2d50bf546b60fb91ab860e0c82865c3e5219546a62708bd6a34f07dc19251a5891617da8d1c48b0a35468617a82a6a33f0b54153519b860e466a8cec4650a35464617a91908a830f9c2a0519b8ab60cfa8ccc46508e217f28cbc465089d4656245917ea3270f7c236844e8f731ee43e15191841e0a9a35ac3070d6945c605b80b922e1463e1878323060e28f2880d1010cb946362bb857b13d1462e17a85fa970f15dc2bc8b869bb71cf431b8ddaa3130dac1ab51878322147a8c2c02b0042049a8c1c62f0d1219fa8c0c4a9005d2906520865ca2ff1a3428d517d85ea0aba8bdc6430d0545e61f38454a2ef03a40cf51758f5a32ba8b9c3e707b215320f6c1ed03be153a8b8c27f005a11525b5c4eb16d545be2758b6ca2db3dfc341516b8b6a16ec5bf51698b6a16ec5125101a2021e9a8b3c4ab0c59459606b8ad69fcb18bc7f251638d1a148217bc2f7055d401631790049bc337843d6903aa0bf417c32e5107a20e3c1a3dfc7570f7e1a0a8b0c9931e05457e1078554a2bb083c2a7515b80f205f28acc1e5058e09fa8abd02b22ab266c341511d859617727d1c6431f45339e0638ce698cb0844632494d835225324a0c0fb12811e4e0648792a0e711c48394e5581a64472723ce551c8d434603e90d0a0970334825515388d214526c1c4751b0544ce31d9132a26302148984d8981ce36228a8c1c10a3d41962b69064a29f032c048514d8586407a605c68d181534760658d1c8f0b00cc3c2500b8736402a88fc03b223d43d634790f4a09b0b3c8264fbd86ea3ef27fac07f0cd219ac0418ff49e7b169479e50b7873242da83fc68920fd430609090c08dbb0b1c36e514b809e08728a4d1451051451e12785faa28b01fc0408de0a28711dc8a0c2cb018144fe0fb828ea27b0e0c79d513b89ea168289cc5310b4a153a89bc471059616542ed51358aee15c456e513389c2128426846458c8a18ec3208c52987315e42b9857d18712e062b585790aee2e025b9cb7920c22dca279c10b09e544c606c8cd88f6b18b43da912f8a7600ba896c3d7195541ce2ca9072893b079424e512b8086107c2a383eca25311bc27a8512a24f040c8095109873a1a3488451258042433418881268bb3077411d45d78bae02fc2ec51238bd62b5a357c6af0d0144860d380d31ae1447e0638090a23b0a24047511b8a0a1cdc370511988f6130a88bc1d3044944561318f02a22716dc83651118c761972887c0cf056a1d9c6b886b1000a018a886c1d90f1d442e2ad90de8fef0ae43fb471d8df21c72884c5ab0cfd441e3d38f971ef544163478f1ca20714bc2a751019f2e0c92737c1571cdd43fe31b8680a1fb074c8715075835641d287dc5a3089d43e62d4854ca1ef0fb438486b2a1eb0e5417c83cea1e716b433f4ca9860e32a2878cd9105c943be70e81591c0d04ee1168983027543b61cb81cea1d73e14874c3ad21cf1d2c3e150e59f2e0c8a871c2b50f1d3e060d58f80a1c3042407f819ca1bf074c15e86a0959b2b343ae50dd808a036403d50db9e92104a86cc4750825435e29b85a0a0ab0b3482a50d5817202dc2f050d387b21132868c2b7019237aa279c4f31e5d433e0d580f70275433625490cb87ce18b20b3c167028d17fe27a8f308bf717ec33a85fea19306ac07b815115e1431e789851aa18b19543164f4f8d223d3a4d3c9a70871430e32783730cc543061b39026815719a405582d10bb1349633e819f1a4a067285fc52f0a993f862a7854d00ae3f8285ec3ef07e200ba85dc37b00f2060267ac08b011233d285cceab1d6e162475f4fd98c9641e23c1cfd90f0542de04280890b5a085c15650b584160a92774c20b066d35a66b4806690a74264429485987260cba429c85321162162429c8531dd213fc42c90b38116021c27d4ee9898a425405e80bb0752145477450b183960f3a857c079030542b62d4867ea10f02140439086a157167c2d085a30bbd42a62d88682a14f3e5c18750a589de428e0898f9aa1431ebc32e509f8e9e1caa84ec085010e068284cc397010a021c84c4e55850e0a0c72a509b8f4e3e5c81d4e479c8e0a147525099838e067a84bc6491ef142561cb80850046006c043837f06ea049c0d05093870641fa848c7570e7d423e31e908e9edb3db43de508da11a0d02847c3410cba423635687ae9f0718cc7c1508b8116021c844c4a709f9421e1cb81bf033d421631e830b2101420e31e830b1f01420619187250e520d0283fc64d0cc541f63ba87bca02f0e5480b507b8c9a41e6345866283d707ac0f6862ca0ef0e7404c507581ee35c2839cffb08a941c6041845f0ecd41be06e82951a8941b631f8682a0d711d420b4293857e0a4c834c1df04ed) (ReplayFast.packedGroup 6 0x1a3430093151e55352627584e116b929461cb81c703451b2e27f851e8ce34c3c7b282ff0602363452891630ce24c3417683010d1a16a431886cb2626153c314861b1ab2006c6a4516385da0c047b2916307ea009c98b51638382006c02a819b22c63cba528c68d0b5218c433f86211fc229426a4cdf109123522365c5230a3e1b2c0cd53178d1a07042918dcf0a3d458e06084890a12458a98ac5a92626440a987d30f2627085464353118a1a0302987c5a91f0e440c2a78533173a3fbc97384f68a6b14d4103854e8f33068c0cf80fd0f314c3602a8126a43b0c647974beda1164b6401746458caa487210dc64517d9082610d82089d8b0e6c0d1819f023a3b128b6d16d20750656283930b032a147a57dc4e109d62bea985c5071ff54c2614183aca60f17242cd5167850632ba764c65122cd3b16043802e9d871b749804ea78cee068a751c5a90a9d3a8608f80589c9f3b2476d82851cb9391e7238ec31c9e0a247504e0981163822732c6770bf1396633593069c9339247628e59050e3a9a729cee3050a3992724ce4905060a247294e499c920a147515307a5624312982c121039d4c0e1cd811d031a0682904c61d24114c0647b86cea51f063494752ff857e09ea862c4a721894bf647b84109cdf0afc162859a9bc739bc6f152fb857e09da97cc26307114bde02b854ca29f00fc8a752f583be09f2739c103028939be2d485311fc24b8a704c3d9005d114e229853307b2154a6f1c5a91bc538067048e731cde3802979c135001e1d9a744c0f1026938267078e0902ba3a22707c15102a6383a978c2c904fd4bbe2c48268a5db0f9422652eb828e0d72354c6a906414a6e3428f85253508261cd8208a5d30b442f052e788e6104a960d2c113594b963218f98a5c714c42d48f3d0b3e077c95d52e1a1820c443ce52df8622431296ec44b1e791e763ce8356a5b7355c86c85faa5b312bc0c692d7241613f296bc4f709f2113c0c68f48a5ab46ac3d18f98a11b18dc8468f8aa5334a6474052cf84c64a42104c209256a4b3a969c653256218b2968c2c10ad14b3e08e8330a59b0f5c95a4d9b9b3605ea965c5a904fa4aec79e52c99dbe3aa41418ecaa58f0d74962c1070c594b0e9588358a58331641318af6a57f19548b352bd8a9e18a419752bb8b3e173413b52b98a9e18a42998535066a4ade08e802ea56b0c4c18a802ea5630c5c95852b3827a05f2958c319005d4abe2348494a55b17842fd52ab8d1a3ebc2fc8f7d01653c4631b8f108d5f18dc357510f80be443a528c9a50165293e342899b0719233652885bb149d230e46188cca553195425583190c594a9e79781a0a53b4a7461952a58caa3e82951c14106ad4a860908336a53f45541c6529d89d62dc294dc63f151d4a6674981531c3d4a5e39a87bca52b03fc080862ca4bb18dc92e529386320d620dec1bd01814a468ba903aa2bb14c42d3915ca51f12bc27c4bed8c722fb2946c5a70cd23d3a945c1c11f49230e27084ef118523b627084ef11d942be0e0814106e242ba5adc1b10a45137e26f84ed09c62d6a58dc91909c62fca466cb1b09c62332934c02324d1221627084ef11092d5e27584e116ad23de328856891b340b40be44df91b2137c47b528992f6138c447493b825e24ea943c6370c762fd2942c6370c7a2a6a941c56d0aee2892940c1a324ff037c6c6527d8d12430a93dc1c10a4549e6517857913d549de12c906704a549d62b78c4ea4e70dd478f527189fe3e127dbc1b11f6d1df631d877ca4df194c2b4526da49e0cba935c0b71a8949a600d81272139499e3de917aa4cb26a40fb8a2ea4c7190c930c5b524bf0b748ed525d8c82190c53950e7a1ce1a0a92dc7b922f540d63259034a4b30fac5a752578d1e0bbc1e752558af6273a929c6510c5a44be29c912ea4a307dc3be45118a22133a82fc63720bd427e347909e8f071e0c82e4a2383ee0c1c511524f84060844017524d860e190c3ba524b86fe3c7a903c655240d40ce2549032a38f1d3435e497d8c7a25f23bec77d097612f48e352498602123c2fd524789de138447752458b6a46f2921c69f0e161412920c2dd21d1288e3248a23235548fe0fb8a00a47b0c1c0898322a477061c0ce4c6980a631a27ecc3811fb148e61be8664a46f0e0c33252359f0a3dfc8d552338c82190c4da47bf8f7e48c6294858ca3e747cc27e501da03a0c8a917c30504a948b60b5816f033948ae6ba8418a45313742398512a44f06740cf9225809a049a788cf110cb9488e1bd900aa4430ddc8054de786fa379a90fc2130aa14876254862ca437049410d8334a433250c90bc0510341485685e854ca42716d48bd521186e61992907c3f10aa1483616d82d70d3d482e237844ea413129c8ec520786e23e82902c52f0aa1480e2d49102a40316a42aa51ff86fe06124a1c19d128606828fec01f005a0fd28fdc04b04a91a0627f8680a3f308542aa4b6f96de240a469c4eb09de234a5b7c4ed16dd47de10f91f5860e18f419f51f388de14525a9d1f309c213ac5a951f396de137c5ee51f18c6e18f431c8a90a3df051c1ab51ed8a6a08142a94fdd816a073c7ee51eb833a068406d81cea3d30b741d651e7842a15428f2c3d9089d478e31b8f9aa1ff16d487f51e18cea198a8efc653046e14bc2b451dd8b523f928edd0e90d0547662b491d788ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19f430040199f8600642518e8891b30dfc84f47e582264392355c509233a13da1d9c14103050da63f2896512de0ecc4b685770afa15c44b4895312d618c429786ab217e154433781f1040a08541b48931046e194c20191e7005e4b1c1b8938086d325944b783b312da15dc4b4857112d61aac297855103e24de41b486b512491aae4b2896f076625b42bb89690ae225ac297857d12a64de48db89630c760da449283e907e224fc49886ab110601e44b381c1060e1ad47cd81f1021e153c33e88d9128524fe8db896312ca25bc1d9896d0afa254c2bb896909420fa42b8896b0a5e18c49bc8369124a1f9432991e70866002431691110f4e1e9423d8769098644cc08981291e2e220a1d9c96512de0ecc98a8952876725944b791b712c64da4441893f128e3c2c3d7874b12ce4e1416a83b303623e929c2c967091625944b793790bf616c47888970a1e3033c8788066a70325944b791b712c6220c1b4892526f218ec9bfc113220124fe1b4892512ca25bc9bf9379236e258c9c089690b5215540f891110f4e3e5c49f538185fe0da4492896512de4da444191b712c615b44b58f0b0f4e3e5c9c2893106d608dc9c08252a70b46dc4b1812f06d22494183896512de4de48475383859e17629c0c1f1127f40ec49f4f95890e3e529bfc96512de0fa49bc91b712c60da449286ab11064da68db87e526d2259a355c4a10226130c3559110a6fb12844be85450d690e1e02b838704394dee0df839724954de68db896312ca13844b7536980f21a342458fa526d2146c0e4847301824b6c600537789164dd66058aa50bee0c0400a5373881a4ac495251b7a36e25944b789530afa25b498ac57b12d215d44b59315239146de4b2896f236e25b42b8840912d546de4b2896f0fca10244b5856d12d210144b385a9232b1a342458c0b154a46da840c45908fd25964b28963206e259a4b2c96506d224941c18373110624c40898649060e0e0c441812f2101379e0608d358b9e15a24b2cf3b0d12259a1b4c36912de0df44b289691a6a1a1c4b6856b0dde25aa69ac36912de0df479d496586fa084c4b2832f0cfa19dc69a854e92cb187c31486630cea153a1b4c7e506d225ac2b685750ae225a44a9896d042616a489c8f2d23960fc41f790bd25b225921b4c3691bce25a42bb857b12da46544a9536f846a03029b6c3d707f54dae21a8258a32b24c49b5865112c646543de876509c23c1a9b5c9310c7a4dac9b68f070f4a3c34394936f0ad2087c99e893ea6df16c48bd8970a6d724c4292936d1e0e1e9c9b5863d0942368c185893ea32b25c47c2896709fe46529b6c4e126d710244b14de786d224c431987e5042614bc2a892030a9e0fa44b6866f0cfa15f44a983f107de4ad4197833506f6043c44184ef1e0e1e9c23d84c3093e1284316865112c50da69b5896f06d2193c33186771a663e44029936f12da0c443f28de712d215e42b5895312d6100c11b924f12820d729b5c31106ca4db49b5896aa6db0d9418887e50ca608dc1ac835d26e225a42bb857b12da254c201936d0422493c1cd8940a6db3d7c9b65371842614bc197867d0a9d4dbe1b48f8ea6db094c17683a4a6d71f942b685750ae225a44a9896d042644e42d483330a9e15548e590bd01fa0f9c4b25369891610e21f3c62709f213f41f3920aa0fb41f434253678c56187c26e488989de2222944c88525111dc6282818b1fda1dc29b2c2370ca64d8e29b8568a33346642e58598a6bb0e4c9ae53618726084c9ae535f889613da1b1c3631f214d761b18d32a6b7015c70452d58c864b527b6c6431eda3e12608c0d718214d660729062a6af022416380c0a6ab10c4663535381e606940c54d13884a344a1e0c1a920950ede1e083b70cfd39a60ae81571cd14d46298859aa6934d243a3534f819e019a9a6c63b1f394d2e35b8064a693264c9a3c30907154d160c3902aa6870ef412c534182a20eba99fc3090d394cf6185833ea67716ac34782f90bf14ce60f5827e9cab00ec72a533782a24cda983c5a3260d4a861cd92a0a4e70e4c939521b8736486a154c0c7055114d62d6853482cf03ec0b347ed82aa1fb24c3c05d130d3e060d28f808f2b01fc3ca5337834e3a2299ac42100720192999c7030d6e018c00386a0a0eb01fc83a53318b92113a7c4c0491f11396e1428e5aa65f011c03d532d846a15a2995c54d239642f2994c0e500f2125a993c05507e94c9618a8330a64703a4812501d858a407a5b5d01d075d2bbe57785f696af2d5c2838b6aa57b01e40a08180a3cf0c6418b852f080642f48f392b09cff39fc70e81531d210bde04a82f68ce318c42d486710736084c95e854f06ea0dec31086291f5e486c7ee92b8a64316ec77a531f810e022c27e531d8602094a98dc14306b94c661ad823f06c14c5e95892bea627021c04583cd21654c3e09e835ca5b70bb42e885fa9ac30bb42e685fa8ce316a43188671073a083c17a85550a9e0abc31086290c36358296bc653046e47628f6c397038e3c7a7b2c263195d3ca62aa854f0a660fd2702c15d02a238126abc6290c360d6a338c5a90ce247242a685331aae4b6a6f1c2330749355e2d486710a9a18843188f871bc647b48fc91c90a663d947d782ed082a355c3468f290a36142c2f051639fda1aca7b2cb9d25b24b5c5f68f490a2919c698785a90ce2) (ReplayFast.packedGroup 6 0x50b2a17c45d1c8550b60688066a85705e471a54299c66093c71a542781ae17ac240542585060b92388c34d1c6909a615d82690e22171aa11c3471c695086040910ca83f0e84718541d85061dda9acc0e522f31f6c66c500f89ea3d822e2c5e70ab61f6c15a8cdf0b8a115c22e846308c238f47208e3b22f2001c0ec8e310592370c9ac8e2b1bea5074033822b0d720ce4352900f074d45e61ef8e410bce156c2d882b5043e1a84383873b0b06507c6fa84351e423c9c47b8e3f0a6e2d5c8bc541f8e0e1cec2c18f9f0f861d2c806871f05ce0ebca0ec7071fe21cec358858300d6058c82f541b8bce156c15a9419010200447188c710d420b24140870704f61d0c2c385c6a8330ad402f878f1f8e07440ec82810e0238c2436c55b1ad221b2a0bc46d0bce156c15a90491c621fdc3838743282b171c2c39192a827093471a53f98bce156c05782b508da0f7c7988e3727f2412471887f70e0e1d0c2e38587089d502638c8760a7f30f7c23682d50fb6087c64a8c9327f238a40d281ab035a38ac7138e4109b213c48999409028e052c00e92d30a6e0f9aa04c0e102de09629fcc4f51c8206bc0d48e271c5602dc3ed81bd224e38d29b1c0ed2087336471b4d69800600446b4458f8aae11cc2b28e2f056a1f6c9978dc3018238f40708df5085a4d8c71d858f20854d8e041845905f5163e070858f0871410e23987db265e03040708df50aca38bc15a86cf09b2389c82c88871c6e410c71a532f85a238da2c7c3d7192a324c905858f1c6e0b441db83a499db33b43504fcfa65e38ac7e78e36a65f06940d48e291c824c4e26c902ca46f0b441d44cfd82e238d2133c7db0bca179c71e8cfd1c6507ee0ea828303f6099c89ecf43268d42261ce809503452dbe4698b6ea10701c421c50818b560bd49fc500789a6135c0f44ffb9ff63cc2743c5d904b5383674e8e0d02b63a1a7e5cf071515399e0ad816102c6399a4c7c0cd200d2226444898e9ee74ac47e54acd81a22b348404f6982ae04e2762c8e1022627d2573d0810b121d6c573844290db0af417d485781a210ac2408feb00c9211e2e4936290870394997483d8d0e44f241ccfe107e51ffe11b82588fb71ffc3ed839b106b048484e480b86ce3da23ffc08b010e20d40878845211221b43ff84e110851ffe3ff880b10d920d641a884703821f6a41ac085010e066a410c2dd271d206e7838f731e051f6e3ed8085010e3b140cd480b90424d3442147d389de1f4a3edc845036221b405e80bb0116009c01180872166422c27e84ff028e18743159239038e0e943ed8361046e10623edc80b107a20d440d87db10ae04bc841480b9016470441c4ec5810a009c011801b004a3b14093486da82648dc43652398cd602f49895237804e48dc05e8419087a504c345864d247219dc7ee52399ee2199433b9415213948de7ec92370c9648e291bc64b246e5022a0ac085010e05d40cf5409a82602d404280230036021c0e79408a82702f4013884f206e40d420c541185ea17e2a07c5a719e950361098d6ca1af022c04490d69ecb40047b24ca199421672a05c1531cf95026093819a96d70c245b55407850638caa02ce2d0a8e38e2a01c0bb074942ae05e80bb011602248555401a0024d1a9ffc02d00560c6a9fec20b25413f962d58fe4a7f702240458cd4a7f30e6410582a6a1cf439c1d753f78ce6148a9fac0e120cd4fce33986790c014fc62b6890ea7df1fa409b53ed8c6218cc9f5d283143615c450e53e987761eaa9f3c0d1019e36729f2d0530ad1076e0e981db06414f8e0e98228a7c311bc23b8598a7bf037c9eec465092d4f269e481c527ad4f6e1689322a7b3071c28f53d78ce6431e86380c0884b10942158dd4a7ab0ad4350533581a24cd2925c1cb24954f4e33986790bf14f4631883f2a79f264c81540158ce619e42fb8aa500294f361f98c7ea79713bc46b857711a9431e28590c6a79319cc9e3cf130a454ef631884ef27864ddc9de8907278b15c448453c389de4f042b688fca78313bc47f53bd8aee15b49de53bf89de24029dec4ef121d47fe0df91fea57b0dc495e53bb8cf6068a9dcc2ed046609629bbc6730cf24dda9dbd01d0bed4ed627788f0a767174499141c98ce612340e48522a763194c1b053af86120e3e131838ea75b169c9d5c5370b35467e1ba909e88ab3c0c1d6825d233d0f961f284f108a94ea694a802e9903007c64053a7841e16b42a75317a62e00ba80ec47720394e96129825500f20e129d1c47708de36da9d0c4a725d936466c88d18a73f19ac33f45118c82144434253078a6e4c1a9cec3651a654e6e2e48db6a73302241659322a0ef066c83b819ca72f19ec0ce50f780720f4c87b9395818a019a9c9c2cb04fd4e462338416a71f1b54781538d86d608dc129538b8e6a1db41a0860b09a14e2628d80e90a3d4e1e1c9832d079d43be16885dc9d2343bc0b181571d214e1607b8134a7030e5c0cf537983d609da8f2c28505660b826c8cd9105c139a6218912c9c0b00cc0324dfb88ca47924bdce691c0a37ea49dc88f127625ea6d9c1a726f236cc099537982a238d2908c64f24214da61ce85a723054d463448522a62b03540db51b78206051a8cec0e1039d44ce23683df083142fe2ad90df0e0e1cec2bf49658b523f124b1c5a526a10d0e02e805f0685162e2d5858a927f)) (q (ReplayFast.packedGroup 6 0x390471b835599b209962c48e42820f008c2b38e2f04ca0d5472181071c760fdc715901f1c664fe4011826501820fdc715905106aa390c80f8e330bd211740618e370ace38bc0818e2900fe1b44a0c43f7820e38ec1aa8e430046099406080c300561b441fb846308ba40fc6d98e411c7a38cc2c384d919561a6c8a946d186aa390c2b3855b1c5d0fde0818e29034a159c71783551c86156c2b38e2f020638a403f82670046099406080c30da238da083ce37020e050c1d4410786aa390c230843b0046099406080c31c6e159c71781031c52041c133802b0832155c3c78c8b1c810d5671b8107020a00ac64a8c931f9e0d5431683a902860fda1aac3551c6d3f3e1328e37020e041464a8c931afe4ba23c7c07f035a1b46820878c87ef14dc86c435586aa0ea2132c5671c5e0fdc1328e3103b2115c0818e2900fe099c23984751c82390c0d6855b0f1d0fdea1f8fda84cb38dc1328e3506923f3a132c46d020638a42b38e2f08ea38dc014827f1c76115c03f826700be1b441328deb2012161c79e84570056007422183d31c720fdc20d84331bea3f440354fdb88ce38f27b1c1050206118c2308e411c763d8c8994db38056115c22745678e22041c0828029192a324c11d85618ac2159c31642679fb636cc64a8c9304ce38ec2c893631c8516460158029209a15942c88319257d4d8e9b18db284cf36cca0b8266a57f4afc86c4fe9804603947f442679b660ac40118029209a390c15b8e371c66099c330823d048a38f47168df5085a00dc5664fdb9b663f6c7219363856e501a7edc4751b660ac40118029018209fc71882b31c6615942edc3010bb536ce71782b91c620ad47198e37057a390c05082b101de00a464a8c9307523f6c1d2827f06720c6471583ab0772164c96383551b66389a03ac2bd1c8611ac03a4fd19c7e41640b18e351fa238aa8b8c55b057a1a84383872322e140fe22e84611c7a40fc71d510b8836442c720935988b6509a885c41b284e11748858e42a5df01dc060510b8fb6442c3ed8e3700ee3362885c1b108f20b549b1507588ea0b143ed92c2a04b0b148124cfd819a058c03244d785764bba0fdc4d707be38ec1eb8e3907a207ec71e84591c7a107ca1f86f9168a11f43ae8751225638b41258e330bd62d34346852283f7135c01080e500f607ec67e8e2683f7135c1eb8e391c7e108c239802701ca0304158802100f60f8c37c812902fe09341c194050aa22de471b84e126b2390c37c8e2b034e091c1268e2f1c5a07ec88544d788e61be471592e70822131426c8e3f1c4e135c71785651c861f6c83a8c831c7a03949b74c8388ba320a83ac2b1056e41d2641c1a700ba50fc2f2842925e6120226bd44f190638f423986f91c561f6c26b82b1056a41d69618e3289af4b9c2ab84730822131426c8e27034e38dca1f942120ea38c426b8e28a89f320c71e86f91c5611cc20884d91c4e069c26292e70aae02c422e8e431c6e0b448208cd2990711cc20884d91906390c9ac8e3699071be47158e27034e320aa26c6f9289238aaa25c42b1c7d51260ac8e3ea87f034406a943ea88f1fa4035486d857a21b2a22c5370b2a15a2a21d0591be9510606980cf287f38ac37c8df492ef0adc4bb542b885e38faa0bd4231c6d502638e8df4a80f38cc962c2431c6925de2f382e68e87132471f45898fb6030482482b1059a0b0c7188e2f1c6607644bb86a10e0e1d0c66f8589282e38ea8b8c45708ce38f421680d10901436623a8418a0af0b3c23a85da8df31be438ec2471c691be638e8e3d086a1be238ed2c522e21f6c070847520ae38c406091711c5e0b1471980d70bd6504c0ec82b91c7238b4a0280430506509438e81fc8df338bc8b890571c62076496280e12856419c03d8e2d280a008401890d90aae1fdc37f86f91c6a07f41279406a2e345c4962d42b009603847ff51719c5e390c71c91711c7e108ca099164a2e3179ca1451659c5a501485f4cd399a604e2871c3d32255415e23a80e1011245024bbc7db0ab625dc721413b801e004409d4f39810207648714c2d8bd245925abce43017e02dc22e846308c238f47208e3b081a102471f8b570a6e4c1c82b850709352d5e2048f610a0e3ce436b929d0b7a2d5c6165045820a4b123d5c3b90f5536460a78157028a389a459c2b3050622cc6c84ad788b62b5a7bac16300d51a6e789869b1a73117471e469b856e106c7898e3d0bd21204a0485c689af11cc82480c30592135c71980e3052637d471681570d3638bc69c83391a1638d234dc2f30db9165e71a823f1c59135e279847320923254649869b1c761b3c27a917109ae3cbc2cb8f748d3738fc02e81590d35320e26282bd01ca119c0fd855b287d07ee37f870319061be47a58135000a03dc8228e351c6e021c12690491c5a030471882c303f638caa1fd0df287b504c716543b80960fd2a1cc0130d414bce3ae87591f864bca961c0e3018101be0379437107f05bc71a458f814602bc22c845b08ba38ec7208e43011644cc80e858f1c651f9e3f3822a80eb0ad415c8e33107e38c2037c141192a324c0378e3d1c6e0d441aa8d751e4101be0b8814108b2117471d8e4301160f7c89986cf00ea194c2b2806f258550de0c283491c6d50d61ef8f2080eb115c045845b08ba390472183df082201d466c54339c6a0d347135431806e) (q (ReplayFast.packedGroup 6 0x1f6c0838e332882119c168932301823c4c715848f045a3904671840922a508b60d4907083f704dc71d8e2f1bea1f6c20d846708f211840fd80c10cc2030c828825910da38ac0d481a7034a38dc7208e271c520d2498941fb88c202dc2c48e36826f38bc6fa84311c7204dc72181fb0f1e38bc2ad8df51b7e1ac47f887f7044b38c41648e3683f710c471c80390fb6106c23380c10cc2030c719919300ce161c35887530b8a38da09bc7db086238e46fa8467020e38cc6df86b11fe24cbc060848f2326165471887f70aae177a083c0eb2049024e3ed8093058a188a049ce2b1bea38cc99784570182024c71781071b9e15942ef4107a65e04a422b8c95192614542b290070476177c71f817d091e46d45b74093a65e1dec19c8092813f11bc27a844c81270ea471b40239c6e04dc0118e2f046a4104049402383f637d409b855701260ce40838e27004638dc71a809f034e04b471583bb074238c43fb8ff10d6208b2011c0931c6e099c09b85570046089419c8e3505f6342c71942fb820e389c71a8e3703f637d401181370aae099c077802b28820d5423a83e5077638ac0ab93331e9604d42628411083635a417d43e5826e099c0118557012638dc1128bfa86ab51040118e372836390a112c2c3059238cc7189441284107ee71b80a3026e008c0838e270df238ac0d381fb1fd238f4a1f8557192a324c71a824f049a38cc71690fd283601fc7218e290ac6157c7bb41fb8aae0b0c11a82c91c6638bc71894411e71008e11280231c6d028e38e8e2e8047028c6fa8457026e00ac01181fb018241241688b571c863c8469c41fb80ee03940fd8e3d08b63902112c0a31bea1be471581072892389a051c10720b20894051822da85601aa112c061015e115c0498339020e389c07786b11f623fc409a84c5045a38f422c845d0b1e38ec72183e51c5e089471b8e350f5603b2116c02b08ae03bc05781071c4e1ac47d88135098a104471f84c91c8208b42468514845b1ac47f884570046030434d8225826e155c3fb8e37209238c209bc1071c4e03bc01581370832104c262822d1c7a10d46fa9059044a02bc05181350fd21642112c02b026e104c1168e3d086a37d42188e390072041c82c841b0832131471380ef044a39040d781351e961adc0344225845a38f401182251c6633dc71b4225805604dc209822d1c7a10d46fa81071c4e008ca208225034e38ac71b905106a908b601581370826041c7138023045a37d482c85db015e069c7158e37229a38cc6fa943f083601ac2f58d108bb700ac09b8419020e08b46fa9059287e104c20d84c51c4e03bc132d447026908b60158137083238fc20984c5020e389c13380ef0df2513471581a7190604d472186e120ea1c8c8858e32844b00ac09b84130836106426281071c4e099c0778225026a35c47a58003269508960839058826f041c713826701de115c239846d08ce390471d8e3d035e020ca1f81371ae204ee7b18e26826f041c71384730e863902049c1071c4e099c077809308ae11cc23684671c8238ec71e81af010650fc3a18c988127041c7138267005600741128411082613142ab813b1c7a024c6fa86f91fd20394715807b034e08d40a78cd31c5d024e0498e33288200ac1128411020e38fc82c81371e961adc63e4093827638f4015822508261044011898701d61984812809316ad04ee01582250826155c20881071c4e099ca1f813b1c8238fc2558df504ca04dc82c842b1c661b7c7a585db1fae1adc7178065000e08b2255c6f903f605647154265805608942088e3f020e04dc7a5905908561adc6d9413ba87e00ac11284130aae104425584c5020e389c13380ef192a324c0d7845b193201fc09d8e291c5e04242b04225820e106c1328f4b0d6e343c6fa82251c5e176c71990591b6751040354591886241646598e3887cb041c0148c951926117422d8e431c8241342c88319201e0f9408645db8046325464989870582414c330903f0bb638f2112cd0f1bea09947a586b70dbe3f5c20d82670e0e089471980a3130d343e13286e10e461be421a8e2b1c7a442c719898720ea50ba112c41b04ce08940334707a69e0896003822484cb106c0838e27005632546498e371f9e027c05781a7035638ac71486f90212042c6fa8db31c5e04dc20c87071afe41441324137820e389c07784c520b204da383c9871c66099c0158c95192610642ab8d7f0456390c38385e91a1d36ce04f82cd1b653f3e0838e2701de04cc7b1d44d2885261e36881071c4e099c07780230182198496180c301ce38f46fa8e2b02ae069c09989871e96000c35b944b00c936ce01180c1020e389c077802b192a324c0d781a7035639047158e290df2143c0848df50ac2106420984c5083641649f7806a99174b1471745db88b2390c71d85650b22176a1fbc23b08320ce426290ce820f041c1fb932f1c850fde08383f70f1f38cc368c2c31c6d0fde08383f70d3738bc2b3c2cd1c6d0fdea2083f7020638a403f85671c82118c34d8df50ab6510487e943c8d370fdca15886c8acf5104133802b003a00a42b3845d08c23d8c71e8e3b0aae13646559355286a106c71c8df50bce36fc8b286b10d723fc4352871304560b942bf83390502150c0a58e3506f608722b3c1071c6e02fc05b858887ef041c05f80b7020638a401180af035a) (ReplayFast.packedGroup 6 0x34c7e3434b89c2197217dc34109923e12133cf030dda40aa116c0f715e108968f984f883d30c2c09784e9211907963288b9083b346bc1d641d38ca629920ddc3070fca1e9c785413b803a04744a141398c52186c1ac41338b5a083c88140af872e0f2a051c3d7264d024e16285f1060901d606a8d2a80df0e4c1b1403196e641945c08b8a80470144704400f8bae177c238859e800f001c71792c5001d001e71a80071c6e0af472182b51c661eac00381bb1c4e028c6fa80231c56055c03780c3006238b468c86b11fe23ec471b80ad01723254649833906960d1409c93e3098a155c9154031800e0ad41248e32804701bc073800f9c66001c71b82b31c620adc72182b51c5e508c78a400780de001c011800f20a211747218e3527d238da007c007014600c403780ed001e38ec71581bb1c4e37d40498e2f015e1ac47d88ff100ea1b3c7f784c50aae50e43bf400f8376389c051846108be003a057ce2b012638bc0dd8e27014637d40ab803100de03b401180c300c607a42c880051c723cac8968557098a4ccc7a5877e8127165c0dd8e27014637d40ab80311c66008c03780c3016e34640498e31116638da049c6b90d4a00c4719802300de030c78a8e4312ee0eac81c8e368063008c003806f016e40fc7218e350f5638da011c0070672505c71780af0376389c03780c3014637d482c8886801f390c0498e40800f04ec0dd8e27004616240118e37000e38bc007834f00de41440dd8e27035e39040d58e29014637d464a8c9304ce143c2b0400f80de38dc0038e2f001e074c71980c3016e028c6fa80311c6222cc2cb403183860e82011ce37000e38bc007806f0186028c6fa805b1b5600c401c8037004638e2007c1bb1c4e01bc06180b7014637d464a8c9301020294001800f1c62018c0f286b10e0245647d885a7026642241db8bfa800f06ec0518df520b238dc0dd8e27014637d40ec83ab000e1adc11686f51c56069c4c7400780de030c0518df500c608940018006845b0eec71a422580de06ec71381a71c56414406180a31bea512c0354007844a38cc0dd8e2700de030c05c80a31bea016c3b38deb1b56443c358900d000e131403586a10836155c20b42259c6e06ec713806f0186028c6fa80e71c56069c4438e3506720ee40e98081283d074e0dd8e2700de039c71581a701d638f406180a31bea016c3b386b103a5008e71681dd00de02d401183e483d3028c6fa803900de030c0518df50046159c0319051044904ee09d81bb80de06ec17e81d980de0a8c71b41d39c7e10ac7ba41bb9c7e028c6fa842f03a6136472080a31bea38cc0ec8e2f045a1bcc3ae81bb26b238f20ddc1d309b2390471f80a31bea01bc06180e91c56058c0d481bb1c6a0eac71b83492071076601181d90e2205120ecce3303a601bc06180b7016a028c6fa8023192a324c0a084d509b6136471f81e91c8208ec826840d1c8600bc23180310bce07648288e3718c606120e9c023029a051c03780a303a64144a1b41d3804605340a3806f0146074c71980e7286d074e05184790046051c03782d5107e03b2037c3f71c7a01bc17d8e2f03a6028c6fa8e3f085608b43ae94268acf00e4210942c87ef0fdc2b34589834e38aa2b3ce431c6e119c2c4806f83a60bec71780a31bea510422b806f20b238dc8248e310ace38f42e285db1c863cac71c803900c61ac47f8855b0fed159e2b38e411c6e117422c8e431c76022c66c45db8b8a390c2308e3b18f2115c0e982fb1c5e51040518df500de38dc8248e310aae2d5c3fb86cf1fe21ac42c845c58ace39048bc8e3680df028c6fa81d305f638bc0118c95192601bc0a281470672135426c8e3f1c82116c231845f1c7a390c71d87db07be31e421782cb1c621c147f886b1269e36fc0188e3925621ed4795406f804601bc0a684d91c82159e22d84631c7a390c1fbc7db07ed0bee2b382fa87cb0f5c01742fb85f638f423383558fb6030217dc1d305aa1f6c0608355014637d40e980230aca11cc236840f1c86390471d8237029a0f9417d458f85020b92255c2b328490f960d78e2683a7074c71942259b2238aa0ecc42b1a2250b20e9cc8b044a390c3ed81d30da203020e9c7db014637d405f86611c7a17948b881d91c620a4c0e98e2c844b1f6c36440a3a852504c2558e430fb60f9471e80e508ce030471680a32882074c6388283044912ae3ed83e51c7a03941fbc467265e03021f2c0a307ca389c0118e371c6a05c480943e59c7e0f9437c8e2b034e0ad402f85eb28821f6c2148ad71c8212ac03b83f708ba410c72143f7856a017c89143e58df238ac0d382b500be510404180a9002238ec1ef846d1c7e10a40ac94270eba4bcc8068b3c86ab38cc2f5944108ea11b47218e3b06aa07740f28e2d209e38c21aac46d1c7611cc72084751c8608ec1aa940905f710b417d4355835e50ca17dc05b01060adc22b8c2c84cf4b1471f842b08e632546498e3305f6106426c90071c4e41646d986b11f62159c1fb8e29010e099c06042fb87ae38e401c83df1c7638fc21585eb1599099e0118e331c6a099c0a786bf20b1099e71b80b7047e38b406183471e0222cc718422d856a51040119009201a01ac383814f1a7a41620fdc5310aa504de2d382ae80eb1f6c2188e391bea016c7178075026e38ec0fd8e43020e38cc6df86b11c6e)))) (q (q (ReplayFast.packedGroup 6 0xe8a77fc4e1140d29ce29e844b0b41229e53988ad09c2229a539c4e309de29ca616c45d18593b8677f85e71dc13fce6298c5b0ad6311a7f4c99f135215ac4cb4063806a03340ae80629fc703ac24d4fdb8cea49ea2d9cc4f0b653ea62d68fa90a6a42f27ebc365204d3e061ba91ec8f731ee48894e6d8c3e18a42b44d4184e607ba5abcb57075d1ce639c902a8c0f181c87246dfa6920eba09ac63d0616421419187251f2e1ca4800874723ea40ac1d783ad056a3e0407b815901a604d44c186df0ae235026ffcdff02b639b26fbc1591bed24fe33b893e9f533ea42a64fd584ba4eb27e8d0a70e8d2bf657e857b16393f3e2ea8db69f533c6410c85549f4314d490a4c9181764ac46484f7f80fe117c9214f73840208340174c918caa32447b94f778aca104c24585de9eeb06c436547b78f6e1c927b4c4a709b93d968c692789ec718a418c92149bb7376c9a3482b90563e2a566c30b159a3e127b0c5b11e7f0b542fc499ba056266c7c24f39848e0d8279acf0104760b3c4b14f17a616141c8c34f158c3e185c312862b2671260e81583891b66260c3fb4f0b820a05320f5c6290c3e189431581eb22b24e4c2b44a758c7a18dc53a4e91834e3da2064c0c923c93a1e067806a982311746084e7f8b464662735c1ad0315389e0148e2685ef0e5c17b4e0f8c4e383a72cc42d2861105630984149c871a449ec4e418aca415a049c0eb012538fe1bd93fc9c7b19a49b44e05818a38122c5c2f90b1538ee01993949c7305b48ce421b8cb2086a684c5a51a1138de2d1939a9c6b19a423a866b1ec243bc0594e338caa4492718c39b25711fb607887ec9c5f3e7c94d4e2d86324b1a715c5a3257538a62e793309c4f007496c4e0f895a48220cac6770329250600e89409c1b05547074e098c664b7a468c66b2189086e31b821a89bf234426f4e078b5a46426fed11b1d1137d62cc859f08ea45026f5ce8704b132962188ca49b6706ac9c24dab82ee210a6d3c39d25f536460ef8700877f10dc93f820f07e50ed61da83bf0cfd25360ac894c9ad303247f1808e882b186c31486210829354e1eb8d529a7b1cd419f4c63a676318c3834d398c6242b2699c3830ddd300660084389a570e747f24d198d12198a688c30b212d343e34883972036143a685c10f247533c63cc82ae99a70e0c3334c998c6243ca64ac5ab1e9d324e99e87771e053166167825889b70e5434784da989f316462785bb18a931662da85b7189516ce6298c5b0b663162645d31108920302641c021195531f629b853b04fd31e62d5820f240644e4186919098c711ac1ca909f1e3e03a445c48f989de23e261cc59f0b32306616585de91a313ac27784e111a130569db8600981f039c0e74c09843e3d9a5fdce991d16055c7084bd5859a08ea5c0c32f0c3e198a5b9c69702f52d5e398833e967b04847d441fb8b4a07ea578c30b1b452b5e29286032152166a566cf6d0f761f0c7cb89930e960c3c1d790c90715284684d8f8a827304e42b4498f85de1a3c05740ed81da19cc5088f7d072e0b441d4836b15a103b616880ed07510d3e27788d4868b15e42bb8b8e81db2844168898f1efa0e5c0d180fd2032021c23b84f3069e14543488acd0cfe194c076862d068a2b4617e83ce869f0b444c78f7d072e068c07e8f2f14224064043847715a2338c6d390c5069e0d142068e59008e014c12b4ad185a21a3c92b87430cfe0d142f080ed21892b3623b8ce30fd24ba2076d12f1b4e011c2f685ef01d929e60d381b694230b4466c8087131f4e041d2498982be4c524c3c62906320c5c85e90f892ef1a1ca0848b39aea1042443c125023a44ba436c465089910fe22f843e90c7067c026819c907f014c02781a0820304048c041cb86e2050432a82370d7e3c5c1ae86250c2e18a4206922925a6072c0368182842f1634848838883cb3c6410b81e4882b35d420a47e98d1a1d0a35fc651046e3e8495181410c56189430b862909ba0a8c239840d01824b4c161806d0d7e09423dac47121a500c60188c390f6a15ec2ba8c368f6b30e46218543187249d23d5c5ab1a491e3e1bd92a08ecf3c642a847538b5608348be47438cd23fca38ed32b23963c6485e91f88e2346ac7bf917a8e0f1a3c2d582f90c011c162e68cf08df30e6495a83348ddb14bc907436387264d74029836286cf0c441b3812306651b8618883671e7d1b4612e83888c470e740ce45c58b8a18dc31c8c0f0c762f5420486370c4630242bd8b648d7f014c02481808d37153c33e8d328c4718dc31e8a790c72477c60745db86220d9c95245c58c7218dc3038c0f0b8a284431185c9182a176c90181f10266262419087251eca2b422edc637181218dc31c8c0f0c762f542bd85da8c4718dc60c86370c72303c31d8bd50afa176e2048b648b8b18dc31c8c0f0c7a29e418885c5183215dc604836526e1171631b88630c72303c31e8a790c762f5431a85d10b9e0d94188823706ba10340a180c1249e4c722cbc39904164e722c4c4ef0b11164633a867d078d16262718bdc8ac3491c48145539cfe154c73581611c0d154e0ad81551bf9143e34883971e69136e17c83c688c30ae4a1043f79d2238321f2c399062a04747ea41e58b5a154a0e9cbb503a607942708f8b0f4a3c347c284ff173a187427c8187176a07940e98ab909c23e2c9e787a6876f) (ReplayFast.packedGroup 6 0x286e2b890c103820dc403c8a1b030a043c270934d22692c065808bbaa0c3400c5674b5f89d2467a580cbab16022d7c61ec36b1a1d2d7e5878bbf16ab13bc8cf4b018afa2eac3ed8b0106d6143c66582c305fa03045aa840711a92d565d5836b0a1e332c16187db05fa03042e982370afa0db45af8e0f088b142427b8fbb088a11248cb4b018afa2eac5aa8b01023e231a5aacb55121a30f44784b558afa2eac32c811f068a2d5461ec4e1233d047e1b881c1046e194c3ed840300f2061408f92b123421d52340c4a90c7218cc32e87a5180a3c343359163219a30f434084f6821b063408645d38ca643041cd83110fb63f5c8488365273a08dc632835d081a051a1b6c2370ca60e5c0df836d00f21ffc12b82f10ba6189c31086130a762bb48a5811f0345174e1b680790ffe0bac11b85d320c13c1678283aca34301e44d287fea33f3e2c3d7874b1e2245be2f383aca24744bc828511b862201bc7d180fb06b9418632990610ad142c63698d7525ad418620385dc8ba7194c11b87ff0ad20bac2e987db04b20bf4060436784220d9a5b3cb670afa307a7d1d24f26b93e062bb8b4c95a312a492941cd839a2b427b4c37f1a1d366e1bf8a5692af0c544ab4a3585222d3a3cfc2ff0f3e17ea4acc5c91f89228e1c9919e8f57141c7b4438b8d1a147a177c21f0b6223da148cb4507160a4442988a312b22aac9bd863d038e1a3c51a84df1c86148c27f850b09221a144c782ef0f7633642fc8993268a1eaa51ad11b1f45256655a937b11b60c2c7c089ed0376044c5ae8b6506464c2c39281872801228e1c58291146a297c9bd863711463e044d849578382068c88486971b350e2e52a83a305222d44555906116ce0e2c57f4795824242c21c5c38b16de2d4c3ca89e312ae1eec7a3895892af3e5c4c991ad20763c0c4ab81f104ba16ac1ce91a08f2b0e2c0908794a1630dec0bf4959861618f439987bb267a0d042b68683043e04a452e8b688f2b0dec4ac438b86163c1c7d18f0f1056423c3ca87a708c606a40f4812b13261dc41c5506195560a4452a8b51168e418457c508d8a0e2c2a830c68d061618f4830814f03821e54270851f09fe1a147b6856d0f761ef44c9873513064cf23cac30b1e0e3e8c787882b211e1e9c3d7846313261d2c781838b075a0acc3ca5061a0c213bc46750618d1a3e8c7ba882a836706a423185bf0366490a801c4ef2245228e8f9912311453f5613187be9cfb3f54657479581a61e525bbc691038e02ba148c291169d295e34890b085232aac1488b51168e29545a18f6520c215dc52b93cb09c245bc0e08b59032a4c2c2838d9f030e390c7a29003160a4f7c0d181f7021e04d252bc30b0c6e19747cd908d0f4e1e9408989930e524df44c191f48dff141c7214291969e2d0c555834514ae18dc37f93cb09de04841bd8959074647e4148857722dd256625e8e7c8dff0d1452b86ff00610a46735839b16ee256446a81bf02421e3c0d1819d03e202340c3902b0e7e1d0430887c30522179c341520f861618dc7878f0720b61e9c3d287af1f4606a44c987290e96118c781833f075a034c23052099e060eb499e82dd0eed47e66878e4306ee141c26f4ee98f763fe2735c3751c7e3ba410582f122f2049412d867505ee01ea37fc6430616155c32e908f1f461e9c3d289930e5240ac1c4833f01ee1fdc37f8fed1cd547ce27788a29a1f071c84c8d0f1c8529762d8902694af297452b434596f60d145c651ed8ba617540604ef98bd63be28f2c5d308da36da8dac0e924ad46be1bf8c62a34b098c918519d9a1a34424ecc2e913b1466605b82cf00f609528c8c4f31f7527ae7979380912727ac44984e913bd06060a68180a31b095c12980e300f531661628c588dfb37cc6f886fd018106d617e81b48f5b1eb48d651878c660e6c3a151818c660c44459517986ea0e4c178820b22f1297652d857714b945f68da8a5492ef16ac4bb51799dd2096c0b983cea2e3297c8dc896096f349645bc5165895a4d7c01751638406493c29e9050a2a7169c33f5143824a4ada8a0c68d234908e611c926ea0a703ac829512d81f6051a822d045028d44963488f6e87fb1a3c1fe4ccb8d220e5c665512382263e7288dc4ff1c85443e2d3859aa2173fc4358934ea1f30c1c321917b0f761ef492d8f970e6a11441a050f3842644e2872d3091e0543662d68454a19f0e742d69182a19307040c150c584260942856c4e91f15429e02a9216a13716642cf82cb26f13c561648f1496e740b45b9410b8216250a7efc5a90d0e3f7a4b9c4e112e542460158fd718ca4e72771c5e50bd63b8a5c3d159054d2dd65ba8c3f170e3152842c087018141d6339851aa0e319cc33d83cea0cb11b49d086cea0b310cc0258c869c8b01f40418e4489e313c423792ec94eb18ec53a493788b211f449b808e9ca3020403e80831ca119162d58c0a8b13191498b45618b12158282bc6750a454146335862d095b12bc25646238382188a256c4ad005d0ef607383bd0609413e2988fcf1871410e7848c2ea0834d4c8b1806284cb056c132503f9e02166a70bd40b1c2d3ba61cc8ee8a073189c8c984f6821b12bc08650279e8223da812c08922851ece03f87b29b6713246d9501b96920fac5db4f0f9e0e3c3c8bd5019a5ce3d02809c0472751403e08c819aa00f168c2fc4f919f22)) (q (ReplayFast.packedGroup 6 0x1d2c3d38f970e2a155c19c8ec11dbe417c78883af00be0af40ed822901a6118c0d48c71201a11843c690d1227e219a449c5b11e221df6115889886db015c8fd422b881201ca0e5c23706e2481c9518a190efa39b2039c11f0cb208ac57f807306da0a8c4ef88b30396139444948b3a4aa27520e5c11f045601cc57f836d0546269450b863703961a344f288b3091217ec16a852103622902365c9c10af62722151c2370ca60a8a1b6c07315fe047c115836d13be138408f81cb15fe1b2c459848908e645fa365c11f00e62bfc115836d13ca26922c7c57b141501ce57f811f045601cc57d811f04562bfc039858f039608dc3658a1789fe1abc2d8847311651b2e32986cb0ad2189c36784f715f91b2e08f868d0fb6173c2e885c59b9a37ca039caff0cb2171426f811f03962bfc32d82370ca61f6c1b88b5f1a921b2c3e1874b075a0b543ff806d00e644bc96b8569081625262e880c08d971a3434186850b6213fc2b4851b0a7232aa2e2caff023e072c3468653046e1b2c2e784890ad217ec31386cf08e60b5427b85210362171452046cb823e072c57f8949116616c43ed85d11be2047c3468a170d961aba459c2370ca63eb473685690c2622ca50bc5d3177e15ec50b8b5c9293047c1158948912f1384277889683b31d2c0ec464585ea191247cc4e111f12bfe08f81cb0fb6286e24592db080e28266f88fa4845708dc32987db06d60bfc631938d0ffe01245048a1904564fd4939821c94330dac17f87ff271a012411b86530fb62d7c5aa8073225e0e7c6f34a0980920dac11b8653080601e488d822b04390a8e18883650545277e4ef857b140526964f6857b1441236e590857b15fd2266611857b16e1174e486857b11b5163e583857b1661072e11b8653023e1f6c2c781cb06d60bfc631938d0ffe012411585d3043908ae014831725d5072e0e5822b11320d9417148998396163c11b865305c60c44151c3590546269493b42e393c615ec509422b8b1e08ac31b82e311fa400c569422b9132308a0e5c1cb0b1e047c115836505c6194c11b8847248e2864788905f0b6213fc50490390ad122669238905142e2f7a2c7c2370ca6047c3ed837116be2d542c7839f05fe1ffc039806d018244bc69a458f8b1e0db432c8b53023e2d5450d857b13c6226457f4b5586e208dc32987db0eaa39b423a85d10182063c03987fe9437163c1b68b211436284a1b6c371046e194c5af87db06d9286e32c8b53023e252631d889986e208dc3298b5f0fb62f6c036912f0ad21df62e883a48c770dc4773458f9436047a171d24705c623bc5ef8637155d0b8e31d8a170efa22d2115c5d3023e072c50d858f13a6491c11b85570bc60ce475d889905020bd476d82b504563d441714899a48e2d540fb89488b1f174c08f8a1b248e100c11b86530aae178c19c87db17ae36ec75d8db911323b6c3ff8253056a01c411592b1201a0d7438f90451c72189c74e8aed01a6163a44cc2d5075a1d2450c889914021d948564bd78ba6047c50d9247080608dc32985570bc60ce43ed8dbb1d7636e45eb8bdb00e24ac41ae90451c7214ec74e89a51db6094c06982b5043a08ac1408f52981b1c7c1724bdb846e1ffc12b82d503e23c125ebc2370ca64a4c8f74a1b86e201e49dc87ff0602286a5aacb2714222a8250dc7db0d03101c06041cb8ba6072c509811323522f5c9a68ad2839723f48d4823706e201e43ff825705aa07c45908f051425047e32c8681023e072c0188a1b0aee15b43ed90af121e31442778637155e4a0c9f6831106ca0e6c7eb8d6d212236ec6328e331b3e303250dc681039615b42bb8c248397196408f86810af6286c0e5857708120d1446b86370cb213bc55785d31ec9286e34085770af6286c5b646bf86e21afa50dc409023f196408f8f568efb1284270911114361e9a1b6c63306220d9c3aa912f2161047e08f836b1a1e0db208fc36d0d0215dc2bd877d16b2047c47a84ef0aee23d42e98a05250e2abe08988d58cba44047cd87a70a8e182c88c477d91aa1df434085d30aee27ea3bec68109c21df250dcf97061240ec2a28da2942f1284089863b22221e9c23d8a168efb44443d3847b1f2e1e9431d857709421df450b81131175285e5aa910091ab0db408f86810af63e023bed03b0a8a4cfa1b6c6810ada15dc61286810aee15ec5b688d506da174c11b86810aee285c340857714363e2c3d3847b0ca62abc2d885690a6e2f6c48084a102261df45aac54709852abe7888a1b97b613a4480477d97b61df4615436d8d0215dc1b688d50cb2410c1b882370ca646843aa8e6d13cb16c4788436d8ca608dc1b88b5f0fb6100c03c8257249e0db246ac6810aee30c2340ca1b17561964557803111aa30dc3ed8c45215e242427786390caa279450e831107363f5c1b2811d273a0494340926c955f235450d8bab0ba628740e58909188a18dc4f2d00315c123565d58c3d11aa15c45d58a1b0cb243244838b290ae22d5461d48d58cb22eac50d857d219247cc1a288d50c6e174c4f29003155d47ce2048a1aa19305040e5803106e201e486441cb8caa05043d587db0395465e1b887db16be35d40175135944224348018ae4994f189c2b441398ca60b0c162813896bf0c649874b01994e40ea50dcb010cb200c45d58bbb0ae22f8461d8c3d0ae22ca450d8b5f120d) (q (ReplayFast.packedGroup 6 0x14c433489490c621f6c329823707ae4ac4828919711f505060a0806d12924a1c0c1d003157d05060a0806d0a26252494388b717ea246c62884e109420dc42ba8b8d00f244443d28769038213440948182916f252445b890189c22e5a465c67d0e3922de45b89490bae239c5e48371264122de4a48bc28c771a4478e414180da252403986310fb6194c297823723be04cc71a903108ea030487782c5028205b447a891b111a41148c488bb1196138408f416da3be194c11b84750a5e1f6c1b8875516be094c1ab87ff23ce2bec0b683d70a9a125c82b414180da2524784863b120101b60398141116e01b45a189f10d570d94188940c8aab15f42b880731706279c9b0919f160514ce109939c86db0bc4665406d80da13bc0368a010ae222dc039814112920db45e381130c6e3e2c8f191010f4e182c0f8847b09860fa42aa85510cea189c29986ab174101b6039894906da28042b8806d11c52b162d68f4e940301b44a48a0109de239a500c94900e60db403688b7158a18e457f820f03e24dfc48d8a01111a047c45d4aff916e01cc0a0806d12920db456288e709de2bfa5a1d1931b3d2bfe31c865d0f4e11ec0898f9b0c16130c1f485550aa219d4313853315fb1aac5d24ac598a2243c089863709de3e745744a01987a232a45bc94900e60db428987ab8ae22eb2289c9491761050632a86310fb619a429885a52272342450093a723962bec9ad83db213501b60a083710caa01cc31887db00da085410287ab215e01e495e81830202137420284012562324428988d11b86152c21c47ab80e601b410981f1028225241b6865515fa1eac45b8b6311b715d45128c5115d213ac50848b78ae215f45b043b38aea2d32036c37100da01e412b8233116d01b60a0837100e625241b686550c621f6c562866f15fa236c2a883b300da2d0c6ac4afd80e625241b68aff15fa2db25a1c3d725612bfe2b8857d16d12bf62ba8c24958b0504039854f1292236c1b6c6310fb614bc11b91df0812103471a840f25522b145778afb0b4a0db42ee4afb842a0814017436d858a48141b6919895df1f6c576d103239608540174ac5846e103c8ef87db06e24a8c9b990ef042a44e2355cd9f0d56113a4c3c52f0ca618c42b48407130d0ece0e083b2954b16b47d049878ca643bc82293b0929301cc2d489871292302c180848b22821f6c3468aa5158a1c14504c68d14122bba562c3010d012abe1cd8fae941311dc28d4987929201cc2d487db0e3a00ac4c3915d1411286603c837104b5261e50c898700e62abc89c913325c52abe03989490fb616a4520c71d0056282250cc073129216a43ed871d00562804504ce271739280631886690a624aa24f0c4e11721261e4a480730b521f6c38e801d2396261c31886530a5e41445ce45cb8b96434a4e4c4e1158a28049678bd892d3046495949498ce201ca1dcc68f0772473c78844dba1ea1f6c99d870727b6136a46dc53320310ff617f83fc917f4f6c0be478d80ee30022c6c68d05ea44242d5839d0cd219ac3008fb32555047e7c587af0e961e9c4c98a1122ce0eb2039c11f11b601cc4a4878d251622fc10d88f3177e047c46d928b0c8a236c08f868d00e627248c38f8b0f4e1e2c5db8969177216ec295858d04c62aea4e4c8e113ea400c55d48f389c24ed23c6c11f11b62524245868d00e615b494588bf0f1a2f1c479882b1f6e417a3c6c0730ada1e3458848bfa516122c322868d0fb63e949bb851b0a0e142c60a8a09031e19bc33e85a3046617ec45f92e91e5e2724230836525c1272690c9083128523ce27784e111e525264a489c90aea2d1a4e4c073176e25262bd80730ada2d2246dcbab00e6234e2b68bac917f3dac95448b780f20dc43ed83b3080a06f2449c01d1a89076e245851b0a16076a3c6c11f00e61e3444982ff073e1a3c45b86010b4609b245bc7db06d60bfc34793db072e0f3a449c11f06d60e5c84f478d823e0dac449839f05fe1e342fd48b3837e0f3a457c5751875224e1b588929133218c6a293809127047c17f88478d1e16442fc478d8d1e1f6c33084670bf2030433e91b48b1f08ac1ae4461a61a1e2421c43498fb6252499d42a38cfa3992115c3110692051c07d833083b71a343ed8dcf0182411c2fd41cb8d1a2d6c1d740738ca6047c3ed823700e610340e581db06d60bfc88d8c6304a61ffc02492b106b20d741cf84d50812103c06093f51f6a41c457641db823e01cc11582a303b60b8c039811f0ca608dc423840d081e113c6cf822b0546076c2c789e08547072c15141db823e01cc11584610ca608dc423840d081e113c6cf81db0b8b13ac5a1446183b608ac08f80730396234a0edc11f00e608ac11b840d0ca6211c0ed8461081e113c6cf8afc88c308ac46d4229918e15ec45f41db83b61184114811f00e6194c11b8637081e103442385c5089e367c55790608b8b047c03981cb04563e2c3d7874b0d1a0ebc1d681b105aa17ec2fc84910b5634940c38ddb0ef908a608f8073046e103c2068653108e113c1144461823e076c039840d0b62173c2e884610d5e13fc34687db0b891df6457857b116d118671482299b3e2ea20edc8930efa076c27f905e83b7047c0398237081e23dc30986271f5a103432987db09ba050c0c781db06922f6c7c4825283b7047c3ed8073046e103c0c78f8b0f5e) (ReplayFast.packedGroup 6 0xd1417189a50ba61434036834f15151436036857b14be0d3e31e830721490b8e1a2834f0c6e0d14057806d0cb21c0c1718a350afa1432171c8d505ea16ac2f183b912923c3c2d885f90d1a0b8a4a4cf8b0f5e1d2c3d287291e1a1e9c7cb8281098a2c3c7c2923d129123560368637137222ac8018a3c8773279499d4345815e19643ed83b9134a235494e84eb068a16ac17a895c91ab2efc036857b1712297c294863d11aa12dc4be43b980da196445b83b892d31c0c2758b4692bb1a342fc86010b9e17446e649358fb646ba1dcc14f015e0a04262806d0cb21c0c1dc88db1f161e9c3d287af1f2e3c34394874b126a28d42be895d165924d638180af11b63e2c3d7874b0f4a1ca478687a71f2e053c14084c50bc624d44aecf8512933c3c231905b075a06a406982b705ca1c7c7e18949100620047e349499ef63a249724935815e1c0c1dc8b0e91b701b453343b9873a0dfc17883b914ae2d9a1dcc5ab0fb64cec38384db05f21a3c2e883b926460f2a057c06d11b602bc2e984ef0e0624ae4cc8c411516236647d8ae4815f236c1a788db015e1314381855700da24ac0d9882b86ea228c17f881387521df605b823524ed06ce036881311b206cc9078b0e83672a8c3be8829104e3c3c82d81b320bd204e52688ab102a204c542905f105606cc788492b80da1964148857d16ea2a1c4ca8ae111f7098c40d48db80da196414884eb00da196405782910afa15ec1bd88db074623b46878c1e91db0e8c1c9927324960ea405f85d10f3d236e1bd8ee691b32cac9078ade8eab2c849078ad2815f02bc4d287550cb613ac5bd8b8924a225823aac9a5177e01b42bd9170815f02bc3aa834f8e0613ac1a74755815e1c0c4fa806d0e063e2c3d2872920be13fc78885b10ca223648fa8307043e423c2b481291e81153649591150d9502be0368659116e02bc03686590eaa153451a475580da0e8a2a6c57d0e0615349bd8a1c8a9b15f4381814f0c6e1314036865926f62dd454383070a991c0e03686590af60a42057c06d0cb202bc51a45558cb20a42057c755098a155c036857b09d63e2c05787a51e1a155444d89f91372200c40089d51e1e416c0d98f848aab01b426288d90c6e0c1c7cd8f8b0f4a1ca43d38f9700da3c4482f81130e0502be036857b0afa18dc057850d943a2a1c2aa8908815f1a3c17f8b77015e27942fd879f08ca14345ce48d99f161e9c7cb88ab11af044c8c7475580da19643aa88b789d628d23aac06d0cb228d426286ab8af6053c2ab806d1f161e9c3d28f9713261ca43d586ab1e22417c44e87030eaa1b2a381c6b523ea0c1c8c790df211e1c0c0d78f4b1d11227651e8a4d1372202e08f89348d570dfc35547ab8afa15ec036865916ea2a1c4ca911515c11d5690789d48d571f6c46c82ff127e0a8c34dd3b30789155618390a28a9b3e6c8478f1120be06bc2de8dfc8a272ba42ba8ab287e315d42b8895c86cf48741b043478d2e068a10dc0b9060905b629783d723b105063d58bb0821b096c1a3825480e7061c9d7406d80e601b489c8213021a05b42b889f7028213bc039806d2272084c08689ff00e627948ef406d80e61aac086816d0ae201b4514814109de086c8cf89d6843705b42b8810d00da05042778a150aaa1f6c1b5850f19960e7c17e80c11e2627c42848fba80db05b4086857d00e62524036851313b905b603986ab0ea905060a088db02da15c403981412272084c08689f682db01cc0a0913904261d520a0c14100e6043410d857102da1aac44e416d80e605b40868141043615c44fb416d86ce05b210dc94911ce01cc4a4810d028215342ba821b0d362524039810d07e227ec0b6c3710fb6084c0b6469b80e61a6c3aac10d129227ea34dc7db04260d9c405811b0ecd086e3ed89e90436235a2a6c7db144a243c10dc36504260d9c0b6c80b0d36046c78c414180e62524036851302da252403991df0ca611d40368e35230227ec086c06d00e604342a6913903e2050410d88b6828301cc2a691390b4a14c46848669021a050403686310ca608dc8ef8e6907ae2bbc6c18e2d0492044c2778e830bd639ea2a6c10d028215c4036854d0436400c55e454d821a053c0a0857d063a01b44a480730c621964329852f046e477c2898e3520624b5c26f8475208a00841eb918521de01ec2a691891c02125c33a81cf0a36285c5a8413da1d23fe2086c1410eaa236c03985a5239615c43ed813d0e3a3d8c471810d1741236e0399139042a16948e585311a1219a403686310fb6194c11b91df0b620f5c9589051232e23b47888ba88eab05042b8816d178e05042b8816d1292175c036875509c2238c5e083710b6a3bd23aac571172504f62b8857d1691043609e8119021905b6036894900e605b4289d1df0ca608dc23a90ef1c6a1f6c8f38755130d05b603991df08ea252481887db01820b14877857d168a05b4467414180da25240399287028244e40f88513116f044c27791008a2701cc0a085a500da25243ed8513116e13842758b5911ea23ec38e48b78a2605044a488b70aea2f3c03985a512921f6c46d871d11ce23ee03c81c112d1236e039913903e225245088ab2916f144c0a088b700e644e40f885a500da2524943831d0fb6243c1b89101021e070446d817f027a1c7246dc94911b62dfa45bc0731a1244e410a85a52396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313447d8aea83b3060405788d90eaa122c346884703b2146c7d281b109fe01b432c8e2f0f761f0c4c9874b076221dc2b683af077121de1d788768763229c1d7908c83b31d54057848b108e1a340c0806d03b23e2c788905f0f4e1ebc2d884ff13261d2c2fd852105aa06c41d883b90ada0fc20ecc18100da3e2c78887af0b62076446648478d1a3dba3aac8d900da06048f893c31192211c7c58f110f4a1ca447687550ab616ec99e8ade91db060446948c9830223649e1806d0bc602bc17f88c906ea228c1668fd307521a5c15882d10bf610dc7278e5d1db63bbc01f8d68908f01b442348d9815e4a2c0c088d5975a15b45d548c980da47c47c58f110f4a29945d689f30e52466a45bc89b0ada2276277890c913713bc489487789de2322432c06d151615b4548484794fa15b453d47aba1aa49222eccc290ada308a169c4ef11f90b3617f825b04b2176416782cd108d060605787db030216a42039195030202bc8e483ef0b521f6c5ce8e270e39076e2d486312209060605787db1436076c057806d0cb20b4c204856100f2488c1bd8121062a0602169c0af03b610244b984e1235248fc4e441db815e01b4169848b25164b6c0ed8a750f5619743d2872914e223ac5cd8d1115851eae16980af09164b6c34687db20be13fc2038df283b71a343ed8fa503b6173c6f842d3976a01b416983a3015e1f6c31b8b9d1f161e947868f9f09fe1a0c2d8852b046a3e5477382430bf5196e38182110406196a169c0af00da0e5c2e98bb513ca1024169452ba32614aa3c7c37b16791c0e1cd8d6d066e049495a465b8736450c95a83308777100c8a142d386ea4dec17f83970fb617ec7ca84031e4208d412a92f50f220b4c1dd87988ba70bfc84f83a9046a4dac96d452b89ee18746534513816e02e40e183a9131d0b8e72d8ec68397122c0e542919f2a17ea057c0af05220b8c5a4857116990b8e05782910afa15d45e142918ba60b8c03686590fb60a442d482131c623a8c314921a87e32f04534896b11f62af2171c0af00da19641f882e30cb628d43c7820f0a560b5417885130ae22e145828b8d22d646f2289c0af0f1e18f45bf8b7d0a262c0a295c39d0b5a14aa32dc70305c70fc414080af00da15ec2be85751092174c61b8a8d189221dc31885ad274e13ac3108c250c762cd41718c508ba719c42ba857b015e2eda295c2af012e3ca2289c13d17050fc632d852b13ba02bc381878f0a261eac2b883f10ba62e123d5cb7d0ba6256a381c06d0cb21eaa295c65b00da14ac4fc8923136223ec4e0452b8cb62194057878f0c7a1c0c8e684b70ae225f42958b8490cb01b432c865b0f5719c414845138a2615c4558478f80da29642b88a5a8e072df44ad88fb1561196e27585750afa02bc32d87030a26267447d8c488e07196c33885750af602bc4c88c3511f62b7232dc575015e01b453445d384c63c0c39e8303097a0c3a2e2c5cf018101ce7ce865d021e1e9c0ce899300e51536109878e8a4b068c5b9819c8773252c59591151545048e31b8682815f02bc09980af0246084c1dc80af00da2d142a689531696295447d8aaa84530dd46874123824608a41dc85250cb617144fc8923139e27a416e813d13d91716292865b02460ee403684bd169a295418383230e4a3c345a58ff916a1153627784e1240a440c33a85c51682233c78b867d03824a047ed45258772277411483b90a4a18f435a865d0f4e1ebc4c9874b12a62be48728aaa8a4b01b452a43b989d60ee2114c22909c213ac5a285c50dfe2d02114c123077201b41148b4b16a216d478843b9824615f40368229a50a19743d38a6d12da2f244c99115157d06ce39287291ecd048e33880af815e01b432c8123146a2dd42bd857d09d631145f28a8710e621c40d9828104522cb4171cf0f130e417a114ca87072a0bc460f869122f228740dd8d9b121106ce0368659024628d405784eb14ea01b432c8a350cba1e9c4c987aa824701b40918703177e02bc0d987030452236c2d582810bc601b453a82f50cba1e947868b0f1e1e3e142d885f90d1a30744338865130d08a61dc868f126a45e42e941b38e062d1c38185570a4a0b8c46d854d036608a482f84ff241e416c0d8838b15a508a611481e915450b8e171852500da0dec355482b86f618cc911839b024218944ab452585c601b441582e300da23b445142e380da02bc32c82e30a4a0e1444d83f31ddd226e213841f1c3a3bc407286cb990601ea355c3a31dcd149638182e300da1b2c292854d988223644cc452580da02bc53a82e3074619743d287290f4e264c38186cb0d563c4482f84a10b6213fc292854d13f114968fa897d043e14942b493010c3a13dc5cf46cb913a2a2a171c703015e4dec76282e28ba701b45f489a50ba606ec54542e380da29d489a865d0f4e3e5c8c789df13721b2c0f4889a815f25a405741238cb222da057c2e3015e0e74091894904161c0c5bd857d188a16ac46a494980da196451a870305c602bc036857d12922a1c1058f070f4a1ca44ae49878b7e0d124aec06d150e18dc2ab8ae106163c4419f85b1043e39b47af920f1659252609182e3015e0e742d5820b11ab0bd484082af21ba456412a450d8d1a17e2091c0af073a0b8c3ed820b06f60cdc1978123081a4ad21a2cf070f5e1d2c787846320b60eb40d483b685c7) (ReplayFast.packedGroup 6 0xe7463c477d856e30b23b8c64927151d9e01f8d128df306b43b846ed806a1fb203ac1a900e904ee1cd813a8bb31f6c9de420984121c0a2e9c2af055a0ba413f453581be0302267c4030df111ee88e856887e34c7c422438f886a1df2199d09f05fe174c409430d8622194c1b2823706ba18cc0a19033249d08ae6658b330a1d07961088055066d0616188865306ca08dc1ac835d073608aa0c1c5230ac104f67718ee08237071c52880fd2701042e337862d252a042a057c307212d01ce03681830ae2046c53480af03ca0c3409e840900da1e2c0e0811b0fb604cc0c281190e3a19f453a8a6114d626cc4988a3709c201ca186c1830ae2046c0368a69061a01b40578333023610244d988a514c2044c9a68a36861b02bc08d806d06190cce036811b030615c453487db00da02bc08d813d061a14bc109889f0812487c88183e90cfa0cd40878a750cba1e9c23d84c309422982186c6590812229a0f2c06d0236299209ec11b030615dc46d411b8236060c2bb8bab071e0ccc08d863d030615c42bb830d015e13841f881e500f23da42048be314062c6409e8be887e323cc20493eb069e241a199c3330236060c2bb8baa86670794057838f0666046c0c18577015e1024479438f8306046c2bb8bb90aee133c5df41e59192046e057838f03ca046c20489e08237046c057838f03ca27cc09986ed0c7a197488386b50f4e043c0f88993220619f44a18187175e259c9d78ab8823702bc1c781330a5e07943ed86590236084c44f921f22063d7c33e8335021e10242b08534871f0c340a081e5815e07941f884090266060c03687db071e07047b48185021e046438e86750a3e13fc3b385d909c22e6c5848acd156d17664fc8eff21fe1eec4c984e10bb11d9e31e91070cba27e43d28f0d21fe27fa1c7c38f015e0fc42048183069e237447284e111d6133e2da8f0e871f02bc0f283f108121bb4099863d0fb627e444b865d0f4e1e944c9876913e2249444a89ef025e128426784ff251e1c74093867d1286270c0c3830b071d0fc605781e50c7a060c2b883f11ed201e44fb876716862c2c5d4813d17451d9e0c1857103ca02bc4fb806d0fb60614087910709c22e4a1f8c1e5030615c44fb834f11c5079605782130fb6227c1cd8335023a486c3b381d90cea043c0f28fab0236060c32c83f1081214d4461888505ba23e487584ff1cd2146a29ac63d0cba1e9c23d83e90c7a060c261836909422c245ca926117350fc60c1857107e213bc47143f1830615c403683f083cb14d41f290bd03c9060e43b806d061a29b40c1830d2326367c5d2433383821e3a0c1c30d00da4a140c1833313f62404183865d239a1ad43d384b71b4615145dd4183830602bc036830d06661f6c4fd8185021e2404883418580f207048ad8185205a48b433e86770e3a148c00e9076866702bc0c1806d024207041cd819d205a42ea08dc213113e0dec199832f0236232a466cc450ada31420c1c8cd03060c34057865908123d5a466c30d03061d4c46988cd11cd234e186806d14d9233618686591e0e1e943948b971a223d52464c30d0cb23d5a0c1c30d03062ec243bc30d17610fbe0c6930a83070c341f7806d250a0c34473830d00da21dc0c189bc90ef0d3c4fd43ef8fb602bc44f921b03b219d4109839b066a04743b383ef07d2043c43b88c909de0c3447348c9861a01b4942865d0f4e11ec261849f15f921de036830d250a1d4c32e87a708f621da44fc62906260c5485e921e853f0a7c8114877898612845cb486597ca15b45f5482da7e224223c5c52f0fb60dec376921f26e20fbc95a47558d2220b2376c2150dd904f618385b5027a45ec38882d50f7a07c412a873518111d4e27084ef11e918e60368a870ada2a321cac39505e2366a2e2c4e117c9162e1838a42876328c444f8a05139607a44de43498a8e42fa186c18106921c1c2c5830d073a16ac057806d05ea19141058753210217ec0ec83b104ba16c48f8865d0f4e1ebc4c9878b0e963c4443285c50ada48c462645c595ca1154598458b830202bc2c584870b9e462a2c5c18106920c341ce85ab015e1f6c17a820b25b64bbc43b4349861a06041ce80af0b560bd4105843510ed0c360c0839d015e01b432c875306920c342478077249222dc86a434985ea16ac099820f22be381c4668f010e0e10dc12a430d83021d4c057864505ea0e742d5806d0cb20c3438385fb0b620d2446681f107623c4431c8a290ada28821d8d3c326da3c921a4c18105ea0c342fd87db25b61712186c181015e1914036848711924cec49a8349278647c4186865d0b161e9c0f88f97076240ec3aa4349919202bc2438349030123260c08753015e191417a839d0b5601b432c87db119223340f8820123261d545d68b9d14ca46ac2b684ad0e4a13dc7869271184518e603688d311b21cbc3d7865d0c7a18e454148d9a07646ac51e48cda74a3c0415348c9815e102405781810c8a121c3ed80c10a2a174411a852b17391d4e1ce80970ea522de21c840307f521de5c38254908f1c4c2bf4755942615b450a45d993f22714493911513690ec6569856d15a907663ed85d8830307642d48181015e0ec42458a09228117661098e30877313bc45443b183b216a405787db148107660c080af03b20ec42ec928b116d0ec60c081d910ca01b4495856d1342)) (q (ReplayFast.packedGroup 6 0xdbc0f282110426082c10183750c660f3c2c785610fb601b47d1835d0e020ddc7f48bff095a111c11285d70b6616bc0cb8ed5076a394a1aec3750b1e04741b7832b0416080c24d835d11b5126e11992e086bb09dc1ae444794e6338c8b2435d86ba186c4c3879d047a16421e7c11d00120d1c3ed84011f450f36855858886f301b45d943778cd202ae2d980aa86bb27840b3835a868f0ddc0f288530406450c1ae8347065608441ba8633173a19ac256822503220f141bc89490cae432c27b43c98a7a16821bbc1e510a6080c8a1840100110d760f2885306ba31921b1c5770ae2300a1a3c85303ca319400482fd05d60ffc060422997f215ac5fb4209a3e219720f2c37507264d7442c831303ca0bfc451825306662f520f2c3470c660dd41c9833710b2189430f862906264d7442982092026002403b81e504a608a41539159088e3c02114c675132107961a3863306ea0e4c19b88590c4a187c314831326ba214c1049013001218ac0f282530452100c11d8bd5017e0f1428a819109f108a61ba834704a61b7400488590c3e41e49ae820900e20c4c18a836304762f5411482cf0b2216721b1c3750c660e4c19b88590c4a187c314831326ba214c809835d880600221a3c00906ea2164104863307260cdc312861f0c520c4c9ae88532026100c83c834703ca158403988da868f00241ba8859041218cc1c983370c4a187c314831326ba214c809840305d60bc413b807120f2013c2b091330b423ccc49a8ee6845301cc5ff420986ea096c004837526ba0bac4298703080627520f2c37526ba0e4c004833710b2214c09288d2809f234c004c009009d05ee833807b008e0cda004c6250cda00241c983751ebe0cc41258173270d013e1ba804e82870a9415785a72671013e004817b072618cc027935d06c60c4432a82410bb60d7403d8143016a35d4936404f80120e4c02781bf024238fc1a3404f90a6196c0108009072608a403d80b705fa0ea41e2400986ea343c02790c103ca0dbc00441e586ea013c03781e5023a05ec32a83630412009401389df21b508260278375062205ec32a863303ca01bc32d9273095243340c884fd173907960279361009e0d8c0f280b5017a126c1e48b4483cb013c188817b0caa0dd43198d750cb5013e1ba8d0f02f60dd40278625244241ec004404f9cd6214c1ba804f041200b41c9817b03ca06fc4e5840d06ee084c7d58fbd04a24d9c0c88f3508e6464c1e6437782f60dd40278853072606fc4e581c305d63eac060847326cd07964298375009e08240bd81e5078a00b42068bd5218907964298375009e08241ba817b081a0bac10989d4809f214c1ba839303ca013c34783c706ee0f3a1e4c3f91385013e0f2837507260f240df812125420f141e78ea7009e49ac1d443c986ea05ec83d8b6f0dd1079617f885303ca0e4c1ba8331024a04740bd86330cb62b4483d803083cb214c0f283c89317385c747496b95a630744c58ecd18450796195861f06ea0e4c108907903ca06fc14f81a287930bfc1ba8d6d0c3e0e4c42992a120f2079651a8b6f12d607941e449918b4e26424f4c9970af226a24efc31124e608dc4ef49e186b208f41e249dfa6860d624eac85904ae0c4c11d41e583ca4b32064ce3b0d721a9417380c91d59272e351932502891b1e5bb86c7246e4052004cb6f0011272619a8b432079270e1e4842f084610a4710479f8cd214dc3cf46e989260fcc37449738b4618023cfcec915a200ba374c3c9146908a69fa897282f708a41ba817b072601bc19b833104960c5437483cf1d4e05340bf90dc8dd306fc9fa422986ea05ec090812502e601ec05c82fd078a08a42c78416845305ec7dc807a82f71ba40bd839306ea0794643417b82f6342411484df0f3e0dd46878493079201cc5a7417b82f61a445a989c2845304848ff417b845205ec26f89c38f3e124c1e4892b969e01b42aa43c98792107c2138e248f3f19c41f9868f02f61ba41ba84df00121e7c49582ff0b1e41ac2fd492ba722119c32991808f3f1a3c0bd86e906ea137c0048f83072618cc6878671146a24ac3478d0508ce17b43cf83ce82f706fc090817a934b0ea42c8458f846e163a4d0c9190af2242a4c8c591079e066478a82a4931f3aec0ad8e8a888f08d422380c1126a1642223d1ed046a36dc22380c0930f003c2cd459d8b361674045853e86f30e4c1bc868b079d25ce0b9833687933bf42168e2286ef0ddc91b85fa86ef4f6c49a879e82f70ddc1c9817b079125b674f8e4b050e3aaa4b5c4671fc5163e1c983110ca60d6418886530b1d05ee19882fb02f525a62b9857918352576234851e925724ac216841f1c31073634881cc8dd30de437449578cc214824a4c515126b02fc1d4449981d2126246dc5b311b524ae70d84271dd9198e325837d0cc5244e3358c98920307c414748fb89163c92156c089010a0ab247cd115157104c6098834091eb02d405d830491db114497248db8bae3bd2469c4012569232e9a092e4912f42dc2d688970a9d0b06160823a919316a479648978c52486c71848858c662aba1f2d0b707ca3ea23b3c0c50ecd20ae860882a82730b0409c41eb8c2e07aa11cc53b04710ef616183bc90ef03a469048458056389a409c07f1c890bee1a88f0a81f3190417d401981f200623f6c45915cd1e3e0158e328f17) (q (ReplayFast.packedGroup 6 0x4740cf851d0a4619d433485ff1b6e35fc1f08e0f09a612c209bc399026d0cce1f98332866f14dc1188d408667013c013837b06fa0e8c51a837709da0e7a0f2c1e518850cc61da89188657245c48c85b512390b8e013837d146a2ecc2be857b183d0b0683593910bed0946833824b04a109f627d85752035094624886008453414c29142259cde0c1210dc073017602f411441fb8a6e3f3c834859e82f72b8c1318996804f0e6c0bd8213041607ec013882b04a2123c31987e925ea084402783a300e6199c13e8225043623a44c5824b06d24a241718ed68437009c10d817b042209f412881fb0cce195c027863304060e8c08e832b0582092c605866f053d0cbe1e48ac08583062414fcd751e9248aa10dc1fb0c66009c3f4817b042620ac128804f0f420e8c039821a84a307ec013825109161a3428d850720fe18cc3f4840a84a3013c0fd907f02f6084c51a8633004e1fa403983a307e613ec772417b809e0e8c0fd8633004e1fa4039882b0d1a0cdc197862b0c4a187c69c8f8f02f6086c128840b1f4a06441ef84fc84370fcc51a84df0b1105ee0fd8027065e187c7c786330fd201cc315821b174d009e027802700e607ec33383a304fa0e4a090c1a71f4d009e0fd866702420cc413e817b04a2047432b8d6d04260844319802722c60d720bdc251009e0484198811d1ada0844109820320160e8c13e81fb004e05ec7738ba706c613bc416417b8a0e4592090c27d03f618a4855865b004205ec71f81212542070411281a282f707ec333817b04fa084c7ab4225853e351434b833282f707ec1ba822504fa18a4855804f074605ec44f844682f70cdc13e86292156196c0108315062618ac0fd817b05820d748b2844b09fa14240c88c390cea149621a852286bb0ffc5d3422584fa18a4855865b004218ac0fd821b044a4a8413e86292156196c010831311a605ea112c32b04160c54112417b858246341ae817a888f137c773440d922e22f4485891d1faa223a1ffcba50aee2e7a13ec1fb04fa0ffc71f8121038214921ffc25104fa07ec1ff804f0806137c355440b80e62e9a1ffc6890cc508a62ee822884fb1034128c7db0cb5086e98f89411b3d07ee02781fb043508a604483a310f61fd4418887f1d9a21f20fdc25104fa07ec114804f07460ffc7c7864b1dd62ed45d685bb175d0ffe0fd825104fa08a43d543c994de25bc88a8bca84534924010802b005a013c2d1853d0b321674225822904160bd413884030476094a13ec25103f609f41eb804f00e60e8c46487a1146a30841e4840d0ade309a1e4cb5307d63bda13ec5a30a7a0f7c2cc42299a8a08a2128c1fb009e0e8c4a483e308161bbc20083ff079209441058665088d094601683d707c6487c3778401009e07ec4a483ff07920e8c13e825108161e52377c40b07c60f5c90f8b450dde25a460f46ef8af215bc5e1440b87c625240fd804f081a102c1e480730dde2eca1e4c0210056009c01685990792169c13b80b71a8a08a428a91648f2b2ec4336c56b17590cce05b8dea84a325ac60f42299e5e4a9c982819e83f7013c0fd821b8cb620d47ee41fb929200b41f1904d03f6086c3d087aa843708a410582f504a507ee016904d009e0e8c4a480b303f6086c37785d684370f8c4a484750436100c61c86751e75086e1f18021129211d402786330dde23347998c39082e19d42d390930c9a35140bd81cf1aea216412841fb87c225240fd80730bae10344888bfe83f70f5c10d821303f5086e02783331c7e19b403c8403043519b61998121004238fc4a18031004e11d420685d5205a06f43ca4333805a41341f18021129211d4199820b0b4e19b48c64333805a41341f080210056013c1d18949016611d431983330802100c32b8911119a3ccc6ba8d451322094a199c02d209a0f84010804f074625240598633231a00c4199832b1afd264619592a69293022c4a0c3df0cb5244627b847788ee1452332c32f0c3e1992466c0b70172177a1b4c3a306d23b7c73082851d95228e162830490b30cac0d1421b98b2177c10d8dea8f5701cc5d9479d8b2a09f2381c6430d0634f43de470197062e3c2b68b7a8dd339843c28e1e8cdb100c61c461b9d52151c77b43478b460d1c2d7c5c922810b0612d82c104ad163e03985b318a645ec54745899dee13ee1f58bbc89531d4c2bb88f289372464488856b1215123e4a08148888f01cc1c9c5d7072506fe0df8ff2879f15ac48c437786ee26821daca99025e2fca1cfcef7084e387a1c9c5b31dd50dde2be857b12110dd63448b8086bb02dc11d4347a60e14dc71b85c91d850cce5b78f911dcd08a62d18e2b0b31079662385b5187d06fe46685710aee30ea0c0c22917f9013e027800906ea06fc59e404f86ea343c027406f88da1682027c39300120dd40c0806f10a6013c17f8f1f213e070c49a833311720b3421a85fa809f00241ba839303020cc430f907903ca01bc4298211256a18ac101804f068e24d44a4840317aa26ec2b081b504b210d41ef813d09ee2ff21a3c3750302013c1c983310c3e41e42b08ee6809f0e4c1ba81810662079403788530422013a112cf2f128506060f2820b072600241ba8633068e0dbc112868f05fe3c7c84f839f03220d743a187db03023e5406085fb08e211dc27d8bfe86bb123c03b89730ffe1eaa112c11d068e) (ReplayFast.packedGroup 6 0x196c29f8211174e12b48b2844b225a142481484fd1872064433a852507ee126a108c64f1a31082e27d8b7882f705ec61f41fb8a9241742938c4a83df007c11d4101805e040407d84dc83d725ec7388e0b02a63a120f4d13900e5076646885411b3d074e382859a8313013c3708de30bb505261888d6c827b500c85581471aad04de036802282570c44027863322c6500c84581472631048654385711505024e1b2802280b30c2c8474023804601641098ea30c5216a490d81d880b3024c02783a30046009c02c85ab0291016609b802706fa2f44013837d026e29bc011802701260df409b8121027a0624185812b036201641c584ff0a0e3db40978b9882570c2c32183af0e724704873874908c61cd4688834102561be20c4c02706fa04dc56041498c660e6c3f4868d110a4e7c05981891f66093c3004121827a04dc0498023004e0dec1be8633117a223c3ec88ad0fae0c2c321839b0fd2245c206911504c616fc2de873d13264e3c39a874705b60d0409083ae827b013c013837d162a04de049802300e619a42d188848127009c1be87ab0046024c840825d0502009c1be804f0bc60dec09b8c3315b229fc4348b25120621ac3218f0306164e3c39e874113261cd43e18747267a0d047c2917b075e0af40968463076d04de011809321020974013804f06f604dc09e8adb120a2a0431e81e9103504f6027802706f6008c049908104ba04dc14085e30c6e04f40a481d3077207a6781830b0e7a264c39a8747068207960ac83ae83a718dc47e88a91e060c2c39e87410e6a1f0c2b6933d06823e7c8bd80f911fe087c09484ff0b62409c4774149804e0dec27788b4827b417c7888f8b08c61e9c3d789930e960ebc1d680d3056e0b9438d813d10360e3440787b2827b28ec4118825068904de5908b271542292c462863703d20c2c7818b170e7a1d0439a87c30ada0d0419f8f9f0d062c8c094821f09fe2972049c02706fa2ecc04988d4821703dc37c409380464c1c71b86dd00e3074ca224023804e0dec1be804f0046084c03880730126315448c8b3b1532316c579810b0b6645ec3dd87c313261d2c88a839b21b226a2085caf31532190c29781331352445439e87410e6a1f0c688933d0d060bbc5f94093809e01c4011802706fa052409e83e5012601cc09b896f02160b7487491128293013c013837d00e2008c1098149112e024a0a4c04f0046084c013837d00e204f444b8073026e042c88987c30e960eb416e857312bd04f6011804f004e0df403880730266024c09b896f05ba0eb43a38993065d04de0398b3914a604f42da864322a9042e039858f2482267a038d0f30047009c1be80231ead0166013837d174d008e013837d004601cc5e8802305c61f6c02c807106260c540f58403080e00bc04b89d9216901c6171802706fa008c3ed805904160e6419a8887029201cc0858403080e464c8a1823103de097413781371be201c427e93c713b2065c33a82ae8293009c1be80230f5504de313861d22b211ea038cc0724ba304c3df85b5182d0166027802300e60b8c013837d06f601641d1810b026e013c1be837b0836155c196824d049208fc97a8070827b01cc59c8a5312a24454554407180e20ca2085c40905c501c694488c306660b740388e78812701cc4d68af718b62cfc54e92c1104101661cd804f004e0df4011807304360e8c171837b00b208c41218247093a0eec19a83150812052409b80932512230c1998dff05ba01c60b08e1480b3013c013837b06fa0e6c011807304360e8c02c82e300e20cd408e8409029204f412a810b2512229c461833305ba0eb47528eb11d1a1d2c2a2833b067a12cc306413d87360cd444392ff03de0eea09bc32b081a497448e4071809e39b4818840311464ad403882548217186c7498edf08823be41984093a59224ec749405980e6079462189971512311c597924122f5008e013837b073609d4011820b066a0c5417184090292427402783a3099e0e6c84e820b066a01642ea85a723ca0a0420d837b06fa025c03883370ac237c40d14059862a0c4c30f820b0a6e15a42018243005e025c09b4023804608441718027049a22dc3c8863304060c9c13a839b213a1e7c1bd814b049214dc027837d0806101c9279303089a07ec085856300b212a45d3405987463bec76f8e9307fe179c1984023873609d484e839b04ea0cd4171802300e20162011c2e3073609d419a802300b3100c95a4023804e0dec1cd833508120c54189837d009e008c2ea80590126159412a409380a23cdc0d140598872413404982548047187c29b8569048608d436e84070b36168433a8059214e008c21885ff0dfa1584724813d1319016621c853500b10cde94c86e886533b047408edf1c3e3b2c01a910b0fed09d61718275281e009c194832d066e0eea13ac02706520cb4171836300ee091c20184070fb614dc8a181ef04ea03021b1c125116e0d8c1188403209a435c8a14363809e095404980eb0806435c8a18537046207bc13a922e86bb08d478943338ea62c6a171c02706fa00c4171802706f60df419990dd049e0934123839b06ba01cc1b181a303420cd40e2861f0c5201ec01089c923b10d8e0238dab00f602d4818888711ee137c09e8bcc86bb0e6c86e835d03460cd484e81c523da39b21aec39b21ba18cc0b983291b56)))) (q (q (ReplayFast.packedGroup 6 0x63494792390c9618bc10081bd041a448a0dec201242204240c692390266192c011866b0c5e2ebc5d58bb114ca27cc5da85290c860c1c0de862d093e368c3dd9212837b4a3c325839d0c4e14e489784f7012e08642e982a5048647820c6c1bd031a080610091c4831b48e4325862f04de14e41f3818d005e3dcc04b82a508e62762137c39d0cd618b482884f3012e08348538fc910c60a941378c0e837b48e401181bd108a0c6a0dec6290c96007c10081e70ad211cc81889d90a2a09542048d3300f504269088023073a19ac31785a722ba48e4267864b0a6e47941ba81bd0b36167c2ea912909e218b408480290402268c80f8d33244d06f62d38023073a19ac13882730212414410684de82130c6c08490e1252a06f48f544df873a007404b831b055e18b480f84f3033d0dd691c84df13b20dd226fc20d0402074a1bac5a7073a0abc4d1809706e9133e3ca8baa8967259c695866b173912c616e8ca886bf4ac41af4213842634221cfc631073d12b61b59016895303347d3449b8bae0b3c7808986891f11040bf8051010a110421b927f02320fcc78c93a6887f0f4c21f91c70121122601189dc87270e4c50f447b8cb201b40dd838488e3020468040eda26203b2229c473210e06d2227ccf523d911363ed81b48893179423f444781e61be2027c04f1d4511163479006881b45d418743f58c860cfc94b8f8487cb0e0426d439983e207a2092c01b0249086622784710a55081e10c8207005d078e31681e302124d6a130c1a3033e03f43c4411d92e64ab2038c4870731013e1fa8687009e077c13b868d017e0ffc0388515081223545d9407187ea013c1f28053003a19dc08e83ff0042015c02492f504c21a1c3468070865f008c4f940718dba2ecc038840911a901c6038913284c338dc6d789a6809f09843c883ff0112077c97a8d09217a015c1fa92e30cee1a3c79181d3009e0cbc43b879884c3077c14982610bf50ffe1ff868d07e90ffe0ef92f504ee02dc05f84951ac10fd60ef827705264bd42e6900687cb077c011821c87c318243688ad685df33541779068879b07dc68143c983ee0c243c143bb88b21e1a1dcce011cce0ee4706815f1c050ee67338df71bf10ede23585de86f30dac687836f06f10ed622484f687630e7467843198caa0c621cfc6690b4a18ea1cdcf950731098613085930f3a4b2a1ccc5a30e0a17da037c53723da01bc060431986324c6a1c9ca2f0ad6289a1c6d21117650e2e4f981f712cd0df646688a286f7014c10e4377a2d227e21bac27303a50da6044808505550d8e3349152866f08dc95194030d7d0c5e0148317045e4baa197c01d031a04644a1430d9f2e264c1b141bb804606ea0e9d28f061906ee03987db06ea0cbc0e9837500e60cbc946857b0a8615541ca81bb0bb2102425441bb86ea0cbc2a1857b0aaa15dc1ca9285072e071c19b8409076219743d38f9713260d8c45d8a4303762b2219bc6591eb10cbe1ba832f0a8615ec1ba8f690aaa0cdc7219125091a046c28384a8866f150c1ba857b0aaa071c34880730fb60e5c19b84090a6e147c8928469091a07ec28b836923da412489d437580e61f6c1ba83772676144c382437580e615b42bd87db06ee1a3c9bd85a305fe3f1419a89730b9a4f047ca837486ef15dc5d843378a860cda1bac95b14b246e44f34369836a0f2a1b3c0fb244d0d961cb837f11650d8e1878d0b268d0be636d912703390bde24b91248573426415c8f132321074e9bd86690b560be43478397038e2ddc88486131cfe074c17b80950f31074e0e980c086af0c242c5433d8b4646c219dcf0d0e5203e20e9c5a30592074a19bc56d0aee4fac31c91b9133904860368120866b168c4ac433185fe4e32197c69105fe01cc4b984890b463f142e687db1b990cae32c87010af622ba189c2cf06250bbe2d282ee86530c2c4c1432780464e9200cc05d00310c560d68f7e862711d47bb431187a61fb2186d0b322c90bbe05f904e81df03bc4a642e3932632ba15cd099088a0302085c4630215046e08d81fa853f0e5c9cf4275873a244a137c0971d41090678c854e8477032c49b421b92ba148a109c5310b4a167c2e5896284073efc1b3411b9e5e224c08d41fb838e0e5c44c41d988a602ca08dc1c7023627aa0c4d15d00e50616025843707e9052615c870c827b1a349cf413b8b4616ba09bc9631e7a09dc05f90d2825702548bb411d9e5e20fc4a1404f831a04ea013cd0900e5008e01183650622009c11b811d0ca20d640279403004e0c44027865106ca08dc1ac86d3061a052208ec0232182009c0c2802281271dac26840278126009c908811d026e04ac5d98b43174d04ae09b8bb30c66013c09b811d0126009c2cb8311073614cc8608fd7021e4e740f8820325ea04ac09e868d09163e9428d816702f6090412583571efa17ea0bdc473180104f64748b9909c6236a095c12b174e07645d9412b87e6082c26f8ed102f607ec3c08763098612845cc4125816a01ea08ec39b0126013c3198669027a04ac013818906223f5c9ce8125023a080c1e68fdd0a7d04ae09e839b012604dc83f802703123f5c9ce8655024a04740958ba6827b0e6c04981370c6604f401383111fae4e74092811d040619a45d9864f053d04f61cd8093026e013c31987e9004e14cc8608fd7273a049408e8203027a) (ReplayFast.packedGroup 6 0x30e01e8e990a8e00fc8a786c10df61d440c8912b1cea005c08981fe815b392c75785eb0fb6032c00180ad182211fc75f8457016b22e475940ad8eb601d67e6914e807b09c401e8e7502be3aea01ec18d1c22053c07d80230f1100360118126800b058475d4003807a392c0028003015a0032001c2011d7208340028ebd08b600f472580751d32038470880c30006141426280db0169030e0a0877280eb080475c80051d7a116c00180c303523acc03a8e8b01b6141439b86f7036e056475d40db800a085c75e403d84023ae40028ebd08b6000c06180db1d3200f47598075820a06a417d8351098a0514282814f0e6e1bdc0db403d81b63a6406c80c31d162fec53c86f320120862002c0051d6a080475c803d1c22098c68e8074807b001475a81c3041a080475c80e301b23abc725914f0d8a1c8c6088ebf01da3aca002cebb0476384400283d70079001613781c31d32000c00280ff0476384406c8e4b01c63abc0f08ce681ff069c05aceb305f63a2a01ec0d91c96000c30f862b016a356c6ae803d00763a7c73a80ff1f1109be0e18e99000a000c314861f1ab635740a78159208a3a2a11dc1c31d320184131826f1d16069c11d8eba84df000c00282fb1d65070e00280030c52187c6ad8d5d01c238440e180b5017202dc80f8eaf1b8a392c0708e11041a1e140f0c003016e0a0414482851d3e3aac0f0827684c7384400280030c52187c6ad8d5d0387053c822898e800b080475c81c31d6a09bc1318e11266a1ac47d884d91d763a2c0028eb284c709bc0e18eb5018603640708e4b1d32136474582630d861bd453c426f84de038474c84d904e33aec0ac8e8a84df384426c898e847708ec10cce11041a34c20e1cebb1d66000c10c8e110386058c4c781611d320d443518e748433000c05a804b07ae4ac47dc41c39d66000c70881c31d160d447dc41c383863a6410680051e961adc698400583863a640d384c5041a030c748877f067200141d183ab0431070e05b81c30749097e67e823b8d6e1bd4825421982c61f0467e4003800601d603a8e4a800702d405c80b704763a6480f8eaf04be384475d820d04023ae40018e050f0a1aec1408289050a1c8c74f8eab0f62377475f85950432116475b40038006097c7088ebb029e263c0b08d7b1ce908ee12f8e1100663aec1068cfd0d663f3411d42638402453c75c425f81b2392c1008eb904be3ad40718eaf041a030c8a786c50e4617ac241425f81c63abc001820d04023ae405c8d5b1aba0f5c21992e70822134c6bf85eb0bf62d3211dc0c30121037622e844880eb037406c825880073af403a80028433083410c875d0283402471d407584023ae422d820d00ea1d743ad90091f9a050475780dd01ce038c7258e991c2200cc67e8eba828308341008eb91ab6357415b82b31d663afc755823b1c96097c74f81df229e3ad402b8e3b1c22038413181411d31098e05c80b507ae10cc01784131e9a157c94a423b9d56080475c80d91c22396474f82991b2101d610682011d72030c23e400384023ae475e845b041a003472580d901ba036c75794271c223a641008eb9041a030c0c6805b0eba1d6480480750006019210cc20d0402509c75c421789923aea006c2011d723af422d820d018602e405b80b5001a3a64070901f1c223abc01980670d761c8ca13400d80fa080475c8ebd08b6083405b8217098a08643a6807500b600040068e1101c63abc1318eb70476110c1408289050a161c74f8ddd1d55098e02d8e1100ee1b3a10cc20d04023ae4061875908f9085e75e81a900fa080475c845b0186490c0d8820d0402016c70880770a3a2102106c2011d7210a475d420181ca03ac12c418d82c63aea0a0d11f1ce904260f8913881df0634532802313e604240a08b0d01de2eac8d6872520023e5c3a387291e1a0a041c58307176a2ae46548f850e223d9c1d79291228a0b5c16d81a908c6156c88640ef8fb6008c4f98141161a063453283070212080416e82db176216a48e5820d176601cc0f48d0903e22ed433890bd0d6a4b5491a80ef0d5108360848141161a080416e8bb11fbe04240a08b0d031a299410082dd176216a416a86870bf216c401189f303e21c445da4201804627cc0a08b0d031a29940848ca9075a07c43a39139132623e45d741db8c8e16dc8ed418d80da0e320a0c18d00da076c5d88b9d031a06ec5d581e9040a0854039857d028216940e98b452746102428a41db831a2e7433581db1756079e03681ba831b0cbc55c818d17660c245ce866b03b60e5c08490050b4a2ec45da8baf037b098c0de418d831a2eaa0dec5b50712085c3a086030f863fe20c6cb9d0cd60e5c0c69005176506361cb86750cf22ecc1b78a65060e06f45d8874315722ebc08481f704c61c3a084c10912ce2e74335818d1a562ec41cb868b19322eac0decfd90cd906365d9806d037606f2084c10912ce2ecc0c681bd83122eaa0c6c0730fb615b42bb857b175a2ec45a285c9260e0bd413882908213259c5ce84b3176204240c68bad108a48e40de8b451f5215ac5d541bd831a15cc5d6418d8c960424011818d22b206f4313853b0a7231f405b80bf05d2079c28a8d331ee2073c33a83b1012e2fb20f3c21909ed06f62b484752239063608492110046063494781bd0c564ffc18d84f703ce08620ded2110212)) (q (ReplayFast.packedGroup 6 0x25b40a080330006041408b85f304ae012c79483f2822f0afc1408a51060904160af8140807700cc73a803b016a3a7c75f81051d5e05040468147022e057e21b8256822f25b424982bf0502356c6ae8116828f00cc73a803b016a3a7c75f81051d5e051c0a080050f0a384421b8492828f0bfc17683a51d65045e13d91391a0a32046d3410585120adc2f38d68816b05040198e750076045c708843704963abc05a8ebf056e179c6b48105169902d63ed814108d6000c05a41178fb605040198e75007600140308e050f0a1acc14081b920423abc0a38e9501e6045c18e8387020e057a0a3ceaf00ae051c6a9815f8a9610c41eb846725fa3caa0a3c00308d60b148424141826e00140198e7500763ae475d814120b238420a0c42b028104de75a80c38066030a065c08b000a381404f80cb1d2903de001805107b20fec0458d8d026e03dc2d6928f040e090209bc0031b1a01441ec83fb22ba482a07bd15d23a9036e3da81368193036c07b8ebb1c2203242148eb881b7106c0a3841b07b211b47a68fef0006356c6ae919320ca14dc0f180db1d724f7490183f281b711e420d943b01b5051e7fd86ce81ef106c36780031d7610ac75c8f2309ea4c2c95740cb806639d407986b10d66089c7e6818b000606b475e8eb308de41248a68146814700cc73a8ebb014612fc7088eb501930f640c240a3806639d40d289891d72028c1e084bf1d7a4d5475a40a3834a00cc73a80f31d16028c70880cd0dda1bac0c540a3836200cc0bf8e750882024625f8eb480eb1f6c0018481284e179475786c91d7d015699a8feb077500ce00280551d6a01d475c80331c96066474c81971d2a069406a81b70de6402499a8e110de23fb451680ca80eb015475a80331c96066474c81971d2a069400280751c2203340db86f3201232ca03ac0331c96013407780031ab6357423384351a8a442424b40558066392c026800301ee00cc7258199009a0214077800307ae015470884330a46147403d867525ce046457683f880ab00cc72581991d32065c74a81a5000a3ae406a81b70de6402469880751d7100ce0518e1100663a6402a8eb900ea032202ac0911d6a015400180f6828f3aac3bc8eae81ef10c42338d530ce2125a019c0a31c2200cc0488eb501de00140c88e9501ee3a2c0b384c52616051c0a080db81b63ae20a3c1c1018a016c00285191e463af475b831505621f342338df081ef00140d580f70a323af475d8db30db23fb451640f79c223ae40198005085a0502051c09101463ad2065c00d1d15028e21980a28123024406580c5018e3ae47088fc11d31024675d80911d1603dc002876681ef00347084091807e001404881911d3229e465b86f081233a5407b81ab007e02443cb86bc828b06ac11641419c0a0314660413985620302064c0d5000a38143598fcd1a4d003607d804702d2003201ec30703663dea00ec4c5099210442398ebc802f005c9e2890a802f15b41e740058006053c01e8e99003a384475d898f02c239d435180c9000a073c1b78b6e800b008c01e8e99002e3ae400e8e11131e3aec0b08e7502ce053c07d81912616146475e80051c9600cc0629185261a3ad421f886d1d6d032601e8e99003a384475d81611cea06440a08eaf007a3a6400e8e11131e005c75c80c9090a000c75990491d560acc28c8ebd1d76058473a8167098a1a8c0028e4b018a016c0a78d5b1aba3a5498583151d6e1e3c43640c99aba356c001814f007a3a6400b8eb9000a392c00e8e1102823abc09c841b018a178c2458487039e43b41d5868f0cfe0f1c2f690490191050601e8e99002e3ae40a780031ab635740a0848b0be617d478e81ce828300f474c80171d72053c0a084851d6645341de8023073a49a20a0c03d1d32005c75c813988ce1262082c281050a0a2475583ff1d3d007601e8e99002e3ae40828ebb029e000c0a08e7502aa3a2c0a3812500f6007401081451e4e119c6f8813924ed051e00b84351d71050600b8eb9029e0502082c0171d72053c0828e75028310d44214105802e3ae40a7810f007a3a6475d81551d16000c8768e39000a0684739836f086a2dba002c03d1d32066473a8005002e3ae40a7843521b9005e00b803d1d32053c08290dd08663ad475d8199097e39d2082c017007a3a6400281991ce903fe8a68258802f03fc74580171d6a00f474c8ebb131e05547088e75086605ca07fc0ff007a3a6408281671cea00140a7803d1d32051c014814b236e059c1258ebb242206841ce8da712da4a22082c0171d6a053c0018105028a1c8400e8e751d7605847ff8e10820b03fc01e8e99029e1f6c0368105229a362483f850b08f211d42028ebb1d7e45fc21485e5171504163ed80171d6a041473a83d706be3aec02581611c2100160028e10820b005c75a831901fe00f474c814f1aba1f6c08283db07ba3824986410580aa3f9c1af40ff802e3ad412c8003029e10cc93b40dda77e30ba06dce1100eb10ac75d4017883e392c00b8e110ace01d43594017802e011c061ce75015b12fc75d40179c96032c056824b1d3e151c00b8ebf0bca03743ae876f0b0a13bc75d4017807a3a643ed814f000601ec0568e4b04963a7c0618547004600fc23c8d5b1aba407406d86fb0ea244ac87183d1002e3adc0fe81ff12da044c8398e751b06118206dc6c1229d) (q (ReplayFast.packedGroup 6 0x50c28f851b27124e64731809b0022020c03e846726ae05a20a1c07d01060474409839d1c7a02cc8c1829b052e050c72f416998e239320a1c62f09e60b241d0864f0285047671e919281673fd454b866b19f64bc413f80b3017e3fda02cc08b00460162051c68903264d4410d885e80b3334c3fe80a30226016440f40a380fa02043e487c50f8e451439f8611227e0a343e880ad0fa9022e808884c80b33d0c8a2404989d204bc02c402d8aee070a012cccd197e17a4668401b829e006c0778c3d067a0cd42d182ff0d1e25cc22282cd02d212442e6807b03de094a00dc14f09b6022c05181b9005a009400d8853043a0cc2016c14f0116028c0dc84db05fe04741988049039e173c2e8802c83730ff422091c8805b012411b8653005a08740dc92b10a760d7c8dd840901823ed426a93f520e218b20e7d1df0472087208ec08b01460bfc347814f023a17e42fd838f1349047604582ff01461a3c0a785d1134a1804072811d086a49da08ec1cf0147022c17f868f04b21ffc11a8853134a3f14300869b20aa4f6c1fb408b85fe022c12c82cd2772028c1a9822f04b6136c08e896506f6154a08ec08b059a4ee413640a385fe427c1e287db127e4c8c151408b81160bfc34784350c0217ec2c880a300ee22e41bc893481170bfc347814f0116419c05b80b901ca0472045c2ff039e094a044c089011602ec05e8ca083ff330c662867e839f091c0e741e388ea30620f0cdc90549073e68780ee8387008c4fd41b9843a0dac18b4121824215dc0dc86388243070c090812f17c1070e2b68571024206e609788648367005c011811300a1005e00b890f1eb6241a0d6c3070f523dea0d5c39d06c5069632280ee833f302c2458667206a093c0bd917e832b008c1c2418d85de07a20c5c303073246aa07bc52f01ed061690983070c861eec7cb8da3096e3dea0bfc325079905b631e8f9882570e7409541698d1a09420afc41b04f9051e2778c20826319240984141875e1cc4688413d8e2a258c12e828a82730e64654413794aa045e908806d169d04166888b408207264c73e40ff8e0e4cec235878a81ef192c0b68550819701b402880cb178903ce57d81e881ab223c089892c8197044c00b40c98ae20eca063d03701dd031605680ee81874bdc2a740ad8ce23e942d4868d015a14643ed8c14815b1a34056851a816b18fc8ed40ad891619c2051c0bb017a1782050c0231379024601188a0811b437413040878c622b1203acd25033e037c2904065a06a03ba016c02d00420872028d3eb072500ee067902f006e1f82019c7a32075007605b82c527c9001635d872308f9000e0028eb91d66119c3ed801d000603fc74c4005806639d400e8e11006a023475b800508b2034421680650d761c8c03a401da0b204da001c0030282392c00e8eb500a200ec643401d8006007475c808d1d6e117c0d48005083e035423e87ef0ebd00ee0198e75007602b475a403b883600740d480331cea10cc75d80551c21000e09b80031d1600cc73a8091266e3f0c37980050076028453c403b803a000c7458091006639d4078808d1d6e117c0d481b1010600146b880c7019a392c2478e10800700ec70880a31d2a021c02d808d1d6e007422f81a9010600140018467027212a2051ce110066410473a403b811a3adc00e845f006639d4048803b088e3a5201dc04b0076106c043810307ae47f40174091898a39a201dcebb003a06a40198e75000a0154708803b036e031c0488e4a80771bc47e6803b006639d400e81a900aa3844048d27f077e0214129846713b100ee0d880331c96066c04380b5006639d41548e9f007639540838eae80ab00d412f401d8362023475b80331cea3af475d805508b23ae406280911c2200d467e86b11f62030c75a8431198e0f5c745801d266d02460d88ebd011a3adc02a84591d723aec0198e75086a028c04840c59d7600cc20d842f1c22028c2118eb48147031422040559d663aec0198e7501223af402a81b10066028c708844126aa05fa051cebb085e03340198e75006a3af4001805508d2412475d8cfd0d663f340518e4b011e02d44b640a38d6606e43588c9d201203340198e75006a016c001846920923aac0468eb7000a021493f8cd920c633dc1408ebf21720ac475784d708e209ac8178013034a31d202acebb1d7a023475b80331cea00140018eb90282392c0428cd91d7e028c708803500aa10ac67e88571d6a1ac42f48051193a3abc6a2906f19fe0a047558e9f03aa135a051ceb91d7a050472581b101920354001808519b23afc0468eb708e6028c060904905620b0c7558eaf182217a43b083110e323ad42e383d7086633aa064cebb0066106c20e90dd1d6a0316663817e814702340019131209242e2046c137011a03dc725408d9d7600cc73a810502823af40468e9509ea3c8c048408d811a3a640198e75028203cc0d280a30de23fb40c5408d887603140468ebd1c223aec1ef80331cea12fc06580c91d69041621d808d018b000c6ad8141086a0412046ce11018a0232082c3df08da1b3c7988497092a43ec0ca813c811b3adc0468e111d763ae421580331cea001401a80650d761c8c22d8074811b000c0468ca5026d023675d80331cea024423283d91bf6023424590fb107214c41f9408d800610c49ee403b80763a7c1448eaf011a) (ReplayFast.packedGroup 6 0xdc41ac821b045101963208f788037006c032823a8037006c5a44137860e0c8c7cb80c78e8e031c1d741179eea0eba082cb011ec245b2063c7330e8e1eec7b3909702620eb47c2917b057a034c280820c815f132c0e1401b84a2006c0578b65030a08ec3358b71073a460a057c1170036297c4b08b710036008c4f68b07047602bc5a380c519a62d3481b88cf05ba2d048ce8ab4815f08ec2b591ad169a1c9441e8729206e233c0828ab48037006c09b8023015d006e09b801b0046270200dc1370036061406380c5169a444c3dd87c30046264c3a5892304a6083c1ce8454818f0c2c09b801b0c7e08ec5a3825f018e2d04011883d1246233c4bb812f0b620d0494b906c818f031c11d4137803608ec09b8257042203143438b47107a233c131843d1681098e29383070c7e344409787330d5a3db47cb899315e21f0c28191ab195e129483681f3057616ec13342118036155c5a685b701de08444a942578036254c12b8b4d0b6e155c5568211873a061411d862f0d1206ac108918284af08ec31783e50b1a2ab2108c5d71ba5006e00d8136815f08444d8401b84ae02bc5a3801b04bf15ac5a6401b8a4e008c31f823b107a233c00d89cf235a0c1c39587250d3a1d3c25a83cc84af02bc5a38023047615ac5a6883d119e095c8bd87bb0f7a3e5c39a91ad01de40dc08289c084af008c11d80af168e15ac5a686870c7e06142d8855b0bf20b541d687470e923e5c39a91ad267a2702057c63f018a2d342db925f018a2d3405786ad0f86444a057c23b04a6095c46780af018e2d0212bc0a70475094e11d80232022273a108c23b06e608444f141858912094457c8b510cfa19d43378185168e326411d91dd169a16945a5895305ba491409b418596a2094457c823b04a62d342d18b4b030a16ec36b8b48830b08ec1298b4d030a254c0fb871122f9094e0c2895303ee12c433a823b218629520c2c0ef030a49f411d41858cfa08ec3378fe5169a169c52a8b51169614a40c24251a02208ee5a7823b00e509063678df50a6e105211dc92b022e19c411d8b4d04820b745a7802314aa07a40f88ca913b9092e88981ce84832d3c011823b14aa2d340f481f1041e248c4b087110bce32a211dc0ef073e2be211cc643061a3ba210ac21503d1052640d90e502924cf2109d14b06f6001a0ebc45306c9065e8d5903b146d01a64be83d5007201a4358819703ae1ad2027c04f042506e60d781b8839f45ec7c28463060e1d2c39786ad075a0ebc8d58f6701a606a40e7401b8702006a06bc0d708b605a2117c24701ed08b687291aa84330dc419b4217804624ba008c011068908360088fa6840f00448e142018022490a0f7c0110ef90066008801883db004434c41d9802248320e7c01121f9070e0089120837300446b8419780221a520c9c0110d3d05a60088726828700447e340a3814636e208ed3ab178903762d6866903b1030e1f589dc816734348fa40a983d22e9a053ccd301dd02960528287051235ca052cd3b050a34fa051c4bd1985026e339867b079628aa045c7911959020e3cd832d18d1018e03186b31f9a447a040c01701ba4f0c0a3856b178901fe305851080fb01f476e85eb1de501f62f285e71db101664798be680ab190c8ab401180aa01b402c88330116020403e88191e061cf41818055271e050c31e8733267a026c00880a700fe15b42bb91ad18dd01fe040805510323c0c39e818b10e90166051805900fe020403e80550c6e4a7c2d881430e8e020c1d682d50bce205c40885a30a19016603f808100fa015431b929f02861ccc0418587002202a4053933d00b24e3a051c08300aa028c2d285a3105215dc41740a381de050c3dd88091f0a13fc8bd85b100aa028c41485770af620bc8a0881c8147020c02a85311e7a258c01380c303da050c3d380551e0e020c0e98f2309de03bc7a288b0810701cc02a407d906e01f404180b300aa06ec42e407d81460294011880500aa01b40f4881703e2083c03e87f2814b20dc02a83fd00e6009c19a8f2a8147015441b806d0376020c052885c80fb01f404080a2814b01542be85711092008c3fe807300fa020489c81f10266029409b81b90fc5029602a8571109210240418851014a05a41a58054814b0294059c06d00a9029602a863d101a020e02a8837014a06ec0c980230106200c3fc87fb100e01544fd807d010202cc39f87410c221f0c8898849026607a448087dc8107015441b80a50376064c011816900aa01fc040811d109215c44398083105d047602a81971f16070c08e8829102a21cc39e8741061615f439a87c301f2155420488548387015403f807d010204cc0f481f11bc220243ef81b983161c5c147419780aa01fc0408875010620ca0c9c05500da20dc0c98055106e06ec0cb8b4700e615d42d189591091065e41b8379106e01540dd819300e60cf443341938d1e18c42d4829e82d31e9c0a1c02313261ff48a2881e823b452440140b380fe02041c840a586f220da041c08303d1028e30c91aa8117008c403408383e2378202ac84d00aa03ba02cccdf0ab633b202ac08b014a01fc04180810d12016471e839d016634ac8c18143053a047474b8197032639dc74d80a31da6148c20d80551c2610dc25f8ece828738f40a191931ca1050e08e808300fa0e7471e80b323060a5c72b86890502))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc47e687f70d4232f40e8803f0ece084a01fc003197e0a0414c8d95000d00e601f80cd002a000c318862f191236846eb80cf007236fc35986b91f9a1a9402d8ccf047e1e6c0418d6b01f60a0415a8cf305c2023c1d58cad032a066419c877b1a5d016e01c805b083618c431786330366155c20480bb19e6054c07888e9112a01b423d84b900d222aa05dc0031b4208fc0a58d6b067202ea01fc0cd002a119c07380e318fe00fc25e8c5e807f000c63986310c1e185c33d862f0cf208fc3cd808318da03ec07e8281056a3184095815918ce066462e82ab007e1e4c82483ab06c20652071c0e70836000c318815b01d608fc3cd808301f60a046728cdd056a038a075c0e702c212ec66440e78c6218bc319801711d2102423d88f281c7038c38f90091d0e36fc0ad8cee81c7033c3ed860f0c2e18bc17082e50756179c0ca806d06c223a40ad816319f24f6c66b40cd819a006c068c42708463222066c01b18fe10bc6eb4015802a36c405fc0570c62354a05dc2b50fce4d3a00ec6130c5e19e4780859b0b65005600a80030c6219ec33986790c66363c63b8dbd056e00e412c81dd0bce109c878828106f607fc25f8db8802b000c12c82cf0aca0eda001c0150006006c00e80bf019a0b1423a8d65017631fc330808881770054066800323ae008423a80e300f602ec2f893288177093c6da8003002a033412784751aca02ec00d40cd819a000c00a86310ce618bc33c82c100610336309860f0ad219e4309801500061b3c2cc80bf0c6218bc122807307e6082c63f40bf8c62000c1f9801b085e109c6eb40bd807200dc6a54099808a0262044c42700e3107c642406b87e6375200ec61507e1000e3ed8002800b46a4610400381d60014001824f003a00540388c6700d646dc044406b8006093c038800518ce03ac00e8015272e01ac044cc6102b23222038c0eb000a000c00e801500e202240358cd702b634ba044c67b196a06740a991b719ad01c607580050006007400a867b02ae0574038819d236e32c2038c0eb000a000c00e816302ae0054679806b8cf618cc8db8366803b18bc47482430c62184c307867900da01cc51582ff05fa005c2278568800718bc0758005002a01ac044806f01c609140018071178a060400e4071802a03ac002806b011201bc31886130ce619e40368073029639bc67492c300e20482044c0eb0c6219cc31788e9002e01cc1768301073501ae002862f01d6348c20d8015011231dc03780cd11d201ac03686b702961bd453c8ce8811302f420392c280df348c33d86730cf231dc044815d225a07fa002c0e7020e01cc00e840701ce01bc075862f020e01cc00e8457017e106c5e28181000608f41228d4318ee059c7ca8db51cb203440024167802a18c433d86730c5e19e40d981ff033206440b38ca31a0e33a471d86b1044e2a520c0c55b08ea36f200ec6130c1e063c060801d0389041e30986791cde18bc075806f01ce0054318867b0ce6030403891e5034606040d9801703fe059c6748121174d01be07380eb0c2619cc31786790786065460781071cde01ba083c107017a101c6f841078c5e08445e280eb04860f0c0ca8339049e092420d81070476080c1128c6d0ab60614647818f1e65080e69b855b04063542112c0d11cb21ac435d8ff10e46089211dcd670ab637a4101c2c504d9041e318862f090a122c08389d9040606fa112c47d08ae02c422e818f1e66445c6b7421181d618bc1e1806d032901be6f8807123ca0c144c38ffd00dd068e309867927c101c605c8070830318541da40eb802a01e407580ef017202fc242868102f641d2075c0eb0c2619e407781c926ee06044ec822500e506060779377039203ac4ec86130c1e18bc33c83051aee228c112801d034503ae0da82eb01d63c4c3aa40eb85fe005420386310c2a44cc23984f7030102261088ce8802b022400a840f089902ee20f8db08113005404482ed0602103c1aa40898112005447a80bd1e6e02ec11d40bd8c26183c12840bb91ea184c30780eb020e4b441824089811202ec17483a6811336b400a82490112103c4ec40bb802a184c30780bd0176094605f801c817b02f400a86170cf618cc11b840f240e49a40c740bd802a185c33d8633017a039c11b920724d2103c06040bd802a102405e823ba7ee03ba05ec0eb0cc202f424b42298bae16cc6de41c58c2618bc33c82c31cde0b140d1c5b31ba1005600a81c505d61f6c0d1421198ee055c69141c581de071400a87db0c6218bc01881bf04220df4101421185e60ba49eb42038c6218bc01886130cf2080c1618e6f189e3742101c6731e6e4f1a0e2c7db00e6184c33c8e6f002a068e318862f00624f2407741a18af603bc9e4801a802b1f6c18082ed0cc200520c2c475191d022633d8679055a23d2037c2f50b4e02243098e6f030a01bc0d081a305e608dc10141a38c2e184c2d38e6f0c1e19ec319836101f6489c17981a2834302243098e6f0c62183c30b86730c5e07146f891e5040606841b042038c62183c30b86730c5e090c1ad81a1a25a431c018406f830a0bd42d380890c2639bc318867b0ce618bc319806f038a37c48f28987052a06840d18243019607fa0d1c60f0c2e0d841018c8b236d01be17a85a70112184c737867b0346422414a806f130d061617a85a70112070430786170ce6) (ReplayFast.packedGroup 6 0x36c40af84fb0b9201ca002c005002a003c0104015802a006c217801b27a2034463f4021800a007600193f2802b32243188043084e006a007c48b01dd0016001800f04aa001400a801b0c6210e402b936c802b18c420d8015279a00140388015800a007400a84251bc90076215842108364f446eb40158c6200aa007c015000a000c318862f0c66003c6ce8051017e007401c802103ee0a0c6218d8105ba3c041b58b2e8043000c0028015001e007411f867b0cf200ec1538f01021a371a00ec0051b6a003e0108015003a00d401b82810dba018c05f800f007e0dc4017403f8c6218bc3198017036632e40cc804d024e345407d815719b5003e05f86330c6218bc02880030c2619e40fb8c430bd617940078da8806f00d400e800300420054318867b0c5e19e4319803f1e0204341b8834d0076032c00b82af00a600dc6a34053800632fc672819902ae347a01bce590d761c8c01b842d0bd643c40589426807f007400180150cf619e4153803b8c6218bc05f8fe8801f0b3c0074035803a000c12d402f9e02000c309862f0cf2126c2cd805a803b0054001823f003a363c11f80bf046617ac31986310c5e01440f886130cf200bc4c3825d25222bca017c62f045100760ee80150c2619e4780938317aa166c039801d1ba10086010823f18ed008600a80bf0c5e18c40018c73000a32142f58c430c6619ec33c8c6b24ca0a9c780810d18f500560108003002a08fc6c740218042000c00a8c73000a367421685571a7e396435c825b0e2600fa010c003002a00146ce85e50aca36a200ac005002a179c2f585651bd1005600a8557000a008420d802f056e00d411f803f00064f9c39d86bb0cbe15946a84035805e0adc2b28dbc805f155c00a80050042106c1188237046a18cc4fd800327ce18c401780390076096c029876f0e761c7c35d82e5285a38ec14080350425014e20d87db0aae0014339862f0cf215fc2c18073034203bc8f28df124f637cc037818309fe417c48d403b8836000c9f3862f007600fe2c1857f0ce618cc077927b08f500ee3b7873b0e3e1aec1738e870756053c0ca40399a9a08fc6da402f806e4d3c87886b903ee211a010c63100360224216806a802b00143188015003602249e64015800a32142f58c890fb618bc20484070666410c0e4936e800b000c318862f002a029405d800518e632240478255004215942048c8f0bce17146214021802a000c05d800518e6023c12a86310c5e02fc62185e700a6323a002c0a50176005400186310c5e00bc6d08d3f1b2e151c12d8255007202fc6218005080203bc31780bf178a000c31881bf062616dc6d44005800634fc2a38467083618c433d862f0cf244cc20c80051b32008424690f7193e00ec1538d4480731f6c318862f081208d47898004805f005400182550072029420d8015017600bc06780670d721c4c3ed86310c2619cc3178679007e155c2b28409017a179c6a88dd90a8e1604002807311e6166c16381c1278d02f6204855708361f6c2c1835d1e1100fe01c80a50836005405d802f0c6218bc3198051017e00fc2f382b7188643c40fb80bc807f02fc01f862f179902fe309867900da01cc24d903e807f0054317803901763d7401f80bd8976352a01fc0150006096c01c80a50176106c01d84bb1bb235f401f8e40807718bc31887db00060b1c780806d1432020407393c909c62f9a01cc0a50836005405d802f019e019c35c87130d4a353c6eb8547017a377c01c80bf019a179c6f78e41226e161c01d8d84819b18c43178c43095601b47808d84817f106c2ab85650afe179c6f740bd802a353c05d8dd70a8e029420d802f019e019c359870907a60fb205dc431014b0054001862f0c620954018801b0c2619ec33c84670aca125c06f82af014a1b742cd40a58cf2000c33d82af0c6218bc039849d00c627a2047cc6b0a8e31fa045c9990aee26aa031c003014a327c64b82831935016e2d98da91aa20a0c6c54053859e0eda01cc0150071010e1f98dd6807f161c01d403980060952017c0bd18fe010c6354015817e0052015c41b07e5005600a823f005e00e43ed80cd002a00fc0b7805b00a60dc40158401027e12f47b98d2f00c6022a015c9a700560532029c67b08120dc4029405b897a3222029d02d245900fe017803f1ac612fc6b5403f805e00fc2608dc0807f00bc08780390fb6184c307803f117e15a201fc02f0072043c3ed86130c5e19e40be846701d222e4824859b00e62f142ad8def097e3762017c02f0c5e18c47ab402f80721f6c0668015000618c4309860f0ce618bc204823f0ad200fc0b58175005e36846728d9300a6147c02d8da4805f00e400a80cd047e00fc0ba816b0c26183c2b484090fb618c4339862f005e32246308c7b00a6147c646805ba0860014264857717b9014e33982d1278e11da017c039002a033420d8403047e00fc0ba816b00a6184c30785690aae053c3ed8e870d621adc7f886f500b6023c05d81df023200ba034c67300d102ee06780030cf619e41558d851aaa338468d80df27aa069c0098d7904ca33642648d86811f1f6c001867b0ce619e412e87f70556037c6af808399b201a628f80ee80b7033c0ba816b00a6053c3188633043a07449ea8cdd14f2345a01fc557029e000c318863318be333c65f8cc9197636fc15a86b10d66)) (q (ReplayFast.packedGroup 6 0x12e5d3839703760dac077836d039a046a023c40b073e03ba022c1e9031a342410280da8087190c7c2806520561a0c0858340807f14c4027403b8b6216dc08e40398e4a3e5c7868747022e3e1201bc3eb003500ce0698142806319042648684805f0c2c39e87410eca1cd43e18f8b01f210245e9402b8d1a03ba014c5a31815009e31b8309004e0c8c3928f971e1a1d1c8b78682804f12f48cf40178afa006c2b886370b0e005c594801f0eee10246578b190e7a1d043b287350f8603e432e401fa3ea1c0c39985b10205005e2b880170eee47d438187350bce3e4a00bccaf271e1d042f387c30245001e03989fb15c20d5c00389950b4e005a003ca8713f62cb431b801f23b6001c059401f965a27ec5708a8706ae007c438863700e6161c16b82db004e001c091916d0f760a0c1714007843e01cc59689fb15c22a1c00f8c370a6e047c2d888f7000e2f9439284e5217e2362013c70316ae0fd423185c703521c640b4401f8c6e01cc2c386590192003416a82db003a007c4aa803323e9005e5438871165a01cc00b80c9004b0094006c0b5075a156c00640258c6e196416a801d0566007c3818b5707ea118c010c0d30352050a00fc21f0ab60c9c0f8916c803b196465792910e7a07c439a91f7064d005e31b8587186e14dc0078015195e103440d873d0e82264c39a87c30e8e47d40b686831f3e03e41d782b502aa03c423181c2802b161c12e859b0b6245b4a0e8702801f18dc8ed8b01271e43ac23181d504d100363a4873523e9001e4fd8be5150e0d5c19d400583d2009c126843700f9000e0028015086a00540028079001e19ec339862f0c6649a40018409080e007c0c18df10ac1000e00a8005000e000c33986790bfa01e400b800f0c6218bc0068da91bb237a46de85eb0bb2093462185471aa1003600a8005000e000c33986790bfa01e400786310c5e0204007860f002a001400e800d0c2a008426e8079000e000c33986790bfa184c31785071e6216642ec85b28043003c00a8005003a01e431991850c5e15846969074803b001400a80170836003c0038003097a028c6688cc9004a09341238cb9069232ea00bc0050866005600a8017000e001431886130c1e18bc01882470ad1005e00d800f27a2108c6d8400f800e000c33c86730bf2003c00380050c62184c307862f002e01e40068db9199e091c2b481b2802f001c00286310c26183c3178016801f001c00286310c26183c317800f002a005e0188569048e36e200ac00700064f4a007c007000619cc33c85f9001e0074697800501c218bc31980071bde000c6d085e713f61f6c0308631086611cc21a80c1003e01e40d980171b72059412686e30dca005430390a0803f001c309860f265900760038def0006368420d8cf300ba00140d3843503de3792007c01d000a003c072860f0c2a137421a86ca803b36e400380030cf219cc2fc800f000a05e428f86e6801f001c00186730cf217f430786151bde368467984dd0a3637b46f282b708c601740d780d70bd21c645fe84f72266155ca0a4007800a003c1268007003e00840028435086612f400ac0030ce619e430086310c5e368400a8d4e800f007c0108005000618c4339862f0cf2001c6d08d4f086a10cc30080159bca375c2f585471885001e00f8005000619ec31786790c66005400e82af000e098403b80290ac24a240319399204a41d2014c01f000a19ec3198077001e091c3c480fb005249a48c280470cf2000c157860f0c2e18bc0808cd9204a0d840318a2b16ee2222003c679000619ec00e82af002a007c01086310c5e001c4449289181610247f4401d8c5e008400a88e9003e001400186310cf619e4015802f003a32e465f8547028e138c6058059188610242f581e3199a0a9c04c401d800a0114042860f0ce618bc319918503321e240068029003a040428f8560805f00146648199001a34a40ac8cee80570014219801e802b005400fc00f000a006c0158177003e333c21193d11991007e0078005006e19e4001867b005e0abc06c8369003e19cc25e80831b9500de1268004805f001434b8005001e00ac0bb801f2775001e0018cb9197e0a24003402b8056007e010800f000a000c309867b0c5e19e431980e102f209340b9807b024a437400f804b055e00bc06a8063059609e42ca8df4805f19e4001867b055e18c43178cb9197e332400385470512265a010c00f000a00840d88179005e00e400280610c6218cc036847b006e24345108a8b0226059437291d080732794017800f000a00840bc8037800a18c4319806d08f628ac16984eb1f7610d400d402f801e0014010817901c216c400186310ce618bc33c84ff005e1abc07780730a32180422785d9006100be0078005004205e43188633005e11ec44e403589de2242017c0030cf619e40078005004209340709025054e05e431886331b42353c6c2828308f62662010c021005e01a427f85b10c62006c25e86af0afa01cc2bd832b0b923112017c00f000a008400d802b02ee13ac667402b800a19ec319808c8043003c002802102e205dc8ad402180d20014076800f000601b404d401d801e0014001860f0c2e03b479c809a801f003c077401580f20012007c00f0fb6001433985230a36038466c8dac801f001421a846b000a039424b86310c5e0074245801b07e6) (q (ReplayFast.packedGroup 6 0x3bc33485a700ae15dc2b6802d1eae4a145368bcf162614dc7aa83070b0e003c00a82d5003900d627b800c8027079c03680350aee2f3c0348049006a01ac2bb928503ee0d5c190872f0f5e197439287290ada2afc0098a6c80d700d40164069806a15dc58940498092251a02dc2d90759012603680350a8615dc0458945008624e201ac06d00d2150c32c800900e603bc945848b0cd2168c09d868d032a22141d1804900b601ac3d28f0d1dce00d47a3851a80d71a3424580670ada1f4c9ba40698a861e9c3dd806d001201cc077928b091604ec34691f100ce146c2b684ff0d0a226a033c06d0411016e7cb81f7235a01b42b6903b147d01262b68073068e27da021c63d00861cd43b28f8b0092004a021c04300190126006830b0c7a010c3b287351f164cf41a085590ab61dd48738055098e05640a2404380e61cf43a487bd20563c0c1d78f9f0246061c12e81b109fe16c427c80ef0c4e443c2cd86750cfa01d2009c30b267a0d0402183ad075e034c15a815914f21bcc378900d1fda1a843fb8a9500262534527404386161d1c3a289931e1a0cec0218328808f03bc0398587008e15c402d8049030e4c2c0348f9f09fe13e4313858700ce16c4035825d0b3619d44b1857100d23e7c27f80ef241e15dc8a888f280d7179c9c740698c7a1eec3de87c313261cd43a5920880cf0c2c2b8863d0d06497c38187bb0eee458202dc073008e18f402d868323b615dc3de82dd1576008c0c4818b1241016e2d885e721d613fc859928f0aee2aec96e80f28093015481589930e8e45ba023c577177e2b0c077863d03d206240f880472056061c9858b9b009225c48f482dd0e9232a43b280910cba153477f40478e7a264c0c5874723d2085a020c691008209d404380ff0b5a011c808805b220607a405580dc80b7083c020c36d072e0e540e382f116ee0e0434884ad0046019c00483f3011a082c366805b0082078404a82f7038e1a4410d4067808e01cc0e38691095a0e5c1ca802305e2019c363804116ee0784023836d05f20e044748069108a48941dc406986da0e045d34067886a4492032cd0d212d018e36a934680830e74020879880c307dc0bf4003800606aa02dc0031929015e00191088083000c1504011800618b2004c01b002200241f584eb07e60e8c77b40118012006c02b8023161e053c00888011372288427591b320b6417c78887af0352118c3a583ad01a60adc10640118022053c27580730b0e012c3d387a50f5e3e5c4c987290e9623648c78041063e0164545880b147901661d783ad01a618f40b691f50686069c15a814915ca3c3c00b905e802301cc14085a7073a13ac02587a70f4a1ebc7cb89931e1a1ca43a588d9075a07c416a82a704ba32bc51e882715ca073c12591f520be088c00840578012006c275804f00a7008c4fa404f80a2013c140804d00961ebc3a587a50e523c3445587cf118e3e1412591f5075a0ad4008404f80a2012c3d7874b0f4a3c3402688ab0f9e222c4638f85075a3c4482d81a905b60b5c00bc4630419002600d8009002e013a028ca8b069e2432027c1bb11c213ac0dd804d80961e9c7cb88d680973e2c7e5404780064a3200bcf6901dd002600481bb13e900360069011002e2c2a01fc30b0379005e01189f1002e029c00640258ae6006a00bc0ef002e298c006868911be00945d44031860e1aa2017d0351725009601c923c803f034c1004017a42200365d4801700622e9c0268073009e007c140803f163a29dc0128c030aea006c0118a0b001a2fdc16a8028804b2e9c027804d00e6007c1408017007e29dc567830b0b464c1c2e48db70a6e097436e8389005e4c0200fc04f003e2b3c0258024803f00940278051003e012c0234051809e2e9c0188189163900960278ba700e6005c01f897e803f01340278ba7003e062453b401f8062013400f8051174e15d400d8309009e01cc00b85e322ba216c0124051809e2e9c4c081891805007e184804f174e013403980170aae4c1c12e838925221d044c981f10f861d1c0f48f9f02460eb41d7897f14ee118c0d48207003d013e0018017174e01cc33480ef2212013c2b683471301013e0018017174e01cc33485a301de22140279109068e15b4506404f809e2e9c0188073002e03bc34685a30c6e07dc2b6857b020a006c09d8b1e809f2e9c018804d00e6005c07786690b4622143468a39153e271c01c91ac809b01b45d3404b83122e9a023c0231415005e5d38073174a2e9c0238023006201b42bb8571163a29dc5058ba9180618f41838537002e25fc16e91e90166476c3a48745043e16c43b287351e1a23dc32e80f917a5005e5d3806d008e15dc53b8023141600c45d483070502005c567404780622c2c5d280a903e22e9c023804b009a0b740368b01147101365d3818900da24ca025c02300da26da023cba9174e0624011804710c2283c4c2818b02721d243de82db075e45ec7c281a908c6076437a839925aa1ad40ac8a78808f2e9c31e81890046011c09c892923d2476c0f487470b6207c409e4047974e062401182dd1252062c3de85e722f500c6023804b17562e9c03980030096011c1cb87e9180a00c461e8a768063071c023804b159e008c5058ba7175218dc1cb830d0e661e9c3dd857123ea05b432e8f8522f6300c10f8129006213fc2d8902717a5) (ReplayFast.packedGroup 6 0x1bd43dd87bd036e3e5c39a88ec803306a4183864308c645ec3dd87bd1f2e368c39a8f7b25ca054400c40978a4e0c1c32192351f0a3db483e91c103e607e43dd81a701a63e5c7bd8451003300643534013806248d496a8711195206a402e8012812b105c05c8240810f01c428f407980f203ba036c06d00ea01c40774005800a021a001c19f0005024600289d2811f433c001408d887a000a045c9770005020671e800280fb40d4001407b9f1a000a03cc667000501d67b8800280e31a24001406f8c9a000a036c64b000501a60028b2a80cf00145244063800a2c22030c0051075016e00289d080b300145884057800a2cb2029c0051641014600288c0809f0014463404d800a276a025c005166d012600289ae808f00144a54045800a253a021c005154d0106001843d02f500be0019037005d00fe001824d045d00d60018243049203da014c3830005009e81b8002802f00141d14015800640d405c848d0f1900469088002801f18fc3208b92801b030c4fa40038006001600780ee8007009c0118005009619a40248045005200fc00a804f002e0164028839d0b4e000c349804303620c343a387bb075a444c16a80670ca614dc006821900fa01e41d880350022025c04092b0801b01349b28641215100160248045007e0034002804f002e01441ce80ef0082010e36f8b6b030e043c089862300d101060d8830d0f76444c7fc80670c8201342048082801b00fc2c38045009e005c02c805100c24d1c0c385ad008601048b9800c808b012401f82dd0116005c1848b01037a07c40fb804b2272001201fc029008d00ee0d890e6802b00a402380290116005c022805300920c74013864300a2005401f882124be0014025825d0b4a00ea022c0490052005c0458071008e014c1ce80ef004e011402b810f0226044403481c10c460c340c387330e8e1eec063806300aa4b9402d8f8505be16e40dc40578c860e74140830f16d61c940d88f0d0e52400411c9113192500a60778023009e00a4036872b0e4a1d3c7869001002e02b4002807700ae009c02881f70792152402585a307c101b600b80ad000a40ec0fb807700ae0142014c049011600a4035c0ef00ee015a014c06d00a2031400280ef006e01ac0348113234e1cac3ab802905aa2c0400b4029805246fc02585b1234a005a036c3e903e24804036800480d70fa405688fb011901863a087c300d5010e2d6862700f62a947c34041801a482c003402d860e190c5ab401d8226018200ac0470092013c03784b100a5003e72190110046023c27f8d0f06d601045bb8fb900ea061c00a800f005a266c0214015812244f4392801d1e360052048c0710645023e04782eb0a1e0de41d4408f878642541758691036a11cc4ab408d806e0012045c023009d01fe03f8f6c8083390c1bc869103ae043c0e38397033a01045288e73202201a434b83b881131dc43de40878046275a00dc4ed00350216273801a810715e400d400d89fa0032040c44b001901f6283800c80f712bc0064079894e003203bc66b001901d602081fa80d7444c03540738f5a4452038c309060e0052037c04f00db07dc028406b8266019a002c005177900ee002803a80d300144744067800a2f1202cc005109d014e0028a6e80a300144b7404f800a27f2026c0051731012e0028bca8093001458a4047800a2f32022c0051095010e00289cc805b00144df4027800a2f4200ec00515ed005e0028ac0802b0014522400f800a28ca004c56f0035001e27c800c800b00140c48006800b002400788e1001e2efc002863720060052004c007031201b40028009003a005c00786b514cd0076003839d01de070400480730b0e053c002800f003a012c3d387a50f5e3e5c4c987290e96463c1868115063e28f402c8aa2803b002400bc4e1097a001c1408005001e2aec5338135161d004e06982b7002d0026003839501dd001e077800700e607a40f8806d001202b40028013003a13fc3db81968013001c002806d03d207c40048027148e1ad427584e10ae2006c565840915d5009e004800700da07a40f8800520761cbc3d780270cba019c53a857d0812006a013c00700e64fec2d280ad09d6138400d871d008a0fbc5cd4009800e01b40f481f1015a001454d89ab06ae2bd48d587252002002497c8c568013001c03681e903e200140568a9b23561c948008af50d6a40ac270818717ea4c2c022400780da0014007802d0092001c02784ef116222ac02188c6800f0124036802d001203bc002800f2516001c51e8a87004e2932003c0ef00da0024945804900da003c0168023000e00340238b0e809301b4007802d001203bc002805115162cc49458c45008e0032016c06d01de00b45bb8fb904560dfc007800502361bfc479804d11c100b6077806d0012003c17e82eb03f60ae45cf4015801e2aea002c02313fe0014006401383120112002c0ef002a008c016804913f2014c2d892dd1e7a027c0368023002600542988f3d0b4a27ec7f093fb25ba07a457d8963042a0e7c0c486590dba41a414980b71a8a01a40ca800504b101a60e0900e80a700540778023005a13fc02489f9073e141c357806d09c226d45848043138901262c38072805b01cc00ec21503a608140f440158046003c4fa4013801e03bc0568052801f004c14085430cb201b400481bb00e6)))) (q (q (ReplayFast.packedGroup 6 0x437408781b10336061c02a88b08043003400c8013003a00840188be88043003400c801d002a00ca00ec647060e1284097802c803300440098a670022003400c81f714e218fc000916d146d00660028019002203bc3228930803300140088029001a00dc00c806b1261006600e88a4802b000487c400d800a031400a800d07e600a444a801b0022005c77b401581de001403d8029112a004402d801500fa122c3228007000645fc91b85ef20ae05ec81281b101321a5c723891f124205044934013818a0016014800511d600640128005004622540138011004207c4009888105ba2c0445840218022001401080250032009c89c88e51106498c4524027804203bc9d38621011d00960028050804300640028023112a004402880ef004e23ac47088a511ba1f2c18386430942031c8e98da3110614a404088e48033239c002c023000a044c00c4005803212f4002400b89c6018a002c0210672005c077814f000a008419c8031029606c4749812f0072281c50287b9005d001601880ef00420ce400c810f029e00140a583b8800b00140388524800b00140778027029e008419c814b025e006c19c800a800b03bc013801b000a053c01083390032043c502802502962e4c0318083140600fc099803503d60b74493400581de009c010806d008200140128a28800b0084077802700da0104021800106ee0014040803c808701b40d8802524b60012020ca31144a2814000812f011241b2010c011136500660108011004626cc07780270046008400c89f913fe008c008923313de138c09789fb01123fe200cc0ef0102006201cc0230022012409780628033008c010805b004200444d9803900420064077807d007b00f416e8924807b076c4fb4039804227fa00cc0ef00220084013814f004600640504021802200e40108066807303bc0088041007a008451b80391261010601e802100ee023c0088a6700fa15ac534403d8042004453640399fa247a2010c307004200c4031812f0c921284271802d8fca024a010cf7b0e4a3e5c3948747005a00e401684e3004100e60f292e4805b3dec39687630e4a1ca418380ef004e00b4261860509420d0c5cd801f9ef63e5c3a387250e523c34972803d1f0a45ec0968463057a0eb400f83ae805b12d407780711ef61c943b4803900ea18d4010812f09a1008607780271735001e01591410916468c04d8040800300042dd801114d616c40038021002200042db8a6c800f004400085b7000e00b40048a86805b000400885b7000e02842dd8a930b62258c89c825d03e24a445214007818a004400085bb000e00245424001804600b400085bb0b6e16c44fc804d0b46010c8a08090808700b400085b7009a16ec4fc80078b4600ac2ab85b1000e17da016c0310002008c0148895005a16dc0218a0501de04bc042807f0ee213fc3a483af0362021a021c001004600b42dd89f90aae00ac2d182c0805b00042dd802313f216dc2d8802900620064010c5a3228203ba00cc339112a281409784e30296002e00b8e928003156c00083070b86002c7b3802d0e661cd47cb8749235600641d6400b8002149c183863f067e1ccc6d184a10065001e2338fef08260f8c2cc4001800e00042d885b700ae16ec03485a300c2002c010803380c600c601380ee8043155c26280948017015c2d1914100a5001e00085b70b76031402585b112c60974003872520023c0c0214007821246aa000c5bb0b6e001c014800b060e1c94181872900023d9a005c0c5235607c489c923d1229000631f85c30b82000402f855d0442002c97287490f7a0ebc1d68f8505b606a418380211ef600cc392402182a20832005c3070e661ab439a8f971b461f0c3a491ab1ef603d47c283af075a07d40d482db03b207b438584a30a09001e00083070b7616dc2d880071ece1cd4005874915c22b7c1d6802b0b463cfa003c3070b82170c31f855d000e1cf44c983030e6a1d1c97283af08a20082003c63f0b861704000805f0aba00c4014804511623c0c003828321d5011631f85c30b82000402f855d00620c1c2dd85b70b6201e47c2800715c22b7c022802b0b463cfc032400789fe0c1c81590e5030e1d1c6d1849f000d0116570807b158d00c6183832100624b5491a8ca90e4a06a416d80338d3a132c1004021860e1cf43a0899306061dd43e187471ef603d47c283af015e0eb2005c7330e6a3e5c4c98749045900062dd85b70b62000400580570116011a005c0c5009645740224001860e16dc2e1863f00420174000800b013a0d0c96a873503fa1d2437d8c0d075900862d885b70b76028c04f806f060e17042e1863f00423d9c972855d0252029c27f80330e8e368c24f84dc80670ebc01983ac81470c1c2dd85c10b6e170c31f85b101460292053d1c1006643aa051c0c50052022c44587eb0145029601480a5014e457444687f10145029e014887101462422052c029122a21e4051c021212d027e04f8bef12f245745f2409f818a022c4ba4033834e00ca010c6ad0e6a1f0c3a48685075e00841d64079860e1eec3de87c31f2e1cd43a588cb064500fe01f8078806b00d403c409ba28e01e204cc24d00f100a60148078812f088c15b87028033149c04b81f303f2034c00c81f7060e190c04c805f068606b439984b71b450266069809703520c1c0a181932226) (ReplayFast.packedGroup 3 0x2242000c001249a499a010c02b011a00a446e401d800a00ac046800b0032191c006801d00c6005491e87250e5200ac0468307002200a41a08bdf0c8a000c49e85a3159601cc5f8400b80320014015801300520034010808d0016009400e8be9002a018a012c647060e243402787cf11e200048de917b0e06025c25087bb0f7a1f0c110924d1f2e1cd43b6874b0a5a3dec09883af099a045408880d30a0207b2005c307000a002c486804f11e20cec47e87450395002e005801509c62fa2010c02500360082012c00d00320c1c0098029121a013c0008711237a45ec38181f105aa1eec3e1821f1f2e1d2c12a8f7b075e)) (q (ReplayFast.packedGroup 2 0x5e1f980370052000400b8ef70036238a005c113001500560008bc6801704dc00f400981de000403e80588003002c0048019000a00ac006808d0002018c01080151735000600e800b0a4e003400c84e3094200040028029004a003200ec00b0032003400e8005004212842938001094200a4012ca23034a) (q (ReplayFast.packedGroup 1 0x1b4000800b178e03bc002807b0916003c001800720ae16c401d400180460002005c023002601b40088029001a00240008015002e21bc483800b1505) (ReplayFast.packedGroup 0 0x230012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33700 : (runProg 6 (evenMask 217) (s33700,get4 s33700 0) p33700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h52 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have good : Claims4 f s33700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4289,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R Z5383 u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1793 99),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2930 u116 116),(R Z6744 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4769,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5493 u48 48) u127 127),Z1076,Z1076⟩,⟨(R Z2055 u48 48),Z6000,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7141 u31 31) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4886 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z5592,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2418,Z6244,Z2418,Z2418⟩,Z3501⟩,⟨⟨(R Z596 u108 108),(R Z5287 u45 45),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1438 84),Z5700,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6474,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5407 u127 127),Z932,Z932⟩,⟨Z1831,(R Z5841 u48 48),Z1831,Z1831⟩,⟨(R u121 Z2958 121),Z6858,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4798 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R (R Z5514 u48 48) u93 93),Z1119,Z1119⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6060,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3324,(R Z7503 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z478 78),(R Z5194 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5632 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2504 u110 110),Z6308,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3548⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5306 u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5727 u38 38) u45 45) u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2771,(R Z6518 u108 108),Z2771,Z2771⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4485 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z5427 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5859 u127 127),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u57 Z3030 57),Z6898,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4827 u38 38) u102 102),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1161 71),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6128,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3375,(R (R Z7601 u31 31) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z529,(R (R Z5227 u45 45) u93 93),Z529,Z529⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5654 u38 38) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2556,Z6360,Z2556,Z2556⟩,Z3596⟩,⟨⟨(R u78 Z797 78),(R Z5328 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1642,(R (R Z5743 u38 38) u102 102),Z1642,Z1642⟩,⟨Z2842,(R Z6570 u31 31),Z2842,Z2842⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4637 u45 45),Z141,Z141⟩,⟨Z1027,(R (R Z5455 u38 38) u102 102),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z5962,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3119 u116 116),(R (R Z7005 u31 31) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4853 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R Z5574 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2245 42),Z6186,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3430,(R Z7723 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z561,(R Z5257 u127 127),Z561,Z561⟩,⟨Z1393,(R Z5682 u45 45),Z1393,Z1393⟩,⟨(R u99 Z2655 99),(R Z6416 u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3694⟩,⟨⟨(R u65 Z845 65),(R Z5355 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5802,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2877 u127 127),Z6664,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4315 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R (R Z5390 u45 45) u48 48),Z899,Z899⟩,⟨(R u99 Z1799 99),(R (R Z5827 u45 45) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u57 Z2946 57),(R Z6760 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4777 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5497,Z1088,Z1088⟩,⟨Z2064,(R Z6014 u108 108),Z2064,Z2064⟩,⟨(R u126 Z3302 126),(R Z7198 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4891,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5599 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,(R Z6256 u28 28),Z2429,Z2429⟩,Z3517⟩,⟨⟨(R Z620 u14 14),(R (R Z5291 u45 45) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5704 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2735,Z6484,Z2735,Z2735⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4399 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z5411 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1835 52),(R (R Z5846 u48 48) u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4806 u48 48),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,(R Z5519 u93 93),Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z6080,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3333,(R (R Z7535 u31 31) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z493,(R Z5200 u45 45),Z493,Z493⟩,⟨Z1317,Z5638,Z1317,Z1317⟩,⟨(R u57 Z2512 57),Z6318,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨(R u7 Z714 7),Z5310,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2809 126),Z6530,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4535 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),(R (R Z5432 u38 38) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R u57 Z3034 57),(R Z6955 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4833,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5556 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z6138,Z2196,Z2196⟩,⟨Z3384,(R (R Z7648 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z543 u67 67),(R Z5240 u48 48),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1373,(R (R Z5658 u38 38) u102 102),Z1373,Z1373⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6368 u31 31),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3616⟩,⟨⟨Z802,(R Z5334 u93 93),Z802,Z802⟩,⟨Z1655,(R (R Z5747 u38 38) u102 102),Z1655,Z1655⟩,⟨Z2852,(R Z6584 u31 31),Z2852,Z2852⟩,Z3999⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4665 u48 48),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,(R (R Z5459 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5972,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7042,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4857 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R Z5578 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,(R Z6194 u28 28),Z2252,Z2252⟩,⟨Z3443,(R (R Z7738 u28 28) u31 31),Z3443,Z3443⟩⟩,⟨⟨Z574,(R (R Z5262 u38 38) u102 102),Z574,Z574⟩,⟨Z1424,(R Z5688 u48 48),Z1424,Z1424⟩,⟨(R Z2661 u116 116),Z6432,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3716⟩,⟨⟨(R u65 Z853 65),Z5360,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5806 u127 127),Z1712,Z1712⟩,⟨Z2888,Z6686,Z2888,Z2888⟩,(R Z4224 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4343 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R (R Z5396 u45 45) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5832 u45 45),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2950 121),(R Z6808 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4783 u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5502 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2076,Z6028,Z2076,Z2076⟩,⟨(R u126 Z3306 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u42 Z450 42),Z4896,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1265 121),(R (R Z5603 u38 38) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6284,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3525⟩,⟨⟨(R u78 Z679 78),Z5298,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z5718 u38 38) u48 48) u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2757,(R Z6496 u28 28),Z2757,Z2757⟩,Z3821⟩⟩,⟨⟨⟨Z35,(R Z4416 u93 93),Z35,Z35⟩,⟨(R u84 Z947 84),(R Z5416 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1845 99),(R (R Z5851 u48 48) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4815 u38 38) u93 93) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5527 u93 93),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6102,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3351,(R Z7579 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z512,(R (R Z5211 u38 38) u102 102),Z512,Z512⟩,⟨Z1337,(R Z5642 u127 127),Z1337,Z1337⟩,⟨(R u121 Z2538 121),(R Z6336 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩,⟨⟨Z758,Z5315,Z758,Z758⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z5735 u38 38) u48 48) u102 102),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2825,(R Z6538 u28 28),Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4591 u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5439,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1921 u102 102),(R Z5867 u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z3058 121),Z6976,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4840,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2213 u35 35),Z6166,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3390,(R Z7663 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z547,Z5245,Z547,Z547⟩,⟨Z1379,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1379,Z1379⟩,⟨(R Z2610 u116 116),Z6398,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3635⟩,⟨⟨Z811,(R (R Z5341 u38 38) u102 102),Z811,Z811⟩,⟨Z1659,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1659,Z1659⟩,⟨Z2858,(R Z6598 u31 31),Z2858,Z2858⟩,Z4027⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4681,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1053,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z5984,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z7071,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4870,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R (R Z5583 u93 93) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2332,Z6212,Z2332,Z2332⟩,⟨Z3470,(R (R Z7759 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z580,(R (R (R Z5267 u38 38) u102 102) u127 127),Z580,Z580⟩,⟨(R u84 Z1428 84),(R (R Z5692 u48 48) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u52 Z2671 52),Z6448,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3752⟩,⟨⟨Z864,(R (R (R Z5365 u38 38) u45 45) u102 102),Z864,Z864⟩,⟨Z1754,(R Z5813 u127 127),Z1754,Z1754⟩,⟨Z2914,(R Z6700 u108 108),Z2914,Z2914⟩,Z4241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4367 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5402 u48 48) u127 127),Z909,Z909⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5836 u45 45) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2954 121),(R Z6840 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4792 u48 48),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,Z5506,Z1108,Z1108⟩,⟨(R Z2080 u102 102),Z6048,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3319,(R Z7413 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z467 78),Z4901,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),Z5619,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2489,Z6300,Z2489,Z2489⟩,Z3531⟩,⟨⟨(R u78 Z689 78),(R Z5302 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1544 126),(R (R Z5723 u38 38) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2766,Z6510,Z2766,Z2766⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4428 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5423 u45 45) u93 93),Z958,Z958⟩,⟨(R (R Z1870 u108 108) u116 116),Z5855,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4822 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2145 42),Z6114,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3357,(R Z7592 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z518,Z5219,Z518,Z518⟩,⟨Z1341,Z5648,Z1341,Z1341⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z5321,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1637,(R (R Z5739 u38 38) u102 102),Z1637,Z1637⟩,⟨Z2833,(R (R Z6554 u28 28) u108 108),Z2833,Z2833⟩,Z3881⟩⟩,⟨⟨⟨Z87,(R (R Z4624 u45 45) u48 48),Z87,Z87⟩,⟨(R (R u84 Z1021 84) u116 116),Z5449,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5871 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z6988 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4847,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,(R (R Z5570 u48 48) u93 93),Z1191,Z1191⟩,⟨(R u99 Z2233 99),Z6176,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z553,Z5252,Z553,Z553⟩,⟨Z1389,Z5677,Z1389,Z1389⟩,⟨(R u52 Z2617 52),Z6408,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),Z5348,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5798 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2873 u127 127),Z6626,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4043⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4709,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1072,(R (R Z5487 u45 45) u127 127),Z1072,Z1072⟩,⟨Z2030,(R Z5992 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z7119 u31 31),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4875 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1223,(R (R Z5587 u38 38) u102 102),Z1223,Z1223⟩,⟨(R Z2344 u110 110),Z6230,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3489,(R (R Z7787 u31 31) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z589,Z5282,Z589,Z589⟩,⟨Z1433,Z5696,Z1433,Z1433⟩,⟨(R u52 Z2678 52),(R Z6458 u31 31),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3757⟩,⟨⟨Z884,(R (R Z5369 u38 38) u102 102),Z884,Z884⟩,⟨(R Z1762 u106 106),(R (R Z5818 u45 45) u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2926 u116 116),Z6733,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4291,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z5384,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1794 99),(R Z5823 u45 45),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u57 Z2939 57),Z6749,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4773 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨(R (R Z2056 u38 38) u48 48),Z6008,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7163 u108 108),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4887 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,Z5593,Z1228,Z1228⟩,⟨Z2420,Z6248,Z2420,Z2420⟩,Z3503⟩,⟨⟨(R Z597 u108 108),(R Z5288 u45 45),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5701 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6476,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4393 u48 48) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5408,Z935,Z935⟩,⟨(R u52 Z1832 52),(R (R Z5842 u48 48) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2959 121),(R Z6859 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4801,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5515 u93 93),Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R Z6062 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3325,(R Z7508 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z480,Z5196,Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5633 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6310 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3550⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5307,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5728 u38 38) u45 45) u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2800 126),(R Z6520 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4520 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z5428 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1897 u45 45),Z5860,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,Z4829,Z334,Z334⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6130 u28 28),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3376,(R Z7634 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z535,(R Z5231 u93 93),Z535,Z535⟩,⟨(R Z1365 u28 28),(R (R (R Z5655 u38 38) u45 45) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,(R Z6362 u28 28),Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5329 u38 38) u93 93) u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1649,(R (R Z5744 u38 38) u102 102),Z1649,Z1649⟩,⟨Z2843,(R Z6572 u31 31),Z2843,Z2843⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4648 u45 45) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),Z7026,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4854 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1204 u20 20),(R Z5575 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u42 Z2246 42),Z6188,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3433,(R Z7729 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z564,(R (R Z5259 u38 38) u102 102),Z564,Z564⟩,⟨Z1421,(R Z5684 u45 45),Z1421,Z1421⟩,⟨(R u99 Z2656 99),Z6418,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R Z5356 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5803,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2878,Z6672,Z2878,Z2878⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4328 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z901 84),(R Z5391 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1803 99),(R Z5828 u45 45),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4778,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5498 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2073,(R Z6016 u108 108),Z2073,Z2073⟩,⟨(R u126 Z3303 126),(R Z7217 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4892,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2432,(R Z6260 u31 31),Z2432,Z2432⟩,Z3519⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5292 u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5705,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2738,Z6490,Z2738,Z2738⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4405 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5412,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,(R Z5847 u48 48),Z1836,Z1836⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4807,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1126,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1126,Z1126⟩,⟨(R u121 Z2125 121),Z6084,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z496,Z5202,Z496,Z496⟩,⟨Z1322,Z5639,Z1322,Z1322⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩,⟨⟨(R u7 Z716 7),(R Z5311 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1606,Z1606⟩,⟨(R u126 Z2813 126),Z6532,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4545 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),(R Z5436 u48 48),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,Z5864,Z1914,Z1914⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4835,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5558 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,Z6148,Z2202,Z2202⟩,⟨Z3385,(R (R Z7656 u31 31) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5241,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1374,(R (R Z5659 u38 38) u102 102),Z1374,Z1374⟩,⟨Z2596,Z6370,Z2596,Z2596⟩,Z3619⟩,⟨⟨Z803,(R Z5337 u93 93),Z803,Z803⟩,⟨Z1656,(R (R Z5748 u38 38) u102 102),Z1656,Z1656⟩,⟨Z2854,(R (R Z6586 u31 31) u108 108),Z2854,Z2854⟩,(R (R Z4005 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4667 u48 48),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1047,(R (R Z5460 u38 38) u102 102),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z5974,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u42 Z2256 42),(R Z6196 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3445,(R (R Z7740 u28 28) u31 31),Z3445,Z3445⟩⟩,⟨⟨Z575,(R (R Z5263 u38 38) u102 102),Z575,Z575⟩,⟨(R u84 Z1425 84),(R Z5689 u48 48),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u52 Z2667 52),(R Z6434 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3718⟩,⟨⟨(R u65 Z854 65),Z5361,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1726 42),Z5808,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u52 Z2897 52),Z6688,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4345,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R Z5397 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5833 u45 45),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2951 121),Z6823,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4787,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,Z5503,Z1103,Z1103⟩,⟨(R Z2077 u102 102),Z6030,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z3315 u127 127),(R (R Z7261 u31 31) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4897 u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1270 121),(R (R Z5605 u38 38) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6292,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3527⟩,⟨⟨(R u78 Z680 78),Z5299,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1539 126),(R (R Z5720 u38 38) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2758,(R Z6498 u31 31),Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4419 u93 93) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z5417 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1848 99),(R (R Z5852 u48 48) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6890,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4818 u45 45) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5529 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6104,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3352,(R (R Z7588 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z5214 u45 45),Z514,Z514⟩,⟨Z1338,Z5643,Z1338,Z1338⟩,⟨(R u121 Z2541 121),Z6340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩,⟨⟨Z775,(R (R Z5316 u38 38) u102 102),Z775,Z775⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5736 u38 38) u48 48) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2826,(R Z6548 u28 28),Z2826,Z2826⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4596 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5441,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1922 u102 102),(R Z5868 u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z3059 121),(R Z6978 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4842 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5566 u48 48) u93 93),Z1177,Z1177⟩,⟨(R u99 Z2226 99),Z6168,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3412,(R Z7674 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z548,(R (R Z5247 u38 38) u102 102),Z548,Z548⟩,⟨Z1384,(R Z5673 u48 48),Z1384,Z1384⟩,⟨Z2611,Z6400,Z2611,Z2611⟩,Z3661⟩,⟨⟨(R u1 Z814 1),(R Z5345 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z5790 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2863,(R Z6600 u31 31),Z2863,Z2863⟩,Z4032⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4683,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1056,Z5479,Z1056,Z1056⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5986,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3200 126),(R Z7078 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4871,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R Z5584 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2334,(R Z6218 u108 108),Z2334,Z2334⟩,⟨Z3471,(R Z7762 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z583,(R Z5278 u48 48),Z583,Z583⟩,⟨(R u84 Z1429 84),Z5693,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u52 Z2672 52),Z6450,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3753⟩,⟨⟨Z873,(R (R (R Z5366 u38 38) u48 48) u102 102),Z873,Z873⟩,⟨(R (R Z1759 u102 102) u106 106),Z5814,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2920,Z6708,Z2920,Z2920⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4368 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,Z5403,Z910,Z910⟩,⟨Z1818,(R Z5838 u48 48),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z6843 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4793,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,(R Z5507 u127 127),Z1109,Z1109⟩,⟨Z2081,Z6054,Z2081,Z2081⟩,⟨Z3320,Z7428,Z3320,Z3320⟩⟩,⟨⟨Z469,(R Z4902 u127 127),Z469,Z469⟩,⟨(R Z1282 u93 93),Z5623,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6302,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3545⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5303,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2767,Z6512,Z2767,Z2767⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4448,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u67 67),(R (R Z5424 u48 48) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R Z5856 u127 127),Z1871,Z1871⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4823 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6118,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3359,(R (R Z7593 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z519,Z5220,Z519,Z519⟩,⟨Z1355,Z5650,Z1355,Z1355⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩,⟨⟨(R Z783 u48 48),Z5323,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1638,(R (R Z5740 u38 38) u102 102),Z1638,Z1638⟩,⟨Z2836,(R (R Z6556 u28 28) u108 108),Z2836,Z2836⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4625 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5451,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z5872 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z3079 52),(R (R Z6992 u28 28) u31 31),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4848 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1196,Z1196⟩,⟨(R u99 Z2235 99),Z6178,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3425,(R (R Z7693 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z555,Z5253,Z555,Z555⟩,⟨Z1390,Z5678,Z1390,Z1390⟩,⟨(R u52 Z2620 52),(R Z6410 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3690⟩,⟨⟨(R u1 Z825 1),Z5349,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5799 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2874,Z6628,Z2874,Z2874⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4716,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1073 u93 93),(R Z5488 u48 48),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2036,(R Z5994 u31 31),Z2036,Z2036⟩,⟨(R u126 Z3206 126),(R Z7124 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4880 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z5589,Z1224,Z1224⟩,⟨(R Z2345 u110 110),Z6232,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3491,(R (R Z7793 u31 31) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z593,Z5283,Z593,Z593⟩,⟨(R u84 Z1434 84),(R Z5697 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u52 Z2680 52),(R Z6460 u31 31),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3763⟩,⟨⟨(R Z885 u20 20),(R (R Z5370 u38 38) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5819 u45 45) u48 48),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2927 u116 116),Z6737,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4259 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4303,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z5387,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1796 99),(R Z5825 u45 45),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u57 Z2940 57),Z6753,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5495,Z1079,Z1079⟩,⟨Z2061,Z6010,Z2061,Z2061⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7191,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4888 u48 48) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,Z5595,Z1232,Z1232⟩,⟨(R (R Z2423 u45 45) u48 48),Z6252,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3505⟩,⟨⟨(R Z598 u108 108),(R Z5289 u45 45),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1443,Z5702,Z1443,Z1443⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6478 u108 108),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4395 u48 48) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z5409,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,(R Z5844 u48 48),Z1833,Z1833⟩,⟨(R u121 Z2960 121),(R Z6874 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4802 u38 38) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,(R Z5517 u93 93),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z6064 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R Z7513 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z5197 u38 38) u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5636 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2507,(R Z6312 u28 28),Z2507,Z2507⟩,Z3563⟩,⟨⟨(R u7 Z707 7),Z5308,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z5729 u38 38) u45 45) u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2803 126),Z6522,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z5429 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,(R Z5861 u127 127),Z1908,Z1908⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4831 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R Z5552 u48 48) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z6132 u28 28),Z2189,Z2189⟩,⟨Z3380,(R Z7639 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5232 u93 93),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1368,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1368,Z1368⟩,⟨(R u52 Z2564 52),(R Z6364 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3614⟩,⟨⟨(R u78 Z799 78),(R Z5331 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1653,(R (R Z5745 u38 38) u102 102),Z1653,Z1653⟩,⟨Z2847,(R Z6580 u31 31),Z2847,Z2847⟩,Z3983⟩⟩,⟨⟨⟨Z163,(R Z4649 u48 48),Z163,Z163⟩,⟨Z1038,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5968,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7033 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4855 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R (R Z5576 u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z6190,Z2250,Z2250⟩,⟨Z3439,(R (R Z7733 u28 28) u31 31),Z3439,Z3439⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5260 u38 38) u45 45) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1422 84),(R (R Z5686 u45 45) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u99 Z2658 99),Z6428,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),Z5357,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5804,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2884 52),(R Z6674 u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4212 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4339 u45 45),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z902 84),(R Z5392 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1805 99),(R Z5829 u45 45),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6783 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z247,Z4781,Z247,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),Z5500,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2074,Z6018,Z2074,Z2074⟩,⟨(R u126 Z3304 126),(R Z7239 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z436,(R Z4893 u127 127),Z436,Z436⟩,⟨(R u57 Z1253 57),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2438,Z6272,Z2438,Z2438⟩,Z3521⟩,⟨⟨(R u78 Z632 78),(R Z5295 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5706 u127 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6492,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4407 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5414 u127 127),Z943,Z943⟩,⟨(R u52 Z1837 52),(R Z5848 u48 48),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2964 121),Z6887,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4811,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5525 u48 48) u93 93),Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R Z6086 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7577,Z3339,Z3339⟩⟩,⟨⟨Z499,Z5206,Z499,Z499⟩,⟨Z1328,Z5640,Z1328,Z1328⟩,⟨(R u57 Z2521 57),Z6332,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3569⟩,⟨⟨(R u7 Z720 7),(R Z5312 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5733 u38 38) u48 48) u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2816 126),(R (R Z6534 u28 28) u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4547 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z5437,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u102 102),(R Z5865 u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3047 121),Z6965,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4836,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u35 35),Z6150,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3386,(R Z7659 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5243,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1375,(R (R Z5660 u38 38) u102 102),Z1375,Z1375⟩,⟨(R Z2607 u116 116),Z6382,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3620⟩,⟨⟨Z804,(R Z5338 u93 93),Z804,Z804⟩,⟨Z1657,(R (R Z5750 u38 38) u102 102),Z1657,Z1657⟩,⟨Z2855,(R (R Z6588 u31 31) u108 108),Z2855,Z2855⟩,(R Z4020 u45 45)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4668 u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1049,(R (R Z5461 u38 38) u102 102),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5978,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3195 126),(R Z7044 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z386,(R Z4868 u45 45),Z386,Z386⟩,⟨(R u84 Z1215 84),(R Z5581 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u42 Z2257 42),(R Z6200 u31 31),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3446,(R Z7743 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z577,(R (R Z5265 u38 38) u102 102),Z577,Z577⟩,⟨Z1426,(R Z5690 u48 48),Z1426,Z1426⟩,⟨(R u52 Z2668 52),Z6440,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3719⟩,⟨⟨(R u65 Z856 65),(R Z5362 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u38 38),(R Z5810 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2907,(R Z6690 u108 108),Z2907,Z2907⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4347,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R Z5398 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5834 u45 45) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2952 121),(R Z6830 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4788 u38 38) u102 102),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1105,Z5504,Z1105,Z1105⟩,⟨(R Z2078 u102 102),Z6032,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u42 Z460 42),Z4898,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 Z1271 121),(R (R Z5606 u38 38) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6294,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3528⟩,⟨⟨(R u78 Z681 78),Z5300,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1541 126),(R (R Z5721 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2761,(R Z6500 u31 31),Z2761,Z2761⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4420 u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R Z5419 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1851 99),Z5853,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z3018,(R Z6891 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4819 u48 48) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6110,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3353,(R Z7589 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z515,Z5216,Z515,Z515⟩,⟨Z1339,Z5644,Z1339,Z1339⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R Z779 u14 14),Z5318,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1634,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z1634,Z1634⟩,⟨Z2827,(R Z6550 u28 28),Z2827,Z2827⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5443 u38 38) u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1923,Z5869,Z1923,Z1923⟩,⟨(R u121 Z3060 121),(R Z6983 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4843,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5567 u48 48) u93 93),Z1182,Z1182⟩,⟨(R u99 Z2230 99),Z6172,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3413,(R Z7684 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z550,Z5249,Z550,Z550⟩,⟨Z1386,Z5674,Z1386,Z1386⟩,⟨(R Z2612 u116 116),Z6402,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3663⟩,⟨⟨(R u1 Z817 1),Z5346,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1669 1),(R (R Z5795 u45 45) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2864,Z6610,Z2864,Z2864⟩,Z4039⟩⟩,⟨⟨⟨Z185,(R Z4691 u127 127),Z185,Z185⟩,⟨Z1062,(R Z5480 u127 127),Z1062,Z1062⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5988,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3201 126),(R Z7097 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4873,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),(R (R Z5585 u93 93) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,(R Z6220 u108 108),Z2336,Z2336⟩,⟨Z3472,(R (R Z7765 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z584,Z5279,Z584,Z584⟩,⟨(R u84 Z1431 84),Z5694,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u52 Z2674 52),Z6452,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3754⟩,⟨⟨Z881,(R (R Z5367 u38 38) u102 102),Z881,Z881⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5815 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2924,Z6713,Z2924,Z2924⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4375 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5405,Z915,Z915⟩,⟨Z1829,(R Z5839 u48 48),Z1829,Z1829⟩,⟨(R u121 Z2956 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4794,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1112,(R Z5508 u127 127),Z1112,Z1112⟩,⟨(R Z2082 u102 102),Z6056,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3321,(R (R Z7449 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z472 78),(R Z4903 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,(R Z5626 u45 45),Z1288,Z1288⟩,⟨(R (R Z2502 u108 108) u110 110),Z6304,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3546⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5304,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2769,Z6514,Z2769,Z2769⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4468 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R Z5425 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1883,Z5857,Z1883,Z1883⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4824 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6122,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z522,(R Z5221 u127 127),Z522,Z522⟩,⟨Z1361,(R Z5651 u127 127),Z1361,Z1361⟩,⟨(R u121 Z2550 121),Z6356,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩,⟨⟨(R u78 Z795 78),Z5324,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1640,(R (R Z5741 u38 38) u102 102),Z1640,Z1640⟩,⟨Z2839,(R Z6566 u28 28),Z2839,Z2839⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4627 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5452,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5954,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6997 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4850 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5572 u93 93),Z1197,Z1197⟩,⟨(R Z2238 u108 108),Z6182,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3427,(R Z7696 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z557,Z5255,Z557,Z557⟩,⟨Z1391,(R Z5679 u127 127),Z1391,Z1391⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R (R Z5352 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5800 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2875 u127 127),Z6656,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5489 u48 48),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5996 u31 31),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 Z3208 126),(R (R Z7128 u28 28) u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4883 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R Z5590 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),Z6236,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,(R Z7808 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z594 u108 108),(R Z5284 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1435 84),Z5698,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 Z2683 52),Z6462,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3776⟩,⟨⟨(R Z887 u20 20),(R (R Z5371 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5820 u45 45) u48 48),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2928,(R Z6738 u28 28),Z2928,Z2928⟩,(R (R Z4271 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4311 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5389 u127 127),Z897,Z897⟩,⟨(R u99 Z1797 99),(R Z5826 u45 45),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2941 57),(R Z6754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4776 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5496,Z1082,Z1082⟩,⟨Z2062,Z6012,Z2062,Z2062⟩,⟨(R u126 Z3301 126),(R Z7192 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4889,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5597 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2428,(R Z6254 u28 28),Z2428,Z2428⟩,Z3506⟩,⟨⟨Z599,(R Z5290 u45 45),Z599,Z599⟩,⟨Z1464,Z5703,Z1464,Z1464⟩,⟨Z2719,Z6482,Z2719,Z2719⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4397 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z5410,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1834 52),(R Z5845 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4804,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,(R Z5518 u93 93),Z1124,Z1124⟩,⟨(R u121 Z2121 121),(R Z6068 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3331,(R Z7518 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z490 u106 106),Z5199,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,(R (R Z5637 u48 48) u127 127),Z1316,Z1316⟩,⟨(R u57 Z2509 57),(R Z6316 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨(R u7 Z710 7),(R Z5309 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5730 u38 38) u45 45) u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2807 126),Z6524,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4528 u38 38) u48 48) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,(R Z5862 u127 127),Z1909,Z1909⟩,⟨(R u57 Z3033 57),(R Z6950 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4832,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5553 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2193,(R Z6136 u31 31),Z2193,Z2193⟩,⟨Z3382,(R (R Z7643 u28 28) u31 31),Z3382,Z3382⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5236 u38 38) u102 102),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1372,(R (R Z5657 u38 38) u102 102),Z1372,Z1372⟩,⟨(R u52 Z2576 52),(R Z6366 u31 31),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3615⟩,⟨⟨(R u78 Z800 78),(R (R Z5332 u45 45) u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1654,(R (R (R Z5746 u38 38) u102 102) u127 127),Z1654,Z1654⟩,⟨Z2848,(R Z6582 u31 31),Z2848,Z2848⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4651 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,(R (R Z5458 u38 38) u102 102),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5970,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7038,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4856 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),(R Z5577 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,⟨Z3441,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z573,(R (R (R Z5261 u38 38) u48 48) u102 102),Z573,Z573⟩,⟨Z1423,(R Z5687 u48 48),Z1423,Z1423⟩,⟨(R u99 Z2659 99),Z6430,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3713⟩,⟨⟨(R u65 Z851 65),Z5358,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z5805,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2885 52),Z6680,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4221 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4341 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5394 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1808 99),(R (R Z5831 u45 45) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2949 121),(R Z6789 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4782,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5501,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2075,Z6026,Z2075,Z2075⟩,⟨(R u126 Z3305 126),(R (R Z7248 u28 28) u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,Z4895,Z440,Z440⟩,⟨(R u57 Z1254 57),(R (R Z5602 u38 38) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2449 u79 79),Z6276,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3522⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5296 u48 48),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5707 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2748,(R Z6494 u28 28),Z2748,Z2748⟩,Z3818⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4411 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z945 84),Z5415,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1838 52),(R Z5850 u48 48),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4814 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R Z5526 u93 93),Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z6100,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z5207 u127 127),Z503,Z503⟩,⟨Z1336,Z5641,Z1336,Z1336⟩,⟨(R u121 Z2535 121),(R Z6334 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3570⟩,⟨⟨(R u7 Z723 7),Z5314,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5734 u38 38) u48 48) u102 102),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2821 u102 102),(R (R Z6536 u28 28) u31 31),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4548 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),Z5438,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u102 102),Z5866,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z3048 121),(R Z6973 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4838 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5560 u45 45) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z6154 u108 108),Z2212,Z2212⟩,⟨Z3388,Z7661,Z3388,Z3388⟩⟩,⟨⟨Z546,Z5244,Z546,Z546⟩,⟨Z1378,(R (R Z5661 u38 38) u102 102),Z1378,Z1378⟩,⟨(R Z2608 u116 116),(R Z6386 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3633⟩,⟨⟨(R Z809 u79 79),Z5340,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1658,(R (R (R Z5751 u38 38) u102 102) u127 127),Z1658,Z1658⟩,⟨Z2857,(R Z6592 u31 31),Z2857,Z2857⟩,Z4025⟩⟩,⟨⟨⟨Z182,Z4673,Z182,Z182⟩,⟨Z1050,(R (R Z5462 u38 38) u102 102),Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z5980,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R Z7049 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4869 u48 48),Z387,Z387⟩,⟨Z1217,(R Z5582 u93 93),Z1217,Z1217⟩,⟨(R u42 Z2258 42),Z6202,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3469,(R (R Z7744 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z578,(R (R Z5266 u38 38) u102 102),Z578,Z578⟩,⟨Z1427,(R Z5691 u48 48),Z1427,Z1427⟩,⟨(R u52 Z2669 52),Z6446,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3722⟩,⟨⟨Z859,(R (R Z5364 u38 38) u102 102),Z859,Z859⟩,⟨Z1741,Z5811,Z1741,Z1741⟩,⟨Z2908,(R Z6698 u108 108),Z2908,Z2908⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4359,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z5400 u48 48),Z908,Z908⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5835 u45 45),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2953 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4790,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1106,(R Z5505 u127 127),Z1106,Z1106⟩,⟨(R Z2079 u102 102),Z6046,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3318,Z7337,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u14 14),Z4899,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5618 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6298,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3530⟩,⟨⟨(R u78 Z683 78),Z5301,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5722 u38 38) u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2764,Z6502,Z2764,Z2764⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4427 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,Z5854,Z1857,Z1857⟩,⟨(R u57 Z3019 57),(R Z6892 u31 31),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4820 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6112,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z517,Z5218,Z517,Z517⟩,⟨Z1340,Z5647,Z1340,Z1340⟩,⟨(R u121 Z2544 121),Z6350,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5319 u45 45),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1635,(R (R Z5738 u38 38) u102 102),Z1635,Z1635⟩,⟨Z2830,(R Z6552 u28 28),Z2830,Z2830⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4620 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5448,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,(R Z5870 u127 127),Z1977,Z1977⟩,⟨(R Z3069 u127 127),Z6986,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4846,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R (R Z5568 u48 48) u93 93),Z1184,Z1184⟩,⟨(R u99 Z2232 99),Z6174,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3422,(R (R Z7688 u28 28) u31 31),Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z5251 u48 48),Z551,Z551⟩,⟨Z1388,Z5676,Z1388,Z1388⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,Z3670⟩,⟨⟨(R u1 Z821 1),Z5347,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5796 u48 48),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2872 u127 127),(R Z6614 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4041⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4697,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1070 u93 93),(R Z5482 u45 45),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z5990 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z7112,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z5586 u93 93) u127 127),Z1222,Z1222⟩,⟨(R Z2342 u110 110),Z6224,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3475,(R (R Z7772 u31 31) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z586,Z5280,Z586,Z586⟩,⟨Z1432,Z5695,Z1432,Z1432⟩,⟨(R u52 Z2677 52),(R Z6456 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3756⟩,⟨⟨Z882,(R (R Z5368 u38 38) u102 102),Z882,Z882⟩,⟨(R Z1761 u102 102),(R (R Z5817 u45 45) u48 48),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2925 u116 116),Z6731,(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5406,Z917,Z917⟩,⟨(R u52 Z1830 52),(R Z5840 u48 48),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2957 121),(R (R Z6852 u31 31) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4796,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5513 u45 45) u93 93),Z1114,Z1114⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z477 78),Z5193,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1296,(R Z5627 u45 45),Z1296,Z1296⟩,⟨(R (R Z2503 u108 108) u110 110),Z6306,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3547⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5305,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1584,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1584,Z1584⟩,⟨Z2770,Z6516,Z2770,Z2770⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4472 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R Z5426 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5858,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3029 57),(R Z6897 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u42 Z2151 42),Z6126,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z523,(R (R (R Z5224 u38 38) u93 93) u102 102),Z523,Z523⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5652 u127 127),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2551 121),Z6358,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩,⟨⟨(R u78 Z796 78),Z5325,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1641,(R (R (R Z5742 u38 38) u102 102) u127 127),Z1641,Z1641⟩,⟨Z2840,(R Z6568 u28 28),Z2840,Z2840⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4636 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z5453 u127 127),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z5958,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7003 u31 31),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,(R Z5573 u93 93),Z1202,Z1202⟩,⟨(R u42 Z2244 42),Z6184,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3428,(R (R Z7701 u31 31) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z559,Z5256,Z559,Z559⟩,⟨Z1392,(R Z5681 u45 45),Z1392,Z1392⟩,⟨(R u99 Z2651 99),(R Z6414 u31 31),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3692⟩,⟨⟨(R u65 Z843 65),Z5354,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5801 u48 48) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2876 u127 127),(R Z6658 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5492 u48 48),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2053 u38 38),Z5998,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7133 u28 28) u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4884 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R Z5591 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,Z6240,Z2401,Z2401⟩,⟨Z3500,(R Z7845 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z595 u108 108),(R Z5286 u45 45),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1437 84),Z5699,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6472,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3780⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5372 u38 38) u102 102) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1792 99),(R (R Z5821 u45 45) u48 48),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2929 u116 116),(R Z6739 u31 31),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R Z4272 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33700 ok33700)
