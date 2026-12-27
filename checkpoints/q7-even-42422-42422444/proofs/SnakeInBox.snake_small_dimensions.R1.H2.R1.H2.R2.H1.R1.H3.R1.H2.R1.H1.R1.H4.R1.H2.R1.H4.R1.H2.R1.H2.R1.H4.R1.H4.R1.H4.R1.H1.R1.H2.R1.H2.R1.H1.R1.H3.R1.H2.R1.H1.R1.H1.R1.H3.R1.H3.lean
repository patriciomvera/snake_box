import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s13299 : Store4 := (node (node (node (node (node (lf 1138821) (lf 7449485359) (lf 128108608659625) (lf 1044926382142177288)) (node (lf 1695919) (lf 1532085) (lf 3227927) (lf 1044923084546768918)) (node (lf 88520954929301) (lf 129207314784459) (lf 8264916049926136627228) (lf 8781532981377116962864)) (node (lf 1859747) (lf 118761551708308) (lf 16107651184) (lf 1859747))) (node (node (lf 13221568645) (lf 7583703085) (lf 140203907735787) (lf 7674521151578461880332)) (node (lf 7674638256168252833928) (lf 1144019321196232862) (lf 3490145) (lf 8781587010278994346006)) (node (lf 87421711769747) (lf 114362968260804) (lf 116559507521576) (lf 1044949476047454278)) (node (lf 15369412781) (lf 119311374647448) (lf 15034171488) (lf 15369412781))) (node (node (lf 756688309476966532) (lf 12282388627) (lf 9372026984762097385646) (lf 1044942875085275148)) (node (lf 86321931657363) (lf 5704884293) (lf 3383707) (lf 882793494203629600)) (node (lf 18143888187405) (lf 7583965261) (lf 8855355988668131672116) (lf 18143888187405)) (node (lf 8486285992611741450374) (lf 15772459235) (lf 16108044400) (lf 8486285992611741450374))) (node (node (lf 7527046286980976582794) (lf 104465887019174) (lf 1859763) (lf 7305676346494193844244)) (node (lf 100615582834835) (lf 6912925767) (lf 8264898033328603856920) (lf 1044939578295173158)) (node (lf 6509830169) (lf 14430150867) (lf 123157516910646) (lf 6509830169)) (node (lf 6862972516324592599178) (lf 196819964190790) (lf 5682227753418909384712) (lf 6862972516324592599178)))) (node (node (node (lf 1204363) (lf 12819243183) (lf 128108541542568) (lf 1044931879700398088)) (node (lf 3288473613) (lf 1482909) (lf 3211553) (lf 7231916392896497319958)) (node (lf 119307817394327) (lf 8634004080183119200394) (lf 125354795368476) (lf 8781587024572645507120)) (node (lf 12013887651) (lf 188022327394326) (lf 125358016593996) (lf 12013887651))) (node (node (lf 1220741) (lf 132503030833297) (lf 132507192058031) (lf 7231844329804901122060)) (node (lf 10134659219) (lf 401441) (lf 3424615) (lf 6494019610548032061466)) (node (lf 120407194820755) (lf 114362968211596) (lf 125355600674856) (lf 120407194820755)) (node (lf 1026919682631073954) (lf 14698561690) (lf 2080986) (lf 1026919682631073954))) (node (node (lf 1269899) (lf 1482805) (lf 1657386792661942320) (lf 127557845483532)) (node (lf 99516071190661) (lf 125907840311491) (lf 12080734260) (lf 891800693458386976)) (node (lf 720662262378037388) (lf 132505178595533) (lf 14631206964) (lf 720662262378037388)) (node (lf 3288670247) (lf 15504007363) (lf 87970325725196) (lf 3288670247))) (node (node (lf 1187979) (lf 855784546461073558) (lf 17114710206) (lf 7674638249566820237332)) (node (lf 6715326495144419672198) (lf 1035945575395639430) (lf 12483493912) (lf 7010555475006696325162)) (node (lf 123705863954585) (lf 14698602707) (lf 131953610063926) (lf 123705863954585)) (node (lf 1417261) (lf 131407277777095) (lf 972858892499451912) (lf 1417261)))) (node (node (node (lf 1597587) (lf 16040452267) (lf 131407411962027) (lf 1044943974328483848)) (node (lf 11879456909) (lf 105015911309471) (lf 3408201) (lf 8781442895090918227990)) (node (lf 119307280490633) (lf 44535388921925) (lf 98967321215016) (lf 127557845893182)) (node (lf 15369314467) (lf 972895731106496662) (lf 125358553464916) (lf 15369314467))) (node (node (lf 1122439) (lf 1080961229026328720) (lf 131407411994799) (lf 1044923083875680268)) (node (lf 10403111059) (lf 15235326147) (lf 3441009) (lf 8781415878990712094752)) (node (lf 8043492070650799079562) (lf 14027448523) (lf 17047027752) (lf 8043492070650799079562)) (node (lf 1026919682631073924) (lf 193520556703776) (lf 131956428636256) (lf 1026919682631073924))) (node (node (lf 42334217805837) (lf 1499191) (lf 132507191877809) (lf 7305604288900155785236)) (node (lf 6641530511650192507012) (lf 125907840311429) (lf 1523847) (lf 972891879459389472)) (node (lf 10805829787) (lf 132505178579089) (lf 15704948788) (lf 10805829787)) (node (lf 128104447402121) (lf 8634112179769926238370) (lf 96767761055776) (lf 128104447402121))) (node (node (lf 1302667) (lf 434217) (lf 3482023) (lf 1044942875622146068)) (node (lf 18143619768341) (lf 4765294601) (lf 125354526933016) (lf 7674737340853250474026)) (node (lf 123705863905425) (lf 14698569875) (lf 14362820694) (lf 123705863905425)) (node (lf 11879686315) (lf 131407143526567) (lf 5903651732698609958920) (lf 11879686315)))) (node (node (node (lf 4630618117) (lf 8781505959783715651750) (lf 130857655943338) (lf 7305577262904345001996)) (node (lf 14026940553) (lf 140200551833759) (lf 3490133) (lf 7674728322658879438870)) (node (lf 972861642219094152) (lf 114912724082885) (lf 7822338313941447966760) (lf 972891881875308612)) (node (lf 15369347241) (lf 119311441764505) (lf 123159664394326) (lf 15369347241))) (node (node (lf 92919001391241) (lf 12148170915) (lf 140203773452463) (lf 7305703363693911605260)) (node (lf 14161240211) (lf 14161633475) (lf 3449251) (lf 972881983854592032)) (node (lf 1286173) (lf 16040714443) (lf 131952938975276) (lf 1286173)) (node (lf 127005875314855) (lf 15101198496) (lf 17047519332) (lf 127005875314855))) (node (node (lf 112709673787525) (lf 105015642841255) (lf 1085498367650955440) (lf 7674566191972782178324)) (node (lf 7822230220957885309060) (lf 1026932878448541828) (lf 2080903) (lf 127557845647392)) (node (lf 12819095707) (lf 1080978823360118928) (lf 112162400469046) (lf 12819095707)) (node (lf 1400875) (lf 15638241507) (lf 14497136710) (lf 1400875))) (node (node (lf 1433735) (lf 12550824107) (lf 3162383) (lf 127557845549076)) (node (lf 1677910025) (lf 120410416455883) (lf 6346436651858344083484) (lf 7305793455477668479024)) (node (lf 1008894837687255184) (lf 186922681532436) (lf 15302344804) (lf 1008894837687255184)) (node (lf 11611234445) (lf 1071984270166999206) (lf 1044923083607244808) (lf 11611234445))))) (node (node (node (node (lf 1204357) (lf 7449468971) (lf 132506789388457) (lf 7231916385199915925512)) (node (lf 7600842271574581133446) (lf 1532077) (lf 3277079) (lf 1044926383081701398)) (node (lf 84122774184073) (lf 129207314800843) (lf 98966515908636) (lf 7674737344151785357360)) (node (lf 11476983971) (lf 117112082825364) (lf 2080954) (lf 11476983971))) (node (node (lf 10000375941) (lf 7583703081) (lf 132507192090831) (lf 7231817308207136849932)) (node (lf 1543675923) (lf 516145) (lf 3514795) (lf 7231844337501482516506)) (node (lf 120407194837147) (lf 936861435992506508) (lf 117659019165736) (lf 127557845958726)) (node (lf 15369347205) (lf 123159866687640) (lf 15436824678) (lf 15369347205))) (node (node (lf 106507) (lf 12550824099) (lf 1974385) (lf 7674737324360576057356)) (node (lf 117108257235091) (lf 6778626117) (lf 702645114081869848) (lf 1044942876427452448)) (node (lf 1279039888305635340) (lf 62128917192781) (lf 112162266251316) (lf 1279039888305635340)) (node (lf 8486322021408760414342) (lf 15369789635) (lf 2081002) (lf 8486322021408760414342))) (node (node (lf 7527046286980775231620) (lf 104465887019158) (lf 1728691) (lf 8781415872393642328084)) (node (lf 100615985504407) (lf 127008023044291) (lf 92369177608216) (lf 7305793449980110340134)) (node (lf 87046200935750735069642768) (lf 14698586323) (lf 125356540198966) (lf 87046200935750735069642768)) (node (lf 8633859947400709554314) (lf 196819964190758) (lf 5903588682303826657288) (lf 8633859947400709554314)))) (node (node (node (lf 1335435) (lf 16040468655) (lf 131957033582760) (lf 972885280778911752)) (node (lf 5435957261) (lf 1417373) (lf 3391789) (lf 7305703369191469744150)) (node (lf 119307280507017) (lf 8634058124478226456714) (lf 126454307012636) (lf 127557845778480)) (node (lf 15235113123) (lf 119311441748167) (lf 15705145420) (lf 15235113123))) (node (node (lf 13221666949) (lf 132503030800529) (lf 140203907735759) (lf 7305631306099873546252)) (node (lf 10403094675) (lf 13356277955) (lf 3285391) (lf 1044942876024799258)) (node (lf 120409073901723) (lf 5436465223) (lf 126455112319016) (lf 120409073901723)) (node (lf 1026915284316078212) (lf 14698496154) (lf 125359358771296) (lf 1026915284316078212))) (node (node (lf 1400971) (lf 20669964308) (lf 202317723467824) (lf 5903633724897170210836)) (node (lf 117108257235077) (lf 125908377182403) (lf 12214919222) (lf 1044943975939096608)) (node (lf 2214846491) (lf 132506252353743) (lf 123157382692916) (lf 2214846491)) (node (lf 2751782921) (lf 15504007331) (lf 96766418878476) (lf 2751782921))) (node (node (lf 1302673) (lf 450613) (lf 2089150) (lf 1044931880505704468)) (node (lf 7895918115861830975622) (lf 1035945575865442438) (lf 116558433779736) (lf 7231916403891613597738)) (node (lf 88521223381137) (lf 14430134467) (lf 17047142454) (lf 88521223381137)) (node (lf 26941055131661) (lf 131407277777063) (lf 1044916486537379848) (lf 26941055131661)))) (node (node (node (lf 1597603) (lf 12819226791) (lf 131407411765419) (lf 972891877848776712)) (node (lf 14026940557) (lf 140200551866551) (lf 3375445) (lf 7231979443291280621590)) (node (lf 119307817394313) (lf 44535388921869) (lf 100066832859176) (lf 972886384317087812)) (node (lf 15369347235) (lf 118761685827734) (lf 126458065109076) (lf 15369347235))) (node (node (lf 1237127) (lf 1080961229026295952) (lf 140203773485263) (lf 6494019602851450667020)) (node (lf 12013723795) (lf 13624729795) (lf 3457393) (lf 7231916398394055458848)) (node (lf 8043618172539944263818) (lf 14027448519) (lf 98967589650476) (lf 8043618172539944263818)) (node (lf 1368103) (lf 123709622460577) (lf 17047486560) (lf 1368103))) (node (node (lf 80999653353768227677749252) (lf 4228309031) (lf 132506789224625) (lf 972862191839690772)) (node (lf 7822230220957885309074) (lf 125908377182341) (lf 1523851) (lf 936836689732173856)) (node (lf 10805829783) (lf 132506252353681) (lf 131953475846196) (lf 10805829783)) (node (lf 11879653513) (lf 1876069) (lf 114361021104176) (lf 11879653513))) (node (node (lf 1433739) (lf 434201) (lf 3178765) (lf 7674737328758622568468)) (node (lf 13745439023113) (lf 5436399625) (lf 15704719384) (lf 127557845729322)) (node (lf 725166411895472272) (lf 8043744303020015894674) (lf 15705260218) (lf 725166411895472272)) (node (lf 11879686315) (lf 127008828350631) (lf 7231844327605877866504) (lf 11879686315)))) (node (node (node (lf 9463472261) (lf 3288719405) (lf 129207784521898) (lf 972858892767887372)) (node (lf 11879587985) (lf 860289795624386718) (lf 3539285) (lf 8781532967083465801750)) (node (lf 972865490711117960) (lf 114912724082829) (lf 8412634124301227360296) (lf 1044949475913236548)) (node (lf 12148088965) (lf 123709622509721) (lf 125358687682646) (lf 12148088965))) (node (node (lf 6198790635083801870468) (lf 12148170899) (lf 9372026984762366017742) (lf 7674638245168773726220)) (node (lf 7748434236364146507923) (lf 15235375299) (lf 3187075) (lf 7305793446681575456800)) (node (lf 18143888236565) (lf 16040714439) (lf 17047060524) (lf 18143888236565)) (node (lf 127005875298467) (lf 123709555343520) (lf 15705358438) (lf 127005875298467))) (node (node (lf 112711552868493) (lf 105015642841239) (lf 132507124760752) (lf 972865490374623252)) (node (lf 1237015) (lf 1026937276495052932) (lf 2080907) (lf 1071975469308297248)) (node (lf 12819095703) (lf 8855446076609906966672) (lf 116560447045686) (lf 12819095703)) (node (lf 129204361732267) (lf 15369789637) (lf 15570960464) (lf 129204361732267))) (node (node (lf 1695879) (lf 105015911276699) (lf 3260687) (lf 7231844335302459260950)) (node (lf 18143619751945) (lf 129206509478091) (lf 8264898035527627112476) (lf 7674728336952530599984)) (node (lf 1368227) (lf 119311307530437) (lf 15436562534) (lf 1368227)) (node (lf 1450157) (lf 1044962122311188646) (lf 7231871349203642138632) (lf 1450157))))) (node (node (node (node (lf 1335429) (lf 7449600047) (lf 131957033582820) (lf 7305703361494888349704)) (node (lf 1187857) (lf 1532061) (lf 3162395) (lf 6494019608349008805910)) (node (lf 119307280507029) (lf 129207314768067) (lf 100066027552796) (lf 972886382974910512)) (node (lf 12013854883) (lf 118761551593620) (lf 116561923440716) (lf 12013854883))) (node (node (lf 1155205) (lf 132503030849709) (lf 132507192090799) (lf 7305604284502109274124)) (node (lf 1812111379) (lf 516129) (lf 3506533) (lf 7305631313796454940698)) (node (lf 120407060603027) (lf 114362968260748) (lf 14631108648) (lf 127557846040656)) (node (lf 15369412741) (lf 123159866671256) (lf 1917146) (lf 15369412741))) (node (node (lf 221195) (lf 12550824083) (lf 62129856716849) (lf 8781541968785162420236)) (node (lf 117108525670547) (lf 6778691653) (lf 102265856811048) (lf 7674737335355692335136)) (node (lf 10537361557) (lf 7584096337) (lf 116560312827956) (lf 10537361557)) (node (lf 8486322024707295297670) (lf 15369789603) (lf 17047617648) (lf 8486322024707295297670))) (node (node (lf 385055) (lf 100617260679318) (lf 15168323762) (lf 7231916391796985692180)) (node (lf 118209782161559) (lf 963883583311200390) (lf 98966247473176) (lf 7674728331454972461094)) (node (lf 88521357631641) (lf 14295916739) (lf 126456051843126) (lf 88521357631641)) (node (lf 8633913991695816810634) (lf 131407277777123) (lf 5682263782215928414216) (lf 8633913991695816810634)))) (node (node (node (lf 1597579) (lf 11745452199) (lf 131957033566376) (lf 1044942874816839688)) (node (lf 9731940489) (lf 102266662387868) (lf 3522869) (lf 7674638250666331865110)) (node (lf 88520954912905) (lf 8634058124478159274122) (lf 17046929436) (lf 1071975470382039088)) (node (lf 11611218083) (lf 118761685926086) (lf 131955086458956) (lf 11611218083))) (node (node (lf 1613957) (lf 797232803100295312) (lf 140203907735727) (lf 7674566187574735667212)) (node (lf 12013707411) (lf 13624713411) (lf 3375473) (lf 127557845598234)) (node (lf 120409073868947) (lf 7449747535) (lf 15704850472) (lf 120409073868947)) (node (lf 1026919682362589316) (lf 120410617757850) (lf 126458870415456) (lf 1026919682362589316))) (node (node (lf 1663115) (lf 1482931) (lf 132507192074449) (lf 1044917586854330388)) (node (lf 117110136316053) (lf 125908377247941) (lf 12214951990) (lf 8781541979780278698016)) (node (lf 2214846487) (lf 132506252353741) (lf 125356405981236) (lf 2214846487)) (node (lf 3288670217) (lf 15772442819) (lf 108861046964236) (lf 3288670217))) (node (node (lf 1433745) (lf 450601) (lf 17114710206) (lf 8781442893991406600212)) (node (lf 7896026205551422750854) (lf 8486466157489704943750) (lf 14630977560) (lf 7674638261661448142890)) (node (lf 123705863938201) (lf 14430134419) (lf 13691732044) (lf 123705863938201)) (node (lf 164929965760554) (lf 128108608413863) (lf 972859992011096072) (lf 164929965760554)))) (node (node (node (lf 7158066364012550996100) (lf 16040452263) (lf 130857656139978) (lf 1044949471886704648)) (node (lf 10805715081) (lf 140200551866527) (lf 3391829) (lf 1044939577221431318)) (node (lf 720660063086346376) (lf 42336231399437) (lf 12483625000) (lf 1044943978355015748)) (node (lf 15369412771) (lf 118211594469526) (lf 131955623329876) (lf 15369412771))) (node (node (lf 1368199) (lf 1080961228892078224) (lf 140203773485231) (lf 8781415867995595816972)) (node (lf 14161207443) (lf 14161600707) (lf 3506545) (lf 972874287273082912)) (node (lf 8043618171440365453450) (lf 16040730831) (lf 100067101294636) (lf 8043618171440365453450)) (node (lf 100616656707747) (lf 15101264080) (lf 126459138850916) (lf 100616656707747))) (node (node (lf 81000833945388945089052676) (lf 4228309015) (lf 132507124957392) (lf 7231844334202947633172)) (node (lf 7822230218758660702340) (lf 1026937276964839618) (lf 1917067) (lf 1044949473497317408)) (node (lf 12819112095) (lf 1080987069898670284) (lf 17047126068) (lf 12819112095)) (node (lf 15637749897) (lf 23891583044) (lf 14496956464) (lf 15637749897))) (node (node (lf 1695883) (lf 335897) (lf 3195149) (lf 972886381095862292)) (node (lf 1677910037) (lf 5436383241) (lf 131951596797976) (lf 1071975469979385898)) (node (lf 1008894837821505688) (lf 22817710148) (lf 1786042) (lf 1008894837821505688)) (node (lf 1417387) (lf 131407143297191) (lf 7305631303900850290696) (lf 1417387)))) (node (node (node (lf 10000343173) (lf 3288703017) (lf 1071985919098699946) (lf 7231799293808627335180)) (node (lf 14027071633) (lf 1144019321196298414) (lf 3359063) (lf 7674755344256643710998)) (node (lf 1269787) (lf 112713566560397) (lf 112161460944936) (lf 127557845942340)) (node (lf 15369412777) (lf 123709622493337) (lf 131955757547606) (lf 15369412777))) (node (node (lf 684626317392527492) (lf 12550856883) (lf 9372026984762366017710) (lf 1044931879968833548)) (node (lf 46732801187861) (lf 8338874188302428700867) (lf 3219847) (lf 7674728328156437577760)) (node (lf 18143888236557) (lf 1712209) (lf 100067638165556) (lf 18143888236557)) (node (lf 127005875364007) (lf 123709555343520) (lf 131956831289446) (lf 127005875364007))) (node (node (lf 6346382602072256233604) (lf 100617327796375) (lf 132506722107568) (lf 1044923084412551188)) (node (lf 84022336846697872777953286) (lf 8412670172895966150788) (lf 6198808653873847435288) (lf 127554087010336)) (node (lf 2214830105) (lf 1080987069898670224) (lf 117659958689846) (lf 2214830105)) (node (lf 129205167038635) (lf 15638241477) (lf 1900760) (lf 129205167038635))) (node (node (lf 1433759) (lf 105015911211163) (lf 3227925) (lf 7305631311597431685142)) (node (lf 1677893641) (lf 120410282221763) (lf 8855193845887406506012) (lf 972885283463266352)) (node (lf 1400995) (lf 119311307415701) (lf 1917114) (lf 1400995)) (node (lf 11879686285) (lf 1071983720075411622) (lf 7305658325498614562824) (lf 11879686285))))) (node (node (node (node (lf 1597573) (lf 11879702699) (lf 1080992019110461608) (lf 7674638242969750470664)) (node (lf 2214731789) (lf 1482925) (lf 3473693) (lf 8781415873493153955862)) (node (lf 88520954929289) (lf 8043708269824413548682) (lf 116558702215196) (lf 972891880533131312)) (node (lf 15235080355) (lf 52232641372183) (lf 123158993305676) (lf 15235080355))) (node (node (lf 13221601413) (lf 132503030849705) (lf 140203907735783) (lf 972862191302819852)) (node (lf 1812127763) (lf 4228259873) (lf 3359079) (lf 972865490777276442)) (node (lf 120409073885339) (lf 112713499443340) (lf 123156577386536) (lf 120409073885339)) (node (lf 810742502202294404) (lf 14698561738) (lf 16107913328) (lf 810742502202294404))) (node (node (lf 1155211) (lf 6863008549520194945170) (lf 202317723713616) (lf 1044949472155140108)) (node (lf 117108525703317) (lf 117111747289283) (lf 12080701492) (lf 972886381901168672)) (node (lf 10805813389) (lf 123709085573325) (lf 117659824472116) (lf 10805813389)) (node (lf 1384489) (lf 15772475619) (lf 81373255860236) (lf 1384489))) (node (node (lf 81605370723245044590002182) (lf 104465886920854) (lf 2089198) (lf 7305703368091958116372)) (node (lf 118209782145171) (lf 1035941177349128326) (lf 100065759117336) (lf 7674737338654227218470)) (node (lf 123705863954589) (lf 14295916691) (lf 15704965174) (lf 123705863954589)) (node (lf 8633913990596238000266) (lf 128108608643239) (lf 5903624711100845686792) (lf 8633913990596238000266)))) (node (node (node (lf 1335443) (lf 12819226795) (lf 131407411962059) (lf 972886380290555912)) (node (lf 10805715085) (lf 105015911309487) (lf 3547567) (lf 1044931880639922198)) (node (lf 119307817394325) (lf 1679437) (lf 94569274638376) (lf 1044942878440718398)) (node (lf 12148088995) (lf 118761685926038) (lf 17047322700) (lf 12148088995))) (node (node (lf 188423) (lf 1080961229026328744) (lf 140203773485287) (lf 972865489837752332)) (node (lf 14161191059) (lf 14161584323) (lf 3408241) (lf 6494019613846566944800)) (node (lf 6862900449933387776138) (lf 7449731143) (lf 131952670539816) (lf 6862900449933387776138)) (node (lf 1026919682631024772) (lf 1843297) (lf 15705309280) (lf 1026919682631024772))) (node (node (lf 1155085) (lf 1482901) (lf 132507192074417) (lf 7231817312605183361044)) (node (lf 117108525670533) (lf 117111747289221) (lf 15704998027) (lf 1044946174962384928)) (node (lf 6375596055) (lf 123709085556881) (lf 126455917625396) (lf 6375596055)) (node (lf 11342766217) (lf 15772442787) (lf 114358605185036) (lf 11342766217))) (node (node (lf 1695889) (lf 450585) (lf 17114710206) (lf 7305793440084505690132)) (node (lf 1253401) (lf 5436399685) (lf 123155503644696) (lf 972874287944171562)) (node (lf 123705863938193) (lf 14698569923) (lf 14228602964) (lf 123705863938193)) (node (lf 164929965760524) (lf 131407143526599) (lf 1044917586049024008) (lf 164929965760524)))) (node (node (node (lf 1409392645) (lf 16040583343) (lf 130857656139946) (lf 127557845450760)) (node (lf 11879456905) (lf 140200551833775) (lf 3473749) (lf 7453367393773962166294)) (node (lf 972865490711134356) (lf 44535388872717) (lf 139650460352552) (lf 8781541999571487998020)) (node (lf 11611218053) (lf 123709622509781) (lf 17047388244) (lf 11611218053))) (node (node (lf 1630343) (lf 12282405043) (lf 140203773452495) (lf 7231916387398939181068)) (node (lf 12013756563) (lf 15235342531) (lf 3252619) (lf 8781442900588476366880)) (node (lf 8043618172539877081226) (lf 13893198023) (lf 125355869110316) (lf 8043618172539877081226)) (node (lf 100617059377319) (lf 15101264032) (lf 131956697071716) (lf 100617059377319))) (node (node (lf 81000834017446539126980612) (lf 3691307031) (lf 132507124957360) (lf 7305631310497920057364)) (node (lf 7822230220957683957892) (lf 954875284410613892) (lf 16107044875) (lf 8781587015776552484896)) (node (lf 10671579287) (lf 1008921229322190992) (lf 12483739702) (lf 10671579287)) (node (lf 1044931881915957384) (lf 23891583044) (lf 15570698288) (lf 1044931881915957384))) (node (node (lf 1302663) (lf 12819325083) (lf 3244301) (lf 8781541973183208931348)) (node (lf 18143619768329) (lf 180325276237892) (lf 17046896664) (lf 972881984928333872)) (node (lf 1008894837821505680) (lf 22817710100) (lf 15033909344) (lf 1008894837821505680)) (node (lf 11611234445) (lf 1071984270166999238) (lf 7674566185375712411656) (lf 11611234445)))) (node (node (node (lf 1122437) (lf 62125695672361) (lf 1957999) (lf 7453160222693544607756)) (node (lf 14027202705) (lf 1144019321196298398) (lf 3408225) (lf 1044949472826228758)) (node (lf 10404098780955983101962) (lf 114912724033677) (lf 8412670153098246389800) (lf 972891882009526342)) (node (lf 15369314437) (lf 123159866687700) (lf 17047404630) (lf 15369314437))) (node (node (lf 756683911430455428) (lf 12282388643) (lf 8855513644349823500462) (lf 8781442889593360089100)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 3416479) (lf 972885282389524512)) (node (lf 15944730714125) (lf 6510223437) (lf 12483723316) (lf 15944730714125)) (node (lf 6715398561535624495238) (lf 15504023779) (lf 17047535718) (lf 6715398561535624495238))) (node (node (lf 7527046280383705464964) (lf 105015642742935) (lf 1859795) (lf 6494019607249497178132)) (node (lf 84023517438318590189256710) (lf 1026937276964839556) (lf 85772107743256) (lf 1044931881713664038)) (node (lf 6509830173) (lf 1080987069898653840) (lf 14631223350) (lf 6509830173)) (node (lf 129205167022243) (lf 127558718603460) (lf 5460866824533992112136) (lf 129205167022243))) (node (node (lf 1695903) (lf 855786745484361882) (lf 3162391) (lf 7674566193072293806102)) (node (lf 2214797321) (lf 129206375243971) (lf 92369446043676) (lf 1044942877501194288)) (node (lf 1466531) (lf 118761551708356) (lf 17047568570) (lf 1466531)) (node (lf 3288719403) (lf 132506789404901) (lf 7674593206973476683784) (lf 3288719403))))))
set_option maxRecDepth 524288 in
private def p13299 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x119c150443d879a0bfc20a41c582f6071221dc43b010210f224fc02700b90ec624a849f0761058e00b81628c4b0dcc23245f7828204ec3134387873a05ca06fc14f070e037a2fac71505ea1c8202ac141010e01520b1c14102c517ce2f985f705de17d22f8c4630729179e0af83b08bcb0bc438e45e385e61c922f0c6bb05e61af22efc5df0d4a04fc31545df828204ec31240ff8602105207ec0fd0bce177c09e85e481fb03f42f1813f0be103f60a0813b0bc103e607f80fd01f2192a3f1c1f104591f8601a8033052608f413447df877e0fea3eec1ad0fb70a1c0d547d9804201023ebc2ad060d1f560c281be8fa70aec23247d180560b623dec27504e614420a2c14501b11cde19c840f05760c22054c46708d60e5c3cf83b70f7a0ed4054825b06c20e341bf87770e6d0c2e1858324884f109c233472d81ca1a661b483a705be0e52310c3c108fa1cb420a461d86020c9a16bc3df005a0b5a18ac39d0f4d0c4618a86210622187218ac313062a1a623e7c2d907051e7e1cb879e8f9b0134023834d06491f2e026804907551f26026804906c60eb21f2c3e508c91f1e1df8464889311c422447c5809a012c25b47c386ba0c923e0c4cd04d61322317c13f0c5d147e10681830381146628f82c30a311efe07287bd86c20e3a0c4c189031611921adc09f06b51eee04d87b982aa020a3dac33b05d51b7e10381f10c1305f40f0460182aa1ed20e6c1cd0c12072c36f41cd8392073430042b786d60adc23247b786d21e521f7c2b708ce0fbc17347b584120a6a3d9c02d00291ec61e48464800b020403781c1000a00fa3d7c157016203b216fc33705bd08d60ac827d041e0a6a117c23500da08ba3d6c35907711eae1b483a881b302ac09740d381b2000c06947a986c60dfa396c2110e590b7e15982e685ab0b5400382de863b009c18e82d7855a0b5a3d3c36307011e96180877a8f470d8c1c147a186c60b341c142af88be0f7c01682af05ad1e7e1b083808f3b0c041d6479b81ca098a3ccc3c108291e5e18083a68f2b049c1d443c5878a0f0c00a422986c60e9a112c22504511e4e3c583b88f23119c216842b01061e2c3c7c35307711e3621680828f1705bc0b380828f13085c21f478782b211aa0a1c15f02851e1619c843e8f07011c047808288ff000c0d3430b86160c34156832880a7005c017808700a60374239c47f08e5014e0a080528f030f1c20a477f866a10fa3bec157016204ba3bdc369074d1de6097813301720e9a3b9c3cf0ee51dde1f784648eeb0f4423242b5856e0ad42324771823e0b5a3a7c33305cd1d36215846689830cec17344bf8866119a25cc3c107bd12de2108418891300cc3b844758846020a0b1c16300aa11d424444a9803e00fa23ec3c1083502fe02980bf08fa11da251c31700a9121639f81aa863f0aac17641af8e7e06ba158c29d02970a6c10b8466814f051c02e408d811a00fa022c0a7029611cc242804480bf024c18f805e823f0ac4157846480cf010c03340dd829a037202bc04300ad0116022811e80a7010c02940df805e037a02ac04300a9123e25c84a8891712fc245447d896e11f2246c48f0919128625184a08933128c24c44a78982129a3a5c04b0e9d1d0e025874a8e67012c3a6472d80961d0a01bc0370e650c1e026830680c7011c031405f808e017a0dfc035037d0c260268308838b00d40e241c3806a070a0e0c0350381078602581e083c7012c0f141e580960792395c04b0e59079e02581e685cf00dc17340e9806603a2076c03301d90176023805c80c3011c03040eb806603aa241c0490e5504c60248130825f01240974135809204d2174c03705d10bae01b82ea85cb00dc1724179856605e20a9c099090500f600d808d007902a60a98033020202a23b9c3cd00290bb601b82ec8977108423644858976121206ec0a301e2037201fc031007d074e00f81d28ee3054c041476f81c202ea397c17b035511e6025872e80cf019c02b430b809a0c2a114c22901050c36026830c80cf11e4033476d82fa069a3b5c20b08a91da60bd81a68ecf05641344495897e12520dbc1b704c11d960dc82608e830cd4041473b811a1cea25ec01f0e8111d625e847488f311e425d84728e77011c00d805c8e6b007c39a4483803e1cea23dc47b00cd120625b848088f711ec24180dc88ff12ec23f403d806200f201dc031007504ce0248132815302a407441b18096083c0f241a9835200140d8404180620102259c035042605ec0e0447188e212ca3b1c0070026069a14fc0210e6904de0248136853b0a7c03e829c8ec3109c2344185830a061c232475f81ca09923aec09d02ed1d6e39f80148eb30d841cc8757818e0e023aac35108b51d4e04d822c893b130424e4751801e00441e8474f831608440f1474d841e07823a5c20d03c51d26166832086bf0c04190435586aa01bc1af47478006004416b4745809605f410781e28e8705f40fa81e08e8300c40ea8040895702a406844838956120a03dc07500f6005239fc17f030211920bcc037066e0b920bac17900d605d239ec07d02ed074e018809703a600fa39dc03103aa00fa39cc09b04611cde199803705560b9a39ac031013200fa399c33305c91cc60d2819500291cbe10881e48e5b060c0f0472b817204c2394c36506ce0052393c2210895161e1a083450b0d) (ReplayFast.packedGroup 6 0x188c0a086a28c33194430c461b8c36194c09e865a8ca3195c09e8650831306240f0427d82b209f43bc47e583121cca3f0c06b00fe0d623ddc331105512ae00184aa8f1b0cb419786428957004416c4157803e0f7c0d640b18162055a19bc01d09550ace19b82b305d91c6e10a81c48bf317e403c875e8bf30f2417183fa89b308dc432884e88e71eec211841483cb00b442c418b834e0a04399408d83ca07840c5841480ab0154239808c89970f0420b44c78842115a24ac4d9098e09ac24a84ca8937108423344958fc21342125c3770496126a248c495092103ce178871a81e303cc07885f88ed30fd4293447b805e11ea3adc01f0eb51d0621c84688d6b02743a04545873a0e02256c42b0f190be617c83a680670a2414580328947011c026832688b3128c30b431d81ce0e3a019c03309ed089e03c87e48243038413240a188c6098a019c5c3095a1ad420183c100660b341ef40338d6a12b4142840303220f041ef82d10a8a0c7418c82fb044e00cc02688590242020c0b5822b0141089e113842508b112b614584ac8def06e4414403380661da235cc3c305960f7a256c5c30d6a067c201819107820f7c25686b9050a1514019884110b11ae643686b5095a1f2420183c107be0b2c0cf81910ed2210400a44ad850a12b2151c2a30dee0aa435c486d8b861ad4201828507820b5c2a240a180720282435c7291085035601580d4829305540a4486982da0e741db451d8a3a150a433c8170a9121960bd875e90c708dc3d84861884a216c22d485f85c2167a42bc2cb06ca0e0a256c8570dbe12b242cc04d10b12106092884090bb0da4232448d891a0c2242dc2070416105a1abc06b06ad055e0ab80ea84770f0411d802d07bd2156104822c8117006404541e782fa079a256c54510b621520bfc46102fe12b242dc4230f761e62074c157016203a209bc159026d11fe007847e90b30ab400a48578782105c20d842310ab1234183485385720c1a424c26504c2056c075436b90921f941b5452b8a5609c42a748518a1e09c4299484f81ca1d7c426c2631097084c0e04545878215143cc4849846e119237dc3050f31181e30386fb05e21c0a423c371074e0ea4184812500f5211609183a8908701e42324833847211922a3c1150741148e2a382710a4520be13287bd816a1192150c06d00d60a8235ac28902c9151620d817d083610940f0423b87821db420d4239847208ec00a4079847e1512019c03500f200ca02fc02700bd151612080148a4f08540e045138a4e152a0b2c55504e214c2090c121018205940a444e786da090423244e584d6155a271c46304c10a8e15182a50d6909d627287bd106509be13a826d04de138a13ac4e704ea144a290c52104e215123f7c123075902b605680af08c905ae0b587ee80ef0cfc4174033806601dc150826690830dc41d4482f85821c623fec82f0ff920fe1b7830889cb1ef427244f789ee155241ec2ab05d120ee1398544885b10b4234434f869e0d1c04144ef84e613ba325c3c90c9520c61638382848b20c412244ed89da152241cc555106f09ac2b545618ac2152a3ffc7ff0a91126615a82ec87af12641eb44ad87be00b40d3435780fe0d5a1adc35b013e0204118436b86d61cc2253c36b08c90f8e1f184a7095920d61608374905b0da4414421f82fa20b20f6c21f03d920be135882e906709c427147c3808e013403480750f850916272826f0a79031e1bf80c70705090e1218245002920c6135827309cd20be13885128ff71fec193482d840e078a415c2ad061120a61fd83f906760b92413c73f034d0aee15d83de8f7f1efc2a844ed84e613b2063c0c7074520961e584649047100c1ef47a786c61e9a0a1c051028520861df83ff07bd1f4613585348f4f0dfc3d382ad0fa1207e1b1802d103b00a41c1481b847a09fa40cc1b90d4d205e1388524902b023c02e4295852a11aa395c5c30aa22014395476b8ed61172409c40308b920461a683b8901f0d341da480d8456089c041480b804a018a3e9c2b90fa51236009800705760ab41ef8403034d092e246824a8ac309ac2b0438d872a0e3407283a48a3b09c428e47bb86621eea404c371025a0ea2403c33106112016149846a900708f43d8480185660cdc184452784e2149a3ffc26b0abd1ff6288826d0a791fee1868331065113c613984f08ff3030c3b747f7815603423b4c769098d1fd60ac82a08fe709c429747f18022001c06a44f784e613da279c27309e51fbe0b280828fdb0a4c2374499893212923f5c2bb055a0f7a3f4c09d06b90de624c83788fcf0a4413147e586da11923dfc2710a591eee19c845a8ed309ac26543e185c20f823a5c2c506e91d0e17283fc876302f40af83b106ed19d605e82e10ce91cae13585668e2b05440414163817a057c32d4087810e058a2fac3990f7d179619e85f489471794391408b8116128a2fbc2090f7503760e785f680ab005c02a408d805e037200dc01b01191046208874a841b083439546bd824e0eaa353c23d04c1029e04780a6838705ec0e1462f88c609922fbc01f0ed117b604980608bd300a406b40f98bee18bc35340f581f217b407a85e88777027c04d83ba8beb0bcc2fa4233877e0fda04bc0970465178e30b85e30e451aee0be81aa8d4b0d8c1d4464b87960052260c3e90981060e0c187428c4f)) (q (ReplayFast.packedGroup 6 0x19406e868d0fba0f74177868881bb007c0e7803f00da22240bd82330116019404c87dd07ba037435082ef0d35037600f81cf007e019404c874701ba0aa433f40dd8116073c00f803f00da22240bd82330fba0f740328747088a0374177867b054a1a4a06ec031003e073c01f806d111201a40bd849f04661f741ee882100ca0f9c04c806f003609643ea850f0652214c188858c8117074c0e7804101161a2c08587048117073c3a38065055219f2032c1cf0082074c3a3862302160a8a022c635008a0194043c0dd05020832032c1d3039e01041028539021607fa022c031003e05ec0e7803f00da22240208069093e08cc1f3863501ba08dc2878289105a0f7404c806b03a61d1c00d80db0a361f541b587290906062c032820304021aa431986ed0d5e1bac09e80450115019603280ef04a2006c30f81ff02220e7c1d7821b0c7e1c2435b87010cda0c5c04341ff8e1a07fc37a418b839e007c0bd818a8c6b07d40f481cf003e01040bd849f04a2074c3a3801b0c3e081429c810b0db60aa4386461f8c3e080c10086af0c661bbc02981110cbd187e30f81ff0dea18d4358811100a6198a30fc70d0c7e1adc08880530cd914e60e982050d0e07fc348420583a6081410182010d0a188c37442238e2e0c5c322421d843a088c29c44f98446088427c44a78e520e0a113c4a7044d06fe10a81be8a3708dc131450f88ca13d61b8836f0029055e00f81ad077e055a15cc2b910c50c46188851b0c3e0c5c34e423382f608cc397828703590b9e29782210a1d02be05785e884e711ac1db860f0769074627a82730aa502ee1b880ba800b074417383ed0026001403681c084f7056413d887c879f0f341e7882e893f00fc03681be84af095c34a40bf8062007442c40a586060eaa044c017011207ac052813f017d1246192849f06410bde1ba849105ed091e12382830ae921c60aa846a8e8f0254254457f87821192109c011000e035a050c0a1042618ba2a5c18d032e0052015c747005513be0a08173076d091e1b48247075113a629f827309d10e3e277854a848f0da4123828b05061df434c8395071e0fbc2bf8369074e0a2c141877d10020f1c440887d02b2099c1fa81f510e1091e1b483a705160a0c3be8395071e0a1c4588129115e200434c83c711021cfc12348b186d20e9c14582830efa0e541f7887d08ca15fc40083c705bd22be1b4828305160fbc2bfc7970afd22b632e80f10d011fce3f985529157140c13984de8a5314a4138854c91530d3422e43ef86d2119c3d58879074e0ce43be83ef0729228e19d826491071cdc1d3487f84e2145243cc3690f5611ac232815910f9211e34c877d0f5520be06180cb0029183e04e88a2801f0bf443c4003801e000a12fc45f0c1d056e12f815a905b007c44143f9813e21fa19bc103066d0e661e383f887230e641c8465b86c2196a3adc0310eb51c4e120882e8007000c423460f86de20b2305c60b0c1e1c4a453c46111391d5e1ce8756914b1ea43dd822891470cd43dc460f8c1e1c7a44fc363103e1212432c55304d615a220ec3ab02b211ba11ac08308660eac1d3877908be1fb4237823508391e0621787808f3b098443282648d2f106c20a8211088106161318265042606121b5c23706d51876448845f0f3907de3b9841a83c70f04448861d02fa00940fb81e2886f10dc233451b86221a5a28cc89f0a32146a450c2b505c914661608518913f0b1428c408f811e01820a5c14b08d5056e0ad82130535227615a82e891370dc41b78730896f0c0425b4899801e000c0d54041803e010237bc36106ca1bda3f3c0e3047a1f9a23ac42508e9225e1678382805300a400f8118912b08dc3af48938022001c068487387060e82307c60b05ea183a3f1c74d10e6020a01ac0350fc507760ee841a91230c0420d41e380ba01b4049835f03c5223e1908327111b024c02e47b9842e1ee20a4c159029121fe105845104611f8e0bd87b2840f081c3f14185830a0702002c03f000a21fa445c2090ea50cee1f9846483070a0c0c1827e85db0cec17647bd806a0974232811f016a1ca41b942e783a20b9a059c0b30f790b9e1f6800505cd221e1ee88868f67047c3d9488982f6073c0e0488782f61f72442c0e304c51eee18c87ba9107073c39746138e9a020a305c6130c160bcc38c461385de0bc43094881871611923b4c33b0ed20fd400982ec90ff001c17344fb814611ea270c0e5073d0b7601682dc805700ac06b4021804200fa0bfc17f0351137626e816102ba13ea26ec4e102be137243ec0b7025d183617982ef0c190b5e16b82d48c3701c4034817681f303e430d4619859a128a2efc5df0c31206e02580490526206a43dc04d0096106a1fbc3c707ed21e61b783a690ef0b1c17e832688fb012c026847c87fb0ff40bc841490eb05a41db487386a621ca214c4290d6921ce0b883bc90e30f1c20b486f878e21b621784168fab0ff43ea825908c91f5610987d490cb0a640754859815a005240cc29310310fde21783f68047008c031484f859a0dfa113c227002920ae18086bc8ff3100c22a43f9885e0fe2351c363047a04b43fc439186c203941c8465b8f3e0e5c015837e8ca702ac05783a88ca30d341904623839e05ec12f8213037d10ee235843a86670ccc1754141876a02741db413b828204fc09d86288283) (q (ReplayFast.packedGroup 6 0xf6c25b454588be220c23345398532221225fc713097d149e219830685570efc3ef82ab1051147e230818486db0db418e442d852e10b2063c3670a3503063ab80c6817701e400a80e1018202ea25fc4bf0a37067c0c880148a1f089427a44fb824208d227ac3c50a89139e0fd88a889af147c293841689a302b408c44bf85560f7a25bc37b08c90d5e1ab875c895b0b4c15144a785920f7a24fc1190e8e045a1a4c32906a20d24041449580de01fc0bb40138ea2139a003c013000e06aa241c22508c912061b18464854b089415241098212099223dc0e304cd0a4644c8372851f0a3c148808287970f2c1c0837f058e0f121e5c365044a0f14167838487930f2c22f83c9078a0e02107c23d0d4e083c0c143f58f1e020a1c9c3f5072506be1b181ae88ef1cbc22240ab815604d2092c1710615048612081208177049405d41af903e06ba23ac40f0e7111163898848849702f4125443b860a1052214c43b08d109ce1398466883b1f841dc440f80da1cf21fcc06f00fe05ca1c3c38702ed04de09b846a87ef0a5c3a0420b8f4e08a2104c2310412082c237414982960524235409188be1bda030c09100c1021e04384a6802f021c00b43f3810e143a1f8c08709e909ce0438272879f021c1e743d7810e152a1e2c087105d0ebe043860e86d7021c40641f7810e07da1a7c08711350cbe0438792865b021c325432b810e17e218bc08710650c4e04387e28623021c23a430f810e1eca0f2c08703c90c2e04387b88607021c30942a5810e210a151c08707890a86043842884fb021c256416b810e05aa12ec0870f2108e6043823884af021c1a74079810e01e2121c0870485095604385f684a7021c3c14251810e1e2a11ac0870e61020e0438082802b021c00a4225810e1ca2102c2050835083e058826283b708f4149879a829b0ea441f83aa811b021c21087c5060212dc0a6808d083a076c1128755046902362108301096e023410784ba829b021c040806f00fe0532119c08708d60a643c8422786d211ac42282b084471de41d5421b86021e02102c465097e214a02cc0590649080e169881c8403021c35a83f90ba107fe15783a683d31e5c415845f039f0c04448827d075506b622f83a7081e119a0d3c0870ee5062e1ce8157810e1f2c1398466829f05c41dc414d860608d2088c43508d103a61d087ab01d21a62079c42f08cd03ae163837e816702cc07540ef85e21b9206fc40b07bd02fe17886c481470b141eb874a811710fc2334087892a0a04268408584aa094c341406784ae1b82032c0ff00af117c3cb405380a61854079872080ab105420d82110311014e2f2860d0c21010e096828c8063025408980210709006614c846a802f012438a40058062007c0bd81cf007e127c034806d00de222400b800507e6014c1558079044e0b9200bc17b003e073c24f803f00da222400c83eb07e2005c0218281003e00fc0188069046e143c28d84650e520264037801b05420fdc029830b0ee1014e00f802e808b1c7439182ef0e49010e018801f02f6073c01f801900d2127c036888907e2005c11b82270a1e0fac3de802f87be1f7200bc031003e05ec0e7849f007e01a4036888900320fc40d683eb02ae005c165886a802f05ec0e7801b003e00fc04c806d111200640d383eb02ae00c424f804100d20fc401781e904a21d1c02180170c8e1a7c02986d4802f007c0d381e9008203bc01f80850e8e006c02286810d9618c4051801700aa015c23b848101be1b7202ac30f06260b5c3674045803e069c0f481d3003609440228053055218f2022c2a90d1d010e0e781d3003e00fc036888900320fac02087470086044432e82a90cd5010e018801f02f6073c24f8041007e01a4036888900320fc41f58157005e1d1c08b80bf0db2047c15282590e2100be12e80e50a1e1ef200cc1cf0082074c3a3808b0032044438282a90d8d00660c5808b00ca007c0e7801b02f6127c02081d3007e01b44448233110e01140778251013202143a387dd1042006431586450c72171c0a6878d088a028c26b847a8033062c0458065008a073c00f803f008205ec24f80ef04a202143a380430032195c36680a3065a11ec0a786c88033062c0458065005e007c0e7801b02f6127c02081d3007e01b44448233110e01140778251010a053402a86770cde199c19683170032019c0f481eb010e198202ac14d0086028c02a847b065a088a0c5c08b00ca073c00f803f008205ec24f82510132074c3a3801b0e06190c38f86c5022219cc02981e903d6021c378408b839e007c01f806d111208cc00d874703a60264443808b031618ec154862c8317073c00f803f00da2224020817b093e08cc3a381d3010a02641288045110e0194045818b01de010c0ff86590dae028c197847b029e1b4a0ffc043039e0104077817b003e127c128803f013202140e9814d05521c24334832f09f5062e08880dd8e0e0aa4368408b85de03740bd81cf0036007c24f80410e8e074c01f8085008a019404582a90c5103760bd81cf0036007c24f80410e8e074c01f8085008a0194045832b01de094402182ef01ba04441548655014611ec0a786c081bb0aa435f408b8116044417786fc811703bc128808b05de18da045c32b00860bbc3598665029a13ea032c01f039e00fc036888902f608cc04c81d30116) (ReplayFast.packedGroup 6 0x117c11b835500821dc411b844507be0fb4305403b83120694031836306ce04d41b2809302ea000422f80ab046a01a4038803b016603e407a84c281131c2c33c86f30d5a1b64324808903d603da07dc54b088903c6259846a817f001c1484093835a0064277800187460a1c0508189017e03c41d080ab000e10dc0d683f70032117c088823706c60dec436809300822284206882900a61cbc000825681e302ac05f8899000e02840c48111035a03c41b9886f061103c640581ad003202ac05f8899025e062422f80b3014210dc11b837b00822284213840d05de03c407e84de817f02840888381036206240508437084e02fc1d080ab06ca0dec1b380fb05ca010403481ca817f06b405080ab084e08bc21b8019046e12f41ee83a111421634034838706b202fa1c0c42f0995028614380a1035a08dc055889908d612cc42440a1831206b422f80190166065405042f588fa033a050c45f046e02ac22280a10381066e12b829708d5062614381ad03120f340cd8237104a02ac0d5802d07cd066e1e68381031206b411b846501561cfc143800703560f4444b801f004a00b417a819b05690bd630682f487030a1c0c481ad046e0f641e683810f620b741f34037881a00da1f3c237104a02ac0d5801f11321e741f3815b08d50f9e11b846504ca228c1f3845887b30f340c481ad046e11941c0873f050e02ac00381ab05ba0f4400f849b05e90f361d08189070602ac39f802d0fb506260c481ad046e11943e381ad046e0f641ed83cd113a11621e6c0ab008106c604383a0831306b411b846507b621ca088c287050206b411b820d0362044422f844482231f94088818885eb102c174c4590e9e16520d6c28103590ad620382d885670acc15a42d985d20e7c16c82f38e6a011216cc39f0bf90ad6176841885631cfc3ba40cf886a10cc04140cd819a1e8c44f87c9077e033c2404205815610320e7c40b0a81021e3d08086835b02ac0d68514814f006c053811a835b09b42ab419d893614b20cdc4090842131c22a809f10aa12ea0c7c8990c6d053e42b8006827f102c055c2810155012e217804a827b1f2c233814f085e0c22055c0ab056a03cc2be40bf817e0aa430382f30c6902ae14080aa826720541dc410d87de15d2055c19b031e02ac2ba857d09a60bd2055c28905020ad405588470ae902ae2be8287039e04cc06480ab027e14040e78133019a0ac40ce84408157073c09980cd033a02ac01182d50582126c202864108761aac09e86c3021e04342fe41338afa0b640cd8133027f126c0d64133850e0b6424d8133033a08140cd806305aa1014160843b0ce21aac09f8640840b066c11b8205079a1202102c23704090af615e801485b3141c0ce82d90a02110616a839f06aa1102283c501056110ee28380a30a110b660ce82d90ae90816143818f033610ec10283cd88be0f343e741cf8afa126c0e7819d080a161a0e7c1cf0ae90b661b1813b0f46066c16c45278bfe149c20d458787420b54160871c88f30e841db42ef85de0e120d8c479036211a22c2c3a501e910ee0f08733022104ce3c38132823f047c312422b8456124215ec3f10579105e2278416834f1fd41d4404b8bfe012c0d3843b0029140624d82b4836f0a5c0db4161834e00543e98415083610d40f040f782c203da24cc76f04c60a6409943fd878e0ff2244c88d064106b60d683f388d6006423382970f0a088a17ac3f10f2d06b611b87cb035a063c1f941cf835a0d8c309415d835a073c23540f782ba140205fc5f30bc20bd405f40f181ee03c42f544418b0e0b0438c43058622185204ec09d0911033e16980ce858b093423242b58502160a076c0ed022901ee15a807b093100f601e83a50bc50b0e036806f0881075630581d500890af618282bc85830b0c2c882c1058a1622161c2c3058a16122efc45f10f608922e3c07d00d608c2178c00f0f96005209dc305074d03ee35c823481ef22b407d80f70c9903f62ef80fd05e204ec2e385ef027a193a179c2f505e61be22f7c65505e2195a10cc2190105165638e872505ea185a078c0f10bdd16360ca83dd0c3d00de38e8459006e185a177c3b300a5072e1ac8052839305e43da879881df03bc0e481cb0c0a181c17786028b0f161c2c6859500ee16c231bc6bb0bff105c20c804d034d17ee3da82bc81df03bc2fd45fd8e3a185c22c82f506661c9201bc2f5006e1c9210fc1f1043d17ee2ff85fb05de17f20e5c1cb01df03bc17a82f30dc503be07786e68c6b180c17786048c330d041fcc2c105ed024e328830d07f22042043c619059a215c3fd8025010e064c02e806f01260c343a4430980322014233822306720c240a68633802204ba0a7c019086e0fdc12b814f010518c600780788c5704dc0a645d18c3203342e8462986861c9a311c39b04e5187e0d280868c2b0dac22d461384f61192308c6b90a1d174616685f90ba20e0a2a0c4a7046908e619f8540819f0b2c11c40c5819e0314151460f85be1dea197c7cb065d18361a683288007004400144a78786129a2fcc36510611076114830900fe0364352427b88c609ec1d442b188d60ac4438841c8bef0d642f1432f886e119c21c832e8bcb11ac3c48466838b07140eb45d186ce08d213dc27b08d504de09b81230295089e3db82268a9705ec0e04313885a00641ce8312896f)))) (q (q (ReplayFast.packedGroup 6 0xff414180370862069c23d40eb81e203ac40280fa803f06d400f86a482030f3c01240fd90be16fa07dc0ab051903e624d85a481ef021c1c882e3078903ae07585a881e30a2c07840f5850a160a078c0eb050a15d2075c0ab07a606ba071c293041d021e11f808681bf0e7440740bf873a0f2c0da823f003206dc132825701bd02e61ce83cb036a08fc03980b90792099405f80e304ae0ed206fc39d02020ef200dc01b0952026419440298052046206cc0190335032600a82250191033609080148127024c31881b70a72020a064c24101c2030c24c40c5873e011c1ab849505d60752060c1b902420f5a05fc081042e1d0a05cc1b90eca138c11f84f4816b0b1c21e82ff0bf5029e14c847a814b0a4c35340178136005a050c16702de051c192804d05f60c12049c36305f10236180812307550196238835f067a111c20f806481171f341a6830106be0c94013805b03fa07e422d861d03ee04a41884089811a07a425d4087836a1d7a009c2930ec20a54009813080ff10bc0dc83fc80f70d8c09d40758eb20302039c36501d5012602483f480e318cc403405390ba0da4029406f85960b4c3e4807900060a8c240406988ce1dfc1dc40638e56211a02fc7a90f460f141d140418bea0102029c25b07290036230826100a60384006405d88be03141c1405388be147a01bc363006e1202025c0ad0bd1011e08d84e1022900ee01d87a280831e7c32d8361072e0c74068403f8fc204ba01ec421099500ee449841c806f21f41d440318602077434b807f044500be0b48171062100a60108095022d009618080ff0d2e0b0c19a8490803f1df43b380d880230f943bb805280170874173400185120a042be849b0001001e408814c80030a1c000800b000e06b444a80e5002206ec11b80ab003e00140d580c9005a00a408a84950fd21034029838b0675007e0d68237001600040038895041a21bc3e383690ae50046233839b0725001e1438001015600c40038005004a1cbc064802d003e046422c815b0ed211a2003c031035a000400580ab045e08dc1328399000e040c0074007815600dc00381ad046e000429c8121025e002c018839904c21d14008822f027a092400f802f0a5a073412f875a803f002c0d680010022007c09e839e806f06b411b800b0062004412f87c6806302ac2068025835a002c00882370f8e06540d2834f06e2012c267401f81560332008c00b08ce10bc2b9400b835a000405584d9015603c4005400d830e0a8c03981c0801706b411b800104ca002c080810501560a1c117813f0e160aa436c400b835a08dc0008539024204bc130826501560a1c0058011080e001c006801f004a00b415a402585b60b6200fc007045e119c1f980a502ae05743e582ed024a042c40582dd039a03f428c84fd09f21bfa006c0ab000206b41438011000e101c005823704c20a5c3048539024204bc1b9800d0562007c012802d05660ba408480fd087500be023861b011100460d6802f046e00040908287032a069400883f2805f06b411b8001024206540d2807b001602ac0188037081606940ca80ab005e0a8c251807500d200fc2fb4037835a08dc0008121001600c414380ab045e0994085840b034a065405581cd005e1314151403187b6047a008c47d02c1002e0d68287046e02ac0058481113e0f6c3d1400b835a000411b80ab050e08bc29c8121025e0044203800b003e009401681cd070a042444e80fd09fd002e23381ad000202ac11b853904c20a5c14380110062002c0068407029e08bc3048121025e099412482ed087e01bc24a833500ba0224085837b00a5002e3ee800b006b0e741394031800206b400880ab0fba06040058287080e08dc0a7822f04c20a5c3048539024204bc124818f019e106c29382b3006a00dc1c280a70632178c0188088806f101c132810b039a149201ac39d0281004605581ad000208dc143814f024213ec0ca81a50ba201a403a807b06b2102c01f85e3096e014a000c2810001003e0e6852c800304341278000801b02ac242400185020a1c000400980b60c0a000c001084e06b40c4845f000210b411b80ab01f5000601d8001031204440d68237015609241178093001a00240078371002200f402080490efa04bc14c8269006a00da020c175011100f605581ad0312117c0068237004a11da008c00d040900260558189000200ec004800d017e117c1b28385059e10343978828801b062401d8093001a002404981110312117c01d886d010e02ac0d681a5008205d4000823700be004405c80b50b0a137c07c805d111a01bc18688a1007a0f74190405f8222062422f803b001221b404381ad034a08dc1b9811f05721224193803a8013024c0ba80ab045e000400484070db21c2c10e84dc8013024c01d8189001200363e1834e8013062422f803b034a024c00680010222017c00480b900c60174036806f0115018e055822f01be05d412483dd0111002600480ab039d017e0c480ab08be06540d6823709ae1112006c1ad012605d4055822f007600040c48111046e09241b18367070a04d416687d908122274044805f0bc50026004800d06e500ee14380a1084e00ec00080ab00c6001c16e8037808200da031c1ad031200ec000845f046e02ac222872f005a0e1201dc0a1084e06240508093007602ac0d681a50002) (ReplayFast.packedGroup 6 0x8e02980c1003f014c01c8035003e00643a6842d01060dac1a98812803f014c01a8023003e155201ac053018e00f401a8055050a160201ac03d006a008c01c806f00ba01cc142857b00be20142b84073850a15ba02ec16d00b901be02a803c80bf0b8430c88050ad90156402828c807b008c02985c50b7e167c01e82e10b2e18642c7404f86820bda01ec0f50b52013c2e140358072008c27b83a102ae13b2011c0530072008c201819f03221ae428784f7032200f405c40238072014c01181b908020efc155809110520dfc401839d09d1008e01c8023006a008c02980b900aa13b2011c03900a613dc1ce807310d2008c2e2850d0a7603f42c7834100a2173c19985cc80bb03641dc4053802616e44028578809f0f040124043893a0e22011c73b011e008a01cc0390a2600e402785b1002616ac0218191007a16ba021c5b30073013c01c81c700a6010c02d855280a71554021c2710073013c00980390a9a14442a981910aaa00f42a84039813e013c0528039033a14ba01cc07f008600e41b484270c1e0e3201cc07f008610b43a680530806064401e805d050a02fc0b5805f091a0abc3f783ad0106051401c804680bf100c0c8819f094e02ea02ec07f085a010c02981910e9a109c049828d047a0a4c3f3826306d6020c0708813007217a41878351018900f625d803d05261cca029c74d084e0bac1cf80130b36030c2da40438026010c213849b0ef611ac2fa872b0d32211c16f805309e2039c02e4043835e100c0cf807500aa1ae40c886a500be0054037804280ff013c00985b700fe0744064872c80ff013c06585c10b3a0e7c00985b700fe16f40e480c28197013c06585f503a1032e02780130b6e170402ac363078201fc39f848104060724120823d00f2015415e40a58a6202940654093874a024a065c0df009e171400fc033003d029604f80df009e1714201819f0d72064400a84f70d46160a03ac36300e60b341d181910f4601d402f80cb0149037e00985b8813f16a407c809e81870b842ec40bf850a13a2049c09302ea22ac0698162813f169c027c09f038e144c027809f017e0d140e38443045e002c2e983550baa1efc3d2839e817f027c0e38866809f027c0e38513013e071c2218345018608bc00588510bae102c2e98355009e0d8c05f404f889612bc24585a9038e0b343b181ed03de076402783810ff5030e0e381a8813f027c289809f071e030c2d981db0aed032620081b9033e0caa061c0130b5616cc061839f019220642bb40c98b3216b417085d9039216ba061c0130b5616842bb85af06c608f42bf40bf903e209a04fc09f088608bc0058345088602fc1aa85d2817f14440b288170886175c3df821b0815029617e888e813f0d14061809f018e0d1404f80a5019215442a480bf0a7d032605280c90a9d02961a2809f014a16ec2d1857b07820a1411e850b09020ec42c940a5868a032405285750e5a13a2064c443019215f4149842881930d1404f80c9014b02940d980df083e1fb206fc3e3088d032606f841f019215d206fc345088e12c42b8848f07c103261e084cb0df60834389851a813f004c29b8221013e20642bc409f888610142ed85d7013e0822063c401077e06e425f83fa81870d1429d8727096a12842c182850bce1432060c5830b52170c05fc23d07822172039c073018e213a05ac3c101fd02ce453883d07bd0176256805c81630b2416880788027004c054c281014700042c140238046046a043c31108a9016e24d87be8027004c02d8063850614fa009c05b0506004c43f405b87a6004c0d4401f80b6165a009c01f0156018c0098087003e02ac05484f6810f007c043823d01820064149828308d2098c05880b3082209fa031c0a30125004e05a801f01560f4c05f8087047a030414980a5050a12ec0c180e300c6004a060c0ab003e13da05fc0b5017e02ac00f83d3080a07441c783450bb613b405c87a506a902fe00f80b507a610141d185dc817313cc2a840b58156007c043881909ed024e41d84ea810f02ac274801f803e01ee269881b09b5007e03d8805003e028c2cb407b803e028c2b7405b8496143201bc3d506f2129200fc01f006e037c02d4037803e00dc02d839d031a0f2a01bc01f006e016c05f83d310d201ec1ce83cb036a00dc0558405010e075c01c833704ce18bc2d482f902020a3c2be4087873a0f2c0c083bb0462216c2e1407b873a0f2c04380b880b7007c1ce8273003e0f4c1ce820b0b5101561568054806f0e7413983150b51007e07580c1006e01ec05a80cb07a6007c2d280930216016c43b401f81d6030403d80c3019603c414185a905e218c400f40b58bea0f3c0648365016901ee075807b018203dc07dc2830af903de064849b01ed01ee1e980eb018200dc03d8355021101ee064828300f615d207bc07b0b51032606183d6806f03c407580c10196030c19680c9006e15f2064c23d031a120a01bc0f700fe06e401b85a8818303ac06080fb050615f421684bb08420a6431340c181e203ec07583d3020617e40cb810501820a0c085818d0191042e0cb807906c60ac2082c1970506063406482250f2d040e1e9835502060414084c4050b1616bc19f85da820b040c07d88190af9040e075828302061e8c2ba410381d60f4c2ba84ab00f60f5a07dc0eb0506160a01bc363078e)) (q (ReplayFast.packedGroup 6 0x11ac14186008007000c1d5815108d6007e13b814a8007119c0018339008a10fc00d817102d20bd200cc15d102210fa00bc3b9076e1fc407480f3100d003e1b183a90f46207c3fb400b869615140a688790016003c0a88478801f0d2c0a6800b10ea0d2c0a6800b02b211b4228844d00060b541d982c10e1e1bfc15386c2801701c43bc4003802e002c0078019000600841ff802307720edc2a2830904f6007c1a5844d01d2009442e814d08da1ebc13b8159028a0452011c0170b8500860108019001e008c1d340218fd60082001c0030065008e1b182ae8007006400b800f00060a1400583b90f960d2c119862a8043003c0058017100e0ee200fc019001e002c00b83b90002062c39582290f7600ea00cc0170b49003e408800b801e100c1ff801700160d2c1a98453089a001400f87fd0042070c0b481a1050213540f3829d0431002e00784030046003c201802d0032003c22d8281080600f43a383dd049a002c07785168017002c15b84c08033003c2018017089e07ec445846d0b85003e013800f0766117404d8455002e006c0b4827d0b85003e1da800f00320ebc013c01709a900661da800f0696050422b81fb04aa21540558038801f001400d816902da005c40783b5004e0d2c007846d08ae087c0fd802b005e092400c8530805f00c423f8130805702ac3e0836a801f006c00b83b502d2050400780ab00561f04150402b802e05041da801b001e02ac228871b03ae041c01a816904fa014a007c4510952010c0074027914a009c0ff4029800a20da00bc47d002e0d340178055005600bc04d801707820d34430847d0ea602ac4118403033e1fe405082c9010e0134146815502a200a2017c811002d00a620980288057005c1e084e703e6105a00bc017033e0694016401984da010200bc01708fa0064226802f0771006600b840300320f0423984cb0f3200ac183885303ea0b143b1402b8782132c00b840308fa1bec0fa802a80ab116c017c02f003500ae015876c802f0f0400b841b0c4205f413c84650bbe0aba00cc0550032100c01640558502006422786df0995006600b83c108fa106c3cc8423089e11440f8805506d6006411d40558782106c0f8885b00d608b43cc80ab0842014e0028838809f05c400d404d84561172020c0050a7a00042b540138026157a00dc0410035012e0028864808f0944022c467042e11aa021c17b037d00d601a84cc808302ac00f403d87d608542a54039800a1f0201bc37d01a900d60428066805b00143fe4029848609fa00bc029009a117422a876b06721cdc1ef87d7005a00d400b83b8806b07ec1dc83a90ea606441f84031851a05fc13f402b869e0c5a014c02709720cc43eb83c105ae0d8c35284650e7e02dc0f24027900e1eec15d402582a6074c22d4023800a008600087fc803f0014137401b800a091200cc019015605f4103828103c2079c212845a803301b414086088027004c2b4801b011215aa009c4430026006400f40138ad6004c00fc50500370a142ab40138f4a157418087810aca000429e80b5086604e4009879703c60d8c1b8831f0ab617a41cf8674803315a42b1856b00021e5c29e83630ab602f401b8377057e019424b4013802604e40ae801900ae00c4012401986020d340458651064a009c099401381e615aa006c06d00d60a6a005c3e90f6900263e98806800b01ec054800b0516007c00280530012017409e886680130014029801f00120e6c072804106da17a424f40098012007c02d805c8013007c029800d0a4214ac29182e1002614a400587f3081600240c982bf0072013c28e400d80260014029801f0a52002c006831302c9003620581a303261842004c193007a0f7c42581a300190016005828b0016091c00f80050012109c0b240098046002c0c98005003e008c29180190a5605941708521073e09d4289800b0036002428e833f07f1002621681c1014e002200dc2bf00720dd400d849301b6010a00cc023000a002c0108821077e064c0d180188043008c0058193003e0014005805d050610b413a81c10242029c097806e801300241a440058016008c0c98004803700ac01440058016091c0118021077e014c00f800b006a0154289805d000a14741aa804b003601dc290401b855a1e043df4005877e068c03983df000a029c09080d70036011c207849504a61fa419181790c1500160de83ed000a182c02f80d7093e011402340738592005407080ad0051017e07084d080ab0e7c01ac01f0046014c005803500420efc0d1805507be017415287c71006017c053887d00df1a94433405f87d60964237405d803e059202ac3bf0031011624a809c807b0f7c1e1803c8043002c123800b003e008c02980550a26102c1cf80b3008a1fcc1a2805d012e0bcc010829f012a037202ec5e308b200e41aa404580da02041ae80450042178a01cc2c901620b4401c4055806a102c0d186b9002a01e4070818480a7007c13a404b8046012c005801f03460054070849e807b068c0664039802a03844268120806b068c1124023802614a400fc00b0332014a00cc2cb0549002e01c80350046006412e801f007200f402a851d006a008c434852102da002c3f984670772107c19e88350892125a02ac039006a008c02e803d803e09d201ac0550047059400fc01f0072008c402862309d1) (q (ReplayFast.packedGroup 5 0x14272400b901600140258007001609ac00c815f002a08842e484750b95005629a80510ab1002600480030aa900260318503000e057c29f8025004e14cc26485550aa2003c00480230096007c010801b0442117c00e841b082a08440ef80cf0402016400a40278a06001c03185330a86050c24384710aaa003c314804a804b001c0318533023a15542a8800f009608840048543001a0d0c00bc0170ba617b42e5400980460eac004402386020022010c12b0011007e0968008803b0dbc0044017801e171c0008503001a057c030801706b618b2005c26b0015003e24d80050ace003c135852d0156154200dc3a70011006600287d08007000c004c0090156003c2924017813605da008c011000d004e009856680230d1411c400f84da09c4020400d8a86140c0288532801700142824009800a1ffa003c0050ac1000e00180f301f6002c0018467087211ac21b87cb000e0a5412b8008800f001c000828c8017000c21b80f3029a11ac0038309001d002601083b8800f002c0018467087203cc2358157086e1f2c420832f008e0a140038463074e0ea442287bb026e020c12b87a304b6026440085f10a8d001e00580030f960a1419780070012036418d81488013001c001832f01e60022003c2851082001c1d5400b8ca60004001815708ce00140068037002e006413d80d101a600741b1800b0021006600b800d000a000c0ab8227065e002c1b183a0802f00340028653000208a41d580d3024e04da006c00508d600341d5800f82b2007a006c00302ae043c1dc87cb01e6001423384390016118c0048257052a15f2005c0010006119c21c80f308d6055c3e583a902b2052c12b87950045001e00281368007119c00183b9001e005c03e80070fc210fc0468018800f005c14a800d00360c5400183b9001e126c40880070246002a00bc7cb00060ee400d8623001a003c235804501060264002829b101203b2007c33508cd003600183b90ca60034012849b02ba003c01380170002034a013c03f0d49005e000800d0006194c01383b6801f00340078363000202ba007c025074e0a04006800302ba20141db8653004e00dc0078016804f0e742f4402580060ee40128811068e1792012c0030772119c19a80250299008e0118806804b000c235804508ce0564024843e8047224c1ce8212801b11ac0068159024e00140a5400d88d60a1401180050019008e1d58467000601141dc8335000e01a418087ac800f126c0034003800a119c23580030f9610ac010c1250035000e235804f02aa000c01087cb08ce0c2c10b83af06720a6c1da86bd02e600040898405038a00b2010c09b0412) (ReplayFast.packedGroup 2 0x300520002001c0050006000413580128003001c00085830502001e0048005050a139414280a30a7d000e000801500060a1400c800f0002002c299804b001a001c0088221002d002e00182850032003c000800a8033000414180158a7e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13299 : (runProg 6 (evenMask 217) (s13299,get4 s13299 0) p13299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h82 h94 h96 h100 h111 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s13299 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u7 Z1139 7),Z2696,(R Z6816 u52 52)⟩,⟨(R u71 Z332 71),(R u126 (R u94 Z1533 94) 126),Z3425,(R Z7200 u52 52)⟩,⟨Z573,Z1905,Z4930,Z7711⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z2185 u110 110) u122 122),(R (R (R Z5584 u29 29) u60 60) u124 124),(R u82 (R u65 Z847 65) 82)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1197 32),Z2853,Z6912⟩,⟨Z386,(R Z1603 u96 96),Z3762,Z7286⟩,⟨Z626,(R (R Z1971 u110 110) u118 118),(R (R Z5155 u60 60) u124 124),(R Z7825 u52 52)⟩,⟨(R u82 Z908 82),(R (R Z2292 u100 100) u124 124),(R (R (R Z5821 u45 45) u60 60) u124 124),(R u82 Z908 82)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1277 121),Z2876,(R Z7014 u52 52)⟩,⟨Z467,(R u36 Z1723 36),Z3881,(R Z7465 u111 111)⟩,⟨Z663,(R u36 Z2042 36),Z5370,Z663⟩,⟨Z966,(R u121 Z2538 121),(R (R (R Z5869 u53 53) u60 60) u124 124),Z966⟩⟩,⟨⟨Z297,(R (R Z1389 u92 92) u123 123),(R u121 Z2962 121),Z7111⟩,⟨Z522,(R u36 Z1773 36),Z4761,(R Z7603 u52 52)⟩,⟨(R u32 Z777 32),(R u121 Z2112 121),(R (R Z5492 u60 60) u124 124),(R u32 Z777 32)⟩,⟨Z1070,(R (R (R Z2634 u49 49) u52 52) u59 59),Z6715,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u71 Z1163 71),(R (R Z2716 u100 100) u124 124),(R Z6837 u52 52)⟩,⟨(R u7 Z337 7),(R u126 (R u94 Z1545 94) 126),Z3470,Z7240⟩,⟨Z579,Z1920,(R (R Z5045 u60 60) u124 124),Z7726⟩,⟨(R u65 Z854 65),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R Z5741 u60 60) u124 124),(R u65 Z854 65)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),Z1224,Z2858,Z6938⟩,⟨(R u65 Z415 65),(R u32 (R u28 Z1623 28) 32),Z3787,Z7332⟩,⟨Z638,(R (R Z1976 u110 110) u118 118),(R (R Z5181 u60 60) u124 124),Z638⟩,⟨(R u82 Z912 82),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R (R Z5837 u45 45) u60 60) u63 63) u124 124),(R u82 Z912 82)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1288,(R (R Z2902 u54 54) u64 64),(R (R Z7032 u44 44) u52 52)⟩,⟨Z480,Z1744,(R (R Z4308 u60 60) u124 124),(R Z7471 u111 111)⟩,⟨(R Z700 u110 110),Z2059,(R (R (R Z5395 u45 45) u60 60) u124 124),(R Z700 u110 110)⟩,⟨(R u28 Z975 28),(R u121 Z2547 121),(R u61 Z6043 61),(R u28 Z975 28)⟩⟩,⟨⟨(R u71 Z318 71),(R Z1393 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128),Z7123⟩,⟨Z540,(R Z1815 u100 100),(R (R (R Z4824 u29 29) u60 60) u124 124),Z7634⟩,⟨Z791,(R u121 Z2121 121),(R (R Z5506 u60 60) u124 124),Z791⟩,⟨Z1076,Z2645,(R Z6744 u44 44),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1171 71),Z2758,(R Z6867 u52 52)⟩,⟨(R u71 Z363 71),Z1591,Z3653,Z7247⟩,⟨Z587,Z1925,(R (R Z5086 u60 60) u124 124),(R (R Z7792 u44 44) u52 52)⟩,⟨(R u82 Z894 82),(R Z2239 u123 123),(R (R Z5777 u60 60) u124 124),(R u82 Z894 82)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1232 u96 96),Z2864,(R Z6944 u52 52)⟩,⟨(R u65 Z424 65),(R u65 Z1695 65),Z3828,Z7433⟩,⟨Z647,(R u71 Z2007 71),(R (R (R Z5192 u60 60) u63 63) u124 124),Z647⟩,⟨(R u82 Z916 82),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5850 u60 60) u124 124),(R u82 Z916 82)⟩⟩,⟨⟨Z267,Z1341,Z2914,Z7061⟩,⟨Z487,Z1757,(R (R (R Z4414 u29 29) u60 60) u124 124),(R Z7479 u44 44)⟩,⟨(R u71 Z733 71),Z2072,(R (R (R Z5413 u53 53) u60 60) u124 124),(R u71 Z733 71)⟩,⟨Z1006,Z2556,(R u61 Z6307 61),Z1006⟩⟩,⟨⟨(R u71 Z324 71),(R u32 (R u28 Z1405 28) 32),Z3335,(R Z7150 u52 52)⟩,⟨Z547,(R u36 Z1822 36),(R (R Z4892 u60 60) u124 124),Z7668⟩,⟨Z802,(R u121 Z2128 121),(R (R (R Z5557 u29 29) u60 60) u124 124),Z802⟩,⟨(R u82 Z1103 82),Z2652,Z6764,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1177,(R (R Z2769 u118 118) u125 125),Z6894⟩,⟨(R u71 Z367 71),Z1598,Z3713,Z7267⟩,⟨(R Z596 u92 92),Z1951,Z5138,(R Z7808 u44 44)⟩,⟨(R u82 Z903 82),Z2272,(R (R Z5800 u60 60) u124 124),(R u82 Z903 82)⟩⟩,⟨⟨Z184,(R u121 Z1270 121),Z2869,Z6985⟩,⟨(R u65 Z431 65),(R u65 Z1703 65),Z3861,(R Z7457 u44 44)⟩,⟨Z652,(R u71 Z2019 71),(R (R Z5310 u60 60) u124 124),Z652⟩,⟨Z952,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z5862 u60 60) u63 63) u124 124),Z952⟩⟩,⟨⟨Z286,Z1378,(R Z2927 u118 118),Z7077⟩,⟨Z492,(R Z1761 u100 100),(R (R (R Z4730 u60 60) u63 63) u124 124),(R (R Z7484 u44 44) u52 52)⟩,⟨(R u71 Z745 71),(R Z2079 u100 100),(R (R Z5462 u60 60) u124 124),(R u71 Z745 71)⟩,⟨Z1023,(R u82 Z2590 82),(R u61 (R Z6639 u44 44) 61),Z1023⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1478 94),Z3382,(R (R Z7168 u44 44) u52 52)⟩,⟨(R u28 Z554 28),Z1899,Z4904,Z7705⟩,⟨(R Z810 u96 96),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z5575 u29 29) u60 60) u124 124),(R Z810 u96 96)⟩,⟨(R u94 Z1110 94),(R Z2661 u123 123),(R Z6791 u52 52),(R u94 Z1110 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1145 7),Z2705,Z6831⟩,⟨(R u71 Z333 71),(R u126 (R u94 Z1535 94) 126),Z3427,(R Z7225 u52 52)⟩,⟨Z574,Z1911,(R (R Z4950 u60 60) u124 124),Z7713⟩,⟨(R u65 Z849 65),(R (R Z2187 u110 110) u122 122),(R (R (R (R Z5586 u29 29) u60 60) u63 63) u124 124),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1200 32),Z2854,Z6924⟩,⟨(R u1 Z389 1),(R u32 (R u28 Z1611 28) 32),Z3763,Z7299⟩,⟨Z629,(R Z1973 u118 118),(R (R Z5163 u60 60) u124 124),(R (R Z7828 u44 44) u52 52)⟩,⟨(R u82 Z909 82),(R (R Z2293 u100 100) u124 124),(R (R (R Z5830 u45 45) u60 60) u124 124),(R u82 Z909 82)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u121 Z1279 121),Z2878,Z7017⟩,⟨Z470,(R u36 Z1724 36),Z3976,(R Z7466 u52 52)⟩,⟨(R (R Z676 u30 30) u46 46),Z2044,(R (R Z5371 u60 60) u124 124),(R (R Z676 u30 30) u46 46)⟩,⟨Z967,(R u121 Z2541 121),(R (R (R (R Z5871 u53 53) u60 60) u63 63) u124 124),Z967⟩⟩,⟨⟨Z298,(R (R Z1390 u92 92) u123 123),(R u121 Z2963 121),Z7117⟩,⟨Z525,Z1805,(R (R Z4766 u60 60) u124 124),Z7605⟩,⟨Z780,(R u121 Z2115 121),(R (R Z5497 u60 60) u124 124),Z780⟩,⟨Z1072,(R (R (R Z2635 u49 49) u52 52) u59 59),Z6716,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u71 Z1165 71),(R (R Z2717 u100 100) u124 124),(R Z6859 u44 44)⟩,⟨(R u7 Z338 7),(R u126 (R u94 Z1546 94) 126),Z3528,Z7241⟩,⟨Z581,Z1921,(R (R Z5049 u60 60) u124 124),(R (R Z7728 u44 44) u52 52)⟩,⟨(R u65 Z856 65),Z2217,(R (R (R Z5748 u53 53) u60 60) u124 124),(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z70 65),Z1227,Z2859,Z6939⟩,⟨(R u65 Z418 65),(R u65 Z1689 65),Z3823,(R Z7375 u52 52)⟩,⟨Z641,(R u7 Z1984 7),(R (R Z5185 u60 60) u124 124),Z641⟩,⟨(R u82 Z913 82),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z5841 u60 60) u124 124),(R u82 Z913 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z1313 u18 18) u25 25) u30 30) u58 58),(R (R (R Z2904 u52 52) u54 54) u64 64),Z7038⟩,⟨Z481,Z1746,(R (R Z4362 u60 60) u124 124),(R Z7472 u52 52)⟩,⟨(R u7 Z707 7),Z2064,(R (R Z5401 u60 60) u124 124),(R u7 Z707 7)⟩,⟨(R u28 Z978 28),(R u121 Z2548 121),(R u61 Z6059 61),(R u28 Z978 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u32 (R u28 Z1395 28) 32),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z7126 u52 52)⟩,⟨Z541,(R Z1816 u100 100),(R (R Z4866 u60 60) u124 124),Z7635⟩,⟨Z795,(R u121 Z2123 121),(R (R (R Z5508 u60 60) u63 63) u124 124),Z795⟩,⟨Z1079,Z2646,(R Z6746 u52 52),Z1079⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1172 71),Z2761,(R Z6874 u44 44)⟩,⟨(R u71 Z364 71),Z1592,Z3707,Z7257⟩,⟨Z590,Z1928,(R (R Z5100 u60 60) u124 124),(R Z7799 u44 44)⟩,⟨(R u82 Z897 82),(R (R Z2240 u111 111) u123 123),(R (R Z5781 u60 60) u124 124),(R u82 Z897 82)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1233 u96 96),Z2865,Z6971⟩,⟨(R u65 Z427 65),(R u65 Z1698 65),Z3829,Z7436⟩,⟨Z649,(R u71 Z2010 71),(R (R Z5206 u60 60) u124 124),Z649⟩,⟨Z917,Z2498,(R (R (R Z5852 u60 60) u63 63) u124 124),Z917⟩⟩,⟨⟨Z268,(R u28 Z1346 28),Z2923,(R Z7064 u44 44)⟩,⟨Z489,Z1758,(R (R (R Z4416 u29 29) u60 60) u124 124),(R Z7480 u111 111)⟩,⟨(R u71 Z736 71),Z2076,(R (R Z5415 u60 60) u124 124),(R u71 Z736 71)⟩,⟨(R u82 Z1008 82),Z2560,(R u61 Z6515 61),(R u82 Z1008 82)⟩⟩,⟨⟨(R u71 Z325 71),(R u32 (R u28 Z1406 28) 32),Z3372,Z7153⟩,⟨Z548,(R u36 Z1825 36),(R (R (R Z4899 u53 53) u60 60) u124 124),(R (R Z7683 u44 44) u52 52)⟩,⟨(R Z805 u96 96),Z2131,(R (R (R Z5562 u29 29) u45 45) u53 53),(R Z805 u96 96)⟩,⟨(R u94 Z1104 94),Z2655,Z6785,(R u94 Z1104 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1184 32),(R (R Z2770 u118 118) u125 125),(R Z6897 u44 44)⟩,⟨(R u71 Z368 71),(R Z1600 u96 96),Z3715,Z7271⟩,⟨(R Z598 u92 92),Z1954,Z5142,(R Z7810 u52 52)⟩,⟨(R u82 Z904 82),Z2275,(R (R Z5805 u60 60) u124 124),(R u82 Z904 82)⟩⟩,⟨⟨Z188,(R u121 Z1271 121),Z2872,Z6987⟩,⟨Z436,(R u65 Z1704 65),Z3866,Z7461⟩,⟨Z653,(R u71 Z2022 71),(R (R (R Z5312 u60 60) u63 63) u124 124),Z653⟩,⟨Z958,(R (R Z2505 u111 111) u128 128),(R (R (R Z5864 u53 53) u60 60) u124 124),Z958⟩⟩,⟨⟨Z289,Z1379,(R (R Z2928 u118 118) u128 128),(R Z7078 u44 44)⟩,⟨Z493,(R Z1762 u100 100),(R (R (R Z4732 u60 60) u63 63) u124 124),(R Z7485 u44 44)⟩,⟨(R u71 Z748 71),Z2080,(R (R Z5471 u60 60) u124 124),(R u71 Z748 71)⟩,⟨Z1053,(R u82 Z2596 82),(R u61 (R Z6683 u52 52) 61),Z1053⟩⟩,⟨⟨(R u71 Z329 71),Z1485,Z3386,Z7194⟩,⟨Z557,Z1900,Z4914,Z7707⟩,⟨(R u82 (R u65 Z840 65) 82),Z2164,(R (R (R Z5579 u29 29) u60 60) u124 124),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2663 u123 123),Z6810,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),(R (R Z2713 u100 100) u124 124),Z6832⟩,⟨Z334,(R u126 (R u94 Z1536 94) 126),Z3441,Z7227⟩,⟨Z576,Z1914,(R (R Z4964 u60 60) u124 124),(R Z7714 u44 44)⟩,⟨(R u65 Z851 65),(R (R Z2188 u110 110) u122 122),(R (R Z5715 u60 60) u124 124),(R u65 Z851 65)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z1212,Z2855,Z6925⟩,⟨(R u1 Z392 1),(R u32 (R u28 Z1612 28) 32),Z3782,Z7300⟩,⟨Z632,(R (R Z1974 u110 110) u118 118),(R (R (R Z5170 u45 45) u60 60) u124 124),(R (R Z7844 u44 44) u52 52)⟩,⟨(R u82 Z910 82),(R (R Z2294 u100 100) u124 124),(R (R (R (R Z5833 u45 45) u53 53) u60 60) u124 124),(R u82 Z910 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u121 Z1280 121),Z2888,Z7021⟩,⟨Z473,(R u36 Z1726 36),(R Z4136 u29 29),Z7469⟩,⟨(R u94 Z684 94),(R u36 Z2047 36),(R (R Z5380 u60 60) u124 124),(R u94 Z684 94)⟩,⟨Z969,(R u121 Z2542 121),(R (R (R Z5872 u60 60) u63 63) u124 124),Z969⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1391 u92 92) u123 123),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7120⟩,⟨Z529,(R Z1813 u100 100),(R (R Z4797 u60 60) u124 124),Z7607⟩,⟨Z785,(R u121 Z2117 121),(R (R Z5501 u60 60) u124 124),Z785⟩,⟨Z1073,Z2640,Z6732,Z1073⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u71 Z1167 71),(R (R Z2718 u100 100) u124 124),(R Z6861 u52 52)⟩,⟨(R u71 Z361 71),(R (R u94 Z1547 94) u96 96),Z3570,Z7243⟩,⟨Z583,Z1923,(R (R (R Z5056 u60 60) u63 63) u124 124),(R Z7729 u44 44)⟩,⟨(R u82 Z891 82),(R (R Z2236 u111 111) u123 123),(R (R Z5750 u60 60) u124 124),(R u82 Z891 82)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R Z1229 u96 96),Z2860,Z6941⟩,⟨(R u65 Z421 65),(R u65 Z1692 65),Z3826,(R (R Z7393 u44 44) u52 52)⟩,⟨Z644,(R u7 Z1987 7),(R (R (R Z5188 u53 53) u60 60) u124 124),Z644⟩,⟨(R u82 Z914 82),(R (R Z2346 u110 110) u125 125),(R (R Z5845 u60 60) u124 124),(R u82 Z914 82)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u94 (R u82 Z1319 82) 94),Z2910,(R Z7051 u52 52)⟩,⟨Z482,Z1755,(R (R Z4364 u60 60) u124 124),Z7473⟩,⟨(R u7 Z710 7),Z2070,(R (R Z5406 u60 60) u124 124),(R u7 Z710 7)⟩,⟨(R u28 Z987 28),(R u121 Z2550 121),(R u61 Z6075 61),(R u28 Z987 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u32 (R u28 Z1399 28) 32),(R (R (R Z3261 u111 111) u125 125) u128 128),Z7127⟩,⟨Z545,Z1817,(R (R (R Z4881 u45 45) u60 60) u124 124),Z7638⟩,⟨Z797,(R u121 Z2125 121),(R (R (R Z5540 u29 29) u60 60) u124 124),Z797⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z2649,(R Z6760 u44 44),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u71 Z1174 71),(R (R Z2766 u118 118) u125 125),(R Z6876 u52 52)⟩,⟨(R u71 Z365 71),Z1595,Z3708,(R Z7263 u52 52)⟩,⟨(R Z593 u92 92),Z1931,(R (R (R Z5113 u29 29) u60 60) u124 124),(R Z7801 u52 52)⟩,⟨(R u82 Z899 82),(R (R Z2241 u111 111) u123 123),(R (R Z5786 u60 60) u124 124),(R u82 Z899 82)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1234 u96 96),Z2866,Z6981⟩,⟨(R u65 Z428 65),(R u65 Z1700 65),Z3831,(R Z7440 u44 44)⟩,⟨Z650,(R u71 Z2013 71),(R (R Z5220 u60 60) u124 124),Z650⟩,⟨Z945,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z5855 u60 60) u124 124),Z945⟩⟩,⟨⟨Z269,(R u28 Z1347 28),(R (R Z2925 u118 118) u128 128),Z7074⟩,⟨Z490,(R Z1759 u100 100),(R (R (R Z4716 u53 53) u60 60) u124 124),(R Z7481 u52 52)⟩,⟨(R u71 Z739 71),(R Z2077 u100 100),(R (R (R Z5417 u60 60) u63 63) u124 124),(R u71 Z739 71)⟩,⟨(R u82 Z1012 82),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R u61 (R Z6519 u44 44) 61),(R u82 Z1012 82)⟩⟩,⟨⟨(R u71 Z326 71),(R u32 (R u28 Z1411 28) 32),Z3373,(R Z7154 u44 44)⟩,⟨(R u28 Z549 28),(R u36 Z1831 36),(R (R Z4901 u60 60) u124 124),(R Z7684 u44 44)⟩,⟨(R Z807 u96 96),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z5564 u29 29) u45 45) u60 60) u124 124),(R Z807 u96 96)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2658,Z6786,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1193 32),(R Z2771 u125 125),Z6909⟩,⟨(R u71 Z369 71),(R Z1601 u96 96),Z3716,Z7278⟩,⟨Z599,Z1957,(R (R Z5146 u60 60) u124 124),(R (R Z7813 u44 44) u52 52)⟩,⟨(R u82 Z905 82),Z2281,(R (R Z5814 u60 60) u124 124),(R u82 Z905 82)⟩⟩,⟨⟨(R Z189 u100 100),(R u121 Z1274 121),Z2873,(R Z6990 u52 52)⟩,⟨Z459,Z1706,Z3868,Z7463⟩,⟨Z654,Z2030,(R (R Z5325 u60 60) u124 124),Z654⟩,⟨Z961,(R (R Z2506 u110 110) u128 128),(R (R Z5866 u60 60) u124 124),Z961⟩⟩,⟨⟨Z294,Z1381,(R (R Z2930 u118 118) u128 128),(R Z7080 u52 52)⟩,⟨Z514,Z1763,Z4733,(R (R Z7486 u52 52) u111 111)⟩,⟨(R u32 Z770 32),(R Z2081 u100 100),(R (R Z5479 u60 60) u124 124),(R u32 Z770 32)⟩,⟨Z1058,(R u82 Z2602 82),(R u61 (R (R Z6695 u44 44) u52 52) 61),Z1058⟩⟩,⟨⟨(R u71 Z330 71),Z1487,Z3415,Z7195⟩,⟨(R u28 Z560 28),Z1902,Z4918,(R Z7708 u44 44)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2177,(R (R (R (R Z5582 u29 29) u53 53) u60 60) u124 124),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u94 Z1116 94),(R Z2665 u123 123),Z6811,(R u94 Z1116 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1158 71),(R Z2714 u124 124),Z6834⟩,⟨(R u7 Z336 7),(R u126 (R u94 Z1544 94) 126),Z3455,Z7237⟩,⟨Z577,Z1919,(R (R Z5019 u60 60) u124 124),(R Z7723 u44 44)⟩,⟨(R u65 Z853 65),Z2207,(R (R Z5736 u60 60) u124 124),(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z68 65),Z1215,Z2856,(R Z6928 u44 44)⟩,⟨(R u1 Z398 1),(R u32 Z1614 32),Z3784,(R Z7303 u44 44)⟩,⟨Z635,(R (R Z1975 u110 110) u118 118),(R (R Z5176 u60 60) u124 124),Z635⟩,⟨(R u82 Z911 82),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z5835 u45 45) u60 60) u124 124),(R u82 Z911 82)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1282,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7029 u52 52)⟩,⟨Z479,Z1743,(R (R Z4306 u60 60) u124 124),(R Z7470 u44 44)⟩,⟨(R u94 Z692 94),Z2058,(R (R Z5388 u60 60) u124 124),(R u94 Z692 94)⟩,⟨Z970,(R u121 Z2544 121),(R u61 Z6031 61),Z970⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1392 u92 92) u123 123),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z7121⟩,⟨Z535,(R Z1814 u100 100),(R (R Z4811 u60 60) u124 124),Z7613⟩,⟨Z788,(R u121 Z2119 121),(R (R (R Z5504 u53 53) u60 60) u124 124),Z788⟩,⟨Z1074,Z2643,Z6733,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1169 71),Z2757,(R Z6865 u44 44)⟩,⟨(R u71 Z362 71),Z1590,Z3620,(R Z7246 u52 52)⟩,⟨Z585,Z1924,(R (R Z5071 u60 60) u124 124),(R Z7774 u52 52)⟩,⟨(R u82 Z892 82),(R (R Z2238 u111 111) u123 123),(R (R (R Z5752 u60 60) u63 63) u124 124),(R u82 Z892 82)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1230 u96 96),Z2862,(R Z6942 u44 44)⟩,⟨(R u65 Z422 65),(R u65 Z1694 65),Z3827,Z7423⟩,⟨Z646,(R u7 Z1996 7),(R (R Z5190 u60 60) u124 124),Z646⟩,⟨(R u82 Z915 82),Z2454,(R (R (R Z5848 u53 53) u60 60) u124 124),(R u82 Z915 82)⟩⟩,⟨⟨Z247,(R u94 (R u82 Z1331 82) 94),Z2911,Z7060⟩,⟨Z484,Z1756,(R (R Z4408 u29 29) u53 53),(R Z7477 u52 52)⟩,⟨(R u7 Z723 7),Z2071,(R (R Z5410 u60 60) u124 124),(R u7 Z723 7)⟩,⟨(R u82 Z999 82),(R u121 Z2551 121),(R u61 Z6083 61),(R u82 Z999 82)⟩⟩,⟨⟨(R u71 Z322 71),(R u32 (R u28 Z1400 28) 32),(R (R (R Z3263 u111 111) u123 123) u125 125),Z7145⟩,⟨Z546,(R u36 Z1819 36),(R (R Z4887 u60 60) u124 124),(R Z7639 u44 44)⟩,⟨Z799,(R u121 Z2126 121),(R (R (R Z5549 u29 29) u60 60) u124 124),Z799⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z2651,(R Z6762 u52 52),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u71 Z1175 71),(R (R Z2767 u118 118) u125 125),(R (R Z6879 u44 44) u52 52)⟩,⟨(R u71 Z366 71),Z1597,Z3712,Z7266⟩,⟨(R Z595 u92 92),Z1937,(R (R Z5114 u29 29) u63 63),Z7802⟩,⟨(R u82 Z902 82),Z2269,(R (R (R Z5788 u60 60) u63 63) u124 124),(R u82 Z902 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1265 121),Z2868,Z6984⟩,⟨(R u65 Z430 65),(R u65 Z1701 65),Z3854,Z7443⟩,⟨Z651,(R u71 Z2016 71),(R (R Z5301 u60 60) u124 124),Z651⟩,⟨Z948,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R Z5860 u60 60) u124 124),Z948⟩⟩,⟨⟨Z270,(R u28 Z1349 28),(R (R Z2926 u118 118) u128 128),Z7075⟩,⟨Z491,(R Z1760 u100 100),(R (R Z4723 u60 60) u124 124),Z7482⟩,⟨(R u71 Z742 71),(R Z2078 u100 100),(R (R (R Z5429 u29 29) u60 60) u124 124),(R u71 Z742 71)⟩,⟨(R Z1021 u92 92),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R u61 (R Z6527 u52 52) 61),(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1476 94),Z3375,Z7157⟩,⟨Z551,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R Z4903 u60 60) u63 63) u124 124),(R Z7701 u44 44)⟩,⟨(R Z808 u96 96),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R Z5570 u29 29) u60 60) u124 124),(R Z808 u96 96)⟩,⟨(R u82 Z1108 82),(R Z2660 u123 123),Z6788,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z1195,Z2825,Z6911⟩,⟨(R u71 Z370 71),(R Z1602 u96 96),Z3759,(R Z7285 u52 52)⟩,⟨(R Z621 u45 45),Z1963,Z5151,(R Z7823 u44 44)⟩,⟨(R u82 Z906 82),(R (R Z2289 u100 100) u124 124),(R (R (R Z5816 u60 60) u63 63) u124 124),(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1276 121),Z2874,Z6991⟩,⟨Z461,Z1712,Z3875,(R Z7464 u44 44)⟩,⟨Z657,(R u36 Z2041 36),(R (R (R Z5338 u29 29) u60 60) u124 124),Z657⟩,⟨Z964,(R u121 Z2535 121),(R (R (R Z5868 u60 60) u63 63) u124 124),Z964⟩⟩,⟨⟨Z296,Z1384,(R u121 Z2961 121),Z7107⟩,⟨Z515,(R Z1764 u100 100),(R (R Z4749 u60 60) u124 124),(R Z7586 u52 52)⟩,⟨(R u32 Z774 32),(R Z2082 u100 100),(R (R (R Z5486 u45 45) u60 60) u124 124),(R u32 Z774 32)⟩,⟨Z1067,(R (R Z2607 u118 118) u122 122),Z6713,Z1067⟩⟩,⟨⟨(R u71 Z331 71),(R Z1499 u125 125),Z3422,Z7197⟩,⟨(R u28 Z563 28),Z1903,(R (R Z4919 u60 60) u124 124),(R Z7710 u52 52)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z2183 u110 110) u122 122),(R (R (R Z5583 u29 29) u53 53) u63 63),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1132 7),Z2693,Z6813,(R u7 Z1132 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13299 ok13299)
