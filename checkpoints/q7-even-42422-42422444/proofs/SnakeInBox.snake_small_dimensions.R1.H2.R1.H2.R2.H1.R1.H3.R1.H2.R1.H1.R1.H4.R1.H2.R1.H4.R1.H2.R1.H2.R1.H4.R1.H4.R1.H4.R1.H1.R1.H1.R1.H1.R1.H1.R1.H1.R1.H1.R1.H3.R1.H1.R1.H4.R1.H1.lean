import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21495 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 693635711039127572) (lf 155653) (lf 155653)) (lf 105564995961004) (lf 1794139) (lf 3342661)) (node (node (lf 11879456909) (lf 12348588064) (lf 11879456909) (lf 11879456909)) (lf 12953575599) (lf 13134568226422340206628) (lf 119857237147676)) (node (node (lf 103364630315148) (lf 7674755353052736733222) (lf 103364630315148) (lf 103364630315148)) (lf 7047028807) (lf 1648378493358686254) (lf 8412634117704157593628)) (node (lf 10994520702001000833058) (lf 16040714439) (lf 3178761) (lf 136353133035596))) (node (node (node (lf 303109) (lf 6494001592850987663380) (lf 303109) (lf 303109)) (lf 12819308723) (lf 6510321749) (lf 3490133)) (node (node (lf 14161240211) (lf 8781397866791225835556) (lf 14161240211) (lf 14161240211)) (lf 175926222913568) (lf 131407277777123) (lf 116561118134336)) (node (node (lf 14966841503) (lf 101166881472560) (lf 14966841503) (lf 14966841503)) (lf 127557846040777) (lf 1728691) (lf 7822338316140471222316)) (node (lf 97318390292621) (lf 941365585509941392) (lf 3326223) (lf 134702523793446))) (node (node (node (lf 95118293082253) (lf 6125057705276382412822) (lf 95118293082253) (lf 95118293082253)) (lf 16644571321) (lf 14967070879) (lf 3391851)) (node (node (lf 10604437650) (lf 891802890871013412) (lf 10604437650) (lf 10604437650)) (lf 13624729795) (lf 66527500755045) (lf 125358553464916)) (node (node (lf 8338730055520019054755) (lf 118759604551748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 42336231399437) (lf 136904835801273) (lf 8265060181606887161914)) (node (lf 8707709976289488437388) (lf 48933972254741) (lf 3178785) (lf 7969660049559096819724))) (node (node (node (lf 1695889) (lf 7674584209669826576410) (lf 1695889) (lf 1695889)) (lf 12953559227) (lf 140752589668568) (lf 3506553)) (node (node (lf 981886983818403986) (lf 7969786164642314584102) (lf 981886983818403986) (lf 981886983818403986)) (lf 113812943986883) (lf 1630363545496207434) (lf 7527046286976412385308)) (node (node (lf 11745419427) (lf 936857579513495620) (lf 11745419427) (lf 11745419427)) (lf 6376005711) (lf 17181819102) (lf 8265060189303468556360)) (node (lf 11745452199) (lf 8120901717) (lf 3473717) (lf 8560027917512914272268)))) (node (node (node (node (lf 548883) (lf 792714901499150356) (lf 548883) (lf 548883)) (lf 1466419) (lf 122610245066955) (lf 3162443)) (node (node (lf 1204243) (lf 108856349327392) (lf 1204243) (lf 1204243)) (lf 12953575583) (lf 1099008067021611234) (lf 1277980)) (node (node (lf 4228128799) (lf 8560226090190170095654) (lf 4228128799) (lf 4228128799)) (lf 5973286981) (lf 974947) (lf 8265096193911231774748)) (node (lf 95669055742114) (lf 101553310987325458780586000) (lf 3326217) (lf 126458065109076))) (node (node (node (lf 4630618117) (lf 8560036929110215540756) (lf 4630618117) (lf 4630618117)) (lf 12819308695) (lf 6241820701) (lf 3440987)) (node (node (lf 5704491029) (lf 828759099465662500) (lf 5704491029) (lf 5704491029)) (lf 106115557171377) (lf 131407277777063) (lf 116561655005256)) (node (node (lf 10625756967207516225552) (lf 972878686393663536) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12175256455500821782594) (lf 2007253) (lf 8043735273822407524396)) (node (lf 103915728511141) (lf 1728595) (lf 3277077) (lf 5682263784414951669772))) (node (node (node (lf 112710479093893) (lf 8560036930209727168534) (lf 112710479093893) (lf 112710479093893)) (lf 1414164371814629402) (lf 53332690018337) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 7969930278730879074340) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 15235375299) (lf 7047258185) (lf 125358956118106)) (node (node (lf 6778363941) (lf 1044943977549987910) (lf 6778363941) (lf 6778363941)) (lf 130306155323595) (lf 1121530463204868280) (lf 8265123232001670463546)) (node (lf 4228259887) (lf 134154915848402) (lf 3211559) (lf 828747003226963980))) (node (node (node (lf 113261375897744) (lf 936833390257668122) (lf 113261375897744) (lf 113261375897744)) (lf 12953559197) (lf 827491) (lf 3375485)) (node (node (lf 18143888236557) (lf 891813892429758502) (lf 18143888236557) (lf 18143888236557)) (lf 113263121064130) (lf 893029) (lf 94568469331996)) (node (node (lf 3288653861) (lf 1044946171204288580) (lf 3288653861) (lf 3288653861)) (lf 7449731147) (lf 15973728446) (lf 126457259802696)) (node (lf 16040452263) (lf 66526963769429) (lf 3391803) (lf 7969741114352389636108)))) (node (node (node (node (lf 1597573) (lf 936830091722489876) (lf 1597573) (lf 1597573)) (lf 1466531) (lf 122060489244874) (lf 3178833)) (node (node (lf 10134659219) (lf 1044953867785797664) (lf 10134659219) (lf 10134659219)) (lf 12819325103) (lf 1099008067021611172) (lf 116559775957036)) (node (node (lf 4228112407) (lf 8560081977201117233194) (lf 4228112407) (lf 4228112407)) (lf 7047159881) (lf 811059) (lf 119857237147676)) (node (lf 1417261) (lf 123709085573325) (lf 3260685) (lf 125359358771296))) (node (node (node (lf 11074117765) (lf 936849887495585812) (lf 11074117765) (lf 11074117765)) (lf 12013854871) (lf 6510338127) (lf 3490145)) (node (node (lf 85771907383428) (lf 7969786163542802956324) (lf 85771907383428) (lf 85771907383428)) (lf 1153027620231151800) (lf 127008828350631) (lf 136352864600136)) (node (node (lf 11476967587) (lf 7969885249331675054128) (lf 11476967587) (lf 11476967587)) (lf 113263389532354) (lf 2039929) (lf 8412724198492798189612)) (node (lf 130304007577741) (lf 14698586323) (lf 3293463) (lf 6272559594774731063308))) (node (node (node (lf 918820095555379332) (lf 8560262110191096102934) (lf 918820095555379332) (lf 918820095555379332)) (lf 105015911276699) (lf 12986944728738600517712) (lf 3391859)) (node (node (lf 102814874558611) (lf 8781695104366632828964) (lf 102814874558611) (lf 102814874558611)) (lf 55530505183301) (lf 136904835915977) (lf 126458870415456)) (node (node (lf 125905692565667) (lf 972891881070067792) (lf 125905692565667) (lf 125905692565667)) (lf 129756332400842) (lf 2105581) (lf 7822338327135587500096)) (node (lf 7449468971) (lf 6376071239) (lf 3244331) (lf 7969687071156861091852))) (node (node (node (lf 3288473613) (lf 747687700647411744) (lf 3288473613) (lf 3288473613)) (lf 35738356244527) (lf 15369789635) (lf 3473789)) (node (node (lf 86322065875085) (lf 999900283486847014) (lf 86322065875085) (lf 86322065875085)) (lf 126457663250626) (lf 7315693613) (lf 102265050841116)) (node (node (lf 7046832167) (lf 1044953867785797700) (lf 7046832167) (lf 7046832167)) (lf 14027448523) (lf 17249018081) (lf 8265123241897275113548)) (node (lf 3288719405) (lf 136903762026697) (lf 3309887) (lf 828759097855049740)))) (node (node (node (node (lf 106663500726404) (lf 6493992585651732906004) (lf 106663500726404) (lf 106663500726404)) (lf 20669939748) (lf 6510321755) (lf 3342673)) (node (node (lf 10403111059) (lf 7674593222366639472676) (lf 10403111059) (lf 10403111059)) (lf 1581121) (lf 57731273252903) (lf 136350985551916)) (node (node (lf 12819095707) (lf 7969885246033140170794) (lf 12819095707) (lf 12819095707)) (lf 128107668971721) (lf 2007251) (lf 126454307012636)) (node (lf 26941055082509) (lf 123709085556881) (lf 3211535) (lf 136354743648356))) (node (node (node (lf 1155085) (lf 7674755343157132083220) (lf 1155085) (lf 1155085)) (lf 101167016493206) (lf 123710025195679) (lf 3424613)) (node (node (lf 954848892909928580) (lf 936849888569327652) (lf 954848892909928580) (lf 954848892909928580)) (lf 4765294659) (lf 1044962122311188646) (lf 1671244)) (node (node (lf 12013854883) (lf 8560262124484747264048) (lf 12013854883) (lf 12013854883)) (lf 44535388921925) (lf 206716307046488) (lf 126455380754476)) (node (lf 8707709976289488486564) (lf 14698569875) (lf 3277083) (lf 666609715228344332))) (node (node (node (lf 647185) (lf 936833390257373210) (lf 647185) (lf 647185)) (lf 855787295844221082) (lf 141302345490649) (lf 3408249)) (node (node (lf 120409073868947) (lf 8560054953404329705510) (lf 120409073868947) (lf 120409073868947)) (lf 97926681079912863791333380) (lf 128108541542600) (lf 1884262)) (node (node (lf 1026915284114751620) (lf 891817184522174526) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 129756332400780) (lf 1941693) (lf 125357211287616)) (node (lf 11879702699) (lf 6375923735) (lf 3178801) (lf 936825693675978764))) (node (node (node (lf 663569) (lf 101166210138144) (lf 663569) (lf 663569)) (lf 1432179870104141854) (lf 1035953273856082082) (lf 94568469331996)) (node (node (lf 86321998758028) (lf 936839987327434790) (lf 86321998758028) (lf 86321998758028)) (lf 4899528773) (lf 15906480301) (lf 8043681221830785957916)) (node (node (lf 860197) (lf 8560262136579375169606) (lf 860197) (lf 860197)) (lf 13893198023) (lf 3187075) (lf 123158993305676)) (node (lf 11215908654132681342992) (lf 136354476007636) (lf 3547567) (lf 936849886958714892))))) (node (node (node (node (node (lf 286725) (lf 7305604288900155785236) (lf 286725) (lf 286725)) (lf 97318457409680) (lf 52232909840411) (lf 3162439)) (node (node (lf 14026940557) (lf 108863999754272) (lf 14026940557) (lf 14026940557)) (lf 12953575583) (lf 128108474425509) (lf 123155772080156)) (node (node (lf 1302559) (lf 8560199068592405823526) (lf 1302559) (lf 1302559)) (lf 48933703852101) (lf 16040911055) (lf 112160655638556)) (node (lf 102816082665643) (lf 16040845519) (lf 3211529) (lf 119860995244116))) (node (node (node (lf 565253) (lf 828753600833699860) (lf 565253) (lf 565253)) (lf 12416606375) (lf 6510321741) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 6494019616045590200356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691421881) (lf 128108608643271) (lf 126456722931776)) (node (node (lf 53330676293661) (lf 891813893100847152) (lf 53330676293661) (lf 53330676293661)) (lf 1663051) (lf 134155586912434) (lf 8043699245025388494892)) (node (lf 130304007577771) (lf 1008921229322190992) (lf 3178773) (lf 134705745166440))) (node (node (node (lf 112710479126669) (lf 6493992586751244533782) (lf 112710479126669) (lf 112710479126669)) (lf 1531963) (lf 1008928926708908190) (lf 3441003)) (node (node (lf 1269787) (lf 936838887815807012) (lf 1269787) (lf 1269787)) (lf 14161600707) (lf 7047274597) (lf 1736788)) (node (node (lf 1351717) (lf 127555697705028) (lf 1351717) (lf 1351717)) (lf 51132727140421) (lf 1153058410180968664) (lf 8412634134196832010298)) (node (lf 1433647) (lf 12544200349672429731908) (lf 3211553) (lf 8191020978444014092300))) (node (node (node (lf 1433759) (lf 828753601236353050) (lf 1433759) (lf 1433759)) (lf 12685107373) (lf 140752589668560) (lf 3539321)) (node (node (lf 981886983952621714) (lf 8560081975002093977638) (lf 981886983952621714) (lf 981886983952621714)) (lf 127007083520195) (lf 1630363545496207402) (lf 7822194192156302082076)) (node (node (lf 15503515811) (lf 972886377069330500) (lf 15503515811) (lf 15503515811)) (lf 7449747535) (lf 17181819070) (lf 112163608428616)) (node (lf 12819226795) (lf 6510288969) (lf 3506485) (lf 6494001588452941152268)))) (node (node (node (node (lf 1161964990027153412) (lf 101165002129428) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 483379) (lf 122610245066907) (lf 3244363)) (node (node (lf 1543675923) (lf 127550328700960) (lf 1543675923) (lf 1543675923)) (lf 12819325103) (lf 9003074085041039229092) (lf 105564659515436)) (node (node (lf 6375612447) (lf 8560262118987189125158) (lf 6375612447) (lf 6375612447)) (lf 7047028805) (lf 974931) (lf 116558702215196)) (node (lf 102266259734699) (lf 12396576851988690042896) (lf 3178765) (lf 136353669906516))) (node (node (node (lf 4630683653) (lf 7674611227969055965204) (lf 4630683653) (lf 4630683653)) (lf 12416508055) (lf 6241755165) (lf 3473755)) (node (node (lf 10182981046450943836164) (lf 7010555471708161441828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 141300197695665) (lf 128108608413863) (lf 123158724870216)) (node (node (lf 2885984291) (lf 1044936280431722544) (lf 2885984291) (lf 2885984291)) (lf 120410416455883) (lf 8121147495) (lf 116559775957036)) (node (lf 97318390243469) (lf 696403) (lf 3162391) (lf 666609712812425228))) (node (node (node (lf 112711552835717) (lf 8560081966206000955414) (lf 112711552835717) (lf 112711552835717)) (lf 1414162721943142426) (lf 53332689952801) (lf 3309935)) (node (node (lf 10404369013426501148690) (lf 8560226089090658467876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1017928978064261315) (lf 8121032777) (lf 1785946)) (node (node (lf 303109) (lf 1071965575314260038) (lf 303109) (lf 303109)) (lf 114912724082829) (lf 9445854496202495295672) (lf 119859250413626)) (node (lf 7449485359) (lf 1098997070630109332) (lf 3227943) (lf 693631312992616460))) (node (node (node (lf 1187857) (lf 1044919782925172762) (lf 1187857) (lf 1187857)) (lf 12684992669) (lf 843875) (lf 3391869)) (node (node (lf 15944730714125) (lf 909828290939273254) (lf 15944730714125) (lf 15944730714125)) (lf 1035941177416278210) (lf 893005) (lf 7527109337371195686940)) (node (node (lf 319525) (lf 972891874627551300) (lf 319525) (lf 319525)) (lf 6375989319) (lf 2105593) (lf 8043735291414593568844)) (node (lf 16040583343) (lf 66526963769417) (lf 3440955) (lf 8560036924712169029644)))) (node (node (node (node (lf 1335443) (lf 972858889278324756) (lf 1335443) (lf 1335443)) (lf 1466515) (lf 122060489244826) (lf 3211601)) (node (node (lf 10403094675) (lf 6494001601647080685604) (lf 10403094675) (lf 10403094675)) (lf 12819325087) (lf 1892455) (lf 119858310889516)) (node (node (lf 6375596055) (lf 972878685991010346) (lf 6375596055) (lf 6375596055)) (lf 119311039013063) (lf 679987) (lf 8412724189696705167388)) (node (lf 26941055131685) (lf 123709085573321) (lf 3293453) (lf 126458870415456))) (node (node (node (lf 11074183301) (lf 1044936278552674324) (lf 11074183301) (lf 11074183301)) (lf 12819161239) (lf 6510338079) (lf 3514795)) (node (node (lf 954848892909928580) (lf 8560081973902582349860) (lf 954848892909928580) (lf 954848892909928580)) (lf 1153027620231151792) (lf 131407143297191) (lf 119860458373196)) (node (node (lf 12013838499) (lf 8560181059691454447664) (lf 12013838499) (lf 12013838499)) (lf 119860593524939) (lf 1693419988264484952) (lf 123156845821996)) (node (lf 103915460010125) (lf 14295916739) (lf 3162395) (lf 6493920523659648335884))) (node (node (node (lf 918828891648401540) (lf 101165404782618) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015911211163) (lf 12986944728738600517664) (lf 3424627)) (node (node (lf 120407060603027) (lf 828755801064947750) (lf 120407060603027) (lf 120407060603027)) (lf 55531042054213) (lf 136904835899593) (lf 1835104)) (node (node (lf 125905692565637) (lf 1044949475108126800) (lf 125905692565637) (lf 125905692565637)) (lf 114362968260748) (lf 2105533) (lf 116561118134336)) (node (lf 4228243495) (lf 6376071191) (lf 3309867) (lf 101164465258508))) (node (node (node (lf 5435957261) (lf 792723697592205344) (lf 5435957261) (lf 5435957261)) (lf 35738356244511) (lf 15369789603) (lf 3506557)) (node (node (lf 103914386186389) (lf 1044936279760633894) (lf 103914386186389) (lf 103914386186389)) (lf 1646665) (lf 7315497005) (lf 7527136358968959959068)) (node (node (lf 860199) (lf 1044957166320730180) (lf 860199) (lf 860199)) (lf 14027448519) (lf 17249018049) (lf 8412697194487219961932)) (node (lf 4362477615) (lf 136904298930377) (lf 3350935) (lf 8560081960708442816524)))) (node (node (node (node (lf 1089541) (lf 828752501322055700) (lf 1089541) (lf 1089541)) (lf 20669939732) (lf 6241869909) (lf 3375445)) (node (node (lf 12013723795) (lf 7969741127546529169444) (lf 12013723795) (lf 12013723795)) (lf 35738356162593) (lf 61029808136231) (lf 126456320278586)) (node (node (lf 14966579355) (lf 7969930282029413957674) (lf 14966579355) (lf 14966579355)) (lf 118761216090310) (lf 2007219) (lf 102266124582956)) (node (lf 11068532859376786292772) (lf 123709085524113) (lf 3244303) (lf 136354877866086))) (node (node (node (lf 9887652997286160605188) (lf 7969930269934786052116) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 104465954029718) (lf 15101321423) (lf 3457381)) (node (node (lf 116558702747780) (lf 972878685588357156) (lf 116558702747780) (lf 116558702747780)) (lf 5033730115) (lf 1071984270166769830) (lf 136353133035596)) (node (node (lf 15235080355) (lf 108863999754308) (lf 15235080355) (lf 15235080355)) (lf 59928820162635) (lf 141303956185305) (lf 136350985551916)) (node (lf 8707655931444491223180) (lf 981901281160872082) (lf 3293467) (lf 7305577262904345001996))) (node (node (node (lf 1216014783430770704) (lf 972862187813208090) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 855787295844155546) (lf 141302345441489) (lf 3424633)) (node (node (lf 837756402579759250) (lf 828759099599880230) (lf 837756402579759250) (lf 837756402579759250)) (lf 97926681115943860034904068) (lf 136355080093896) (lf 2031736)) (node (node (lf 125355399856260) (lf 972881979022803006) (lf 125355399856260) (lf 125355399856260)) (lf 1695823) (lf 140753864851644) (lf 136352327729216)) (node (lf 11879702695) (lf 1777753) (lf 3375413) (lf 972854491231813644))) (node (node (node (lf 3288604689) (lf 936839987327189024) (lf 3288604689) (lf 3288604689)) (lf 1432179320012783646) (lf 1876069) (lf 109961632350236)) (node (node (lf 103364630364308) (lf 972868784883269670) (lf 103364630364308) (lf 103364630364308)) (lf 48933703852103) (lf 130307430383788) (lf 7822338307344378200092)) (node (node (lf 860209) (lf 8560226109981379395658) (lf 860209) (lf 860209)) (lf 14966972619) (lf 3195139) (lf 8486529206778466173004)) (node (lf 106114751783085) (lf 136354006204616) (lf 3178821) (lf 1044936278015803404))))) (node (node (node (node (node (lf 548869) (lf 7674539170375017906196) (lf 548869) (lf 548869)) (lf 105564995960976) (lf 12765570287955625001034) (lf 3227975)) (node (node (lf 14027202705) (lf 114361557975072) (lf 14027202705) (lf 14027202705)) (lf 1581247) (lf 130307497681061) (lf 125354795368476)) (node (node (lf 2214846491) (lf 7969930279830390702118) (lf 2214846491) (lf 2214846491)) (lf 5436416069) (lf 16040911023) (lf 9150503880653881835548)) (node (lf 102815948431523) (lf 1712209) (lf 3227913) (lf 123159530176596))) (node (node (node (lf 1409392645) (lf 7674593213570546450452) (lf 1409392645) (lf 1409392645)) (lf 12416606359) (lf 6510321693) (lf 3359067)) (node (node (lf 1220629) (lf 7674611236765148987428) (lf 1220629) (lf 1220629)) (lf 106115691389105) (lf 128108608643239) (lf 1572928)) (node (node (lf 10625612834976808796176) (lf 909828291610361904) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5302231115) (lf 2040053) (lf 8265060173910305767468)) (node (lf 95119232770189) (lf 1008921229322158224) (lf 3195157) (lf 1103509466550960216))) (node (node (node (lf 112711552868493) (lf 6494001593950499291158) (lf 112711552868493) (lf 112711552868493)) (lf 34638576050203) (lf 1843297) (lf 3457387)) (node (node (lf 50031738724379) (lf 1044925280483311652) (lf 50031738724379) (lf 50031738724379)) (lf 15235342531) (lf 8121032807) (lf 136353669906516)) (node (node (lf 303139) (lf 936857586492899398) (lf 303139) (lf 303139)) (lf 59928820162629) (lf 1153058410180968632) (lf 112162668904506)) (node (lf 3288719403) (lf 12544200349672429731860) (lf 3244321) (lf 8559955859918876213260))) (node (node (node (lf 1695903) (lf 936849887898239002) (lf 1695903) (lf 1695903)) (lf 12685107357) (lf 140752589619408) (lf 3187075)) (node (node (lf 1286173) (lf 855785095410728998) (lf 1286173) (lf 1286173)) (lf 127007486189767) (lf 1630362445313294378) (lf 8043555121041219354652)) (node (node (lf 15503581351) (lf 1044943972181000260) (lf 15503581351) (lf 15503581351)) (lf 5302214727) (lf 17181687998) (lf 8265096218100487585864)) (node (lf 16040452267) (lf 8120967257) (lf 3522869) (lf 828753600296828940)))) (node (node (node (node (lf 1204357) (lf 81368424120340) (lf 1204357) (lf 1204357)) (lf 417811) (lf 122610245001371) (lf 3293515)) (node (node (lf 1812111379) (lf 972886377069330464) (lf 1812111379) (lf 1812111379)) (lf 12819325087) (lf 1099005867797004452) (lf 109962706092076)) (node (node (lf 2080595991) (lf 8560289140584953397286) (lf 2080595991) (lf 2080595991)) (lf 5973352521) (lf 974899) (lf 8265123215508996046876)) (node (lf 102266125508770) (lf 12396644407632502259728) (lf 3195149) (lf 123159932829786))) (node (node (node (lf 4630814725) (lf 7674638249566820237332) (lf 4630814725) (lf 4630814725)) (lf 12819259559) (lf 1826911) (lf 3318163)) (node (node (lf 117108525670547) (lf 7305703376888051138596) (lf 117108525670547) (lf 117108525670547)) (lf 869299194305118384) (lf 131407143526599) (lf 125357748158536)) (node (node (lf 2886000675) (lf 891809487940780080) (lf 2886000675) (lf 2886000675)) (lf 120410282221763) (lf 991351) (lf 8265123224305089069100)) (node (lf 130304007577765) (lf 6107603027) (lf 3227927) (lf 6051198665889813790732))) (node (node (node (lf 112711552966797) (lf 936849887629803542) (lf 112711552966797) (lf 112711552966797)) (lf 105016045559979) (lf 53332555735073) (lf 3482023)) (node (node (lf 102815008792731) (lf 8560262117887677497380) (lf 102815008792731) (lf 102815008792731)) (lf 55530505150531) (lf 136904835916005) (lf 136354072559706)) (node (node (lf 827429) (lf 936859785516154954) (lf 827429) (lf 827429)) (lf 130305886871693) (lf 893021) (lf 123157785346106)) (node (lf 3154468903) (lf 134154714497172) (lf 3309863) (lf 7305604284502109274124))) (node (node (node (lf 139277) (lf 8560226083593100328986) (lf 139277) (lf 139277)) (lf 864795044787617948) (lf 6913024035) (lf 3416479)) (node (node (lf 18143888187405) (lf 936849888703545382) (lf 18143888187405) (lf 18143888187405)) (lf 126457260597442) (lf 892973) (lf 8043618171436002656284)) (node (node (lf 7046750245) (lf 999913472794427460) (lf 7046750245) (lf 7046750245)) (lf 7449731143) (lf 2105569) (lf 8265096220299510841420)) (node (lf 8781505959783715651750) (lf 123709622493385) (lf 3162431) (lf 7969759128750899150860)))) (node (node (node (node (lf 1597587) (lf 1044916484389994516) (lf 1597587) (lf 1597587)) (lf 12550824099) (lf 122060489179290) (lf 3244369)) (node (node (lf 12013707411) (lf 828753601907441700) (lf 12013707411) (lf 12013707411)) (lf 1564847) (lf 61029942616135) (lf 123156845821996)) (node (node (lf 6375858207) (lf 1044936280029069354) (lf 6375858207) (lf 6375858207)) (lf 128107132035271) (lf 1666396739890462770) (lf 123155772080156)) (node (lf 26941055131661) (lf 123709085556937) (lf 3326221) (lf 136354475212896))) (node (node (node (lf 90169886736517) (lf 936830091722784788) (lf 90169886736517) (lf 90169886736517)) (lf 104465954128038) (lf 6376087583) (lf 3375461)) (node (node (lf 116558702747794) (lf 101166076166180) (lf 116558702747794) (lf 116558702747794)) (lf 1153027620231119024) (lf 1071984270166999238) (lf 123158993305676)) (node (node (lf 15235063971) (lf 8191291214212866113584) (lf 15235063971) (lf 15235063971)) (lf 119860593516738) (lf 206716307161192) (lf 125355869110316)) (node (lf 130303739076749) (lf 14295916691) (lf 3195163) (lf 828743704692031500))) (node (node (node (lf 918828892453732493) (lf 84666959003674) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816351084699) (lf 12986944727638820388896) (lf 3252619)) (node (node (lf 120409073885339) (lf 7674611237864660615206) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 1117020816129425608) (lf 136354475212896)) (node (node (lf 94569074278532) (lf 1044953873154637912) (lf 94569074278532) (lf 94569074278532)) (lf 1062963875027697804) (lf 2007277) (lf 119859653066816)) (node (lf 7449468967) (lf 5973270551) (lf 3391789) (lf 76970377609228))) (node (node (node (lf 270353) (lf 1044925280483049504) (lf 270353) (lf 270353)) (lf 11732417495893935505438) (lf 15504007363) (lf 3539325)) (node (node (lf 103914386186381) (lf 1071957877524906022) (lf 103914386186381) (lf 103914386186381)) (lf 44535120453701) (lf 15906676941) (lf 7822284264148849655836)) (node (node (lf 401445) (lf 7969930297422576746566) (lf 401445) (lf 401445)) (lf 14966989007) (lf 17248821441) (lf 119860458373196)) (node (lf 4362477613) (lf 1117015867454554312) (lf 3440961) (lf 101164465553420)))) (node (node (node (node (lf 106501) (lf 7674584206371291693076) (lf 106501) (lf 106501)) (lf 169328146415636) (lf 6241869901) (lf 3391829)) (node (node (lf 14161207443) (lf 8191102056431446442020) (lf 14161207443) (lf 14161207443)) (lf 175926223028272) (lf 108203214782563847118798886) (lf 1523770)) (node (node (lf 12819095703) (lf 8560262121186212380714) (lf 12819095703) (lf 12819095703)) (lf 127557309112518) (lf 1859795) (lf 7527136367765052981292)) (node (lf 11068532859376786243596) (lf 1008921229322191048) (lf 3260687) (lf 1103463281961631756))) (node (node (node (lf 9887797112474236461060) (lf 8560226080294565445652) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 104465551376534) (lf 15101321375) (lf 3457383)) (node (node (lf 152834129715218) (lf 1044936279626416164) (lf 152834129715218) (lf 152834129715218)) (lf 5033746499) (lf 1071983720075411622) (lf 119860995244116)) (node (node (lf 12013887651) (lf 111063023042628) (lf 12013887651) (lf 12013887651)) (lf 44535388921869) (lf 141303956185273) (lf 109963645616186)) (node (lf 8707709976289488486540) (lf 1744981) (lf 3326235) (lf 7453151215494289850380))) (node (node (node (lf 1302673) (lf 6125057707475405668378) (lf 1302673) (lf 1302673)) (lf 846779546229620890) (lf 1153045214564909264) (lf 3449251)) (node (node (lf 981871590655615122) (lf 7305703377987562766374) (lf 981871590655615122) (lf 981871590655615122)) (lf 6912811079) (lf 136355080077512) (lf 6862963500321660567580)) (node (node (lf 125355869642884) (lf 7969885257028256448574) (lf 125355869642884) (lf 125355869642884)) (lf 5436465227) (lf 17248936159) (lf 7822338331533634011208)) (node (lf 12819243183) (lf 6510288981) (lf 3391797) (lf 6125057699778824273932))) (node (node (node (lf 5436088337) (lf 1044926379994693664) (lf 5436088337) (lf 5436088337)) (lf 12953575611) (lf 57731139018789) (lf 112160655638556)) (node (node (lf 103364630364300) (lf 7969885243834116915238) (lf 103364630364300) (lf 103364630364300)) (lf 5436416071) (lf 1957999) (lf 8043699236229295472668)) (node (node (lf 1400875) (lf 8560262142076933308496) (lf 1400875) (lf 1400875)) (lf 16040714443) (lf 3227907) (lf 125358016593996)) (node (lf 106114751766673) (lf 136354476007624) (lf 3195205) (lf 8560262104693537964044))))) (node (node (node (node (node (lf 286739) (lf 7969687075554907602964) (lf 286739) (lf 286739)) (lf 105564995944592) (lf 12765570287955625000986) (lf 3342663)) (node (node (lf 114361021636748) (lf 127555697704992) (lf 114361021636748) (lf 114361021636748)) (lf 12953575599) (lf 130307766132901) (lf 126454307012636)) (node (node (lf 2214846487) (lf 8191291208715307974694) (lf 2214846487) (lf 2214846487)) (lf 57730333745221) (lf 131407076245678) (lf 8043735265026314502172)) (node (lf 837765199746654370) (lf 53331750395977) (lf 3260681) (lf 125358553464916))) (node (node (node (lf 2483134469) (lf 7969741118750436147220) (lf 2483134469) (lf 2483134469)) (lf 12819308711) (lf 6241820749) (lf 3391835)) (node (node (lf 1946329107) (lf 8560054952304818077732) (lf 1946329107) (lf 1946329107)) (lf 141300197744825) (lf 131407277777095) (lf 112163608428616)) (node (node (lf 10625756950164884652048) (lf 936849889374634032) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 6107537483) (lf 2007269) (lf 112161729380396)) (node (lf 130303739125925) (lf 1008921229187940496) (lf 3227925) (lf 5534689831825006821388))) (node (node (node (lf 95118293049477) (lf 828753600967917590) (lf 95118293049477) (lf 95118293049477)) (lf 1414164371814629418) (lf 53332690018385) (lf 3244399)) (node (node (lf 10404224882845128286226) (lf 7969885242734605287460) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14161633475) (lf 8121032805) (lf 123159932829786)) (node (node (lf 368677) (lf 972886383511928902) (lf 368677) (lf 368677)) (lf 44535388872717) (lf 1153058410180837560) (lf 116560715481146)) (node (lf 3288719399) (lf 119311307530389) (lf 3277089) (lf 8781316788803793485836))) (node (node (node (lf 1695919) (lf 1044936278955327514) (lf 1695919) (lf 1695919)) (lf 12953559213) (lf 1859683) (lf 3219847)) (node (node (lf 18143888236565) (lf 101166210383910) (lf 18143888236565) (lf 18143888236565)) (lf 127007486173379) (lf 1941613) (lf 8486276978811053899804)) (node (node (lf 126455515504802) (lf 936859778536783940) (lf 126455515504802) (lf 126455515504802)) (lf 6375989323) (lf 140753462083774) (lf 116561655005256)) (node (lf 12819226791) (lf 8120901705) (lf 3359035) (lf 7674593209172499939340)))) (node (node (node (node (lf 1335429) (lf 891794094777696276) (lf 1335429) (lf 1335429)) (lf 1532083) (lf 120410684874907) (lf 3342667)) (node (node (lf 1812127763) (lf 1044943972181000224) (lf 1812127763) (lf 1812127763)) (lf 1564859) (lf 1099008066820260004) (lf 112161729380396)) (node (node (lf 4228112411) (lf 8781695105466144456742) (lf 4228112411) (lf 4228112411)) (lf 7047094345) (lf 811091) (lf 8412697168098940895260)) (node (lf 102266259726498) (lf 114912858317001) (lf 3244301) (lf 125358956118106))) (node (node (node (lf 10000375941) (lf 8560081965106489327636) (lf 10000375941) (lf 10000375941)) (lf 12819259543) (lf 6510338139) (lf 3440993)) (node (node (lf 117108525670533) (lf 7674638258362913259556) (lf 117108525670533) (lf 117108525670533)) (lf 9445602264933595545776) (lf 131407143526567) (lf 1638472)) (node (node (lf 11208532131) (lf 972874282441408560) (lf 11208532131) (lf 11208532131)) (lf 981897982156300482) (lf 974951) (lf 119858310889516)) (node (lf 103915728511117) (lf 745555) (lf 3277079) (lf 6124985642184786214924))) (node (node (node (lf 774704907479523460) (lf 1044936278686892054) (lf 774704907479523460) (lf 774704907479523460)) (lf 105015911276715) (lf 53332287299617) (lf 3359091)) (node (node (lf 120407194837147) (lf 8560289139485441769508) (lf 120407194837147) (lf 120407194837147)) (lf 46734412161093) (lf 128108608659657) (lf 125359358771296)) (node (node (lf 6778363941) (lf 1044946176573243466) (lf 6778363941) (lf 6778363941)) (lf 130306155323533) (lf 25502253148) (lf 125356808634426)) (node (lf 4228243499) (lf 134154915848340) (lf 3162411) (lf 7674539165976971395084))) (node (node (node (lf 2214731789) (lf 8560262112390119358490) (lf 2214731789) (lf 2214731789)) (lf 1564735) (lf 15504023779) (lf 3441021)) (node (node (lf 10478164982626875818004) (lf 972878685722574886) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 126457663258823) (lf 7315693645) (lf 8264979100320919928860)) (node (node (lf 401447) (lf 1044949469739221060) (lf 401447) (lf 401447)) (lf 7449862223) (lf 2105537) (lf 116561923440716)) (node (lf 1450033) (lf 136904298930389) (lf 3277119) (lf 8560054939110678544396)))) (node (node (node (node (lf 1597603) (lf 6125057704176870785044) (lf 1597603) (lf 1597603)) (lf 12550824083) (lf 120410617757850) (lf 3260753)) (node (node (lf 14161191059) (lf 7305658340891777351716) (lf 14161191059) (lf 14161191059)) (lf 1564831) (lf 61029942616103) (lf 1409068)) (node (node (lf 10671579287) (lf 972870983906525226) (lf 10671579287) (lf 10671579287)) (lf 128107668906183) (lf 2007267) (lf 125354795368476)) (node (lf 24741897609229) (lf 114912724066449) (lf 3162383) (lf 126459138850916))) (node (node (node (lf 145140366835716) (lf 1044916484390289428) (lf 145140366835716) (lf 145140366835716)) (lf 104465954128022) (lf 15101321435) (lf 3391845)) (node (node (lf 116558232961156) (lf 891813892295540772) (lf 116558232961156) (lf 116558232961156)) (lf 1597507) (lf 1071984270166999206) (lf 125358016593996)) (node (node (lf 11476983971) (lf 8560226095687728234544) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 206716307161176) (lf 9150611975841031946284)) (node (lf 6936768500368374268044) (lf 14698569923) (lf 3244315) (lf 7010429357724455305228))) (node (node (node (lf 385041) (lf 891797393312579610) (lf 385041) (lf 385041)) (lf 855787295844221098) (lf 123710025179345) (lf 3375481)) (node (node (lf 102815008776339) (lf 7969759143044550311974) (lf 102815008776339) (lf 102815008776339)) (lf 97926090784102505085681668) (lf 136355080093924) (lf 1867876)) (node (node (lf 125355869642914) (lf 1071984267011932264) (lf 125355869642914) (lf 125355869642914)) (lf 129756131049612) (lf 2007229) (lf 123158187999296)) (node (lf 7449600047) (lf 5570617367) (lf 3457325) (lf 891789696731185164))) (node (node (node (lf 401425) (lf 792724797103849504) (lf 401425) (lf 401425)) (lf 11732417495893935505438) (lf 15504007331) (lf 3383707)) (node (node (lf 103914386137229) (lf 891803990382641190) (lf 103914386137229) (lf 103914386137229)) (lf 48933166964805) (lf 15906676909) (lf 7527172387765978988572)) (node (node (lf 7046832165) (lf 8560226107782356140102) (lf 7046832165) (lf 7046832165)) (lf 16040730831) (lf 3162371) (lf 8412724216084984234060)) (node (lf 4362477585) (lf 123159866671304) (lf 3522881) (lf 909828289194442764)))) (node (node (node (node (lf 172037) (lf 7969732111551181389844) (lf 172037) (lf 172037)) (lf 20669825044) (lf 6241869853) (lf 3473749)) (node (node (lf 12013756563) (lf 8560036937906308562980) (lf 12013756563) (lf 12013756563)) (lf 175926223028256) (lf 108203214755541699262988326) (lf 109964048269376)) (node (node (lf 14966579351) (lf 8781695107665167712298) (lf 14966579351) (lf 14966579351)) (lf 127557845983430) (lf 1859763) (lf 109962706092076)) (node (lf 97318390292645) (lf 8265082710607389065360) (lf 3293455) (lf 1103509463061299236))) (node (node (node (lf 9887797121270329483268) (lf 8560262109091584475156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16711688377) (lf 14967070927) (lf 3359083)) (node (node (lf 10671546515) (lf 7674701308757696561188) (lf 10671546515) (lf 10671546515)) (lf 5570617411) (lf 1908841) (lf 123159530176596)) (node (node (lf 15235113123) (lf 114361557975108) (lf 15235113123) (lf 15235113123)) (lf 51132458688581) (lf 141303956054201) (lf 8043699252721969889338)) (node (lf 8707709974640019669132) (lf 51133264076869) (lf 3391773) (lf 7674512144379207122956))) (node (node (node (lf 1433745) (lf 6493992588950267789338) (lf 1433745) (lf 1433745)) (lf 855786745484361882) (lf 123709958062288) (lf 3473785)) (node (node (lf 981886983952629915) (lf 7674638259462424887334) (lf 981886983952629915) (lf 981886983952629915)) (lf 12027736546106405347394) (lf 7449698347) (lf 7379472334386467536924)) (node (node (lf 1324114368627269666) (lf 8560262132181328658494) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5436465223) (lf 16040845503) (lf 8043699260418551283784)) (node (lf 16040468655) (lf 5973385289) (lf 3424565) (lf 6493992581253686394892))) (node (node (node (lf 5436219409) (lf 1044931877552914464) (lf 5436219409) (lf 5436219409)) (lf 12953575611) (lf 13134568226422340206660) (lf 116558702215196)) (node (node (lf 846763051944411276) (lf 8560181054193896308774) (lf 846763051944411276) (lf 846763051944411276)) (lf 5973286983) (lf 7449927759) (lf 8265060165114212745244)) (node (node (lf 3959791659) (lf 8560289163674697580624) (lf 3959791659) (lf 3959791659)) (lf 14966972615) (lf 3318163) (lf 126457528238156)) (node (lf 864788446912544912) (lf 1117015867454554312) (lf 3227973) (lf 828747003763834900))))))
set_option maxRecDepth 524288 in
private def p21495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7e01b8a9d944a00f254dc5f307192a6620c857c83ff077c0ff4a9783be080a54ac2a503ba0812549c1dd024229a24d3c121134d2a46227838894f7047453d4a8f824e00f4546c58d0b852a2e117852295130dfc17849a783d6269a543c37f05dd2a162d3858e950729341c44a81823a1992123c37f05d104ee505813b048d29ce1a3803c94bb0dcc1744a51894e0bc2523c373073d06d60da81b30ab50a9e153855a93e318244f84a3b878202aa4dbc44f0da519de24982f08ceb0ae416f41bb86e60bc20dbc1bb0ab206da339c611071119c631284048cdb0d8c1c5466b8ad62682333c66f08a318c422846658122030232ec07914b919561b08a3a8c9b00cc4db464b820e29ca324c35f14a1191601981548c73197431c46338cda19aa2eac66d0ba916fe33685be8017195400545a78caa169a304c665148d15de33285768bf3199430445f78bf217da2f2c5f90bc918c631986308c4318cc310463f8c9a191231ec64d0c7918ee326863a8a2b19dc28a46198cee18fa2f9c5f30c3118062f986008c5b18b432545c78c92171a2bdc6670af517f633385fc8a9f19d42a7466f8ce6153a335c66b0a9d193e338854e8afb19bc2a745158c9e1452005c57d001515ee2bd800a8aef15dc0054a7f848a043c0e7827493ef023c4fb4a77820a29da4e1c5251385152e292854a937700cc4dd448b8a4e122a2a1c5250a85122629384888923149c248448d8a4e1232247c527091d0f3e29483ce879714a41e543cd8a520f322a2c5250a891526292854893570b044d54a7d8ada156a53dc1eb141129e627a855a94ef023407380c68baf178432685d6931b15d4133898c94eb13e41a84a23821e288a2f8c02f01610ad631685f0855b0ad42a982ac8c1f17cc30745b38cca16ca013c0710332009c01d4a73811602f2538c1bf0bdf0204102459d823629a202dc05b0b3a19242f7827894df167402d4a6d810a29ae1b9806894d302141ba806893fb27f401f4a6783be08122d4c6490b51165e04181008af3016c2bc859694cb180c2c04a63937212f2530c1d900d1297e0ed806894bb0c141c44a5b80c2019c1014a59803a00fa2cfc05b0b3e295e316864b0a012956030820494a70d7415e8a5185fa0b7a2d0c5a100b5293e02e8063040529362c286149497016c2ce86490bde09d2524c05b0b3a19242f7827a948f165c02d4a45848a09ea521c11f0479194633686510a29290618983a4947f00cc0584a3d80460c2c01b4a3b88960e3251cc6490bdd27be02d89ef025128de047810d048a031c51185ad0b6d27ce005805b13e615ea2e9c62d0ba528d6060811d046928ce0488a2e9463019c1d2499d88960d844ce4a2f823e03022ffc6550bfd28b615982408c0f17cc30349fd93fa016a515c031034a04c40aa45998b32016a4cec05b071a26742cb4a298bea0a82503c033140d289e2988240944b16142c74a23811e02f2510c2450301287e20c83af085e101a50bc063142d28760498100943707d415045e98cda17a250cc075020e049405e85ad0b89285e02e82048b27174c316859293ff02040d589fe8beb196c2fa4a158a6a284e2a786590cda19aa313c66d0c4d284618a83a08cb7197432d4a0f8b3e016a30ec66d0c392836105821a9417082c10c45a58b4a199c2c14a0986ee01a2503c12f02a928061058a008b9f19942e74a05825a126c0af45cb8caa172a501c5c50b0b19542c24a01843204ec12445e78cee179a2c6c6670b1927fe018804e93fb165c332858a8b37166c02d46058caa18124fdc37100d127e64fc805a8b5b19542d649f98b3a16bc05e4005800a0b7a2d5c6650b55279602d89e50b0116e632485b893ef043405e45b58cce16d24fac131031d180e332860293e7199c2cc49f18b82049a4f7c9e50b8127b602e81fe93d716ac33285808b9b170c33385a48aff15fc2e646418cda19024f4c5cd00b615fc2cf415d83c6062a0abc157001e05724f3c09901c52796332859693c7079c4f0c12f02cd275e008801702a90f2629483c88277275c2f34139827204ec29149c984d227224efc52507e213442a149dd8a52156a4edc6590bbb19b42ee45798af218441c545478a4a15cc11f854693b304cc00c49d78cee176a2efc21b026b153c09a85de93ab186c312c6770c49274e2ac82b28ca71454314865d0ca5274612c825b042a06224e7c65d0bbd2736009801508f1272e09f81e50311272602180fc938f078c0c349c583c20622317c4f506a10e9e29984510cb61974317439d873a01841d349c38ad615124e0c3df07560f0a4dfc25904ba04c40f18188937b09fc12c49bb812a02c24cdc2c1133526e61bc82c1066913063c084c10efd152e2b8854a936f02c4009815a936b098c12e45d980ba01842214277823e110a0fcc1c903f209dc2ec85ed8cca17b24d9c56f04ce156a2d7c6490b5d26c617589af8946148a4d6c54f0c7204d632e866e826704cc09a852293570de417449a986f60cd24d3c38300d1269604b83ba9347024405949a18a4a151a4cfc37507492676332861093370de4197499989f214644cbc26b0ab52656134855a8cd310142a786250cee19a24c9c1e50315264629a8481131f196431bc66d0c6d263627c855a93170e4c1cd80689313028406e498787ca0f843c2498587660ed400c4983883210bc4c0c3af0809) (ReplayFast.packedGroup 6 0x2a42968af097c3054c2474bdf83b20812077c12301dd2f7609b81e1031d2f6e1e2851304352eee5098538973b0f9456f400183920002546c06f15192dbe03d8b9c951f01bc54740c796de031a5c9c075024d29160e78a44956f0e0455b4b0f870a2eea4b1cb9312c529ce0418b0e80e701cc5394ad1804a2b42550c073154128860e78a208cab01f432a4a0583a228125d7c35d175d2f6608d8ba68b6f00942db45bb813216ea57fc42115fd2f5e13089bc979b15bc5e640038236000a561c11b15852f562b5856297a70e0c0f2806897a3029410f4bcf841e08d25e6c2850ac52f2e009800d02b52f2628f84b8978f148411c4bc586fa2f0e0f2850682bf04b40af4bc18ada15925dfc03301711f6e20d87da922b253c4ab84df1229216e27584e90ef91f6e21484270df91f463e887db10b52ef636b86b905aa1b0a5ddc2fd12c92ee623784b4976f09740cf89be800702840014bb58762104a5d9c11b01752ec623b8018975f0aec19c8328938b129c17548ad826e271244bc89702de22b2118c2310272148c1648018975b04e4277c1db02cd11fe277847e973b03b45ce43c388360eb41e14a8f804a2a3a5d5caa304812ea622b8ab8974f103406e4ba597420e925d1c155091d2e8622d855a8fa303b407387d0973f2e0c1e54b9d833200ea4b2c965060a0c2c4bb496592c20c3c4b248ad82d622b22dbc0ed0b6d15ee096857a8b6f01bc01e45a78b4e16da547c0ed151d1f5e012806f0fad2e6e2448b998a3a0f325cbc46f09112a8e1558aa2972b099406e49798bca087a49dc2ff061224ea4b1c97912c60c444b2497986120c2c4bc4b9385f20c0417f897097230bfc17c82fd12d52e3e184830d12c125d64ba830512c52e360d4864485530aa45564b3588362cd25a0cb4114192e2e23484e909012e26237848a970f137426d846f091d2a162ee821e90af0be449f47d781da2a123e6c7cd10ae03ac3eb47cd81da039c3e64b8589f201341ac4b838a4208f25c0c2bd06512dfe2ee821896872d0c29c4a85807a2a140554b7184ca2dc25bec023006e0b642fe858296f70bf4182893a96f313dc4d94b49847e2d225bbc4f70ab521061ea884094cb0ae45324897912e05d446e4b3d967a08625bac56b0a852dce2fe82d6960309ac5804b7181aa03ea5b7c17302f621da417c82f02e620825b6c17311312dae0b7816b11512da627b849084eb042413a4b67831e062443fc20f0ba7098c12c45bb822e03022c9c32905ae17fc30542eb87020baa2c8c4ab13c1031e43f816f10f9001e0e580710b35000e20580e2800309140ca8003018e00040038592800716ec2dc85d30b222884001803a96cb09942ad4593838a164a5b1c2c90a452d86206899a82bf07340af45f58bea14e25afc0f301752d7613580fd0202024c0714b5b86fa0b24198462b8c7e18aa5accad506a92d5e060823c960709845814b558d0a02a4360477b88d211ac3bd4b5384c2156a0ddc31f03760c825a8c4d90a852d3e1f883c88c4711a423f450b8a1614343114b33850a2cca5a2c46f16892d3613584f9009a06f25a5c8e705f223a25a4c5730a892d1e48a87fb032a24aa5a2c4cf0911159e22185668fff202c3ff80e90f692d0e32c85dd14192d062f286630a6d2cfe1f683c8967b18ec2f04b3b826a282a59cc6590bba282a59bc46909012cd61d683c48c470f1410d85e50c452cce2b7856496631284291464f8c9e18ec23f4a598416177a512c01d006e289452c47cf81da039c3e7466f8cde0f0a3edc0eb0fb52cbe0f0813702cd2cb651e89eb93d602f2595c1db13c104fe09e813f0a452ca60e28a0e964f02141d14b2586ce1822591c17b11e52c8608c825301b52c7e1c082ee963b07640cf8b1b8262061a4c7c98f0a692c6620183288b2706542c94b17806602da2c9c03b0b26060258ac10d011e031a51dc02b14752c4e0f180688b4b0c241e085a5006d2c46045808f0f5116962d280aa961f0d3c1d14b0d813e038a585c56d0ac12c2623a85228c870de43214b0784a6271a582c1b1040f02040294201840e017c1004b0384fa083c12b4b01809a040257fc3ab07ba0f1257ec5730ab502ee04980da816b02ec00680b495f70ec41e44af981060e8a321c2c105d518e631c864295ef020c029466f8c4219ba57ac3b10799273e28e84888bd717ac4e78a0c95e710b42094af187c20f1431086610a6d184e16c85fd0c252bbe32c853695db149c53c4aeb815e0f32574c47308e20062573c3b108212b96131855a8beb17d414f4ae387c22b7a125c20b04952b86098818895bf284c29b4629943e18a432d853695bb11a42724adb86d2182256cc00d02a927264e4806895af15641a84ad586b20cca569c03302b5192e012806f15a2192c2d5858a95a303b401d427583920a6c13a4a4b83920a6c5254acf80e20d0401489fc94cb008c17c82df14ca00da566cacd12620c244964acd85f20bfc4974acb83be2b261bb8506958f045c04c80da958b13e41ab4ac388162622546c03b151a049a560c11101792afe06d80df0142104255ec20300ce0e8255dc08504052ae62008442956f005404a809705e22ad6256852295670b141618522956307741528aac955f0dcc1754aad810a0812555c0e902492aa61b08608954f04740344aa5802602c2551c2a90ab52a8600e8305068e)) (q (ReplayFast.packedGroup 6 0x100c4314ced803e02340738075019233b401b4d1b8446320268cc08d020a032254fc30906822a7a5c9c44902162e4a68bc09917b1169600f85a49a2b0ae417b83c105ad344e041837106960144008832e98c709bc6314b418a5a2d02688c4f71689092610582489a1f01d40928a03006d343617c896e9a17147c11c4d0984161452289c5dd0416144c28a4d07896633125b7c02516dd29160878a44989715bc6254d05809a2b12270c4e909c1138e27484e29a0713e45f0462389d2188a568c06f15a133ee2b58cfa949704245254d01860a008c01b4cff83fa07ec0344cfd883a15f2678c56d19e133ee2b081eb0ac933e61f6846099ef14142b149c1884e270267ac43d08c533ce2b181e51852096c04f80dc85130a24143806899e310dc2314c4b84c2312a229c123084a114a038c47109110006038800099df106c3194ced8b6a160a3b0c26902011d763ae8421084e1d825cec423173933ae1d883b501c533a608080fd01262c5a0cdc17f0335339e08d80f88297052c5054ce587660f323a4cce50e9210743a04ce58832108c39f4bef97de061a671c1d9031533860528be499bf07640c349ed80c627b2039c02900e5337628f848899b704640714ad980262b6266cc1e3031d335e163832e99ab0f3429083b5130a04bc51aca350471334e1d88c5299a3079c0b34ccf865a0d42069c3b901a6333c6338416999f104c0698018819f033c2094cbb9992148a5b5ccbb16d62252622c3e5188933360a38a0a999708e4494c09d0a4522ee49488bb0326244a664c211199132ee0ba8cba9993084c00c4cc786ea0e7a662c1e902cd330e48e895f048a21ba660c92b02de23ca65fc04d06a932f6290823498e70f746394cbb96d6236a65cc11f047532de04a80970a4532d61098234996705ec0b988da9963046c07e4caf8a8224fa656c04101f91a86034869f80822d721efc6a107be1a7a35ec3e10d7932ae1db8330994b077c2b146c5994a1b12346c3e70d1932a61f086c2994f0d242ad4ca395f6328a652c3df0d61328e1ca83c9076611942a883511352117a272c17d09c932860608c9e89cb0c8c2724c9f848208ea270c46909c132763c1841d0edd326e2b883f3188f13442a1429384ca0a4c066825898530a44623825697630e641c88068890330a4240447588ea2ec264cc0d504b1325e10f80a5079d15e603e8578983f0a3c60f462987ca18a264ac5f90b1531d663a85da8ec70b54169876299270dd422146718ce218d260fc20f183e2f3a648c56b0aca32242214c8f818603ea646c4ed09d21cd2271c46909c52cf6210872a966f2cf459b4c8b83ca2f52644c56b17aa321e1c18564990b0dec2214c8386fa26f419a4a29871e28a2315c62b09c1320655982f098ff03ec07e8c7d805e02da355c3df0d5531ee2698b748c5314b43144c7989fa10b45bf456780ce07942b7856698ef0dc41994c758c4a101a62ec00f18b931ce1f1876698e322b4637c22704ad31b62378c6b89ea1222634c013002e0eea633c37b0661270616789c08ba3109c3bc412b88461dba005c12b001617440c04c6588de1232571c52d15c5318e216856498c313ac27687208ecb149c23785228ebb1d7421187648a1b153c2f282190a1a2b7a62fc4ed0e55012627a801100922fda14ec1f50539317600980b698b7085412b4c59818208ea5d1c017002211c45d14c57866631561bd837d16fd314e1fe83c898a30f242a889ce842f085412c40d184ca30c40688216988b0f9c355421784ca30c462280cd0181085610a82170031313e2398140989b03541328c30989709fc1584bf797ee0d5a624c35701060e924e8c56f04fe274412d8c4783ca158a622c20f051e307c11e49cb84ae272c29145cd815617340934c438ade09fc2b24c4189d613b439345138752144c5f64b5784fa083c5ab4c3f828e086261ec4ed0e6530ee1d483c8987312e425b8c3787020ba261ac4f516892fb65f683cc986704cc0aa4c31841e0a3c12c4c2f841e0a3c12b4c2d88de12fc2464c2b89ea123a5b1cb0304fa2d8a5bfc56b0ac114464c886590a222dfa614c50d1679309e017804e984b02941ed8be597ca14e2611c14d043d03be21280ee984311dc2914c1f915a095a3bbc51d0eed30760b788ec8eef058c25e421d843a02941e647138e26108c21287008e271ddc215871298370ec460cc0330799305e292820f0a453056107825e931f13a44c7862297fb2ff42994c138bca30462868218981f004c0c44c0d8f76302e1ec87c296c722b45e749bd858e2d8a4bcc9790a9d1db6130820f13791c263a8876d0df6108c384476d884a10ac3b64751884e108421486fe8deb1d4421586f493b7276c2994c0986e20cc2603c28f0ac9301616083790661300e5e581b8935b11a427489ad090130061b883c917ff0ecc1d8833497fb1964313898297f714ec18c83fc97f326141e44bf7866a0dc41ac4bf58ad615925f9cb8709212e762968b9c97d7018c0328bea8497030c1254bf1802a004405b4bef8026038a5f6c0a5043528a61cb80688a6f28a429b4add89d22b725f3c2c906691946235852b0ca22f9a5f5c18f002e0cd25f4c117013203725edc143091d2bfe32c85dd0c3a2f6a4eac98313aa2bfa5f3c6590a692e5e2668b9697cb2a1432c4af187562bc25f1c01102b52bf62928afc95e3) (q (ReplayFast.packedGroup 6 0x369c3d3811d022e047c3db87a90f861eac0e9844b00fa166c53786090c0a28e430882fd071200143e38d6709261ee441c8bc51a35001613c87bf05fa167c3d78da70f4e1eac03e835f020604743db81d30b361614302849b000a00da6d3c2790f7e0d7c2cf87af02061eac03e83d90f86048408d87b71622074c4fc42a986d60aa43dd42798b3e1ebc13c87b70f6a2ac4511c16f0f650aa61b783670f8e36cc3de42799b4e1f142cf87af0206019402e806303a609e43d3811f0f861eac03a8a230f6636c46da85c1055136d60818b250c121ef41b7836b0f8e1eec18a8db3858227126d8c2991559288e2cf844982de1eba154c129088a11241d283190f8109e62cf87af00ca0174031879d04f2288c3d4811b02de1f0c0b587b307a60f643da87ad15760aa43e087bb035a0c4c5d242798b3e1ebc0e9810300c616c415a816f0f662ab414c82789b5f067c55d4dad80ea1eaa6d5ca3d0f7136a609f818e9b4f167c0b987ae9b4b01ec3d54b2d8956059a58ec36d0f8d167e031859f13c21eb46bf87a70f6a089c596459f963a1f140818493095212ac3e387bb06da36943d3811d0f6e1eac0eb80750b3d369658e87c50956368c3e18121165b2cb43d54da387b21eea6d0c1d71b2d2c763da822b0f4e2c743d54d9f85860f326cec3131355346e52287b0965b2c743e280750f6e01943ce87b51b3a1f1c59687bb0956346a6cec06500c612a42834b2d8206075c1b683d90f86046c58889f8963b01d40818b1d0f8e05e43d68d9d0f760f643e1811b16222cb26ccc1750f592c7603a8d990f52046c3e1836f163a040c3dc89e51479367603184b313c1366e0cf82029b33023c0818b2d965a1ee258ec1d103ae072c3d887b70f662c740bc87ac963b0a3458e4d979ae61eda6cac1c903ae1ecc3e3808506ee297a6c9cb2b1afe1eb26c8c29b0c12170450782b5045609d453f87a704861ea44fc8d6101123612119c107046524a604d892884671e9c08482330f6d363e04287bf1b1e05ac3d7805f1b261eec6c881669b271eac08380850f7e01ac17e83d900421f0c2c085850c1236040e887b70abe1f1a6c8c01700c20bc26c7c35d06be1ef428887ba9b1b1efc18a8d8b82f61f126c4c19f0401361e1218d8581ca036a6c1c109039218226c0c1cf0b3535fe0b58d7d8f6a08ac3d74d7b80461ee26bcc5bb0f51358e15287b4965301fc1c6464782de1ebc03f86470c0a18b41b68d6309262cbc4f087b103ce2ca43db81110f4e35de11587b49ac7358c3244d7586f60b1a6b9c2270f6935c617c87b89adf10344dc4d6d84521ed26b5c9ab0f7935a613281009acf358c16f4d65965e1ec26b1c2b90f7117ae2f582488fff09ac02081008f331e643ff4d6180ea0492348c691015219e2315c3af0c5520e66b0883906821efa6b0c34706721ef2683c3811a0e12cc00b82f0944b01b45124d5f805e02e2691c3391a45352603c830d1a9133061c082f099672cbc59581be9097212c45e816b11e5212e0b98179112921266598cc08fc720a406387e3109205bc425484990921faa3f1c17302f6211432587e29aab33740ab489f82f220be0b98870905320bc6aa816f1051212e3f9864b1095212632588489127027c06d48039126227a3e8c7d1100535761f683ce9ab7090411b462b864e13ac31584049ab30c3c18588349aaf073c4fc4d5582e605ec410499789f2265a6a9c51f0969259625f830112c9224e0b9817b02f2224a203c3af080d1f362378d248f931f343e44d5181d2049a6a7c3f1079d2e665cc8c2a9a4f00541db84171a4e10426a6c54d190f131c6434d4b84d63502377c42308561bba5f0c4f717c13006239815118552fee29384f715ca01345c28d051802116c6a58bf717f601c26a5c04d04c6035407e40a7841a029c10d4d49806e2a6e54d85888e6305340a387309a8333fc15944f189e235022fdc6030bf5351e03c8d009a2b00ac68a49cb84aa2b0c4e54d458a52265a0a4c14917150b1e16384090669350e2948ccb846a08e408e8ccb01812ece20b8bb3082135060a78480995f32bc4b549b5830a26d2643c14d09012a4e27b89d691c713dc245489f913e05bc0b588b2913f227c0ba88e29377156407e4855825e2b4a409cb7f15262f521d3c52d085e0e9a2e6c08b020e17323cdc03115ed19c60d1820088ff106c1d6846905aa11fc193867081b300cc4dd80b101b209623ccc8130f321e6a429c4f50921104e04980970825204e076879a8e4f0d043934807990e141a0bbc1e5031d05c61b982ee82db05b445e892b02d223ca0b6c17102ee05b446d4171915205c444a47d58ade0a242b247cb8f9603ac07387d48f971f2c07688548f931f243dd48038f82201c07488128fa72004074880c8f93203c07488028f371f4c07387c88f3303ac42947978f32131426387968f331e64261879a8043008401b41398272059a69fc01d007534f60998ad29a77023c0644d3984d203f269bc13f030d34d60838d0e9a67100406e4d318a6213724f7c1c913dd34be15e836505bd34b600e80369a57017403283a09a5329845814d278236036a300c6010b29349627b8488952315c4232451186f20b0417842fb85f62a42284c4370825120628885090901144628885349a470d741c542c98a3a104c20b82c918cd348620f86329a3f15c41f985429a3b) (ReplayFast.packedGroup 6 0x26c3d3810d00b21eec1268089000a077c6dd827b00d202143df835f13f109ee06587c701361e9c02c87bb0706302a118c7b304621122065c0cb0f66369417540cb84f6019c02c87bb04621ebc04d87a7021a022400281d903ba1ec43db824507b20f5450282eb0f861f042e48db30b6a1efc5d480ca85d701643dd836d01361e9c086824d011227e213dc0590f760db404d87a7021a093404489f900b21eec04d87a7000a01ac6d980690f7e0dd46054231802608c413d8da509de1eca13dc27b05d607840f381db0f621edc2cc87b285d708c441c42b586ea115c221427b80b21eec002836d06d60d7c3e387c30f7e07a45348648846335cc6d684930f6e09ec3e284a900b21eec3e3836d01361e9c086824d000a283c2d082b50c0e0f643e182eb096a1ecc53487bf14a608c43de44b58f6e09ec3e284a90f8e01643dd836d0b321ec425a857e8b3309142bfca4b0f550bae0f08d1a84f71edc06180590f76026c00284bf05d607a413d835b06be365c034427b8136016406184bf05d607a46dd87a7021a093450782b5148a09ec3d884b584862f72175cd53096a1474051411386e61efa02cc09b0f4e093400a805906b60dfc1bc83730f861ef43df81131b6616842f982eb05da0bcc69187b885d701641bf87c301361e9c1ad811306e61efc6d9824d141e18b41c087c70926140205ec3b50799016600a82e9017a16bc2c380590f5e0bac3d98da50afe1efc6d28db48aff0c546d587c485d7004c00282eb03b6166202cc0bd0b5e161c0b7857f0f660164175457f82e61f1418a8db50f7d02f604d87a7017a041c3d540bd81361e9c04480bc85d7026c3d3824d0112005433b81df03b607740ec87c70f5e1edc3d8811105d6166c6d987bf05d20c543e2849702be15fc2d88ac08cef026c3d3824d01120014034806b0b731eac08389f88b3335fc3e384b302cd0bae2e5867702bd026e175809b0f8e07a43d781df1445026e53782eb013a026c126879d156a1ecc0ed87af0b721a6c0b987c50b3226bc3dd459986da36b42cc469b85d62ad43d981db0f5e02643d481dd0f6e07643d882450136097c6b687bb09361a6a6b6c2eb00ce005417845b981321ea41758ab50f6607743db81d90f6209145378067011200542da80cb09be16e255ac16f1af929be04c87a9020a1eaa51ccab10f690bae1758d6d0f6d16e620083350f790bae04c87a901360bac51c826f002636e468d42eb8b7236ec04c87a9021e027404d824d0f3a29bc175835f06ba1eec3de8ab50a210bae00a809b013a16e404c87a9021e09346bb87af1b7629bc002835b00d20bac3e187bf14d2288a175c79d06c20dac3df87bb010a2ad41758d8d0f6536ee002806b1b6601a41bb87be8b730264137809b002600143e385b900d636cc03487bf06e21ef426f8db90f6116e63e380990f52043c137809b049a022400a80131b721ec412284df0f7a36ec53785b9019610044d485689b770054002835b06c60db419887bf0f7628a452e4db9831e174c0c44da18962148a6cbc7bf010a05ec3d948398026059a126c24d107236843e34839849a070c0098839031e1ec40e78d969073070c1268015001a004c3ce82151072059c257c4af0a4520e60e18013014220e25dbc5d3115a097a41cc28f16ce3052126c015001a1ebc0e981c7039a1edc3d987b110720854129824d176e36c60b587ac90731ebc0e181cd0f62004c0c744a3888e0d846d9879d0c12184432e8839066e0b041bc899b05e236c4251800d077232ea6d8c00507a636be06087a69b33137c3de4137802e0bc42888cc105da1ef43e38d990f5e04dc6d3c4df0f6136661bf87c305e636cc0ea87ab133b042c4ce4d93862a29726c7c4d70f2e1f126bfc36306da1efc6bcca6d0f7535960ef8069040a0e0c59946498f6607a40bd87c5095216ae4f08d98801304446d98d7f0b02161430185ab017a00246bc87c71a0e1eec1af86491b02124c6b24d7f9b6636d26bcc36303ae166a5e2c5810c1228863db81110f4e043c6bc457b800a0302163c5810c06160c1798ab1062a1edc3dd87b903a60ae416387b1025a15ec0448a2103be1f1c1b6849b05bd288616387b115621edc2c385c70b02173c0028aad15760a640c887ab0302288408482430f52361409242c783b236ba118c37b178a1f1c3dd87b9000a1e746bf849309361ebc59581db14be1eb401a8b2f02ce1ec40098d8f058e08c43d34d7f86be36cc5324bc58f761ee43d5835f1b662f142498a64978b0d7c6d98bc50abe1ec43db8109039e369a41ccdb3070a1ef441c835d071128260ef8a089acf1eac680c075006d2a0e5418cb382161eaa541c1d106da2a0c6d98a0f0afe0f643d38d93140a1eba541c00507b21e9c0608213013a35fc3b28bcb0f59167e249859f0f5e076c102820304ce32cc27b84d7047e1ed22cfc49309361f1c1c1827983be141a002c00504f21efc18287b8800b09e43df8db3000a0d843e1811f02361e9c3d489f70b5e161c6da40058b3e1ebc6b387ab04f21efc6d980050f76167c3d78db90f8e129c3dc8db103a607343db87b102422f143e18d011072112c5414db18f7209e43df8db31b6136e613c87bf1b66167c3d7810303aa36de2cd85851b6b34043dc4db380fa1eaa6d8c1031b4f27946804d6782e61f12002c2790f7e167c3d7810306be)))) (q (q (ReplayFast.packedGroup 6 0x12d604980dc894700bc02840cf8872033a24dc49b02ea05ac43b449b90e605bc438444995d212321a4c349121e05ac468434982e605e445042eb85d605e4417834908962db21a4c17311390bae1758875119e112c46542eb85d605ac43e844b12190bae0b5890885c311bc267848c85bf30545ca82568327005400880b080b301643f987e103261fba157c5510ab20aba163c39506b10aa608d8c8484eb046c071424d841e2c32119c521046d07862dd8236838f13e41d041a38bae08620ccc4f7091d04de041804e822b13e465f41138a3e08d204dc5bb1829022603d85ae80b709a4159405980b224440cb88b280b306640ca88a6801301f45544005801200143d781c703a607340b587b30f6e1ec43d687b5054a3622002c009000a35cc3db8d950afd002602c805b0f76002403080890f5e026c1b1835d0f8e1ef4160817314a21f1204dc0090f7e02145114089801202243d6809b0f7e02140ba87b28137016c3dd836106c61f0c3e384b304e9016e1af836d06d61efc02d87c6811304bc004805f02ce02243d9817b0f8a16442548b1d0f750226004805f000a02146bf87bf0f8e0d7c25987ba80b302243d78d7300b1022612687a7001201ac0b787b3010a1efc3d581071b6d01663db80890f5e09343d38111001201ac304859b0b8216b42bd824d0f4e0444004806b00b200143df80850f561ecc4fb829b14961ea46c38d60811309343d387b702220024035816f0f6602146db87be80b7026c3e1403588ae267a004c0350892016c0f087b103ce002202dc0351b4a001402d87bf13f61ef408987bb06ca0af40bd817501121eb43da87c713c2089c11581cb09261edc3d381110b3618146b882de8227016c3df800514d5016e01a8d8b006a016c3dd835f0226124c25487c7039605d43d686470a01044e2d5803480b712ac15440358f6615a43e2805b02261efc01a87af03b612ac2cc403582261efc3d98005026e00d41b181a2806b08cc08a87b1039a044c3df8db30f6600d417542338f6a1ecc54a8a20826f04543d887b300b60de41c082330f7904560b585b482271ecc00285690f8a016c1b98a610f620c5404487c709be35aa02dc0350ad21e743dd8113022a02243e3813705c20e8416381d90f62016c1a48d9885c31ee415c87b900460bcc1b682df0c0e16246b341fb874226341d241378f761ee417c87bb0ad204543dc82b901121f1c1b6803505be181451c82050f6e1eac0ec807509dd04563dd87bf06be36cc089800514be1ebc09b81fb0f62081453381dd0f8e1edc510811483f7001453041378226001452f87af0f7604dc0d1c7c703be01a209bc35f1b6605ac3d687b5054a1eac3db81090b621ec408acd810b962812089c0670406019c0898205034606b43d887ad02d61ebc3da82a500131eac00487b68227019c102805b8f3a2a8c3da4035806a2f7c01a8a670f8e044c3d7849b0f76124c02d86431b4e1ef202dc1130f5e15a43e2803514ce1f1c0ea83150f7e016c0028a610f62124c2888d9880b70dfc09b87c2806b044c3d78493006a2a5c10187c7038607740ec849b0f621eec3dc802300b6190c6cc405b8ad21f1417983150f7e36cc1b18bc51acd00d608987af092615a43e2800503f616e43df805b022a1eec01a87b1039a04dc3e1837f00d104de3dc83170f820bcc65984a2806b0164002819f14c200d41708137003104562b487c50b3e1f0c02c80050969016e2b481fb09261f1426d805b0f76167c6b18bf480b715a424981130f5e16e43df80050c8601a41bf805b07021f1a02dc7c30f7a0d746d9829903aa358c3db811500b516e600280890f8e126c6bc4113892615a43e281db16562cbc08987bf155a080c13381bf09ee13646c783190a8d044e24985690f8a2cbc3d880051aca1f1c0ed806902261eec541859f0f8515a62b484930b91044e0ed8599022515a600285b902e61ebc3da8a5f044e0d6c6d687b90ad229943dd456986fe15a22dcc00503be16e403445c982e605e43d78b2b0f5916e600280cb0f7e0df43de83810f76294c3038589061e36cc6bd80368b6b1ecc3d685b183b2366a2d7c1cb0b3516761af82f50ce9166659587ad055205e43e242a9826e2cb213ac37f05e2005c16087bd165e33143d8823389be1f1a004c7b504ea1ecc0ed823300ea001411580090f4e1efc1548d57162216745368c0c85530214002835b14bd09d60e7823300ea00140bd87b50f8a364413a8d7b006e0aa43dc4275853616042cc85ed048609d2154c2f305f20aa43dd87c309562a1a2ccc059000a16042c385ed0b8e29fc6b08d850f5115fe3df857b8f6a002611582270f4e00243db44ef8f6204246c0427b894e141a044c27b011112d61ec8dae84f71f141bb879d010a077c565827b07420b1e3da8085155a2a8c27c820284f712a43d782f30f72008c3da87ab00ea34041638db0849b01642bd423182162c92065c0851411026e002808903be29a2044c7b302de19243d74059802a01643dd80cb0f5202241ad836b06ca12d43e1408984621f0c02c87bb01361e9c00283d50f8202246d98da504f61efc3d9806708ae077c0ec84430f8e09343d844b58f7a103419a42eb93d2057a126c0cb0f5210346cc408981361e9c12680890b7109ee002806b1b6601a41ba87be8463026c3d380591b45032e11880cb0f8e) (q (ReplayFast.packedGroup 6 0x44a368c0150022275c27b86d099e7059c0ed81b8856315642a882b08f2713143c484210f252aee0ed8aba99db131436c473989da1ce23b4c4cb098a1da266fc4e70a1931e661684c6854f149c63c42a385460a9a66dc46f097e122266bc38308c510e621c846280e312fc03885270912147463c46d1897e2ba4244411388e6059c08946878d0e048c368425f985e22b412f4cbf939a32da5a9c29716a51b3e36783e90d8118ae20e84690c5532ce59789e103712ed65da837b17670ec45d94707883a1c1a655c53107f9059611a823702ca02fc0344ca38a520ec42914c9985c614a44c28cba99230a540344c8585160a340344aa7846a08e41458aa6979f012c5fb41e1841e07825dbc3b30791294e1078bcf03c307845db41bd8372294c0de4c798f7a0f3263ac3730b3d31ce090806898a3262c4b44c218aea29ac599843d181b262c2324c0b96660e0c5e644c7898e1b5a5f7caeb19912f7e1f286d28467107c119425f8ada083c1478c07047a10f42dd80c104be004c5b34bd787c21b02578c42915e116d60ee81df0b692f1621e898a977f10dc6788bc1052e262a5d4c5bb04792e6e0b184b88ebf141428180688df3228429146f78ebe1bdc37c4b9584d62e4602680fc971f15d402d4b89827e06325c0c20f023e046c5db823c96ef2fa411e49cb84fe09845998bcd13962c0a5b6c52913292d9621b8b328c6b201c2b146198c6a18642714b5989ce27723afc41f08561d7a37bc41d0ded2cde2948c8306a1253625484a11a8524f62a0822710051fde0018b368feb25343fb833d06721fd23fbc93d068e1fda4a6c7f9129a0d0449f4b37966e15925abc1df05652d4e21e85649673336c071843d17812cde5738cda9647038c69c429384ca083c14782931932324258ec0a516012c66107828f186216ec6ad4a6b852a29aa1d3c419074d1016135840494e329c40dc44bd8a3a148425e4abf86ee118a2cbc4630b2e01a2353c52d14290156040805485ab0b5435349738a5a2b7a4b4c56d08c918fe21b85091956105231ccabf0829189627c89b28c3f099c6a0461b831e05dc0f18562880b13e402681be87870c9c20e82d5075a18e425f8b7507b60f0c30f861b0c7e18942708c79080918e616a832708fe31e431c486b92e625a4201886a962300bc1e64b0f886e15b46034b0b886e2c2a579c43714c12b0605880b5012e0f2255ac25301bd227e49480c090fb0ae416b4821850a016a40cc82102d62062422c84302d6211243ac89f10ea05ac43e4aa989ee35120e0c26b009a13e40e04aa3958e026408b8b56952f148c12a8d36952b2c3c6868976914f078c4534a83965e2f3a53fc4f517351f6626983f118a2150a31cc6230c721382325c1010ab20d62075c64b01d603a4408464b800a039c3ec45fb8c9622122cec34700520bd415c859d0bf60b62204c40906f6335a16fc24d05be038a339c44b0ce529be13182568e7707d439d47058e0a1c2a536c985079929a65348442933b01f44ce4a6b8ada33da1dcc52307720edc00c42c789f20b1a534c56d0ac51c163ed842b0edd1bee37d87050fb62b8a533c363071929862b6846094bf2efc2474a538062056a1eec9870f2a0f743c5498d885202a44bc4779931a1c0c212877894970df4198467386ba01f41188672912704641288892948b017403283a494732ce42994a23945e08f2510c0a90d11283e1008926941307142cd46b1988a1ac2502c04d09f22fda501c437178127ee14a8cf6897b167c25e49f9876a02c24fbc3c90a3a30aa4f4c55916b1279e08d80de93b7276c50649d9899e2e224e8c4eb0edd27162378198935f13ac3a240b9802a004405c4233818a31d450641e78466079c5e3499f862a2712000c0eb00011d063a084250dd52636211842b0e292056037803e901320540bd880892eb147c2f647c5841605343e249118a3e12f2487c74701521bc20e9c4e90dad073e0e981cf11a5243612085ec91a31b4c35281230d11233e5ad84109167030c57948a78a3614846d448a18a3e12dc11685628f7704143dd489d820a33b22bfc0230afd0cb61968d26833713b40cd40d38026034a43bc4f506b121ce1f68ca28acf018c2b34001821e0002438c16f164520e61b28b808c5b021431641ff810a07fa417c06d1a591fce0738d188b5b15b42d647ef822e279a3e3c29119e51f162748b3681a700340694567850e159a3e1c3e50d991b1630286c48d570f7435547c184c227423dfc21118410aa620682a88f7b00cc4ec47bb80de35423dcc1951a7d1ede132826b19bd1ed6129805d00be336c5f780930ffd1ece0f28ae08f632e445c789748f5f2dec4a247ad815e02b423a47ab89ea0e541a847a981a213e45b247a78a42310c2058bd68f3b059c595847309151d9e1f88afa8283058c0a0476389f2351235fc9ab14e91a6e2378c2a8cef13e457246758a4e2dda324c2950ac5191e27a832d06ad18b61bb83a48c0f11dc0c7460587ce0f84354460198e61aac35f45ed846e08e40f381388b930d7c1c545b980520b5c300803c8b6b044c25b45b18ec61d9c168c2d10edd16be08381268b5b10ec2d5c5030ac116962b782b081c3036c070811b0821167e55982e88b3315d45a9432f86e20cba2bfc3091726280c680457b811a16922b4c3671631140607e802f01f513be019803101fd) (ReplayFast.packedGroup 6 0x5d446047af810a2af236ac7af16f6215a1f1c3e30da9246e27a89dc92330e743d842cb8a3e0b2a3fbca87163e2dfa0fdc1fb04051cfe4a082f9128d1c3645c816b11d912162428c9c8ddb1bb45cc46ff876a1fda215c423083a10ac38646ed89ea33945fb803114da3004027806101060cd431746938dc610ac390468f8d26107434746e58dda10ac20e86e48ddb1b8420f87228dd71bac215841d0dd91bae39f841f0dd518e63ba8b0f086e2c2c31c837d066218fc00a80da8b27107c20e86fe865b083c1968cc889c72b7427182bb06d2164a48bc51106a122ce5cc8c0102a629b237ec467091d1bce23486fd171513862a686f28017138456e81d1001505de0bb876b0ac503be22988b301dd244e2488522921f144418d451588d230ec28a48cf970e214a453cb991856224e05780ad15d11fb62128bba8e3b13ac38e47db94421b0a37ec14309c919461d586508deb1bd437e47cd85da0b0c1e4473d80da1cf22dac1db0b691f1e1468b808f7301fc533479d80da1ee21d3c3e5074d0bee03e82fa8eff046455a40d3802a034a3bac56d16a51dce2388c6a8ed7093c453427b870209ea3b4c0630f8d1cf60148a9e8e73076c3ce450980f6360a004c10b00110bee1af82fa89cb10142728d04891713d424544bb80222f3a05dcbb30662019405d8bb489231484248850885a705dc25d42d185a60b42394c8910536257a387c27f0c691c1e3b080931a711c0663b831c8df715442a981b8890b106c39e42078356081a153c48508560a9a379c7db0de610ac20f876a8deb106437f46f38fb61c1c37d468387ca1e4210bc2170e1610943c24217884210a438a416d82da1dbc215870a830702c453640d784c600540068c5b042e060c06b80688d03339c22144ef8dea10a421386f2899713e44ee44c7898e1c0c20e8710898f10ac20f8774892310dc4498bc087d70fac36944858e1e107438042a7883e1dca0ddc52709ea29f20b6c429084e1c0a038c16d098e14c425f84cb00e213dc5a28491091233740a9851d15d206ec1428728837714741e68113012209042b78d1a80e3131c0b685310e7206ec0388285052a0a5c4f08ad913ae09040608bc7054d01c639c852715b2275c0388551090a349c29082a680e31ce456c8070837714c4263816d09961ce40a18c35168a31042ac8ad903762a4c1428297051e14841d8824119d628d40b18a0702aa0f3c6ae803109de0f6c3cc86810d06106428641bb968a30d439c84bf15b21fb45498033183614846ae81ba8e7312fc6328a2d091a0a1428e87298482044c1e644cb898e132c27b8cdb0ed1132e263872902da1da466d8ad9152612fc23789d71872281c1d8855902c60554018810118d61ce426586f68e73131c0b687690e5212fc23789d71872281c1e783db18d631040a1850c8e53131c61687688e3f26a42b047058a3a10dc4678b0a8df3109c20e87288ceb09ac33a44c599822a242b042b1965e33ca0ddc5510aca158c281844300ba047c1d1823d1a0e0c720b6c4c5098e05b437c871f0ed2149c0dd82b1052a2efc39c82c70ada19d41358704898b1c7c1588297052a1be43b4898b02da050c26384c5058e1dfc28683db12d10b1e27b852714fa06cc16344c58e3e1be40dd816d0286131c2938739098a2464579471f83760ac4142816d098e149c29884bf08de349438f4793921e087a38fc9d702aa3324097824119951be667684bf098e1f344c381bb02da050c26384bf15b22ba437c8793122d1be60b681bb02aa04bc2638ad915d2275c0a184bf187230d46208d2c83770ac414b829502da050c26384bf0022054c37c8769098a06ec1ed850d0f2615b44c5831d1512118a37cc4c7097e05b415881430a4e11bc2448c6b09ce154469686f907b61c7a37cc011001a12fc5798a610abe0eec37c471f85620a5414b816d02860a1414784c702a612fc2378c6b0912139c69685ad00d2003c4e38201006214c4120871f1316021a38fc53107f61c7c489491799be122239ccad913ae05541dd813285630ac4676459d94462cca262c4c50e710ac60b684c7097e11bc48b859d0ada158c5e0843716a629ac263846f02da050c29884bf001e00340a98189091231ac16f84e70ab213bc38282b11942341c28683db063e1b12158c16d098e054c25f846f091215642ce856d16a62f0421b800d14d6003c0c482df09de31ac382852700220eec29184e702860ac41118c39184224661ed850c8e0b1f6c382459d898e11bc0b68531097e261c1fc859d122f12243f6c55109ee159456c89d702aa33240b18a228b3b131c23784930a6212fc00680110062054c2448c6b0aa215642b18cf70a062b84617859d06420c7c59383a30566341c02e8ca08b3b131c23d839d05d21c7c48b87ed1236167448c4d2d930e04ac2864c79806200cc080416d9a5a0a1429884c718f212fc120848d092211cc27b8cd1040205b2696cc79097e131c2988a2c9a4f18d468d8063113d28b624684910a3e15442ac86350ac6077c0f48a2d0469346e31a856303d208f23bfc4c509d61dfa224c0ad015e1122549c46f097e31942448a93054d34662ba89948ba313b434b412b8ba204ac3c245d18842174239ec4270ee91c7e265873d02fe1c7a686cb17091917b6635811314fd047652782b28227147c28e85270bda02440608063023a))) (q (ReplayFast.packedGroup 6 0x7846a1449983720b84302853100aa09040dc8201188211bc0388527091e156460f818b07f622ec5dd812b121e1a3a0f3c265183d06fe37c872108361c8a0dcc49903ce09ac27b80550a621d2c0cc82b10a3e11cc1208235052a33640df81b9008208123a5c1e700aa14c437bc2410e11079e0f38bdf0ded1d260a388a88def1bdc62081e709320344038853905be196432d85dd089214e432c85dd0e4b2bd4651821b814a082410d46f78dee079c0388c4102562eea37bc1e7130d1aa62ec8bd288932eec3a48ccd0e49079e02a85310eea112435483ed1aba2cfc332824103ce3142354c5310d5212642b68675188201c43b086f6889312643a5853108911ebe28089848ef315b42b08ac908c51d2e24c856d0cea01c4298890f0d8a1d2a3b0cb0b140633c414a8ac88ea3083c5d4825885632684158474187f61d023a5cc410def12145dd44eb8e8a10743a54499893213ac03887790d4d12663a884eb0932015403885310eea18e437b8d5d167e025c05886650482148451a800f12b91bde37b86a68ebb14b429a47518ea201c42758a928ea313ac0388639154513ae27586b88e83136c12089548e3b13b438e470984c60a3c5418c2e893301c4298874109322744353449989321c223a0c07107c214c43a080bb15c51d063a884998c721382246c3ab1a11065e1d78d08817715340cb405580aa0b8405d43ff87da303216fc51d11260f3205dc285156a02ec134856f056502ee14280ba850714744ba42818ade2ccc605896b088502ee02a828305c20a042b78bcd1666302c4b5863503ca2c0c05d844285070a044c382810e12015414189d909ce25ca141c2810ade2f34605870904f20acc1338740850301542ba828307b60a0414183db0aea015416f8b3f05c22bec28e8199093201541ff82df99520a0e2ba805505be0fb4246828185020a0c606448d80aa0b7c59f851d03320fb457d82e10aea123424cca5b149e09e45348cf8891b015416f83ff967e1474247855907fd0b7e02a82df179a302c0ef82e10a0d0b7e16f84f704ce29c40dc848d19b211cc247448d84ce0ffe2ba82b285bf14c4620863909c225ca02aca670a4e14c44e9805504d215bc1428bcd03be0b7c55488070406293c3d780d1031602042d282a5076233c462942df8a4e2de416f40cd98161db40668d2885bf01544e98bcd03be14c416f862d00e2080c04085390cb2310429883ff179a1d845f88c370f621d7431942df8ade1262152c269054a34e408080ad05bd09ee1fd846480ab1ff4237819900a9065e4e8850b0d1101563fe846f13a601c42938285179a0a1c101805d00aa319425485390cb2177444f823d0a4208245f6405593a61ff402a827b179a123467180710a6202d41ff819709521f6c40f816b104d19ee65b8a5e84f71ff424686390eea037c1438bcd13a6338c02a80710a621ebc05a83fb153e065c3e8827b095219ec3f488c68ffb2ad44e94197816a247446687fd107e065c348449987f6126255ac56f050a2f340ef8806904315bc41049d38ade0a1429889d317e52a8e2638bba828308440a0418b915a062c4c98b8900ce12f2246c20f04fa2c0c3b688ad154608f2224c4db091a147422483cc817702ec57a4a9f8fa219e211dccb5145e08ea383c70716452a5614285a48e5b15bc5b647258e4a108c20c87228e4b1cb467e87248a1702a42858aff0a652a4e3bc8bba936713dc29389b28177064c05d4a7189ee149c2cc46f787ce1bda533c3e70d5d28b621e806893432cbc0b08a708ba72ddc2e9497d965e31ba3a0cc4112e5123626d848c8ddf1bbc3a0497189da1c6a207c8c1063a1aba029c0fb020200c40294115955a103c08a4733967a1cca4b5c063052e18d24aec1e702cd1d6e14b8c908e77115c5d88295178102fe14b80bf047907b614a81ec8dbf1b844e086de8c331cec3ad42cd8c322e2a103c031040d04fe09f861a850f15bc1438cf680170b3400546ed95ea1bb24adc4f30d7125662b38b1a865f0e54197435597620d524a5c94905f2250a49dc00f009d247e67d85068fa708dc51785648f971f2c3e9800482bb264c0ae8562921f0fec579490b81be046408d8564870f0e1c357413797ee00bc09b804f06a201845f34905921e0d4247ec74d08421d1a169cbdd05a51aa665486da85ab1aa416a86ac916323f418488b091fb256417f895a80a70404029805d01c50b2e29082ca91c3004400b83b906651dc62b889a08d4710943b846878d0e1a8a458c2f912b9203e178831a901b36a40db41d583aa073448f449988ca1184042837507410c460b58904861b0c341888498800324e4437891d12be20fc00087fc90031f2417c87cb000a20340748800901b203417c880e861b1264184830d12dd1cfe1a886431181044e23781128d630dcc1d2449991620c14185897c870f0e1c36943e387c61ac21c3c3870d710f8e62283e2892f24ec39f4495892a125c24c894a892b23a424a88f491af23f448542fd91d20bf447648b192e20c3c4b5489b913605ac0b788b0913723840ba889a918f232417e88c68fd305ac44d87e9032e235a510c4b3163d22de45b82fd1171271e5598d929247248c17c892091fb05bc49c48fb91f60be447e496597422ec427d4947956600624a0c01f003a0012094c075025123064b28a9490af0f6c18482ff159a) (q (ReplayFast.packedGroup 6 0x1832003c8790216020c3f2836f010a236c0e5819511de239c003858502f623cc18c882f16962dac6c989ab11d62b3c0c889d6832b239c04288db0396020c3f2801d10f201ac1848d010b020654478836f021618220cac06b010a020c3f2887911ce00741848d0116d6160c2c688db00be00fc43180e90f3a00ec469819115c100fe2c1858d0b02239c04288db0396020c3f2801d10f201ac0fa85090c1223940838847013200fc1a088eb081a345c3f780e50f3a094c469403f807e00f40ca80e51642234a0fac05d00be0db41b488e911d62d842068bb10bb1068e082810710c606762dd8846833714942b587a882ff275c56c83ba8257085c125819101a204aa0a7ca2317e904ae47e812b0496175c3ab413b83ea051c2a686590cc617542ee8255033904ae095814f0276353414e414f9426085a09dc13b0fa6085c29382690ae629e4095413b853a085c134813b15fa1f4a09dc7d30496053c0c8821701a223f4105817f033609bc09d419b833607bc11f82ae8337082c125814f0346066a125c421025503fe07f817d0495108621087330cde10843ca87338e66353449849f9963a2d0a498c217022a0a72210c4210e65191e2a089308843085c428812a853b1e1c210879084ab30fc10f820d0bee0a7450d81090fae108454741d9869227e440141c196262f4c5344115960209ac5c8809314d6013408a8405169a23fc50b864701c62fec58b4115960209ac5c88093009a149c08a88ff0c8e34144de825517d62c3208acb0104d62e44049811500922ba40cc4115838207641358b9114d6149c06a81151b5129ae293862494c701d44f84a5f895207a44f048419082226a52ac3f314c1294e15d83410ad2325401e4a1986ea31ca051c51d0a3e028a007c00f1549285663c81548e6f05340a38736942709a4293856f14f117962f286630eb9280e61580548a9f153c6098a1493f3261413c45d783ea175a4f1c20f12fa1d42245c48b00a9175e0a3819b0bae3332463c8c70eb1274e0a686d693a316b43ba8a6b00d123fe0a981510031237646e817b02de23fa46ec93302e62372309c3391a460aec309413983d204e411184ae939b0d942cd45c98be617224e5c4cd11c527166418a6291130c2c44443e587ca2ff24d6c4a7163d07ee032805d00c62ab418c81fa901702d4405499586ba0ce432e45c985ea1722128c251161921ee01180371a8e01d443d489798d204ca422c995135a1a2a420c845112e05d40b78840935b07d434b49a18e5607d43a9499583ea1a924c3cab30989211644b83d5108906b60d6820090b3167c63a885891130c04444498580ce29524bac9bd1811117e543817108bd07760ee8bd48c5b18b44094973950e2c7c2b0496b86ee2dfa4aec28504762cca0dcc8530371247e5cc81b8923b0f1c18d436b91d20dac4784913899a1512463c1f50e6921661bf8462828306140a0480587e2151a3e7c91f16fd03ae075885901d61f3c40248bb99a233145ea47c98f961f4417b87c884af2cbc6688256912713dc2398151091d21be28e8be113092146292856b132d20fe027803110a5209e288817106a1207e1348a94901f0ec42948c1b18651ff64f189e103d22f523f4c16718d204e23e9c7950cdf10843c5464f829a26b2287c66f0a1e193a3dac045010d1d5e3ab84210ea51ebe51a89e313c208dc03180c08f1b1294685477f8cca04023a5c1931b3d1cfe00982110fa509260628248855b2f341428c0b04f20ab239dc89f139a0302396c19319c91c96605844316651c8e29287218a3a148466546a3841e098c614828f0c69164e4d5835689f7321406b442b8856164c27d86a28e2b0a3c52947138ada2bcc21b870708c51c460308397101d181e3038bdd09711c1e3ba873a8e030f244fc83ce8b7301b42dc46f989aa1cfa2d5c43f0b551bd63de86ef802e2f8a370c15701991b063608419083e1c52360c78d084a1c4235bc01501b91ab602a86d709d313a464346938a5a263a347c5290dd61bbc1d8870512251a0e200899a85ab1adc36082cf0d590b4616882d4884f1a4c21384290dc116762b68cf48b2710ac37a4177827a05da05fc213017d050623b814089f710642c944398aea10e224ccca3166d1106267870082cb084c0b241eb850a16720d8c9cb0ed9034e3da877e819b01542b7807103d609a459984990d06034c3478d45036232c402a807103d62f3424c81df0d06034c0fe80cd1666110427d8c0b08851a3e605849900aa01c40f5868301a607f45e681df0a6203341348b330ade0a1422084fb01ca0a646a5811b023e0fe41ee868f10a221bc448808f14311a3e254823d042631fa27dcc0b0eea1a82220c4411ac9034e5e681df00e214c410184fb149e034404087070e5a2f342b782851406265406983f907ba12a43d24683979a12646058278893315bc142807100b607aa069c2850ade034c4ca851b0b391126257875083d701540f5885b190d07ae02a81eb0e26216c3418bba8437302c599828504ce15bc3e38d4083d70a1450182a710b61a9a0f0c4690a25062e0f582b280ab06e44e281b905c2299c0dc849905c201c429c86590bba196c23785270a62015412081e103160504620848f0ab21a3c50984490eea131c10d8ceb0f5d086e1e6821b0ec91a3e0dc849900e214e432c85dd08de1c920f0c20f051e) (ReplayFast.packedGroup 6 0x1aba092c12500e61804477412580e60fda04fc3d3048e23c2044c361088e3522039c08911de01cc47689b710f1022603988ed077a0f1c473809f01120cdc18287a100f2008c6a385830b1217f42f9887d05ae0b6c47482b7062e23cc336847d11ea225455b87bc813f049419b809e824b01cc47688e7060a0ef40118d470b0617f443e82d711d20aec4d588ea8113239c03988ed077a027c179812511d20ae409e80230112351a09ec8e7024a23a40038343068e0ce41a287e5094621e407280f110c6041403e8d470b02161c2d985c7024e112c4788a33108e0f5c3348d3a824b239c35c8339180a23aa04fc073070e23b2044cb730b0501ce00380730112291c1cf8cc706ee027c5bf83fc813f23c447483d111dd022604488e7013e01cc18c83f111e623ac03886bb06820c9c3f286cd15ce10fc57c409f80e6023e0038371074501ce039808f11d20dcc5db8007079214741788d93096e2f1c53d8cbc811f01cc5db88ef15f60f4404788f1071e110c0908cb880e70cdc1de88e7000e01cc43c408f94ba23a41ea83d1108e23c408f8c9281131e8439083c880e701d403980890d622d2a044c07500e6008c01b85830bfa21f416b88e9056e2972039c02305e60c4c01b88e90b0617f443e4041861e1aba013c8e7003a0bcc5a58305135623b452e85bb11d6064c43180e514a5001e03987e50102236c02088f110f2001c47680270346234c04481a516d5022603987e50102236c02088f110f2042c00388ed08960d84092806b00be04f40c3824f11ca0a6c4f740738082085c4784041824a009c00388ed00d621e414e88e710f6008c2c085830b0e16cc2c685c7013e218c02080731a1e049c3f284450102176446d840105360324472808f04a9010604487e510f2027c43180e7104600bc0928095008202c204fc8e7004e001c43d85810bf2010409288ed00ba027c06e8bd9032902264738027000e21ec2c085f9008221e409288ed00ba03a4129886311d6027c06e8401175d0106020886301ca239c0928879053a009c00388ed00d621ec0118aa10b02161c68787e50b66171c040812711b6111414d85d911ca100411780c9011e211a020c0e511ce049443c829d0a3e1484013800711da01ac02f87a110f62a842c287e501020224020804311b62a5c5b088d311d60d74504429d8212041c4728255845e211a129c0ed04a508d644e8862832b10045d788ea824b239c0ca88ef046a1f9443c800711da113c04088db024a009c044887b0b1217cc3dc899511ea23ac16089ab1512129c190425384a6208a125c0e9080212d4431419584aa092c47487e5000e23b4013806b032a1854473835f068e0e2a12ac24b024a239c044c8e9004e01ac01180370b0216242c285f3000e23b443c808111b60d7c013806b1a460e3447584450552218c0828509011223942af88f4849701843d0824b046a1f940408848846b239c013800711da01ac1a382550cda23d4092855f046909560ca861484970c5c2cf4125824a001c47688f1089621e2092c8f1024a085c3f24195804e065210bc879004e001c47686550c2a06562c2882e824b049447488f1004e001c476808111b621e40ca821711ea072c4ce421791d60af443c808111b6001c47688f1004e13f44738023132a0ce430a867302f605d42ff81c5059a0b620d1c1c51339065604088db000e23b41b08027165221e400388ed0012020446d80610f42072c47a819506622d6c47041958102236c0e288d30396085c47a412591e204940ca88eb0582068c3f2808111b6072c0e288f511a6292c10bc0450f662daa0d1c8f1000e23b41b0802700d62a6c013882e832b001c4768361004e065430a85850bfe068c46d8081105e1f920d1c1cb038a07bc4248027000e23b425f88e700460ce415d82d902ea0b320cac027000e23b40358389067a1f940408b2911b5049600388ed11e20d8409287e50102236c0ca8879000e23b4004c0090c2106560138007165223b2092c879000e23b447883610012009c00388ed00d618441c4803f868e239a013c00711da0c14473400780d6020c3f2801d004e00dc5a5800711ea021446d80830fca009c438801d00d600dc17989ac804f001c47a802716960bcc47389ad061623ca013c8790346161c2e385830b1a16042d9887901061f9404288db00d6017c013882301da2dbc56881250f3a22540c8829b11a62c6c09888e504862c1c53b8862804f00fc47785830b1a001c47a80830fca007443c808511b601ac02e8195049623a41e888f104a600ec013821684a70394074886301262e9a125c9ab0582001c47a83971495065604288eb032a23a435783151091065601f88ef0b02001c47a8879010a236c1b2850907a2065201fc879000e23d40fa808511b6020c3f2824b104600fc18986ae8497160c2c680ed16de2b4410bc79d112a06443d988d283eb042c084819591e2157c472403f91d2161c2e3800711ea21e404187e5010a236c035805d007e0d941b588eb08ae157c15488e510c60a6c555403f8b021424472855f11e20f643328846800f020c3f2801d00d606545a58037032a23a41b6800711e2021446d81cb10f201ac2c0803f0c1204144314195832a23bc00388f111ce021446d81cb01061f94030805d06262a1c17482b51356124c15b840111d60da41a0832914ae))))) (q (q (q (ReplayFast.packedGroup 6 0x40c2c385c7024a039407687e500a20044198412586e2001c1d1844508ae049c08588f0820701d40138823003e0dc4003803705e60e8205cc027104601d404fc57b11cd023e1ec819c80e7009c411811f0236211c43c886301ce16ba014c44511da009c41188e70052040c6a380790b0e171c039836111e2046c43c886301ce049a039c8ed1a8e16242f98445007e23ac182865d16520cdc46d8129133500a601488e7088a23b4003803f11d60de44d5851100d20c5c2da8848807f351c52689948053239c477802710460f04361402780e600fc4b4808f11d200fc01387a106e6027c01483c90a420ecc2cf8d9305e60692014c029108e0244473803f11de0c240d1409f811e23a41b9809f05d2023c474803f004e0b0c1e480b8813f160c2fe808f11d2239c01f802700e6001c1798395062a128c479854b00461f9404f82b705820b8c475834109820b6204fc08f11d20c54014884701221e8404f85210f7a212a04fc08f11d2001c0138073072a128c3f285870b8e0dcc0148847088a21e43dd8863154e2b1a014c08f11d200fc477802700e6111400387a1032a005404a80970126218c092802911da06bc0d285870b8e027c1ca84a310f21eec3f241af86e60c544d84029832a023c47488e70f4200a41b18ab711e9049604b8095002a023c47488e7007e23bc3d082f306060c1c092419591ce00fc4778309032a218c43c88e7004e01cc22281870b0e171c3dd85f10fc9068e013882f1abe1f920cac19511e200fc1e988ee832b00fc0138ac3079202d20c3c0231a01023e047807303e623b41ca803f11de239c17b86ae811f00fc47788e705ee009c00384a30fca023c4758341030e211c39e882f0b020f442fc88f1107221e408f824a830f00fc1ea88ee811f001c01384a30fca00fc4778187007e23bc473802707a223c468b808e830f0f5442341298872285a092c8ed11e60dcc4d8403f91ce00fc0038073032a1f9400e806d030e11143d081a311da115c1b9887911e2042c09288eb06ce0aec1a081af10c607ec09482170c16183c2c2859503e2168210bc29911d6009c1948401096a0464472829b13da236a0fdc06d003a0d0408580070f4217142e185c10b0a163459281f1947a20540e181f111e601a40fd88da835f03a45294125830e04944d541a3824a04f201fc1950fca06440d788ed03460bcc01f8a248347068c47589ab030d068e0d788ed06ba068a0d7c191000e01cc01381950fca00740c384450f42115c22d8373062621e447881c702162a3457280e910c626ac52e8093058603820cac00700e6009c3d08c27094613e40ca8895042e23b45d081af02ea236a10bc073000e009c2518c27030e0e1410b83ed0d7d085e01380b4832b01cc00380270946309c27c87a1036606545d088f111da0d840d1418791d2061c47681f386be068e01488e6832b11640da418780e6115c47888e907b2211c048877501810496039802707da02d2014c02700e611140d18d47149a1972013c073088a039401387e501e221e4431810511ce00a4476807d024e00f62e285851a8d00a647380270fca21e40788863020a03dc03980e5088a001c3d0802300ea049c2e28585006e0bcc1848b4b11de0dcc1d0834f1741009e47381f300e6009c423802901ca11140038aa111da21e42d785c50b8616142c6882f147a00f45a588f3066e0dcc508402780e603942228091145e23c443c810b024e17142c28027105d023e4318073088a0c2441785870b8e1eec43c4073824a0bcc0ca88e700e6061c072808f066e0d2c3f28029016507ce0378878816720bc0368a9c811f06540478073832a049403981f30122085c4778319045e02cc019884a845f239c01188eb024a0bcc072822f0fca20bc0368341153908be0f98091145e23c447580f110c6105420186ca842f239c011812505e6085c12787e5000e07cc47388eb057616042c385f90b8e08bc08f811711e221e44318b930ad2039419b84a2845f160412787e500e607cc129822f000e06541ed8125063e0dcc03481c3049e1f9453988eb11ce1e8407280f701e221e42ad886300ea15fc0828adb11e2157447a42538122357a127c22f11e601cc0f9812511ce23ac15d82f30e7a01b41a080e516fa11f444a8033134508be0f988e711d60aec0ca812505e60c544748365045e1f9441783410b020f442fc88f106520dd408f8ab8845f23ac0928195062a23a41b288e7000e07cc01182f3045e0394078887910c601d4680857f020a1604478860906ea047c0e18068845f00bc03989a303e70654092884703e60c6418a88ef07aa23a210bcd0110f107ce42388eb042e07cc4774217832a049418988e906ca23cc47382f307b223c410b80e510f2041e1ba802311d2001c03a81071a6a28f45328581092a16cc304855f03862394034827102362c544314217832a049418988e906ca23cc17981a50b02180c6978493092a157c47288790a122b2c46d41f387b601cc2a483dc834b20bc424884b13fe1f92010c6550013042c03e86150c2e00242c285c7105e008409487e503e622544ff88da832b23b40ca81868347001c19b834709461f920cac8e71a8e16242f985870b8e16042d9887900fa04941798073014a039455087e501e2218c0828127089623c451988471a761b0c69189d4830f01cc05a413d860a) (q (ReplayFast.packedGroup 6 0x9a014c201118e1d22013c2010c32055c39b8241115100961b189f08043228c4558a371085007e2b7820305123292004c85d02de217a003c87911ce0024475801f000e23b4225803e800f007c085800911d6009c41188e700560084014800705e60c4c01e88e8800f0084473801f001223ac0138823000e1f9403783410b6e08c42c54007800e23a45a5804e800f00940038028809f0084013882311ce00ac00f810b001223ac01ec075139a161401b40078012001c3d08a5d0586004400a8373006a2e942a980f501c22b940274035869e071c57b4025804a002447588e70576007c013882310c6100c3f985bd0c1e15a4167889c804b009c41188e70056007c00488eb006a218c04680e708060094055403580ea00f401a8847088a0084013882311ce00ac00488eb003e0d9c085842d14c6166c072858517d200dc2088b4b076e297201ac029007a116c22280271046239c015800911d6007c00387a10116173401a80e50fca0f644748a5d002a004416180e100a219dc027403d8042002447588e70576009c411802b003e0d9c0858007073a0e9419b837300ea166c2ff8b4b05ad00a6477800911d6239c00f83670216008401440258b4e1fca010c0570386239c00488eb003e0d9c01e82f300e623a453283d107b223bc42383190042009447988db01961252039c2f3000e0c4c1b988ef07a6211c0128068807b239c3d086af06162d2c479837305de129c47a859f03ae0744472876b11a5009600488eb022e34740d14021800e07240e588e514f623d200fc8e700420024475802506ca23a41b488f5007a23bc0138823003e34042c185fd07820aec19282d6807b23bc17988e7060e01ca012c8e7007a23d401088ef004a0bcc17b830711d201ce4d688f2804b00f447a802511ca042401088ef11e2009c4118007003e01d403981cf17a6046c43180e7013d00f601e88e680e72794680403d804a23940eb8109004200a4477403586821f5a014c30900ea27940c3402591e200244758007024200941ba8b1311a6269c26f88f4804b008447788ed11e2002447580271046009447488e7067202e419c8d14804b001c4d388f502420024475837f1626137c469402191e2008401482fd11e200940038034805323c4357802585e60024475802111d20d940138823000e239c0128375063223cc03a8a65147a12542c081f50c12070c034811b023e218c42380e7020d0096473800911d6008447488ed00fa0ce46a385c90b11008600488eb000e239c01088ed00fa00941798d470b1217cc691402586fe0ba4003802700423394014402186fe115c5204009804e208c012887900121f9407681291b3a00243f28879004e208c076812911ce00ac0128103066e2d2c059400990f201cc478810b00420d2c4768073007a0394010834b11da21e403988f108960d8403e8337013200241c4407380e623a443c8027104626ac6b782f310c6227420089b8807b21e403e88f1007a112c093407390f200841a588ed066e239c0478863020a032406b808900e6001c0e18069024223940e781c911b6068449d818881af009c43c808f10c60414044807300420d2c476833711ce001c5c280fb04ca03240e18069024223940eb81cf132623d2064c2f506be15e2047c08900420d3401287a1011e03d42ad84590551023e03980070112046c034840d17b2279c006804f0522035a044c021069623b443c807d004e208c478803d0216112c09380e7011e218a039c021069623b443c807d004e208c1bd832b11e200f4085844b024e0394073886307b22fa4423402190f2239c04488ed00fa01cc1bc837b11d223c401e82f50216112c09380e5004101ce087808911da21e40138823013201cc474899b16c2100411a4073811223b41af88e70572043c216887900fa009c411802b0646351c53285810b6614bc0398445089a0aa4431808d020a039c0648a770aee26041d7820b08da194a039c08911da239c6a385870b8e0d7c087887900fa009c411800700e601a40e1812510c610341994125820a039c531410f90f20224476807d11ce23c4085844b007a049c0728305004100f601e88e68133239c17982f5135623a2044c8790206009201cc40106690096012808911e1009601388230132218c01280e710f1009601287e5021e04940268038824b009c01287e5021e239c00388230132218c0468337069623b4092804f01ca23bc51d85a90b0e351a092c027104623bc1e0802b060600c444a8d470b0617f40a682da821f043c0088c66821f239c204837b004e208c04c8863011a00943f288ef000e1e8402880e51476168c2d9833305921004064810d021e211c54588e4813323bc04488f10132211c1ea8d6f11d1026604488f1023610341bd800701321fbc6428c58817317fc30a82fa807323bc013882311ce0f3c1e0870a804b23bc01388230072009443c806f01da022447880b910c6239c1e08125108e173422282a8824b10340928d16817321e4013882301da02e44774089864623bc47580271046007c0ca808911d9068e0138823022e08d443c419591de001c1b881950746009c411801f066e0d2c3f288e7061202cc0768878832b23bc0ca839511ce067618486ae832b23bc1e88c0511d104a64768aa111cd00a601483f6824b35a43f7410386e2009c411800700ea) (ReplayFast.packedGroup 6 0x230a128c2cb1991093e36c84c30dad092e483816f126908d618686ae83c30784123408d811a05e40b987dc841b14944c341e1988e2a220becb3b0d39052602f8a30821b1f2c18487d081e32f2c58b40e791f60c2417f88f681571d2c174400b97be299c65488730156216c005807101e2153a055cca910e615b400583db00e2075c0a180ab0cea31042a7409f84c630c41478c2f180e046c354856280a301c4353403f819e0f72005cca9007e002a016ca0d0d39002e005817d013d002e04f80e7001621cc533400b813e0f6c038800b03ae0f3c0a180a50bca087a005c00b083a1df2005c0e7013e0434005887303c201c429685350cb2190431b854d0de60524346400b83c201c4296809f00a214d432c83db0cae145431b8b8b005a11a432081490d66144c106833f0015078604f80710d9214b429a86590bba0f6c0eb81d58286325a04fc6bd083a106c3b781d501ce0f6c2988bd70d8a13d461a809e83ab01c40ea83bf0d2507562428469021a153403881d50a5a14d44c886590286190427241d580e213c4395410d9a9a04320bec0e700e214b41f385350cb218dc5c581430d5a21cc357410d821a0f6c1f0817d083e1e0c20f84c703c21e3a0bec70b098e078438b410d819e039e07386c107b62bec09540e782560f6c57d812b01ce0f6c09580710d8e107429685350d6a19645db83cf0bba281405280d1141a1d32073c3db0a62106457d87c2804b1cb409b4007872a15b4231839512d210ec11a83f3072a357428d859d0a3e227c3cb84d7004a001c0734025804a20ca073c51b0482088c3128157003e200a012c24f170a1f6a003c51b0ada033c222805f00d61fa431a850702fa1dac110884f1066254c0038867110e255c08680e703aa009211ac24b046a0e542ac83f31209092e2b682350aae261c26b8395081d08d61ca859d0ada08d41258a7d09f21cec01382851a35093e0ab89d31179092e1ca856d049610ec231424b872a08d42ce824b0f2e135c3d18241050a045c0ab89d30f3d092e2b680690f2e135c3d18241050a2d5c5e642358a4a0e542b683f30467261c18d4231903205d40b78816845f129c1238b7e83bb077c0ee421782d605e446c42038cf21a2c091869483f7248c0b7800683eb282c3a641f38ee61bba0f8c1b301ee309a0f0c6ed13ee00cc38041d793ee01520e8cb5505e60b420e7c2951a35072e1f98c7a838f274c59d41c393a6282a05cc889017106e655484f7162e123a093cc35024d06be28c84bc8167007405941a584d632b208bc575022d068e36886ee8343033c59c419588ee2e6a0c3c46f139505f608c8250825331b42f6412793721102092c5170505047e111897c822f017430f411386ee335a087c0a9075a03141198c630bd5042e27a8026820f133463241058ad61a8a081c26104fe312c10780ff98e21d4207dcafb184a2bd207ac83d060a20da078c1430d5903be61580ed8482044a06cc8310a8220ea067c7130c7203b40778761161614145798cf101e2148406780d881e333c4579870701e21d8467880ed1616141421b856d0aca16b431f89750232155c2cb40f18ec22bcc21b8ae701de33c458585050ada159420a811913160fea076c7611616141421b856d0aca03b45738415023233c44c580f081db1d840768527086e2c2c2b6856515e616b45b280f519e219d40ff87070eea301c31f8975180a2d7c110822d1792156c2438b6a81eb1d84076846f0922328c05a40ed8ec22c2c282877519e2262c07680f181de243a076c4370ada1d8458585050eea301c6788bb10b5a18fc5af89d101062bcc07684130a520ec44b286f5101903be3b08af301de133458584a90a821dd42828cf1176216b421b806901da1c8c2088c090dde2daa077c761086e15b458585050eea33c45d8870515e60fcc2928565138608841138859097103b60428cf081b3262c57a83fa81af230435740c98daa1aba05cc88f05f2222a03fc2631631013e02783f10db5013e1ed80b90a5a032403f86d700e214cc32c86610b7e18c410780d70d12013c36583b115ea1d9405280d901de06e402a86a5063213d41ac803d0ed9036634483db014a0f1c07786a504c209f406c404f8a5a14cc32c8627009e0e9c4c186b906761fb206bc0c907b602e403f86d700e2099416f8a030286338457a86cb191e18a203fc3db0a5a02e403885330cb21904313863701920bcc1de807f16061db40be80c30c462e2c50f802d0286138c19b86ac80ff0f6c29680b900e214cc33086310192090c1f686a501ae1a24468842508a6115429b85f5086210cc03f81c91491035e1ed852d017201c429986590c8218dc23d81d309e21a5c3798b9d0d71032629683db01ae1b5c0648aee81af1a7429683db00e228e45a08143014a0b8448f40c98d3a14b41ed80710a72078432b40b987da1b4a04ecc17051e083c5c1809d029d02c62668542815735741f680331581027e1ca8904813313dc5cb40738b76017c0f28072811f14841da87ae811b1f840b587ea8113083c2e9407d89e615f2039cc851829015e214850a806b03f4280808300690146038898e809f14b403883a707ca0e14191862e807f0f6c57d403d805e024c07880b0803f296c00f402b84d6013407f840480530a3c3a8402782ae009c39a82410051009e0158027029a3234240402b80e2))) (q (ReplayFast.packedGroup 6 0x1be207fcd310a6215bc08185ad022e1b8407f846507f602ac2074117820616b414382850eea045c03441778b5a0a1c13f8c43022e28b2029ccff03fa014a081cd310d5e00fc298856f050a2f3413b81031216086c683823d02ee0fac146421b8ade00fc6988103050a0a1c14841038436040a148c6af07d614c44858607051b0ff4145c07119861a7213bcb33181600fc13b40ff8b5a0a1c1cc8bb100a710f43ea403f81fe00fc15b86590bba014a07fc27f0f4e098406785310ade16942b180711606083c4f18029001603fc0c28291095e14a41fc87a484bb282c4b8421d843a13b436e421d841630fc37186510dcd00fe2b7821d007e19d4068830c83af082410c403f83ae1f6c03881d70a6200fc10e814317c9096629880490581087629380550ade13d40eb8531007e123c239846f043a0a142b182ad198a2eac44d421d819e0fe20ebc0cf0a6215bc4d9821d00aa075c5098b990d3613d44298cd306320d64613805f050a18d210ec3b1183626cc2938c3283ab14bc24641bf852e290c2b2419985be280a0b6c4cd139d02fe3408564815f0a5c05f814e80fb0bfc3574059806630ca029c1c30d39012615b86590bba149c2378049041e148c05780590322014c0cc80550286087c052817f16e20adc32d807102da01f438180570edd066610e805388de066463580590322014c0df4199809211bc1078a030286328c02c8191020601c412e895b098e153a02cc0490a4e11bc1078523033201640a0c14110dd0166029804908de083c0cc8a030286328c03885310206075412e825909ce016212ec46f140614c4132824105f6058c50a42598dca153a02cc059091106660cc821d814207560298c6d037f0124081853100b3090402c41998142014c02480af0a4e11bc1078523056e196430e85dd00e201540a1821f014a06642868c6100ae275c56c83bb16e21b7a0ccc42716e206fa02cc05905f5028623783030092149c10781410772098c27b852300a6028408a81d503320874146828b13122ec412e8a2b06b10876131820f04b20c1c537414182a205020eac11504c613dc293820f0a460a3c6188259131229141a840a180a61abc23783030092149c107805502a2014c27b85230a6207543b680a1128e166414c41d588de0124293820f00a613dc29189cf04c614c410e84ab053209040ea429987ea246210ec04904c600a20eac6d51742125a057c3db08de0adc32c85dd015e075450140af80a61812024c04909ea11bc15b86590bba02bc5ed8a0a815f012405781150e36051c15b86590bba0bf2024c2b70cb2177402480550286282c3a24049856e19642ee80550286282c02480530c3a1d1c4e086ae815f012415b86590bba087402a8143015d087627a846f17b6012415b86590bba02be5058792809311bc15b86590bba280c0a18049015e086410f8209014a328c37682b70cb217740a18a0b00e225c41874049809202be2378a0302a20adc32c85dd028621bc2378527015e148a024c053056e19642ee846f1406050c298821d13ae203c56c80af009200645e8816309ea203c4eb8bf7008611bc6358527079a271431789c70eee0ddc1d28d1905c9087600582b70cb217742378a030286282c4b8821d09d6143210ecca3015f1484104821c80a711bc15b86590bba01c42988c351406344414c8b4509ce0c5c18f80530a420844575815480a72d142ac846f00f230d46518765076a014c12080af06110c7e5018143141608641048ca3061f1bac2a742999a220a642378a0300f230d4186820f0eca0c3c4eb8ad907760c7c4df80d509de0adc32c871d0c650c7e2ac8b44862f01e46888a27061f083c13e826101fd0c3615b86590bba050c17e42998532289c03c430995b2275c0aa8cc902c607aa183ca2b06ad0c0e0a98d0300a90bf6505869c85cb1bb4120804919a90b8606e8c0f01bd08ae293867a824f08ac24b407988de133c17084890ab22a5403c81ad109101e623784cf0912156403c8a9505c234942a8891300e230d40b189d70c3206b40aa892100621fc41728925024e16ac19842e586821e0203cc4cf05ca01e417e846f097234942448abb0ab2270c4958a950c310bf6267831d05cb133c17284b308de3494424895d04010b962678bb9099e11bc25b8c35180a133c2378d25115a245203cc07908de280c2678c35097234944a1831d15761e6c4568b470ff6275c6048727129d01e62678c3505ca0b8c17e895305e611ec4a18331004601e4309894e85fb0c4c005895485f711bc1078527199501665b184ab04021abc4918b631089000602c800100161a6217bc43b0381046608c811b17e90bd62a086d48197032c40942db8c8e24ca16cc23f050a0b2216bc4a904750b46003887301690b3e038872f09e21e3a166c53100fd03be0778b98859715b42938a0300aa147c23887ab19061c7a0d8c0d103610b262b585650e7e22ec11d42c19856135a12fc7b106361aba12dc775179a0a145998c0b0aea0984581820f18522f4c08b825e81bf037c06e800d04b500ae052802a837306e44eb42bd830a21ba15dc89319b10ade038875c84b3148c12c89bd01420eea157c22117a90aa61358100853b033c62b429189523312141c531004d096e62d86b704b509c627c84ba842b006410a89b484ab30640ad413f827e0a3c2b1425382d6) (q (ReplayFast.packedGroup 6 0xf1c081c073186503fe27a8c2b17320b7c09b40ef805e13d45d1402f813e00bc5e68026813f2d3c1d983f1005e0c8418d84d115122dfa017c073005e2d3c1f8852119060d442a88c47046500be01780ff10e60a04253831b10e6027a017c109020601cc0178241004e03bc61a808f186504261e6851d0a42042c24c40ff81fe0c744dc862f004d040e43b802681ff01cc07f8321063a0f1c4dc838106a20d4c56b8551005e2adc08b850708ea1efc64c40ff879a339429083b5063a330425981ea81db14845888cc881d30c4c48b40bd8cca02f406040df81da2bd205fc3cd01da029e0398263041e30bc15e852281430e04528407b8dde0ba2039c5290a4a007c36d405781d200ea012c0b5116a074440d401f80f6037c03880a1003e015c15b86630bee14c403d80010ea6007c3c28123053e0a840e4865f0c7a19642ee865700e202fc053878908d607dc4d0852b0dee1d1c505814b04e634240a28169093a127c27f82bf13e5007e00f870b00f6007c15b86590bba01c405f812b004a01cc10e863280e702fc147820f01fe158c009863500e6346a07fc0010a62154c1208c1e804b007c15b86570cb202fc012802984c61c2408f8028804b177407f8143004a119c37881d50e3103fe50586f080af002c02b40bf809202fa06fc0710256193a050c07b00e2007c3678102803f01ec05082b70cb204ac00f80710ba22eea00fc12b003e18ca050c07b0a620f74000853101be03fc05086f681ff01ec095807103a62eea06fc07b056e19642ee812b017e045402a8143017618ca05fc07b02560adc32c81d30c6501ee067807b01be1dd407f81090aaa146c05f869f023a0a5408d8068823b09ac3ba856d0cea158c00986351a36079413c8c030181042606f807b0ada03fc3ba86750e760424033811b88761de2084c0df00f6033c3ba80bf0d3e15b4000853100d2192414a81e9193d03fe3ba856d019e27ec2d680bf0d41037e03d856d056e196431380df180e0994618842d018603fc20380cf0d9503fe03d80df04ca01c42b680cf090a042457682cf09e2106c3c340df856e033c00080df01fe0cdc084811b02761d5208dc2b7083604ec3a941098e56106c39740ff81be033c24240df81fe042415b86590bba01c402a814301bd042615b865902121c6c2768632821303fc27a852d056e19642ee8a0b028618cc32b8c5f07561bf468440ff80020a0a03dc2b70cb2033c03d80ff0e1634843c140ff80f60adc32c80cf19de1b2a03dc07b09da1cac57886e881bf09742a740d18f321fd433e407b801601ea05dca0b135d01ee00080cf056e196c038853100f6028405d8741019e0b1c16540bb8a62138405d857c80f7033c15b86590a6201ec42d84e10c6501ee03d80cd05a101ee298856d04f6033405f856d019e242c3ba8071032214c4383839507220e645d88a6109aa192414a81c11986257c13c8891021224e403d872903f103362d6856d13f613e43ba80cf13a22ec40228ad506a902fe00082cc80b7083c224405185ea2302003c2d9000e2cca01fcc1d124d001e0038b4909522f32003c23f050a08ea000c00713660002012c53100aa0b04471401f987a0fa462f4001800e014402d800104b2122a000c0bf007e001c0288a1300b600942b7801f02ba242c038853108de302c1428bcd01be18d413c82cb00be136c41f83fb000102fe0038051142600fc02d80b5004b13d434d8a03004a247a02dc00700a2284c56c805b147e1bb202dc9d7000e014427a8527007e225c0aa803117ed0146003805100aa050c0388c0b050a2f34024805b001609e45c787db17c9016e0038049050a01542b78635179a2ccc14281e913ae2b64511852118323322028c03f00b610ac620805080b700fc0038055003e25641348ad916662a5413a811d000e015458b8821040e03e200fc0070a4e06c2009c5650706158a003c00704d200fc2b78c0b050a2ccc5e68013171e096c3ba811719fe007c370401381a2004c0038b33050a302c01f856f00b6352c08d8b95019a2f2c58b8207017d03465998007179a0a146058269007e15bc37080d100b6045c00fc269149e007c4e48043143a09d2009cbcd000e00fc00980ff01a2264c08ecbcd050a15bc02d8a4f1aca020415240ff8a522ccc134803f0ade1d8c39280cd023606d407e4013903e001e009800701bf00fc1404013800e03fc2b78285179a18d4168856f0dc2099c08b4007850a00fc2b78565002610f40038c8d056e19643608632800f15bc005807104ce14e432c85dd000e1ab426580df0fb6308a06fc0710205001e2b78565002610f4143800713ea15bc0a1800b00e214e432c85dd0ac6001c01f890b01fe037c52f81d7037d037e298828b013f013c1fc40138ade158c2b2828700e200fc07f875f0bb2002c1ff85390cb2040c3ed814d1509001e01f826104fe027c003828718861f0408d82e0800f027c13f826101fe00fc3e086e1023a037c06e84b5002606240038566823b027c13f82610ade047204fc56f007e062c0bb809e8317098401f856f0ed21c3a07fc0ff1799040e38b80570f0d03fe07f810304ce15bc08b8c0b0a0d045e0ef818a820734c42988071020632ac1f1815713a62332081c0ff179a302c13c80ff0ade25cc69886af12c61b8414280ff0ade00fc3ba8b330d5e14c415a82b30ab2) (ReplayFast.packedGroup 6 0x2a445ba80330a8e055c10081cb0d5e275c2b880b1155e2b34025848714c210ec02983a100be27840b780e680a7033c5fb404b8066055c0e585710162033c01881030fee097c57b8083037607c41e7817e806715c402580910096014c3358b75010e02145bf8bd50242033c03d8227156210b421d86ef13522b140198bc503c607b2019cbcb0dde12fc36586af016600cc1e783bb0132037406840b382b600f40d784d8810f012c03d85710cea033c27b80b31216072c3578053016205c40a98701016a021a042c07b0096014c5ba80cf0ae2021405881cb09ee19d40a88153090602cc48586af02e22fe4115808790021a22042c0850abe01ec21e842d00a62dd402584fd097e033c2b886ef133e021c35784d90ebe0e6406980cf019503461e4810c81972f2c06e86ef0d96032c06887c9075204da069c26b16ba00bc63c81a718b5034636580dd098e032c3e48033042a216c068877d0f8a1d12068c3270cd1032e381862b0e2d021e042843d0096014c5ba807b0dde267c0678571188e2f1419780870066052a043c07b0096014c1ca8571188e033c3658d5d01320624082869d021e1b0a042c0530ae2118203dc07b00a6012c5ba80850dde021c0508b7e810f15c40f040858ae202c40e587f680f7097c029c3ef0096014c2b8809101320fcc22b807b16fe0ddc35780870a82297c06583a1010a07ea065c70700a502661358ce8810f05a4029845717820fcc1f787071386089c05a8d2b019620a203dcb7f0fee29744d684ad1a4a1bba029c3f300a61fdc04c804b07e6014c3fb85ad00f5014e1f980d28097012c02980850102021c1f980d109f2164c06940d1810e0fbc1f9804b00a60204042806100ba04fc4d582e9002a2fc43ff83f30d5e0fbc06780dd0306150406841838fb603d209fc08707e61abc0258053010a0142069c0510d5d021e0258053010a2a42029c04b00a615c4032843b0196118a029c1dd00d2014c50b404b8ae2012c0db808701a62dfc55f804b036e021c0698a6114aa060c2ce87070741034e067843d05ed021e069839b010e2dd402581b700be0174030866b14c204fc0828571030e201c5ea41878576136209fc571030e062c2af8227035e04fa0c5cbd5094212a4091823c830f033c1088221049a2d9a069c969010f062c1f78061009606dc067808708ae2f0406981a5127a02d436587990f9e061c0c4418b87321ed20c4c6850cfe0f0c33e410d816a0434342867f08fe19f20c1c0691626322a07acd5901e905a61f787da8097012c2b88169008a1c1c2ce8463087601a40c1864903d2200a0c1c54113a21d6c164416980960fcc2b8816508c610ec35780510fee27ec35780510fee04740b488a102ef15042558b6a82d3141c2538d07100505961f98457010625ac1d0415d87e615c44e886af09b225cc460404b94c210f421d815d00be27442b88a61087610f40ae805f0096033c0e08405053a011c33a8b7509b22a4418a814b8276052a0aec06901062a42039c8571135012e530843b087a033c2b884651a26020c034807305e60e84025870113a20bcc335854708be057409382291162126c566829b07be226a0aec2f308be15c40a5c251039d01ce530843d087615c4232808300d22dd435784d3188e0c54324813b03d22102015ca0b141a050c015405980e6016202dc07300b505160398cbe827f01cc09f413980e604e209dc0730e7504de03986f4826701cc4de412980e624a2091c073113d047e03987bc823b01cc2cf411b80e6368208bc073095d042e0398b30821301cc5d640ff80e634f207bc073132d03be0398cb681db01cc64040e980e61efa059c07315c9027e0398b08812301cc0da403d80e604ca017c0730ab500660398522801f0064048803d001e1d9c013400f807a00640178091072e027c013872d1a9e0fc4613800f188e15445fb400f813e00bc01e80910032009c5a783b50a42353c0078397071e22ec013875b029d00f6048803c813f024404f803d8fb2090401e409f803200bc04882f3004e353c5a78157004e03941008337033615ac04f80f713a6211405987de813f01cc2ad8ca7069e1bfc4dd4091900a000436d404d82ae200a01ecc35005e04a418c83c9011e27da00cc02f072a0e3c1cb83bd066e0bcc01e809107e20c4c18c824102521c5400c80e5009a027c3cb894312921fec15c85b8813f065407482d316990066120871502521cb404f819501d203b402580ef003103b60ca824102522b1416981b70c9a2ffc1e640e98b6a2ab204fc2410f2e2344443409195f602445db8a04812309c4380403d80e61892017c02f09f200f448280e907e20c7426b89b300e600bc01e84f906b224141f880e9063a135c459804b170a224c0c1809110de1cb4076890c807b027c61a802f09f20d640258a75170a1cb4076870107e226e419a831d00ce01941be80bd02160f1c01e810901fe1db4120410b879a1ddc536410980e60f1c007818f01fe09041338bab037903fe0398239094a32ea04fc073186a00bc27c8359008a012c53a8b8515ea0ec43b38ccf06560cb43df8019012213ec5e5809f048203be3ad8164813f099c14484cb046e08f41558bdd0df500be017804f15f500be03980ef013e00bc61a84f510ee18bc482833500ce019405e80ff13c204241e6872117060a8c12041098062)))) (q (q (ReplayFast.packedGroup 6 0x17bc02b87f8807f000401589c309a230740ba88bb025e22e2015c02b12a2067449f402b819600fc01540cb87ee00fe01f80a7019100fe00083ef007e01cc4e180c9011300042b589ad009615842b182e7019500fe00089c30002001c064853b127e043405a8c5d01120bbc0338061165a081401f40898002133408380f70111043600080c9078e029c26684ab01fe1c32053c7f7000100ae0008107014e20c40158770820f001c4228a0e814f000405a8bf10ae219d407b893f01120fcc64d845d1512097a015c00107e600ac053892680573074083817b02ea019c4a9802b1171041e60e817b12a6032425582ee814f001c00080a507ee080405380010ae21f6c33a8106814f2c040b4402b8b22029a013c00107b6009c2a0802b01022202070c0070fb60382083c089127d03ee00083db063232ba004c0090001001e003800081eb18b400040e798920e72071c8cb00f6230a059c08112ed010605980e3008201ec4b3840310d1038e020807b12d902ce435813d01650386468880a81bf03b412f40dd93a625e206ac2f104bd034e5a8800081a3002c08f807280a7002c02940cf81c20172066c4f7139d004e0098ab88197048455c4021845a008205fcd9f05d102ee4888a348173147c25b8381179102ce436897f080625ea053c93f01022512051ccc90031024e0498d32811316c416a40638ad62fd4644863500c62ae2043c00b079502161ba8ab8806f0bcc01b408185f21aba03fc3010d5d01ee18586ae80e30b74357406988020eea02fc40101c5017620b86ca80ab102c365405181aa1b2a025c4d1045d01262b5820c8087002414940338fee0fdc12f402b91061504446402781721aba012c74d0e622cea00fc5eb0e99000600086da80170ec43654001803e002c0158025000214c4013826b006615b45ac804b019e1b2c2b680f7056e196c32b84e900ba33f44e887430ef60142019c4e90f21002e015802509d21e4400f802b0a620004013800b056e1964038856d019e00cc00784f913ba1374021811308761582021c0cf008603343ba856d00d219240ef81e909fa01244f4870711ad01260d981d880870184022839913d100ce274885b054e18ca015c01f005600cc0a180850086007c15b86590bba14c402580bb14161a3c3194043810a007c01580330286203c00582b70cb2177460884c718822b7a019c53101021ab2015c025003e0004298803300560662019c2df014e09040f3402b8286007c15b86590bba000429881f50ada012433a8241011e30640814025856e19642ee801f000214c402f8025009201fc02a8143005602ec02a8143003e0adc32d8071153203ec365402b82a2083c13180330085009602f807b0056007c00582b70cb20ef403884e9004a1d3c31989f910b500ae15b86590bd21774274842308321b2c626877d00561d3a03dc4e90e2e13a400f800b056e198431883bd00e2021c22980250a5a10bc3a7807b13b5021e00084e90eb1017e0008531004e0adc32d801f010a0154620880f00bd021600f800100fd020627a800f119d01fe00784f50a621abc0388049104e136c120894a80f70294039caf50d95017602e869e80bf2a64365405388221b2a028c52d032d009601286d68097000403f4025804a13dc107804b020a05b43b2404b803e1e2a021c257014e0a3c16f80888067037c0534025804a098c0198b0304fa2cbc3a84033804a0414012803310de02fa019c4f704c6083c0a88185189e2c0c1584025841e05043b24021894a0062004c00907e61abc0108051004a002402583f30066091c00b80110086270c0aa88031442089c5ea40438012012c1f982470022005c54380250066150426684ab02b22daa012c1dd009610f421d80690102002401083f30d5e0fbc0198051150e091c00b801500222fc402980f9004a01cc0aa8106804b00241f7804b07e600843578051150e010c0198541099a055c4e980248087010c02f8009004201ec27a815c80f7002401083f30d5e0d444d58050809b028c574404380120fbc010804b087610f40678069009a010c1a9864b17e226a2026c04b087a10ec034804d00f600242a0804b00420fcc357803302ae021454389ab06a602040bb408582ae274c45b407b809a00241f7802107e61abc019807382ae02d407a8b5513a6132446583051189013627a8009009600841f986af172e2a1c028404b804215c4231402180120fbc01980cf08ae2f045bf802100962fc44d2804d01de006458b8221045a2daa026c00908ae2f04067804b07de2fc44d2803316fe00841bb851f00e601ec2508117009901ee004845716fe0ddc3e740738a3e1d943e740358ab200d2025c04b00661a5a025c04b0012115c5e0826f0ae201cc603869d02ca03e40618147140101ce3838008809700241f787db0012115c2b8804b180e00b2025c0cf00120fbc1ed86cb0bc6188459a86c280430a140ff40098cd62dd42b88073001202144b9400980e600cc2a382010cd61dd40258b75019e1b2c2b884d3188e0834290821104460894110820f161a0f240c689d30d3a211400486c3021e0082039c0330a8e08043ba804b16ea15c412f80730d5e134c623839b072601ec09d8840810b16b425382af023901ee45d816100d101ce3358b7500e6049c11382230316346a029c0cf023206846b480dc8097) (q (ReplayFast.packedGroup 6 0xda010c0df06ee0432009c11304f1004600980d8801f0354007813101b20b5c045400f852e018c03f80c1051e0024036807d00420324008839d0e5a003c032891b185623fc03b400f8012018c01080c9052e035400785210016253404280de8043018c06a80a700960ecc007401180c60a54004806d01920e7407b801100f60192008c06d020e006a007c06d020e018c14b807f01aa0024010800f0022012c05d875f15d6009a007c0d5004203a403681070012056c03a807f051e018c06a8009019202244d58073001e033a03fc063001a00541da80a300fa2a041e6407d81aa1e3409240638012018a037c37701bd00de28786d68037015c037400f81f6019c06484ab006e03fc00780f7003501ee16f88a7022a27844eb808f17de350a030cc4102f9006e1c3801a804f018403d806101f6013c67282e900f2009a03dc0fb009e064c32682e9019201d607a8b6a80df055c4e9810f115101a6237806718d5019626c80d480c70fdc07d4041826e01a2015c057021e008e011819d010204ba011c92d00fa24ba007c05716d500160078063000a01fc011807504be129c09f8560800b006c0078063000a01fc01f83c700f6010401180e90a3e02540378c39017202ac029802b01c5014e0dc8254808326ac04f811d0032091c03280530f5a024c0204063801e00241fb806280df088c08d4063800a003c03f802300ea02c412f84ab01e212fc031806e80ff003c002807f027a097a03fc01b000a003c01f807f150e0bb4321801500220b1416180b705de036c029806500be010203fc01b007e01ee03f807b016501fe4b7807f12c104fe12f83c906fe148408e413d8f9a2fc41764063833a0c44031406f84a623e2011c00f003601bc011823480c7006c465803f119100060318000806700cc000413783ba0002057c0af0001001e003868682630b24000412f85b60002096c1e10001012e0258000816302c4000404980920002093cc47000104860038202813b0274000411f829e000208cc0070bdd045e00381ac8227001c4c2411190a20002087c007108904363e780008213001c50b410792260002021c04300010416003867081f719ac00040f399120002077cc55000103ae63d800081bf2dfc00040db982e000206ccbf5000103564e1800081a32dd400040cd800e2ab2065c9df0001022e5ea800080ef001c13640758a860002037c53d000101b62b5800080d3001c1024067899a000202bc007040101462698000807f150400040378a760002011c53f0001003e0008005004600dc007803f00ae014432687d90169014600081ab04d6019c02880f080cf00043ec8ce880af00ac44c8173119500fe0038201001f003c01b88df004605cc49b40378002008c0078005006e076c01f816718ba01461f88320807f006c0028023001e00dc1138163007e00042ac8553171a27644ef80b504ca03cc3db89d30d3a218445f8245114900fe0118005001e00dc00d80070002347c11181db040217bc190831d0a7e0fc417184b1023602d409580ef1a1a2664034885b14b203f4028869c806f24dc0bc88af10aa04bc50381a309ee2d1402b831c8047000400780050036150426984d1004600dc42a803f13a622ba01fc007130a076c0b3801701a900de0008007003613442a088df130a00dc29080de806f000426980ff13a62262011c16b097e008c10f85e10c762e2a011c00109a61b5a007c16f000a00dc01f80010fb2006c42a8ad3026223540e2815703220fc45e586ef001e01dc0f7817b121214f426880ff01a2024448e88f90d061f9c0f082f1004624041a0824b06b610d44fe403f806e00140bd81751196019c00b803e80cf0004268801b0a7a0fc41e484c51239015e178806702cd00de01b8057007f000400d817b02ea232c44c854109a2059c111803f04bd015e62e8004806f00140f7817b003600dc484831d10aa281c05a84f7044609ac5a28cb3007f019c07640378002134c07840058002022c02b803f09a200dc0028824806f1ff4000400580da0004003808b00ea064402b803f09a2134c50b819f03562cac4158005104a04b40e68bcb102201bc4a080370b02160c2e7858d030200ec12180e501b603aa045c0070002015c01f8075103a0644268801b011620b40ee85ef040a00144a0806b02d6209401b81090b06089c082858d17ea00ec00180ea811705d440e4075800e000402b803f09a6080441688c702ae053440e403f800e00fc41e820100e900fe41e8075000e000402b856b007e27ec64d85ef10220aa403cc00711a1011e13580f7020200bc0238b04807f20f403c882d007e093a03cc17b107901d60bd882c80db05bc41640578002015c41e80d9033a20d202bc07b106900fe003803f08de3494100403f800e20f410084f70e7205cc412402b82d605e4484401b800200ac00d88b9007e134c4e9403f92a6006c0bc88b88037000401f802b003613442a4807912a6041c2dd83f1179606444268b17106205ec49381ab0bf61fe200dc03f0b760004015805712a6134c42686ef1796050c01f80c300561ebc290820f199203fc34e801b006220c450087f900da022c08889eb006d015e000803f097e151408385bb049e154409280cd19ba006201fc8650002001c01589c30cd6041c07d81910046221403a80370b06163401f892703ba) (ReplayFast.packedGroup 5 0x32c2818037007200d4073401d8042097a006c003014a001c00683c90a3a1484005809d023e1a7413785eb018a1a22006c003001a1c0200dc085002f04b412f401180060f22003c00f000603440368227011607a42548634800b0f3c001c00f007e0024002804f0006004402b801700860074003815709ea013c004814302560182003c157000e006a00ec00f007e0014008805700060c740138802802f02d403281210d222022008c06d002e00a41478c070f8e098c43f808b0022015402d40178012007403c801f003a01b400b81a9022e00ba00bc00f000a013c05a8016803f003c002801d000600fc004831d004e01e443a401d801e06440018009000a013c095803f00da03dc135831d004a2da40138803021204dc08c877f020200bc07e80a517e2216c602810501861314249801d047a08242ef401d801e000c072803f000a0c740138803008201ac09b8119011a007401d858f0b960024137801f05d6157c1a48015042e057c26f81791205009e00782271a0e022a012c005009e01b40488098802b280434e400799ba2d140244003801e0014027803f00da005400380b5008600941358003100619d40784003801e02d4021822700ea036404b800318fd00960078c5d014a00541c28009025600fc1ed86451006089c06c842d004a11442f1802c804b00243694007801e005400283850012013c09583db00da001c113807501e6036428e842d0062010c00180f901060e8c4cc8027191a199c0124031800a013c0048079001e005400bc03f0fb6202200ac1370199001e007803f0012013c40180c70286001c03c800f007e200c021801501e6005c07c85bb047a33a404c85591aa9005e004808300620e8c0888102802b003c01e814304de088411480190d3a280406180f9006201340ad4007818e002428e8521013a02bc0918b830d3a09bc14a8a010186001c07c8a2901060e8c50c806e800f002403c4005801e00fc00483f7000a0e7407a8a45017a001c0398a7f0022021411380df10060ddc0ab83a5032201143f14007801e002407a839d07ee00fc03683c700ea200c063805903e603fc07b8a5d00d223740388006800b003c00483f7007e01b401b80a700ee0ba408e8017002a0ecc162822300f602940c9800500a6200c02b80f7070d01ee01b80a7017e01de281837f01bd0046004806d002101d600782270272022a032c6890d86051c0c885d11319018e05a869d04621f145aa4037801e097c01f80d6804f0144635401b801e097c01f831c801f03ec036800901aa003c02780510036009c07b80e0804f035400780fb00a2013c361885b001204ac25f83db177a))) (q (ReplayFast.packedGroup 4 0x2c00240018002004434e820b04de002c0018013028608642ed85e70d120924043800f000209bc008869d0416004c0a182190bb6179c34482490bc6188400a80c30442012414a82970006002409586c3003202a402e83a9078a1aac12f8a29002d0066007800101de1d6c1108133001204ac008869d0416004c0a182190092000c068806d04be005c38880d3021a120c6ba8018802f000c0688009003a01441ce4013801e00041108049052a08a400380031082033412f4001802e006c009800301a20004028800900da18d40a48032802703640058007000628bc5cf40018016000c00480130002021a009c08b0026000c06880110012001c25f812b0d3a074c03187c502862d544bc401d90b604d200dc007042604a411e401781e6001c036851f037e08f4076813b00060344004806d00a218d40a4825e8023001c00180d1041e0a3c04e80f3011608f428e810b1786026a005c00b0006004407580f100da049c5f88c5d000e11e40a2809d18fa186c00d81b7022604dc06680170219006e001801101d6002c004812b014a323406e4011801e002c5f880b50012000c06884bf00da003401b80f5073a008c07b810e801b000c068806d00961312005c00700060344004806d001a010c05680110a420ecc00581bf0036017c06f80a1003a) (q (ReplayFast.packedGroup 2 0x144006802a800b004434e80070286282c00480050002000c0688111002601441ce803280270024002812b0039001e00480050256004434e80010006004c088800701d600740e140078006001c44d800500121802009c0070006226c00280d10012004c028860080270024002812b00221a7464681c6800b) (ReplayFast.packedGroup 1 0x221a74000800301a2019c25f87c50dad00060028001001601b40238056800b003c00180d1097e001c002815713ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21495 : (runProg 6 (evenMask 217) (s21495,get4 s21495 0) p21495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21495 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7060 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1230 u84 84) u120 120),Z2295,Z3641⟩,⟨⟨(R u71 Z363 71),(R (R (R Z7445 u28 28) u80 80) u98 98),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1584 91),(R Z2582 u58 58),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z7618,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R u4 Z1828 4),(R (R Z2850 u56 56) u63 63),Z5006⟩,⟨(R Z1044 u5 5),(R u71 Z2022 71),Z3351,(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7096,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u91 Z1368 91),(R u62 Z2360 62),Z3713⟩,⟨⟨(R u65 Z431 65),Z7500,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2640,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z7689 u28 28) u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1870 u68 68) u98 98),(R u121 Z2963 121),Z5258⟩,⟨Z1105,(R Z2079 u120 120),Z3390,(R Z6410 u28 28)⟩⟩,⟨⟨⟨Z287,Z7202,Z287,Z287⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u127 Z2443 127),Z3803⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7539 u98 98),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u65 Z1698 65),Z2668,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z859,(R (R Z7744 u28 28) u98 98),Z859,Z859⟩,Z1931,Z3117,Z5535⟩,⟨Z1128,Z2151,Z3469,Z6897⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7315,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1530 126),(R (R Z2503 u80 80) u110 110),Z3863⟩,⟨⟨(R Z650 u69 69),Z7584,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1792,(R (R u53 Z2740 53) u61 61),Z4926⟩,⟨⟨(R u91 Z954 91),(R Z7798 u98 98),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u7 Z1986 7),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z5656⟩,⟨(R u71 Z1167 71),(R u43 Z2245 43),Z3568,Z6957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7071 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1235,Z2332,Z3661⟩,⟨⟨Z387,(R (R Z7461 u80 80) u98 98),Z387,Z387⟩,(R u127 Z1589 127),(R Z2607 u98 98),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z713 7),Z7625,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u4 Z1833 4),(R u57 Z2939 57),Z5014⟩,⟨(R (R Z1072 u69 69) u117 117),Z2052,Z3359,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7105,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1373 91),(R u62 Z2367 62),Z3737⟩,⟨⟨(R u26 Z459 26),(R Z7512 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1643,Z2646,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z7693 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1893 u5 5),(R u126 (R u121 Z2997 121) 126),Z5269⟩,⟨Z1113,Z2083,Z3417,Z6885⟩⟩,⟨⟨⟨Z291,Z7225,Z291,Z291⟩,(R (R Z1470 u30 30) u61 61),Z2461,Z3823⟩,⟨⟨(R Z621 u5 5),Z7557,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1704 65),(R u20 Z2682 20),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z7752 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1953,(R Z3121 u123 123),Z5559⟩,⟨(R u7 Z1137 7),(R (R Z2183 u98 98) u110 110),Z3500,(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7372 u98 98),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u126 Z1542 126),(R u57 (R u53 Z2512 53) 57),Z3873⟩,⟨⟨Z654,(R Z7590 u28 28),Z654,Z654⟩,(R (R Z1813 u67 67) u107 107),(R u62 (R u53 Z2777 53) 62),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7806 u98 98),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1993 7),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z5699 u56 56) u120 120)⟩,⟨(R u71 Z1174 71),Z2254,Z3591,Z6967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7077 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1276 91) 121),(R (R Z2342 u110 110) u125 125),Z3689⟩,⟨⟨(R u65 Z415 65),(R Z7484 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u127 Z1594 127),(R Z2612 u98 98),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z7641,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u4 Z1838 4),(R u57 Z2946 57),(R (R Z5033 u56 56) u120 120)⟩,⟨Z1076,Z2058,Z3376,(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7132 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1381 91),(R u43 Z2406 43),Z3762⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7518,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1655 u80 80),Z2655,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z7714,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1920 u69 69) u117 117),Z3071,Z5292⟩,⟨Z1118,(R u121 Z2115 121),Z3428,Z6889⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7288,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1485,(R Z2475 u64 64),Z3835⟩,⟨⟨Z631,Z7566,Z631,Z631⟩,Z1724,Z2700,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z897,(R Z7759 u28 28),Z897,Z897⟩,(R (R Z1971 u98 98) u110 110),(R u126 Z3201 126),Z5598⟩,⟨(R u7 Z1145 7),(R u43 Z2194 43),Z3521,Z6928⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7398 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1555,(R u121 Z2541 121),Z3877⟩,⟨⟨Z683,(R Z7594 u28 28),Z683,Z683⟩,(R (R Z1817 u67 67) u107 107),(R u62 Z2790 62),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),(R Z7813 u98 98),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2007 71),(R u126 Z3302 126),Z5725⟩,⟨(R u20 Z1183 20),Z2282,Z3611,(R Z6982 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7084,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u62 Z2351 62),Z3696⟩,⟨⟨(R u65 Z424 65),Z7496,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1606,Z2623,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z7669,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1861,(R u121 Z2952 121),(R (R Z5048 u56 56) u120 120)⟩,⟨Z1088,Z2071,Z3384,(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z7158,Z247,Z247⟩,(R (R u91 Z1391 91) u123 123),Z2431,Z3778⟩,⟨⟨(R Z491 u90 90),(R Z7526 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u1 Z1663 1),(R Z2663 u123 123),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z851 65),Z7728,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1925,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5304 u56 56) u120 120)⟩,⟨Z1124,(R u121 Z2128 121),Z3446,(R Z6893 u98 98)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7302 u80 80),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1496 u125 125),Z2486,Z3859⟩,⟨⟨Z644,Z7576,Z644,Z644⟩,Z1735,(R (R Z2715 u84 84) u120 120),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z913 u84 84),(R Z7769 u98 98),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1976 u98 98) u110 110),(R u126 Z3208 126),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u71 Z1158 71),(R u43 Z2207 43),Z3545,(R Z6941 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z7413 u28 28) u80 80),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R (R Z1578 u27 27) u63 63),(R Z2556 u117 117),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z7607 u98 98),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,(R u4 Z1822 4),(R u126 Z2818 126),Z4994⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z7828,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,(R u71 Z2016 71),Z3318,(R (R Z5735 u56 56) u120 120)⟩,⟨(R Z1206 u56 56),(R (R Z2291 u76 76) u107 107),Z3620,(R Z6996 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7061,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1231 u84 84) u120 120),Z2310,Z3642⟩,⟨⟨(R u71 Z364 71),(R (R Z7446 u28 28) u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1585 91),Z2590,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z705,Z7621,Z705,Z705⟩,Z1829,(R u127 Z2868 127),(R (R Z5009 u56 56) u120 120)⟩,⟨Z1051,(R u71 Z2023 71),Z3352,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7097 u28 28),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u91 Z1369 91),(R u62 Z2362 62),Z3715⟩,⟨⟨Z436,Z7501,Z436,Z436⟩,Z1633,Z2642,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z774,(R Z7690 u28 28),Z774,Z774⟩,Z1871,(R (R (R u121 Z2964 121) u123 123) u125 125),Z5260⟩,⟨Z1106,(R Z2080 u120 120),Z3412,(R Z6562 u28 28)⟩⟩,⟨⟨⟨Z288,Z7204,Z288,Z288⟩,Z1447,(R Z2449 u107 107),Z3805⟩,⟨⟨Z599,(R Z7541 u98 98),Z599,Z599⟩,(R u65 Z1700 65),(R u20 Z2670 20),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z864,(R (R Z7746 u28 28) u98 98),Z864,Z864⟩,Z1935,(R Z3118 u123 123),Z5536⟩,⟨Z1129,(R Z2157 u58 58),Z3470,Z6898⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7322 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1535 126),(R (R Z2504 u80 80) u110 110),Z3864⟩,⟨⟨(R Z651 u69 69),Z7586,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1794,(R (R u53 Z2741 53) u61 61),Z4927⟩,⟨⟨(R u91 Z958 91),(R Z7799 u98 98),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u7 Z1987 7),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z5660 u56 56) u120 120)⟩,⟨(R u71 Z1169 71),(R u43 Z2247 43),Z3569,Z6960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z7072 u28 28) u80 80),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u57 (R u26 Z1242 26) 57),Z2334,Z3665⟩,⟨⟨(R u1 Z389 1),(R (R Z7466 u80 80) u98 98),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1590 91),Z2608,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z7628,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u4 Z1834 4),(R u57 Z2940 57),(R (R Z5018 u56 56) u120 120)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2053 u56 56),Z3372,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7113,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1375 91),(R u62 Z2368 62),Z3738⟩,⟨⟨(R Z462 u12 12),Z7513,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1650,Z2649,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z7695 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1899,(R u57 Z3020 57),(R (R Z5274 u56 56) u120 120)⟩,⟨Z1114,(R u57 (R u43 Z2086 43) 57),Z3422,(R Z6886 u80 80)⟩⟩,⟨⟨⟨Z292,Z7246,Z292,Z292⟩,(R (R Z1472 u30 30) u61 61),Z2463,Z3824⟩,⟨⟨(R Z625 u5 5),Z7559,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1706 u98 98),(R u20 Z2686 20),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z7753 u28 28),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,Z1954,Z3123,(R (R Z5563 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),(R Z2186 u98 98),Z3501,(R Z6924 u98 98)⟩⟩,⟨⟨⟨Z334,(R Z7375 u98 98),Z334,Z334⟩,(R u126 Z1546 126),(R u57 (R u53 Z2518 53) 57),Z3874⟩,⟨⟨Z657,(R Z7591 u28 28),Z657,Z657⟩,(R Z1814 u67 67),(R u62 (R u53 Z2780 53) 62),Z4968⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z7808 u98 98),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,(R u7 Z1995 7),(R u127 (R u126 Z3291 126) 127),Z5709⟩,⟨(R u71 Z1175 71),Z2259,Z3593,Z6969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7078 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2344 u110 110) u125 125),Z3690⟩,⟨⟨(R u65 Z418 65),Z7490,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u127 Z1595 127),Z2613,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z7648 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1849,(R u57 Z2947 57),Z5036⟩,⟨Z1077,Z2061,Z3378,(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7135 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1384 91),(R u43 Z2408 43),Z3763⟩,⟨⟨(R Z488 u76 76),Z7520,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1656 u80 80),Z2658,(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z7716,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1921 u69 69) u117 117),(R (R Z3092 u58 58) u64 64),(R (R Z5295 u56 56) u120 120)⟩,⟨Z1119,(R u121 Z2117 121),Z3441,Z6890⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z7297 u28 28) u80 80),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1487,(R Z2477 u64 64),Z3837⟩,⟨⟨Z632,(R Z7568 u28 28),Z632,Z632⟩,Z1726,Z2706,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z909,(R Z7761 u28 28),Z909,Z909⟩,(R (R Z1972 u98 98) u110 110),(R u126 Z3203 126),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u7 Z1146 7),(R u43 Z2196 43),Z3524,(R (R Z6936 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7400 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1556,(R u121 Z2542 121),Z3878⟩,⟨⟨Z684,(R Z7595 u28 28),Z684,Z684⟩,Z1818,(R u62 Z2792 62),Z4980⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R Z7815 u98 98),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,(R u71 Z2010 71),(R u126 Z3303 126),Z5726⟩,⟨(R u20 Z1187 20),Z2285,Z3613,Z6990⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7085 u28 28),Z35,Z35⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u62 Z2354 62),Z3707⟩,⟨⟨(R u65 Z427 65),Z7497,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1614,Z2632,(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),Z7678,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1866 u68 68) u98 98),(R u121 Z2953 121),(R (R Z5232 u56 56) u120 120)⟩,⟨(R Z1098 u30 30),Z2074,Z3385,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7163,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R u91 Z1392 91) u123 123),(R u127 Z2435 127),Z3780⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7527 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u1 Z1666 1),(R Z2664 u123 123),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z7741 u28 28) u98 98),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1927,Z3114,(R (R Z5310 u56 56) u120 120)⟩,⟨Z1125,(R Z2131 u107 107),Z3447,Z6894⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7303 u80 80),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1497 u125 125),Z2497,Z3860⟩,⟨⟨(R Z646 u69 69),(R Z7578 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1738,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7772 u98 98),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1977,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z5650 u56 56) u120 120)⟩,⟨(R u71 Z1161 71),Z2242,Z3563,(R Z6942 u80 80)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7418 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1579 u27 27) u63 63),Z2560,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z7608 u98 98),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,Z1823,(R (R Z2821 u117 117) u120 120),Z5002⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z7835,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,(R u71 Z2018 71),Z3319,Z5738⟩,⟨Z1210,(R (R Z2292 u76 76) u107 107),Z3632,(R Z6999 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7063,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1233 u84 84) u120 120),(R Z2316 u61 61),Z3645⟩,⟨⟨(R u71 Z370 71),(R (R Z7448 u28 28) u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u127 (R u91 Z1586 91) 127),Z2593,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z7623,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u4 Z1831 4),(R u127 Z2869 127),Z5010⟩,⟨Z1054,Z2030,Z3353,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7102,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1370 91),(R u62 Z2364 62),Z3733⟩,⟨⟨Z440,Z7507,Z440,Z440⟩,Z1637,Z2643,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z779 u12 12),(R Z7691 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u53 Z1874 53),(R u126 (R u121 Z2992 121) 126),Z5261⟩,⟨Z1108,(R Z2081 u120 120),Z3413,Z6694⟩⟩,⟨⟨⟨Z289,Z7216,Z289,Z289⟩,Z1461,Z2454,Z3806⟩,⟨⟨Z609,(R Z7544 u98 98),Z609,Z609⟩,(R u65 Z1701 65),(R u20 Z2675 20),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z7749 u28 28),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,Z1936,(R Z3119 u123 123),(R (R Z5539 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),(R Z2159 u58 58),Z3471,Z6899⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7357 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1536 126),(R (R Z2506 u80 80) u110 110),Z3866⟩,⟨⟨Z652,(R Z7588 u28 28),Z652,Z652⟩,Z1797,(R (R u53 Z2744 53) u61 61),Z4929⟩,⟨⟨(R u91 Z961 91),(R Z7801 u98 98),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u7 Z1990 7),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z5665⟩,⟨(R u71 Z1171 71),(R u43 Z2248 43),Z3570,(R Z6961 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7074 u80 80) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u26 Z1245 26) 57),Z2336,Z3668⟩,⟨⟨(R u1 Z392 1),(R Z7470 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u91 Z1591 91),(R Z2610 u98 98),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z7630,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u4 Z1836 4),(R u57 Z2941 57),Z5029⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2055 u56 56),Z3373,(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7123,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1378 91),Z2401,Z3756⟩,⟨⟨Z473,Z7515,Z473,Z473⟩,(R Z1653 u80 80),Z2651,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z7705 u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1902,(R u57 (R u43 Z3021 43) 57),Z5285⟩,⟨Z1115,(R u57 Z2089 57),Z3425,Z6887⟩⟩,⟨⟨⟨Z293,(R Z7252 u28 28),Z293,Z293⟩,Z1475,Z2469,Z3830⟩,⟨⟨Z628,Z7562,Z628,Z628⟩,Z1718,Z2694,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7754 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1960,(R u62 Z3191 62),(R (R Z5569 u56 56) u120 120)⟩,⟨(R u7 Z1141 7),(R (R Z2187 u98 98) u110 110),Z3505,Z6925⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z7390,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R Z1547 u90 90),(R u57 Z2522 57),Z3875⟩,⟨⟨Z663,(R Z7592 u28 28),Z663,Z663⟩,(R (R Z1815 u67 67) u107 107),(R u62 (R u53 Z2781 53) 62),Z4971⟩,⟨⟨(R u20 Z974 20),(R Z7809 u98 98),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u7 Z1996 7),(R u127 (R u126 Z3293 126) 127),Z5710⟩,⟨Z1177,Z2279,Z3606,Z6978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7080 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1279 121),(R (R Z2345 u110 110) u125 125),Z3691⟩,⟨⟨(R u65 Z421 65),(R Z7491 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u127 (R u91 Z1597 91) 127),Z2619,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z7650 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1850,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5039 u56 56) u120 120)⟩,⟨Z1079,Z2067,Z3380,(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z7147 u98 98),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,(R (R u91 Z1389 91) u123 123),(R u43 Z2414 43),Z3775⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z7523 u28 28) u98 98),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R Z1657 u80 80),(R Z2660 u123 123),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z7724,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1923 u69 69) u117 117),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5300 u56 56) u120 120)⟩,⟨Z1121,(R u121 Z2119 121),Z3443,(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7299 u80 80) u98 98),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1490,(R Z2480 u64 64),Z3854⟩,⟨⟨Z635,Z7573,Z635,Z635⟩,Z1729,(R Z2713 u120 120),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7764 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z1974 u110 110),(R u126 Z3204 126),(R (R Z5629 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),(R u43 Z2198 43),Z3528,(R (R Z6938 u80 80) u98 98)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R Z7409 u80 80),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R Z1574 u27 27),(R u121 Z2547 121),Z3879⟩,⟨⟨Z686,(R Z7596 u28 28),Z686,Z686⟩,Z1819,(R u126 Z2815 126),Z4981⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z7823,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,(R u71 Z2012 71),(R u126 Z3306 126),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u20 Z1193 20),(R Z2289 u107 107),Z3616,(R (R Z6993 u28 28) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7090,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u62 Z2356 62),Z3708⟩,⟨⟨(R u65 Z428 65),Z7498,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2635,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z748 71),Z7683,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1867 u68 68) u98 98),(R u121 Z2961 121),Z5236⟩,⟨(R Z1102 u30 30),(R Z2077 u120 120),Z3386,Z6030⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7165,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u91 Z1393 91) u123 123),(R u127 Z2437 127),Z3789⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z7529 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,(R u1 Z1672 1),(R Z2665 u123 123),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z7742 u28 28) u98 98),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1928,Z3115,(R (R Z5529 u56 56) u120 120)⟩,⟨Z1126,Z2136,Z3449,Z6895⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7307,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1498 u125 125),(R Z2501 u110 110),Z3861⟩,⟨⟨(R Z647 u69 69),Z7581,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u43 Z1773 43),(R (R Z2718 u84 84) u120 120),Z4923⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7778,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1981 7),(R u127 Z3245 127),Z5653⟩,⟨(R u71 Z1163 71),(R u43 Z2243 43),Z3564,Z6946⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7421 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1580 91),Z2576,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z7614,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R u4 Z1825 4),Z2825,Z5004⟩,⟨⟨Z1023,Z7844,Z1023,Z1023⟩,(R u71 Z2019 71),Z3321,(R (R Z5740 u56 56) u120 120)⟩,⟨Z1222,(R (R Z2293 u76 76) u107 107),Z3633,Z7032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7064,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1234 u84 84) u120 120),(R Z2318 u61 61),Z3651⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z7451 u28 28) u80 80),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,(R u127 Z1588 127),Z2599,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z7624,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1832,(R (R Z2874 u117 117) u120 120),Z5013⟩,⟨(R Z1070 u69 69),Z2041,Z3355,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7103,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1372 91),(R u62 Z2365 62),Z3735⟩,⟨⟨(R u26 Z446 26),Z7510,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1639,Z2645,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z7692 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u53 Z1879 53),(R u126 (R u121 Z2996 121) 126),(R (R Z5265 u56 56) u120 120)⟩,⟨Z1109,(R Z2082 u120 120),Z3415,Z6884⟩⟩,⟨⟨⟨Z290,(R Z7217 u28 28),Z290,Z290⟩,(R (R Z1469 u30 30) u61 61),Z2459,Z3821⟩,⟨⟨(R Z620 u5 5),Z7548,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1703 65),(R u20 Z2681 20),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7750 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1937,(R Z3120 u123 123),(R (R Z5548 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),Z2166,Z3472,Z6900⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7360 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u126 Z1541 126),Z2507,Z3868⟩,⟨⟨Z653,(R (R Z7589 u28 28) u98 98),Z653,Z653⟩,Z1803,Z2772,Z4932⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7803 u98 98),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1992 7),(R u127 (R Z3261 u125 125) 127),(R (R Z5669 u56 56) u120 120)⟩,⟨(R u71 Z1172 71),(R u43 Z2250 43),Z3589,Z6966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7075 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2339,Z3670⟩,⟨⟨(R u1 Z398 1),(R Z7472 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u127 (R u91 Z1592 91) 127),(R Z2611 u98 98),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z7632,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u4 Z1837 4),(R u57 Z2945 57),Z5030⟩,⟨(R (R Z1075 u69 69) u117 117),Z2057,Z3375,(R (R Z5825 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7126,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1379 91),(R u43 Z2402 43),Z3760⟩,⟨⟨Z484,Z7517,Z484,Z484⟩,Z1654,Z2652,(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z7708 u98 98),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1919 u69 69),(R u57 (R u43 Z3032 43) 57),(R (R Z5289 u56 56) u120 120)⟩,⟨Z1116,(R u57 (R u43 Z2095 43) 57),Z3427,Z6888⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7255 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1484,Z2472,Z3833⟩,⟨⟨Z629,Z7564,Z629,Z629⟩,Z1723,Z2695,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u26 Z882 26),(R Z7757 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,Z1966,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5574 u56 56) u120 120)⟩,⟨(R u7 Z1143 7),(R (R Z2188 u98 98) u110 110),Z3517,Z6927⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7393,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1553,(R u121 Z2535 121),Z3876⟩,⟨⟨(R Z675 u30 30),(R Z7593 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1816 u67 67) u107 107),(R u62 Z2789 62),Z4972⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R Z7810 u98 98),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,(R u7 Z1997 7),(R u127 (R u126 Z3294 126) 127),(R (R Z5714 u56 56) u120 120)⟩,⟨Z1182,Z2280,Z3610,Z6980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7082,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1280 121),(R (R Z2346 u110 110) u125 125),Z3692⟩,⟨⟨(R u65 Z422 65),Z7494,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u127 (R u91 Z1598 91) 127),Z2620,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z7663 u98 98),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1852,(R u121 Z2951 121),(R (R Z5044 u56 56) u120 120)⟩,⟨Z1082,Z2069,Z3382,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z7150 u98 98),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,(R (R u91 Z1390 91) u123 123),(R u127 Z2430 127),Z3776⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7524 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1659,(R Z2661 u123 123),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z7725,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1924,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5301⟩,⟨Z1123,(R u121 Z2126 121),Z3445,Z6892⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7300 u80 80),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1495 u125 125),Z2485,Z3858⟩,⟨⟨Z637,Z7574,Z637,Z637⟩,Z1734,(R (R Z2714 u84 84) u120 120),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7768 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z1975 u98 98) u110 110),(R u126 Z3206 126),(R (R Z5635 u56 56) u120 120)⟩,⟨(R u7 Z1149 7),(R u43 Z2204 43),Z3531,(R Z6939 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),(R Z7412 u80 80),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R Z1577 u63 63),(R u121 Z2548 121),Z3881⟩,⟨⟨Z695,(R Z7605 u98 98),Z695,Z695⟩,Z1820,(R u126 Z2816 126),Z4991⟩,⟨⟨(R u20 Z983 20),Z7825,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u71 Z2013 71),Z3317,Z5732⟩,⟨(R u20 Z1199 20),(R (R Z2290 u76 76) u107 107),Z3619,(R Z6995 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7091,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u62 Z2358 62),Z3712⟩,⟨⟨(R u65 Z430 65),Z7499,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2637,(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z7687,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1868 u68 68) u98 98),(R u121 Z2962 121),(R (R Z5255 u56 56) u120 120)⟩,⟨Z1103,Z2078,Z3388,Z6394⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7168,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1427 91),(R u127 Z2441 127),Z3801⟩,⟨⟨(R u91 Z531 91),Z7534,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u1 Z1674 1),Z2666,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z7743 u28 28) u98 98),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1929,Z3116,Z5534⟩,⟨Z1127,Z2147,Z3452,Z6896⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7309,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1499 u125 125),(R (R Z2502 u80 80) u110 110),Z3862⟩,⟨⟨(R Z649 u69 69),Z7583,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1788 u3 3),(R u53 Z2735 53),Z4925⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7792,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u7 Z1984 7),(R u127 Z3257 127),Z5655⟩,⟨(R u71 Z1165 71),(R u43 Z2244 43),Z3566,Z6948⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7442 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u127 Z1583 127),(R Z2581 u58 58),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z703 u110 110),Z7616,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u4 Z1827 4),(R u53 Z2837 53),Z5005⟩,⟨⟨(R u53 Z1032 53),Z7846,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u71 Z2021 71),Z3326,(R (R Z5744 u56 56) u120 120)⟩,⟨(R Z1229 u84 84),(R Z2294 u76 76),Z3635,(R Z7058 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21495 ok21495)
