import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s36835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 3020202019) (lf 102260353220648) (lf 3020202019) (lf 3020202019)) (node (lf 12175328513094792527882) (lf 15033172054) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355080077512) (lf 7010438364923710062604) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 15704506474) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 7674566191972782178324) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 13422911560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331803290) (lf 1130514567479771162) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162371) (lf 7453223284083444187168) (lf 3162371) (lf 3162371))) (node (node (lf 86321998758028) (lf 8412490002516081475612) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 954873080621727816) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 138001058758704) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162411) (lf 8781650071668893925418) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 1008922871206674472) (lf 6912548903) (lf 6912548903)) (node (lf 13624713357) (lf 136347898544214) (lf 13624713357) (lf 13624713357)) (node (lf 131407411765419) (lf 6272613637970259607564) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 10469212171) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 8634058105779951190060) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1130517865075179532) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 7674728321559367811092) (lf 991351) (lf 991351))) (node (node (lf 1515671) (lf 128652189450326) (lf 1515671) (lf 1515671)) (node (lf 4362592287) (lf 136351925076026) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 1103490771094913056) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 7822320292945868685340) (lf 14966595743) (lf 14966595743)) (node (lf 15369576645) (lf 1026930674659786824) (lf 15369576645) (lf 15369576645)) (node (lf 61029942616103) (lf 134705745166440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424565) (lf 1071961177267748926) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 58826892337187) (lf 1053965465221333032) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 1053962168028708954) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 8560054939110678544396) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 9329164328) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622121) (lf 1035922480751755308) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 1103509461987557396) (lf 6510272597) (lf 6510272597)) (node (lf 9445854497302812360888) (lf 7674638250666331865110) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407194837147) (lf 15033524320) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 1008911876090413120) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 1130507971080994852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 999900283352629284) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 119857237147676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 8634058127770183745620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1130525565549002822) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 1071984267011932264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 8412553061706957799468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 15033417824) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 8781541968785162420236) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1053944574500093959) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189211) (lf 1130514567211335702) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105595) (lf 6272613645666841002010) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521691) (lf 1032203) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620231119008) (lf 1026926276613275712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 1130514568285077542) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 1071957877524906022) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 10470015004) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 1035944470984310868) (lf 5436416069) (lf 5436416069)) (node (lf 57731273269289) (lf 5682263784414951669772) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342663) (lf 8560289158177139441734) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 6778331173) (lf 102263037575208) (lf 6778331173) (lf 6778331173)) (node (lf 14698537163) (lf 1053967664244621398) (lf 14698537163) (lf 14698537163)) (node (lf 61030211084331) (lf 8781325796003048243212) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10537246853) (lf 3539327) (lf 10537246853) (lf 10537246853)) (node (lf 792728653582860428) (lf 116559775957036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 1130484879725854732) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 828753600833699860) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 1008922874092453972) (lf 14295474325) (lf 14295474325)) (node (lf 1414197357163397146) (lf 123157785346106) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6241869853) (lf 1130531060154433562) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 7305658338692754096160) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 774704906270769180) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 13422477384) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134550210374361710628) (lf 1130517867491098672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3326251) (lf 936849889374634032) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 1117009263874179112) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906513037) (lf 123159932829786) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234301610) (lf 7674566187574735667212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302667) (lf 94560953106443) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 12544200348022960848916) (lf 1103466581033435156) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986798679) (lf 8560226080294565445652) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515681) (lf 1008926172627337306) (lf 1515681) (lf 1515681)) (node (lf 4228341791) (lf 900825484362317888) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195727) (lf 1130517866417356832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 1053952272424058952) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798918) (lf 1130514569895690302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359031) (lf 1044942878038360132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1053967664244621352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 8486529217773582450784) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 8560081960708442816524) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 136350985551916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120967255) (lf 1103469879702585366) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 999900282413105174) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 15301959780) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028256) (lf 105561572687936) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1103503965503078436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 8560181053094384680996) (lf 3162395) (lf 3162395))) (node (node (lf 12953329823) (lf 123155772080156) (lf 12953329823) (lf 12953329823)) (node (lf 113263121064130) (lf 8412724220483030745172) (lf 113263121064130) (lf 113263121064130)) (node (lf 9076870068535266394310) (lf 1130517869235929162) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 8191246185913173721150) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 1035953267077333092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 5682272796012252938260) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1116994971498381370) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 8412670162993851039802) (lf 20669825044) (lf 20669825044)) (node (lf 50033349713947) (lf 1103509462121775126) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007277) (lf 6493992588950267789338) (lf 2007277) (lf 2007277))) (node (node (lf 51129505521685) (lf 954848888546983964) (lf 51129505521685) (lf 51129505521685)) (node (lf 4765294659) (lf 128655746220096) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1130531060959739942) (lf 15369789635) (lf 15369789635)) (node (lf 3326241) (lf 8781505954281794551846) (lf 3326241) (lf 3326241))) (node (node (lf 11208532131) (lf 900814488306286632) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 136353669906516) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 6272559594774731063308) (lf 66527500509225) (lf 66527500509225)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1035933474257109032) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772377291) (lf 1053968763756265558) (lf 15772377291) (lf 15772377291)) (node (lf 61030076604459) (lf 6493947545257412608012) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 837755296490422283) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 1008900880974135340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1130491476795719692) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 7674638249566820237332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 14228217940) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 9150611983537613340730) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12839366271999406669852) (lf 1130494776672829472) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3318163) (lf 7674638256163890004000) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 102265050841116) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 981894678385999944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474179749) (lf 138001461477438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178801) (lf 7453340386469849055280) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 125351037157416) (lf 26940786663461) (lf 26940786663461)) (node (lf 129755929673868) (lf 125358956118106) (lf 129755929673868) (lf 129755929673868)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 119852807553035) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1008900882987483180) (lf 11745452199) (lf 11745452199)) (node (lf 1098995421161226388) (lf 1130496974890811412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16645021926) (lf 5903651740395191353366) (lf 16645021926) (lf 16645021926))) (node (node (lf 50031738724379) (lf 1053962168901124186) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 954868679890862144) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160269373598) (lf 1130494776941264932) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326223) (lf 7010528450110397169700) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1008892084881113116) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1008922871206690900) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 1130531062570352702) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522871) (lf 1044943977549987910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 15435874344) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 1026943868799320160) (lf 16040730831) (lf 16040730831)) (node (lf 13503516619794991923246) (lf 7305766414088694906892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1712273) (lf 1116987274916986924) (lf 1712273) (lf 1712273)) (node (lf 106114751783085) (lf 7822284280641524072506) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120868937) (lf 1130494776001740822) (lf 8120868937) (lf 8120868937)) (node (lf 1007675) (lf 8191210135125922136086) (lf 1007675) (lf 1007675))) (node (node (lf 6862900449933387776138) (lf 126453166358630) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744825) (lf 8412724209487914467392) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709957996704) (lf 1130534359360454692) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 15100813469) (lf 125354795368476) (lf 15100813469) (lf 15100813469)) (node (lf 126457663250626) (lf 1008922873220038740) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266164902) (lf 1103509466014089296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 8781650082664010203198) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7822320301741961707564) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573321) (lf 136354743648356) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666398940256026706) (lf 6272586620770541846548) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 14161207443) (lf 1053947873035026439) (lf 14161207443) (lf 14161207443)) (node (lf 7986470935) (lf 981886979388653626) (lf 7986470935) (lf 7986470935)) (node (lf 104576584816600607743361050) (lf 1130491477735243802) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 828755800259641370) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164982626875768844) (lf 1026906483658653724) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6644392003) (lf 1116998269160849472) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 1130507971483648042) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 8781695105466144456742) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1008900880973791272) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1035947767908483158) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 7231790286609372577804) (lf 128108608659657) (lf 128108608659657)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 109956934729768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027415749) (lf 1117021358502264918) (lf 14027415749) (lf 14027415749)) (node (lf 109412288167125515646877738) (lf 7674539165976971395084) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647179) (lf 981870490002604060) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 11543429164) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1130496974353940492) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 999900282278887444) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 123151745466379) (lf 10805764245) (lf 10805764245)) (node (lf 9224227823600260169882) (lf 1035930177333149754) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 134702523744288) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 999900283084193824) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 8412580074508629049372) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 9150593976835685220424) (lf 14295802051) (lf 14295802051)) (node (lf 9003074083391570215076) (lf 138002266783818) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 891817192172601406) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 14630469672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 126458467762266) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 828755799320117260) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731789) (lf 327687) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 6376054807) (lf 1130507970007253012) (lf 6376054807) (lf 6376054807)) (node (lf 141303956299961) (lf 828753600967917590) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590957989897477251082) (lf 119855223881739) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583406) (lf 116561118134336) (lf 105565935583406) (lf 105565935583406)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293649) (lf 1116978477548617756) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 14227783764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 1130534361507938372) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 1044949475108126800) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3424627) (lf 1646725) (lf 1646725)) (node (lf 102816082649251) (lf 1032232) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 128657893703776) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 7674728317161321299980) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 981886979388424203) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 8412580091001303466042) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549304248956272712) (lf 138001058545686) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1007725) (lf 8560181045397803286550) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539877081226) (lf 1117021359777448042) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 1008911878103760960) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 101166210834470) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 909828290939273254) (lf 3440925) (lf 3440925))) (node (node (lf 15100813457) (lf 1035913684658733084) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 9150611997831264501844) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 1130534363252768862) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 8191291225207982391364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9887652990688889487364) (lf 3506557) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 1053968765098475622) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007251) (lf 6051252713483388846100) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 105561572507659) (lf 1220629) (lf 1220629)) (node (lf 170432221462550) (lf 12482953274) (lf 170432221462550) (lf 170432221462550)) (node (lf 122610245001371) (lf 1130500273828397082) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 936849887898239002) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 7084324429206577840156) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 8486457146985404858440) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130525563669954602) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 909828291207708714) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 11543085096) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 119855223881814) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 8191020978444014092300) (lf 136355080093924) (lf 136355080093924)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 6778298403) (lf 1053944574500093992) (lf 6778298403) (lf 6778298403)) (node (lf 12175328519692063694858) (lf 1117015860944044118) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1925227) (lf 7305586270103599759372) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3441023) (lf 10537279629) (lf 10537279629)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1117021358905032810) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 8191075026037589147668) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 116554004594695) (lf 10537312403) (lf 10537312403)) (node (lf 1414197357364863018) (lf 981886981804605498) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 1126020317460381850) (lf 1130517866014703642) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3187075) (lf 7674584212968361459744) (lf 3187075) (lf 3187075))) (node (node (lf 87971467526284) (lf 8486276978811053899804) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235375299) (lf 1008916274136924232) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 1130507971886301232) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 6912598055) (lf 1026937269984591912) (lf 6912598055) (lf 6912598055)) (node (lf 15906463885) (lf 8412724223781565628506) (lf 15906463885) (lf 15906463885)) (node (lf 129207851638955) (lf 828750301761896460) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 10470121500) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 119858310889516) (lf 4228243495) (lf 4228243495)) (node (lf 6241820741) (lf 1130525561656688652) (lf 6241820741) (lf 6241820741)) (node (lf 8523800679) (lf 7674737328758622568468) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319061) (lf 704523) (lf 1319061) (lf 1319061)) (node (lf 8523358271) (lf 12483280954) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 1130512368859136032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 7674728328156437577760) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 126457259802696) (lf 13490495621) (lf 13490495621)) (node (lf 57731273252903) (lf 138004682702958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 891820490707484740) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 15033172008) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 136354072559706) (lf 7449731147) (lf 7449731147)) (node (lf 1941677) (lf 8781415867995595816972) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 837764092583575563) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 128654404042796) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167561) (lf 1130531059751780372) (lf 5839167561) (lf 5839167561)) (node (lf 1153058410315284664) (lf 855785094336987158) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102814874558611) (lf 123153758814219) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1026926274868330560) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1130514568150859812) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 1044936279626416164) (lf 3277079) (lf 3277079))) (node (node (lf 10805829789) (lf 9150566931048665137180) (lf 10805829789) (lf 10805829789)) (node (lf 113812943986883) (lf 119860995244116) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 1103509465343000646) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375425) (lf 7305793463174249873470) (lf 3375425) (lf 3375425)))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 8633913990591875072044) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396644407632502259728) (lf 1117015861346893920) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1076488969238724782) (lf 8191264172823892541452) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570224147) (lf 1053944576715079738) (lf 5570224147) (lf 5570224147)) (node (lf 102266595197074) (lf 864793391492759610) (lf 102266595197074) (lf 102266595197074)) (node (lf 51133398212635) (lf 1103496267982045206) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056429) (lf 828750302701420570) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 1138814) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231053472) (lf 8634112159970596012096) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181459523) (lf 1130517866820010022) (lf 7181459523) (lf 7181459523)) (node (lf 3211553) (lf 7305766428382346068006) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 1116978477951549468) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 128657088397396) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 5903624713299868942348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 8781650087062056714310) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 6778363941) (lf 105558888153128) (lf 6778363941) (lf 6778363941)) (node (lf 15772278987) (lf 15301640278) (lf 15772278987) (lf 15772278987)) (node (lf 59930564976683) (lf 6051225687487578062860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11610988677) (lf 85771235328007) (lf 11610988677) (lf 11610988677)) (node (lf 1062946280693907620) (lf 9150539918246993887276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102157552558725185994768402) (lf 1130485979237498892) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 1026937269984591883) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 1008908579568877626) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 1130534358689366042) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 7674593220167616217120) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 7084387479601361141788) (lf 4228128799) (lf 4228128799)) (node (lf 11953868501719538221060) (lf 1117002666804428872) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134568224772871192612) (lf 1130525564072607792) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391789) (lf 999900284157935664) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 15436406946) (lf 116556688949288) (lf 15436406946) (lf 15436406946)) (node (lf 129756332376260) (lf 9150593986731289870426) (lf 129756332376260) (lf 129756332376260)) (node (lf 9224435015574619766954) (lf 828752500785184780) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1433739) (lf 94567328481320) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 8486511174787770613804) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 1130488178797658132) (lf 117112149942421) (lf 117112149942421)) (node (lf 974951) (lf 8781587009179482718228) (lf 974951) (lf 974951))) (node (node (lf 101165808402580) (lf 1026940568519524363) (lf 101165808402580) (lf 101165808402580)) (node (lf 8523341883) (lf 8265042170506912530496) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 1130525562998865952) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 136352864600136) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563847118798886) (lf 1130517868430622782) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 1071964475802632260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 15301640232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 8634103170363527299168) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324303) (lf 855785093665898508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 11543085063) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 11543756844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120885321) (lf 1130491477466808342) (lf 8120885321) (lf 8120885321)) (node (lf 1040507) (lf 1044936278686892054) (lf 1040507) (lf 1040507))) (node (node (lf 120407194820755) (lf 15435874315) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926222913568) (lf 8265123235300205346880) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 1130525563267301412) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195163) (lf 8191291207615796346916) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 9150593952646429409308) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177416278210) (lf 8634085149367948017748) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266394278) (lf 1130525565817438282) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 8560181067388035842110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 8633941012189639344172) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791027728) (lf 128658162139236) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007715) (lf 7674521155976508391444) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 102263037575179) (lf 14161191059) (lf 14161191059)) (node (lf 20669825044) (lf 8634031091878768312378) (lf 20669825044) (lf 20669825044)) (node (lf 104576584825608357357961290) (lf 1130531059885998102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754267570412) (lf 828753601236353050) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10478164982626875818004) (lf 85767678656540) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 1053947874377547840) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130534359494672422) (lf 15369789603) (lf 15369789603)) (node (lf 3178789) (lf 8191246172719034187814) (lf 3178789) (lf 3178789))) (node (node (lf 11476967587) (lf 954857684640038952) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 14228111444) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004680) (lf 6493920523659648335884) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1053947873035026472) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 15435874390) (lf 129207314800843) (lf 129207314800843)) (node (lf 58830516477995) (lf 828747003226963980) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 139271) (lf 900805696709787676) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 1026915279752052780) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1103472078054785036) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 8560081965106489327636) (lf 2040053) (lf 2040053))) (node (node (lf 5838725143) (lf 116556688949259) (lf 5838725143) (lf 5838725143)) (node (lf 1126004372998078618) (lf 1026922978078392378) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1103475377931894816) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 855785095008075808) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 837755301054070812) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910847266820) (lf 8412724213885960978504) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041039229124) (lf 134703329247300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 8191210149419573297200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 704552) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756332327052) (lf 9150612001129799385178) (lf 129756332327052) (lf 129756332327052)) (node (lf 7315742765) (lf 7453232280287582666764) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 119856096297000) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 134154714382484) (lf 1103478675661520916) (lf 134154714382484) (lf 134154714382484)) (node (lf 2039929) (lf 828747003898052630) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 14630469643) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 8265096213702441074752) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708908190) (lf 1103475378200330276) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178773) (lf 8560054952304818077732) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749213) (lf 1026906483659030556) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630151028807) (lf 1026937269984608340) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643239) (lf 1130534361105285182) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359035) (lf 1071965575314260038) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 15704342568) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 8634112177562782056544) (lf 13893198023) (lf 13893198023)) (node (lf 13503584176538181550126) (lf 7453340366678639755276) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 94567329153068) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 864793388808405050) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967241) (lf 1130496975025029142) (lf 8120967241) (lf 8120967241)) (node (lf 2056427) (lf 7305793441184017317910) (lf 2056427) (lf 2056427))) (node (node (lf 8043492070650799079562) (lf 15704342535) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 8486511185782886891584) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668512) (lf 1130496976098770982) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326235) (lf 855785095410728998) (lf 3326235) (lf 3326235))) (node (node (lf 106113677893777) (lf 9150611967044938924060) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 8486529211176512684116) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1130534362313244752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 8781695118660283990078) (lf 3260741) (lf 3260741)))) (node (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 900814489246040108) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 15301853284) (lf 15101206729) (lf 15101206729)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 12885426187) (lf 12013756563) (lf 12013756563)) (node (lf 170428463366166) (lf 1008908577555529786) (lf 170428463366166) (lf 170428463366166)) (node (lf 104576584825607806998102042) (lf 1130493676758532122) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 8781415875692177211418) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223397525) (lf 1053928081825529884) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 954873077937373256) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 1130512369530224682) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 828759099868315690) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 1026915279751708712) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1053962166686400598) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 7305577262904345001996) (lf 136904835915977) (lf 136904835915977)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 1035937872303685672) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906513099) (lf 128651317035094) (lf 15906513099) (lf 15906513099)) (node (lf 109412288176132714901618730) (lf 8191048000041778364428) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647199) (lf 1026906486276390940) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1116987273641639980) (lf 7449485359) (lf 7449485359)) (node (lf 5704933397) (lf 1130500272888872972) (lf 5704933397) (lf 5704933397)) (node (lf 8523817079) (lf 1044936278552674324) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237141) (lf 123154631229526) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 128655343566906) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 1130507970812559392) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 1044936279357980704) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 8633941003393546321948) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 8486529204579442917448) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041038983332) (lf 134704134553680) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326257) (lf 936853188446388286) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667058085924) (lf 119855223881768) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6376005711) (lf 1035947769519194202) (lf 6376005711) (lf 6376005711)) (node (lf 1941739) (lf 7010528436916257636364) (lf 1941739) (lf 1941739))) (node (node (lf 3288473613) (lf 327691) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1026915281496997932) (lf 16040583343) (lf 16040583343)) (node (lf 5839052823) (lf 1130514567077117972) (lf 5839052823) (lf 5839052823)) (node (lf 136905775456441) (lf 7305658333195195957270) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590957989897410068490) (lf 1026943869671735392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583390) (lf 9150539929242110165056) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690051105) (lf 134702523777060) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326229) (lf 855785095276511268) (lf 3326229) (lf 3326229))) (node (node (lf 10625612834976808796176) (lf 8412697168098940895260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 1117009263874195540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1130514570432561222) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 1071971072872398928) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3539315) (lf 1646737) (lf 1646737)) (node (lf 129205167055019) (lf 7084387488397454164012) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 9150639026026098540640) (lf 16040714439) (lf 16040714439)) (node (lf 131407344877774) (lf 7453376395475658784780) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1543675923) (lf 1008908577555300359) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 8486367067296275890234) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549304248956256328) (lf 1130507970141470742) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1007709) (lf 8781541974282720559126) (lf 1007709) (lf 1007709))) (node (node (lf 1286173) (lf 128652189614186) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 8486529200181396406336) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (node (lf 3473693) (lf 936849888703545382) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 128653330300956) (lf 15101075617) (lf 15101075617)) (node (lf 5436416071) (lf 1026937271729553492) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498665) (lf 1103512766159634536) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 8560226106682844512324) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9887652997286160605194) (lf 3539325) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068532859376786243596) (lf 900814491930394668) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6272613642368306118676) (lf 2007219) (lf 2007219))) (node (node (lf 1946329107) (lf 1053952273296474184) (lf 1946329107) (lf 1946329107)) (node (lf 16711688377) (lf 8265123232001670463546) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 138001058578458) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 1044936278955327514) (lf 17249018049) (lf 17249018049))) (node (node (lf 720662262378037388) (lf 7822194192156302082076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 8634031099575349706824) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264549) (lf 1103509463463952426) (lf 57731139264549) (lf 57731139264549)) (node (lf 3326247) (lf 936849888971980842) (lf 3326247) (lf 3326247))) (node (node (lf 8338730055520019054755) (lf 1116987273641295912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1026943867054456918) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108541542600) (lf 8559955859918876213260) (lf 128108541542600) (lf 128108541542600)) (lf 3277139))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 3020234789) (lf 12482723880) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385788735498) (lf 123153758814294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084387) (lf 7453160222693544607756) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 11611021453) (lf 3473791) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577741) (lf 8486457131592242069548) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 16644030584) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 7674584206371291693076) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 116554004594699) (lf 14295408787) (lf 14295408787)) (node (lf 1414197357364863002) (lf 8412724206189379584058) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 6510321755) (lf 1130525562596212762) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 8191093047033168429088) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 8633850931400998748188) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1026930672914841672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568226422340206660) (lf 1130512369932877872) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244331) (lf 882806693846089776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1053958868151468072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513093) (lf 8486511200076538052698) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234498250) (lf 7010483400919983849484) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433745) (lf 85770362912779) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 6241820693) (lf 1103509461450686476) (lf 6241820693) (lf 6241820693)) (node (lf 8523800663) (lf 7674755343157132083220) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458901) (lf 8456421387) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956063) (lf 1116994970625966138) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 1130514567882424352) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326221) (lf 8191237162221244547104) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 954848888681562140) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1035937873914544200) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391780423) (lf 1130511271360757822) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506485) (lf 936856486981271620) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 1117015860944044072) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 14630764634) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 954857684640038923) (lf 1187981) (lf 1187981)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120885333) (lf 1130534358286712852) (lf 8120885333) (lf 8120885333)) (node (lf 1121531563521933496) (lf 891813891356016662) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1035933474257289280) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 1103496268921569316) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293463) (lf 1071957877390688292) (lf 3293463) (lf 3293463))) (node (node (lf 106113677910173) (lf 981870489130188828) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007083520195) (lf 9150566961834990714964) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 1130531063107223622) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 7674728344649111994430) (lf 3408193) (lf 3408193)))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 102266124582956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513254010252492816) (lf 8634112179761805312100) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007735) (lf 8781559983183671934988) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 12482723851) (lf 10134659219) (lf 10134659219)) (node (lf 2523172) (lf 109963645616186) (lf 2523172) (lf 2523172)) (node (lf 52232909905947) (lf 1130517865746268182) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105589) (lf 7010483408616565243930) (lf 2105589) (lf 2105589))) (node (node (lf 51129237069845) (lf 136348771008632) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027619828400288) (lf 126456722931776) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 1130525563401519142) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 8191210143922015158310) (lf 3244321) (lf 3244321))) (node (node (lf 6644080675) (lf 837764092583575592) (lf 6644080675) (lf 6644080675)) (node (lf 7047028805) (lf 9150639019429028773972) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 6051198665889813790732) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 8781695123058330501190) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 6778298373) (lf 1008911876090232872) (lf 6778298373) (lf 6778298373)) (node (lf 14698504387) (lf 1117018059967332438) (lf 14698504387) (lf 14698504387)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11611119757) (lf 85771235426332) (lf 11611119757) (lf 11611119757)) (node (lf 1062946280693907596) (lf 954857687458938924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1103466580496564236) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 8560036929110215540756) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 1053958870366240852) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 8634103149472806371386) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 1103472079396962336) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 828755800662294560) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 8043618171436002656284) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 109959619199048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134568226422339960868) (lf 1130531061630828592) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457325) (lf 1044936280431722544) (lf 3457325) (lf 3457325)))) (node (node (node (lf 873787397950750852) (lf 3539301) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15436464295) (lf 119852807929896) (lf 15436464295) (lf 15436464295)) (node (lf 114362766885004) (lf 1008926171754922074) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224444022773874507946) (lf 7010501415318493364236) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695883) (lf 116553870016523) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8634085127377715462188) (lf 12819243183) (lf 12819243183)) (node (lf 134154714497220) (lf 1130491477332590612) (lf 134154714497220) (lf 134154714497220)) (node (lf 974935) (lf 8781650059574266019860) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1053962166686400519) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 109964048269376) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160269373646) (lf 1103509462792863776) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260687) (lf 8781397866791225835556) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 13422805064) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1130525565012131902) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424567) (lf 936857586492899398) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1117018059967332392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 125359358771296) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291535) (lf 936849886958714892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1319057) (lf 11543085067) (lf 1319057) (lf 1319057)) (node (lf 11215908654132681342992) (lf 1116987274044571692) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510256201) (lf 1103472078725873686) (lf 6510256201) (lf 6510256201)) (node (lf 1007723) (lf 1071957876451164182) (lf 1007723) (lf 1007723))) (node (node (lf 120409073901723) (lf 15436177510) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389105) (lf 119859653066816) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 1103509463061299236) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244315) (lf 8560289139485441769508) (lf 3244315) (lf 3244315))) (node (node (lf 10805813393) (lf 8486529180390187106332) (lf 10805813393) (lf 10805813393)) (node (lf 126457260597442) (lf 123159530176596) (lf 126457260597442) (lf 126457260597442)) (node (lf 8781695141208057757862) (lf 1130534361910591562) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178821) (lf 8781541996272953114686) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 9150639028225121796196) (lf 14027448521) (lf 14027448521)) (node (lf 1007699) (lf 6051225691885624573972) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 105558888153099) (lf 10403111059) (lf 10403111059)) (node (lf 4228177943) (lf 116560715481146) (lf 4228177943) (lf 4228177943)) (node (lf 104576584825608357357961242) (lf 1130534358420930582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826975227967) (lf 8560036932408750424090) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10478164982626875817996) (lf 981870486713860124) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5570601027) (lf 136352327729216) (lf 5570601027) (lf 5570601027)) (node (lf 15772475619) (lf 1130500274902138922) (lf 15772475619) (lf 15772475619)) (node (lf 3227941) (lf 8560289140584953397286) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 94563771711528) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1117009264277127252) (lf 14027399367) (lf 14027399367)) (node (lf 13282128667113555558440) (lf 828743704692031500) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3293533) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 12885426216) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 126452293746774) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261609034) (lf 7010456379322219577356) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647185) (lf 954848892238331932) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1035922479141011500) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1130493675819008012) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 855785094202769428) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044682629126) (lf 119852807929867) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998013082) (lf 8634112156672061128762) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 1130496975696117792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 891813892027105312) (lf 3416479) (lf 3416479))) (node (node (lf 4228112407) (lf 864776896133988380) (lf 4228112407) (lf 4228112407)) (node (lf 13490495683) (lf 8634085142770878251080) (lf 13490495683) (lf 13490495683)) (node (lf 9003074085041039229092) (lf 134703463465030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 8560145030894435418160) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 1008926169741606952) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1026940570264436826) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 7674593209172499939340) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837191354318986) (lf 123151745089547) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452267) (lf 8634103141776224976940) (lf 16040452267) (lf 16040452267)) (node (lf 5839151175) (lf 134702523645972) (lf 5839151175) (lf 5839151175)) (node (lf 206716307161192) (lf 7010456384819777716246) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85231410240267290920763402) (lf 14630871130) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 8412670166292385923136) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269275294) (lf 1130496975964553252) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195157) (lf 828759099465662500) (lf 3195157) (lf 3195157))) (node (node (lf 35736342732817) (lf 1035913683047989276) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 1035944469373567060) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1103496271069052996) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391803) (lf 1044946176573243466) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 128651317035048) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 126458870415456) (lf 14966972619) (lf 14966972619)) (node (lf 110621361574202983892762670) (lf 7674701295563557027852) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 954865381221548043) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 8043645209526441345082) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549291054145634376) (lf 1130500273559961622) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2056411) (lf 7674728322658879438870) (lf 2056411) (lf 2056411))) (node (node (lf 8043618172539944263818) (lf 15704342539) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744817) (lf 123158187999296) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 1130500274633703462) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375389) (lf 882806693175001126) (lf 3375389) (lf 3375389))) (node (node (lf 123705863938193) (lf 8634112140179386712092) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 8634103163766457532500) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1103509466953613406) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 7674737355146901635140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 8265042159511796252716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027399313) (lf 1117018060370149476) (lf 14027399313) (lf 14027399313)) (node (lf 2056437) (lf 7010456383720266088468) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 12886040640) (lf 14161240211) (lf 14161240211)) (node (lf 170432221659174) (lf 1035930175722405946) (lf 170432221659174) (lf 170432221659174)) (node (lf 122610245066955) (lf 1130494776270176282) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902398014) (lf 7010555466210603302938) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521223397517) (lf 10469310492) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 8265096218100487585864) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1130514568553513002) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 7010555475006696325162) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 1035922479140667432) (lf 15235080355) (lf 15235080355)) (node (lf 15638077641) (lf 14630469718) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 7453151215494289850380) (lf 136904835899593) (lf 136904835899593)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 13422362664) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027415693) (lf 16643981398) (lf 14027415693) (lf 14027415693)) (node (lf 131407411962059) (lf 8781343810401557757964) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 1035913685531148316) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 94566456410156) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 1130507969470382092) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 1071957876316946452) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 125353654517846) (lf 12416376981) (lf 12416376981)) (node (lf 4362592315) (lf 9150639005135377612858) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451415) (lf 1103489671583268896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 7674701306558673305632) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 105563585773596) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 125357748158536) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 138002669437008) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 999903583229689918) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 1333122667527872548) (lf 1026943867054456872) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 7449747535) (lf 128657491050586) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 7453250294686092181516) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 1138728) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 8634112148975479734316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470487) (lf 1130517865612050452) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956185273) (lf 828755799991205910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421711769747) (lf 1053965467436007520) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 954868682575216704) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338129) (lf 101166076616740) (lf 6510338129) (lf 6510338129)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652048) (lf 8486484144393913319452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821732469624815622) (lf 116556688965716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1103496271203270726) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 1044957171689521246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13422952580) (lf 3252619) (lf 13422952580) (lf 13422952580)) (node (lf 129205167022243) (lf 7822257251347178405932) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1053965466563592288) (lf 16040845519) (lf 16040845519)) (node (lf 131407344877742) (lf 7674737324360576057356) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1812111379) (lf 1026922976333217803) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 8633941019886220738618) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 1103489670912180246) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 6051252716781923729434) (lf 893021) (lf 893021))) (node (node (lf 18143888236565) (lf 16643981323) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 8634103152771341254720) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1130507971215212582) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 999900283486847014) (lf 3490077) (lf 3490077))) (node (node (lf 8265006124671624773776) (lf 9150638988642703196188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874311) (lf 8634112170965712289876) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 1130534363923857512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 8781650085962545086532) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887652997285959254020) (lf 3359103) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390292645) (lf 954857684774584364) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 15436071014) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 828750302298767380) (lf 2056439) (lf 2056439))) (node (node (lf 5704425491) (lf 13422362631) (lf 5704425491) (lf 5704425491)) (node (lf 16644571321) (lf 8486484160886587736122) (lf 16644571321) (lf 16644571321)) (node (lf 1126021967331868874) (lf 1130507970409906202) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17248821441) (lf 8781650062872800903194) (lf 17248821441) (lf 17248821441))) (node (node (lf 87971467575444) (lf 8043555121041219354652) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161600707) (lf 116561655005256) (lf 14161600707) (lf 14161600707)) (node (lf 59930162520101) (lf 1130534359763107882) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457321) (lf 1044936280029069354) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 94566456066088) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1035951066443415638) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117020816129425608) (lf 8781316788803793485836) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490133))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 1116994970222805032) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 1035953265466703958) (lf 13893198019) (lf 13893198019)) (node (lf 61030211084363) (lf 7674521151578461880332) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 8634031084182186917932) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 1103463281961631756) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 8560027921910960783380) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 116557561380948) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957843482) (lf 8634085135074296856634) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1103509462390210586) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 828753601639006240) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1053952271081717832) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206628) (lf 1130514568956166192) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309867) (lf 891813893100847152) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 11678310562) (lf 14227767336) (lf 11678310562) (lf 11678310562)) (node (lf 14027366541) (lf 8634085152666482901082) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234498218) (lf 7305631306099873546252) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695889) (lf 94560953106439) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 981879285223211052) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 1130534357749841932) (lf 5704818709) (lf 5704818709)) (node (lf 1040503) (lf 8191291198819703324692) (lf 1040503) (lf 1040503))) (node (node (lf 1515669) (lf 9329164374) (lf 1515669) (lf 1515669)) (node (lf 4228341807) (lf 7822320312737077985344) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424395685918) (lf 1103496268653133856) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162383) (lf 7674737335355692335136) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 128656283091016) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 1130512370872401982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522869) (lf 999906881764573252) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1117012562812010586) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 7010555458514021908492) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 10805715085) (lf 10805715085)) (node (lf 35737416572945) (lf 1053936879261270060) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510272585) (lf 1130488178931875862) (lf 6510272585) (lf 6510272585)) (node (lf 1153058410180968632) (lf 936849887629803542) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120409073885339) (lf 15301640203) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 12885606464) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1130517866685792292) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 8560145024297365651492) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954589) (lf 8412724189696705167388) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486189767) (lf 981901275455766612) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1130534361642156102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 7674737351848366751806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 837764097147093036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 126459138850916) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974947) (lf 8781650055176219508748) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 12483387450) (lf 10403094675) (lf 10403094675)) (node (lf 2523156) (lf 900822188511789114) (lf 2523156) (lf 2523156)) (node (lf 52232909840411) (lf 1130525562327777302) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 6272631660065350516762) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 774704900767809564) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1035933475868033088) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 1103509463195516966) (lf 15772459235) (lf 15772459235)) (node (lf 3277089) (lf 8560145025396877279270) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 7047094345) (lf 1053958869493825620) (lf 7047094345) (lf 7047094345)) (node (lf 57731139051561) (lf 6124985642184786214924) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244363) (lf 8781695136252470034526) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1026926274868150312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772246211) (lf 125352782102614) (lf 15772246211) (lf 15772246211)) (node (lf 61030076801067) (lf 6272586616372495335436) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 981879282807259180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 1130488178260787212) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 8781397857995132813332) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 125356808634426) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 1130493677161185312) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 7305703374689027883040) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 8633913981795782049820) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 119860189937736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132933) (lf 1130534360165761072) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 1071957878195994672) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 126455515504802) (lf 123151745466408) (lf 126455515504802) (lf 126455515504802)) (node (lf 129756332376204) (lf 8634103167064992415834) (lf 129756332376204) (lf 129756332376204)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 5771689991) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 134154714497172) (lf 1103472078591655956) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712130791) (lf 8781695095570539806740) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 1053962166686400523) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 900825487046672448) (lf 8523341871) (lf 8523341871)) (node (lf 1008928926708908190) (lf 1130534359092019232) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 981870486714236956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 981901273039814740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777123) (lf 1103509464806129726) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473719) (lf 999907981276201030) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 125352782102568) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 9150612004428334268512) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 1044936278015803404) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1450129) (lf 11543863340) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681310224) (lf 7379562422871689527354) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120967253) (lf 1130493676490096662) (lf 8120967253) (lf 8120967253)) (node (lf 1007707) (lf 7305766419586253045782) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 981890280339488832) (lf 106115691389089) (lf 106115691389089)) (node (lf 140752589668560) (lf 1044925281758674980) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 12953329821) (lf 8634103132980131954716) (lf 12953329821) (lf 12953329821)) (node (lf 126457663258823) (lf 9150593983432754987092) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076843046387410583718) (lf 1130525566220091472) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 8191291221909447508030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1663115) (lf 3375485) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 864785694911365164) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1053967665586847844) (lf 15101206735) (lf 15101206735)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 7986470951) (lf 954865384040333370) (lf 7986470951) (lf 7986470951)) (node (lf 104576584825608357357895706) (lf 1103469879971020826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69826438225983) (lf 6494019610548032061466) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478164980977407000588) (lf 1008892084880736284) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 12885934144) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 138001058709546) (lf 15504007363) (lf 15504007363)) (node (lf 3260709) (lf 8781650069469870669862) (lf 3260709) (lf 3260709))) (node (node (lf 15235063971) (lf 981879282806915112) (lf 15235063971) (lf 15235063971)) (node (lf 15638012103) (lf 1026940568519524438) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 7010429357724455305228) (lf 136904835916005) (lf 136904835916005)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 105561572507688) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478159274122) (lf 15704342614) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261609002) (lf 7453178237092054122508) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385035) (lf 85771235803164) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1053936877918928940) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 1130494775330652172) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007253) (lf 936849887495585812) (lf 2007253) (lf 2007253))) (node (node (lf 10604437650) (lf 119856096297046) (lf 10604437650) (lf 10604437650)) (node (lf 1126002723126591642) (lf 126456320278586) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 1130500274231050272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 8043645193033766928412) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 123158724870216) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003056068993060733092) (lf 138001998348358) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 882809992917844030) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 1026940568519524392) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 8634112174264247173210) (lf 5436465227) (lf 5436465227)) (node (lf 1639370194860933164) (lf 8191102043237306908684) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1187857) (lf 125351036780555) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 6376054855) (lf 138001058529300) (lf 6376054855) (lf 6376054855)) (node (lf 141303956300009) (lf 7010483406417541988374) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 8486457142587358347328) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610177917086) (lf 792723702625468452) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227925) (lf 7010555471708161441828) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 10469687324) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687948871) (lf 1053958868151484500) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 1103509465208782916) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 999913478834339920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3391859) (lf 1187973) (lf 1187973)) (node (lf 129205167038635) (lf 16643981352) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 1035951068054077536) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 8191210129628363997196) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 102260353220619) (lf 14027202705) (lf 14027202705)) (node (lf 105564995961004) (lf 8265006138411358617658) (lf 105564995961004) (lf 105564995961004)) (node (lf 1549304248285167688) (lf 134702523662358) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2056379) (lf 7674737329858134196246) (lf 2056379) (lf 2056379))) (node (node (lf 8043618171440365453450) (lf 15704612970) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288670369) (lf 9150593972437638709312) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589553824) (lf 134702523793446) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391773) (lf 891813892429758502) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454621) (lf 126454307012636) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528773) (lf 125358553464916) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 1130531064717836382) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 8560181070686570725444) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9887580933094851559428) (lf 3473789) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532859376786292772) (lf 8633977040986658373676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206673) (lf 128658296356966) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 7674539170375017906196) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170432221659158) (lf 1053944574500323386) (lf 170432221659158) (lf 170432221659158)) (node (lf 122610245066907) (lf 1130496975293464602) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 855785094605422618) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86322065875085) (lf 6862963500321660567580) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8412670170690432434248) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 1130517867088445482) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260711) (lf 8560081977201117233194) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 1053936877918584872) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747652) (lf 1117012562409111638) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 7674512144379207122956) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 116554004594728) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 1032278) (lf 15906463941) (lf 15906463941)) (node (lf 131407411962027) (lf 6051252709085342334988) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 1053928084040663068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8412697176895033917484) (lf 4228243499) (lf 4228243499)) (node (lf 51132995624981) (lf 1130514566540247052) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 7305793440084505690132) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319063) (lf 128649974693899) (lf 1319063) (lf 1319063)) (node (lf 69823350956091) (lf 1053944575842664506) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 1130511269347491872) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 8191210140623480274976) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 864776898818342940) (lf 12819112095) (lf 12819112095)) (node (lf 14295834821) (lf 9150611991234194735176) (lf 14295834821) (lf 14295834821)) (node (lf 61029942616135) (lf 138003608961118) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391797) (lf 1044939579503476798) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 9150639022727563657306) (lf 5302214727) (lf 5302214727)) (node (lf 1941733) (lf 8191120057635816423436) (lf 1941733) (lf 1941733))) (node (node (lf 3288604689) (lf 136348770959400) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284712) (lf 828759098526138390) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 102815008792731) (lf 15033171979) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935485086) (lf 981890277923536960) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338081) (lf 138001058660388) (lf 6510338081) (lf 6510338081)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 8634058096983858167836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 8412697198885266473044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 1130517868967493702) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309887) (lf 1071978769453793374) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 8043618180232095678508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 136354475212896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407344681134) (lf 8191246158425383026700) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5570207763) (lf 1035930178205564986) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189267) (lf 1130512368188047382) (lf 52233044189267) (lf 52233044189267)) (node (lf 208915397443676) (lf 6125039693076896153626) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119024) (lf 125357211287616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806307) (lf 1130512369261789222) (lf 6778806307) (lf 6778806307)) (node (lf 3522845) (lf 1044936279760633894) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 126458065109076) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 5534689831825006821388) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 8560226107782356140102) (lf 3293511) (lf 3293511)))) (node (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 8043735273822407524396) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 136355146301546) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7010483405318030360596) (lf 2023651) (lf 2023651))) (node (node (lf 5704491029) (lf 13422362635) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 8634058113476532584506) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868826) (lf 1130512368456482842) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303889002688) (lf 7305649331493499338784) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 87971467575436) (lf 8264916049926136627228) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235342531) (lf 9150539933640156676168) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 134702523875376) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522857) (lf 8781505956480817807402) (lf 3522857) (lf 3522857))) (node (node (lf 2751766563) (lf 864793387331960872) (lf 2751766563) (lf 2751766563)) (node (lf 12175256455500754599946) (lf 1053965465221333078) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355080093896) (lf 5682272791614206427148) (lf 136355080093896) (lf 136355080093896)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p36835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440287ac79721f20ab436b90f5220327bc19e50f5994e1e5c87c83531a5e009c86e8d0b02be43f46be86e3051e07a46b5829d00a600ac05c90d700c21b5436980b1035a06a420b8dd919da373486280e109ce43d287fc86d0e9543f6653879721f20d4c69780b921ae0ab403082690dae1b54369827d04ce3544013802b00664374685815f00ea1c74381874921fa0cf405881ad0352105c6ec8ced1b9a03842738136a1fb1e5c4f790f98dc61b5c369828d052201b415990f8a1f70a4487cc1eb04cd43de22a85368faf21ac3eb50f5826e027c3a587e990da1ca2387c1370e961d3c383870f0e521fa404f800907fd0d4e0cf86d7055a0d4c19e47978f2e368a879c74f109a1fa2878c70321df1d840de50e581c2014487247718ee221ac3b050ed8376433604f90cd0ec143ae36b86d521d301ac0aa50c9a192057c0348ca6a1471b8436b833906820ab41b247978dae428c86f87971b1e0d3419e80a305a9437e36b819f069e0cf23cbc9ed1afa1e5c1358d5104da437c65350e781c2027c872c7270e521cac38187070e161d843a58741037a04dc28a8114a1c31b5c1a050df808e01a40628215011e009c093817d21bb069485450a38f2e27b46be86d7014a02ac05782ad1b1e09ac1368d51194e011c0478339069e08540938027215205f24bfc7630e6b21b439a479792fe1b5c1a0879721460adc1568d6b1b1e08c410b8d50a07f21fc42a49ef869a368a4f6c6d70da601b486f49e58182374a455c06f207d22a638887788f2f1b544fe89ef0f2e06b44f68dd88f2f1b5c3cb8338914f220441ec87310791e5e6d183430da627dc36b89e5115643846be8245114e22a436a90dd069e0d346978d8f219602fc6e982c9086a43143cb8dd908ee14ca871c779013e1c4439750d18dae1b5486850e18dae1b4c86fc2b304c5437686b821d9a5e436c6d14217842e007410e50db8dae43661a78338a1af061436b86d5030e06246858ced21ab01ac86850d38a6e3762868c0ed02b10b2616490cf813e1e44866c86b0e4d432e36a86d301860b243c887030e4e027c21b843921551e5e36b86d5017e0b243c887970e061c3c3938767013e43146ec85330a7206fc0ad90c902aa342a864c15b02ba057c6628ca7218f011404750c58daa1b4c22284412157371c8278dcca147430c18d90c5056e0ab46b58d8f13f208d46ee8da32172017409090a32155431636b834112ff06b40d2819f12fd27b628e89ec92ff368c6978d0b1bb21b840938553198a05f429f815d12fd430e36b90c1814602941a050bf856e42f60f48226a17707a411450b98dc61a1433a80410086166285bc373079942d600f802b042942ce021901aa163031402e50aba15617d456450af8d461bcc38dc87d0e3642b643786dea1571b8c34286750742164a854c6d70daa429e0358158a14b116429b50a399da1b4c36485d506762b1c7fa8a7b0be22b042b0869d0d6a217c38d882f0b5212ec54e4ff589962a7219dc69b1fe90ce619d80af06711ec634b839f09591c6638c87b08e2b0c143d987b50e361c543ce885f0f560b9435a823305e9420684087b2a14307cc0fa8690a13f1a4c2f986bea13b020c219509b8d36421283bd0770f654266430879f90e61e7a38bc8630e2e1f1c1a35097857e0d1a84ac7030fde1192849c0b30a694246821802ca11f1c6c3e1508d808e0862845c6a70de942261a482f7210f1f0c3d4c87f0f51421636586f48f431e841a487170f8d420e43e908190fe1e7283fc2e7208b1b7c82287a0a0fb088417a485990b219c2404c80910fe1d5283dc80f10421eea83cc87f101141de43f885ea0eb075c2ab50738e2e1eb417b50718ce220344328858a0df1b5c189831505be0982836c8650f4141ae04181d502fd41a60e99067810605fa832c6850cee1baa831c2b304bd41861588260a0bf18fc1d3842a891311fc244905d8716005c3e6886b0e01416e31d84110855416634a84aca0af1a9c19182f4a0ab07b40f58316a0a70c4c18b806d03d60acc130505188b240ea827c06f08a60dec20b46c78df21b1a826c2cb0ee221ac3c843178dae0c5a825c7dd0b7721343a145b1879616c42dd8690a09306ac08b50478dbe20a4822c86510e9410e0f681ef0d21410622983c8a07f115420b503d88ba02d281dc1a10a5d40e637d86c6a06f1abc3624467886e119a81ac3f500b940ce34986c6a0631524817c44f08f140b605781dca0571b4c36b8b1ea05318042fd86af0d861b843485027819e0172812c3f300b9408e43587eea0430abc330501f8dc2155a2a6c54d0dd5151e2a386eaa03b113c23c80a30a6514c61b983ca8a5b14c4058852ca0231134808501b81a240661f8805ca02f06842a4844f0a65405622683ed0795404e22683ed079140461f68478a01f1b7c1a3887110e61f12806c8750e2e1e84172500b8cf21baa804c4eb200f1b7c404900590fe21ba801c2b504c540060f8825e9fff1ad42c38ffd90c2209e43988269ff71a1c33c8ff98c861baa28fc6cf0a3e13cc22186f09fef14142764ff58d6a1bcc42f8ff390fe21f27f8c0f502a53fbe7f78bcd098a30027f7c4c9099e2ee27f6c48f092200b27e8c6d1063a0c0a7b2cfd11f92169c7b2422f83e20ac41174feb8a0a1b3c28a848309d52cae7f584c909962caa7f5cb2909a62d027f4c2210471) (ReplayFast.packedGroup 6 0x21943d687b310fe1e746dc916120ae45b611882e4a2d71b4c64186d5187e147460c51698d421ad417a8235068d218e43288628e5f1cbc04f516799fa434466d4dd784ce35c2586c6d50da61b5c8158aff163a2c1c5868b150a2e175c6eb51638686458c191902aa2cb1b4c36b8add22c71b4c18e832b16d545868a8908f868e423c3d9515f8d4a146437a515d9b52110c6d9515980d61b4c36b9158a2b706941a0515984ca098c01380af2151455e0cd80e702b1403680686dea2ab066c86950d1834643428a9c06b0daa1b5c073817702ad45461958304a18f031c863514f88a2197a8a6c87f10fa426a8a5c3050f6621fc42f86b4a29333dc3088d00a28f11fc80251458da6117432f514388a202d28a0c0c5223544fe369865ea27b039c86e513ba27644f4644815d191d44f60b3815f195544ee6568cf102c6324289cc6d30cb944de058865ea25f10d432f51039a4a0624670510184921fa604f87e90f051e064358780a1bf00f485850db8daa1b4c6ba904f1ae5436642e87748e07048438390d90e16087436a86d319a21c0c0c28189031e344467a90df00d642a486980b3056600a487c8c971aa6105c1368d610c222b0a86cc6d70da6017c031806519ea354c0d291028e1702fc0948d108e07436c3838cd100a2087489b829b0dae027c393872b0e061c2c3b087412202354c89790d91a2144be89780510dae1b54369811506720d0c0e085390a5a359425f85150a32357c620904f0c223582880d12f00a21b5c369806d0566098c13390f9003a07ac69882371ad2031402e83ef1abe12ec08a50db8e0e3344028821d226e0a6c36b86d321b6354c03682b304c6099c8808269004e344486e80bf031233d40319128a1b71c1c6688051043a44dc14d86d700ca436c68880bf0312027c39387030f220ce41a182cea26f1b543698443088e35848278d5ea25f0364070912ea26b030c04f513385ca4204182513190fe1eca6e2c5a10b4e3712897d0dd19e944b6172912ba1321ad23c9c7830f260b2a6ddcd610b4e36ea38fc86d0e3d44a686782caa00b19c436f900510a91c6e38d86f4a07f36fc8908dce904b19c481f8824a24f011c047477380ca014c0f3910904921dcc892c86d0f05448e0299108a2431164882511f830e057c04f8077223b1c9c435871ca23701a401e808ea233047c88bc11b02f9445601e803f0301444e22184471b754446395809ea21f21743ed47798ef2206c3ef510d8e220b2a885c05300aa357a884c1e70449441e1b784bf0781441636a8536a20742a4159802704cd438636a86d30886111c6c3904f1b09434603590d08e1f413c6e04707843a1c3c38390e0a2031b5c0cf8340a187010481a4d39818610f43cc479390da1e4a64ac06f13db112c05a4707a1f227b415b86d70daa1b4c86f8341044e02a40588185035a069401581df03d205fc20b90c30e0e345c67c8c9b1a7235b46c58d8702be139c137897c8e0f014486b910122061c1c135826d1929440e14d8d25193e34046e580bf02be11244f7510182fe1b5464c8d3519ee34546ba8d7904e6057c273897ca18706a405489ed2186334a387c2b7217a1c3a870c6e10dae43840cf8365067143d642e8740a1e71b4c5b78b690c8e2d92873c74110ba1caa872c3ed0b911e6604f872f059a1c463888798a1af018c0328cf6a18f01a40bc90c68e7b21ac39e49ef80a2439a387c70f0f2f0adc113470f8dc60adc03487970516087436a86d3003a009c01590dd21c2028c0588185035a067c047841702fa056c38781a913dd1c3e01390dd03be1b8c15b87970516019415090d700a21c3c8728cf91b16361c070844909ce184420190f3026d1d3e426874ea1cb09ac38381271b311c1e15080650daa1b4c2218611154209243c187070e52027c05f8cf109ce34aa387cd3919e6343c6a58d4301c202fc38750e1856e438286bc6e3056e1e5c14586d70682430e01390dd00561b5436980b1035a06a420b8cd5199e331c6708ce704d618442738aa093df27bc6694db98da6294a4f7cd151ada33dc6bc8d75017e0a6c03180e10e1f1124273870e8f2f1b5c36990c2843b1b8c36b86d30f2e43d4034821d1b720adc4f7828b218707c4133501f84122fea6dcc21d1aa243d486186870cea35ac86b82310466368c6c78ddd007a01741a983f307de048409383f51a5e36e46e384ad19da33146e9901f0976150c2538bb0a1af08743cb86e30dae43940c290d71a5e0d4c14582b3068143968728d8f13df1b5c4f78338a1cb08746b590f500d21e5c13486e30dae1b4c15f828b0566099c01390dd1a16018c88090e5017e34bc86f8da2a2030acc87a8069218610d486280b5035a3762872c29700a61b5c880421da1ea1e5c14082831afa363c0328295043a06140d681a9034a067c6ec8ced1a1634bc8628051017e439404f510185920d0c19c50e5817e368c88090e4843b08740ad90eb1a16368c880c129024e34bc0ae8cc4a1a705d4875421da1a6087287ec5f10435434e87082b71ad6014c05990f50f2e0a0c6c780bf21ae0a046be829500ca1b5c36a8339068606ec3b087030e4e027c86290d2a1eb43d40549100a1eb329c3cb90f906a634bc05c82ad00c243f46be90f5220206b40d481a51bb233b4685815f00a2431486b90e5013e0a741138d6aa2031e5c87c82ad0dae)) (q (ReplayFast.packedGroup 6 0x64405980ad00c61b4c36b802701b20394133813b026e0c0465850e7813e439c08a522781924872912c6d50da6105e0378416a4472944910ca530c8e296290fc44f08b236fa90ec2ab0169480e6e48dd30c22480a650cca1232e35da8e8c74b0f061f948e8520387621a1433e86d30dae480c6b151b1857246c28cac6d32329485e3699216a27f0aac89f521b814e02cc16c51d18322018c8e8521988ba485e15c865ea42b113c22e8dd2a42702cc29b5211889e14da907c29905463552906c6d52417117429b52098b3e2c52903c6d30dae2c6a902cd651bb21a1433e86d30dae3704901c5d32403169c58a51978552465a8ffc60d200947f635690049b6708746d95095813e425439351fb814e0b6a8fccdcd0d0a19f436b85d31b762c628fbcdc90dc21b5c2aa8d250a822c2a8fac09f0e5621743ed83bb23e7167432e51cb84da472a8f8c6e3085d47be36b806d0da60ad4133802b0daa115c20b51ed88a247ae36991e9856a197a8f3ccdf1ae6369c07083010275436e394886d0fca0ffc86d411d8daa35c468a8cb11af235f43778525036e04745a751e58e62027a8f1cce709ce3382855cdd909ce42aa8f0cced088633828efc85d0e11476e8d791daa3a30ff48e850ab8daa1b4c85551dd8daa1b4c6d38dad209e139c6d451db9ae20a846d951d9a35635e2658cd1502ba32c28ebc0a3015e0b628a4c1552292342a202c6110809271636a86ef09ce27128d7c29f235d47562a09022a3a746fc6d6819f1a5547463088400a3631b4c8d843fd853e0c04009801502760ff412642f185e24012889d1131b8e10fc6e651cf9b5a06ac66d51cd8e4e027a8e5c3450602296a8e4d1b5053235c2387c6d50da611042228da9209e369a307c60f054a0a9c6ae460f9ad60a8c6d944e58e1e372a270c6d51ae235d437784e71875100e031844905de36a4273861108050bbe36a86c90da61b5c377830116062c7c27384e509c2183c3048d6105de40128e3c61115fd438e8718224a38b33b436a86850cfa1b4c36b824d162a1e0c2e9886d209e1ca46708443013d469e36a86d30886111c8d351c3815e197a8e0c6111ae146fe0d081ad1a3546f643988570ce146ee36a86d7063a0c8c58151b98daa1b5c5a7832b15a92b4e28e8ad2a36f02c4057913e9baf02bc05486d30dae077c0f38dd6a36b0a7c14a8d82a36702c405786d3087e110c6e08dd92363171c33151af854e35f28d6c345059d46ae2a08468a3530d0c16d50c5889243128d3cd25209e348a8d2c441013d468e6c182ed19a946868b18adca31307ac8c4519f8a8210ec811519d8fde11a23e8c85d0fa1466e0f5828c8fc31f043f05199869a0b6a8cbc0690da61b5c13f8262a32b0abc32f511da23a027a8c9c047050246460f58214a31f21b48c6c729013d408e04f846920461c9a8c5cd6d0602360a381c06d0e05462636986d700da09f413251878602091a8c2c5050906145427651838a2a31428c0c2ad067945ce057917295d72bac04f517fa152039c0c1517d85860d2a8bdc2c316d145e618f83468e071b4c36b8702a2ef22048bac8730f6945ce05182da88e31b54370852d0a6e11c42ab51618dc21b4c8b0517181a60b6a8b7c7f90f821c928b6c44d22d70dcc1e4515785560b6a893c06901920a0c893513d839e05f287cc1db0aad406643187c68e0707c4158826682ab055480c8702a19b0aac113502b8d6a1b7c430887310e1406619586d3190136e63d1877d90a61df2655c08d03052c1e00d803d0306055a57bd0cd037d2bae426872c91c71b84091812706c10476370811d02320d82381c6d30dae238c0aa916322ca0c6c57b8b0705f62c74655870315d532ae33a8687095d2c1e36a86e10dae33ec8b5836095ef1b4c36b815511c6458c8b2831b0daa1b8457b8b1d05f633ec8ab836095ef1b4c36b88e30daa1c0c5758109020a055c8b747038dae1b4c2628af68deb03e4173434f855642f20aac6f5069e33f436a86d70da6238c6558cb90e06056400d81550cea1b8434384af15d6129c6d28db9160e07440c18557018a40626dcc6d30dae130457b47038daa1b4c36b8aff0e0640aa655c6d50da61b5c57f902b01ce42a4381c1a721f236b21a9c2311a810d3e37a86d71b720ce489e834f034a0d0415b82ad0e060d4c6ad8d81046234fa381c6d70dea1b4c19c8db9227a0d3c0d28341055a0aec15b86850cfa1c0c1108b150b96175436a86d30dae2bfc81582fb22da2c721a7c6d30dae19d43438cfb19560d3c0be898f01fe12bc575513da27a45be0938cfaa2db428c42f887f10fa426c87cc51d15ed428e34d86b48deb1b2437a81fd22650d4e8518cfb033e0d4c86e90d3004e006c87c8214a147428c0d28cfa901701ac36a86d702b20554013801b01ce202c10a516b8336073c0aa51618a7e12e4289855317fd202e14181828e071c0c6aa47b391021c56439880a8deb45843538db90d921c5418287b30f6e1ef443f88650f961e743d6888905ca0bd4104822122da45ac37a516d8d92422c33a86850dc645bc8b686d50da630dc28e8c10a2df1b543698c2f0a3a30228b6c5ef0b291c563538db90d921c528b0cdb90d921b4c8b08c830d421c528b0c6d322c22dac6dc86c90dae0c143d9887f0f3a0bec6c88cfb034a0d0415b82ad1ab645b46c051618da6320436483050f6e) (q (ReplayFast.packedGroup 6 0x1a1433e86d30dae04741779149032248fc6d48d5d1ae236cc89086110ba6369c61b85a702662c52177c2ef19fa499468242efa4ca48fa08ed0d70daa04741779149198a33948e38da91b66033c3088d910252377429b89bf87621b5436991dd09ca0fb402e803f007a445489d89be9bbb11646ee51c7a38a0c0436a86d30dae471c9008aff24b61844902c2ed1ad5480636a85371b89471e1d884591bba37148e391b9249a0d5c6d14ce5998a0bbc8a4867d0d0a1b4c36b85d319ca36a46ae8da71b66033c2d38611186e2c5427381311b5a36444ea911500ba04a42384ce5823a33948e2cd61231f0bb46704ce5998a0bbc8a4811d24aa435c5789105089e33924c5c323131533961808ce50cfa1a142e986d30dae44646b5861122c6356c1ab8adca2331b4c36b82ed19be33b492d920099cb0c04889910b19ca35ac86dcd63231e3442672d10b03ce0bb466f8ccb19ca33b492d85a701824712578c30115fa2bc427390db1bb1331608e8cc4a15700f402e503f89d2138c3768dc78c1a181c80242ef823a0bbc67e8cf5198f0bb466342ef823a33146e3845b24760abc37180cf05dd371e86b86d52216465493284351b8e36a46ae8da71b5a336c1b784bf09ce28b4110922d0781371e932923b060240fc6e38af1a372076c578503f8dc215545788dc7a3c637141768d6095e32bc46b282ed19cd371627391e305da3592662cd710a4b354c1768cd285df02d4034842e823b047c08e8dc5229233146e391210762495436a86d305de36a468d91dd1b66184427283ed223214944df815f193913966d68d1b0daa1b8436985551b56150461342efa2420ec48a490d7215640fc17784e4a07f0c0489083b10daa1b4c36b84430c22238457f84e723a234ac4368729013e02e40608ca3207e0fb429250ab860244841d886d50dae34bc85591bb07da4464292898d02be329a8ddcdd90dc246ea6e3c11f0cfa1a142e986d30dae371c6d48d5d1b4e36cc91b85a70c222c54098911713a9371e36a83011b8e37348fc86ef24c1371e36a853715fb0c0436986d715fa184458f86ef24092bf633e86850ba6033c3708dc71bb2139c57e90b9237715548dd8dd2998b047c66290c982423662662c67d1b8a1a1486b811d1bba44842e9844f0a26495436986d7198a35746d38db30b4e184461b8b15026244644ea4cc586023314901903e998b0c0433e86850ba6442c21a86d30dae331430891d1162a21b4394809f018234442d38d22998b10d40538d6b1a5e079c060809f0e5221b43a58783048e09a4864813501ba046c6624ddd9bba0ec4226921f1b52372c6e683010dde47da90fc6e10aaa10d492a921f1b5a35946ec8d2b1b9e014c8c7c0c1231e474290fc6d50da6139c90f91bb1a3636cc2a08611184d46ee36a86d70602493457d85411a5d377605386850cfa174c22f8461217237746d48dcb1b9a0c0437791f89bbb37746d68dd90602436e30892049bbb19f434285d309ce487c57e8c370c2236ca57ec6d50dae0c049268afd1ad6168c6ee50b987ea17ec85c805c9b8b047c93391949963139c57849299b56030468d411d823e0472270cd7d0d0a19f46b985d324b2138208ecd75125235f42218d5300a633dc92a90d70daa1a1433e8d151962047404f80b9018232646bb852507ea0fb42e58dc509c235e423985328a4b00f4813411d8daa14dc396884d10321ca4436874b1a2a35f42218d531ae235e437784e70a4a04742a081372376004c86d4cb19a2a35d46be84431aa6014c92a86850cfa32c404f80c11aee4924227844d24b235e42e984e0996335f42218d5300a61cac42e87db196235e4922844f06de49646bb83db077532c6394886d0e9632c46b84929823e48ec6bb82af019e33dc6ba86d50dc23454933920d016a15546bc84e71251495692a829f053a357292ad2551ae1499e933926aa4df3664936c4e71b3d49ae0539269855e0b6a933c6e102420d82658c4e719611ce64268738a4cb11748ca5263886a10fc8d88da6a4c314dc6e5525f868a06ea92dd25b19d947266c38d6d0c22363a8dad1b5239235b292ec6111aed496e3088cd2a4b335f42d38d52a4af01a4037842ea4ab0a8c6a9525382b2494601390cca47711448ca4d05832a066467390d11a0930de6ae8db30daa1a1433e86d30ba6369c2d38c36a3771b54342867d0762169c2e98c3b0dde48ea897c6d3225d46e68dd91b8a49f0d148dc44e58daa1b4c27250e1a1c2363a8f5c43523d5492e3f083b8a48f1b543698c45187a191c61c521fa43e491c924924b249e49348e3524f9b5611346d3524d8daa1b5c18086ef1605492e9238dd3089a371a924cd77089a35ca923c45108b636fa494c5411251471e36a86d30dae37046bc8dd9209e0c048e38dcaa3ab144c12291d4880b0dbc20252418daa1b4c9204af18daa1b5c5818afb0a322bc2922cd7908b235ca921c36f07fd49065f983bf0c8e2fe291fc191032636b2122c4610dc206c42a0855504890cb668d829f1a29091636a86d30dae2bec6168c27048a0cb46b8523d8a8230a28e0c6d50da601b48e08930a46f36cc6ae86d50d0a19f41d885d3246d48ee6e78d792473035c91852378b4e30e291ac7d9246721b43f2523180da0aa405a522f9aa6465c64b522d8fb221b43f283fea45732748cb8d70a453465c2174cb1822e) (ReplayFast.packedGroup 6 0x6fc5758c9b0daa484408e80c70dc20d8c292817f037e326c36a853703ce014c180920f0322018c21a8459048e21b43948c8b0ddb480c6df42478602018c3c191d1048e09b465341bf8dc60a3490786d50d921b4c6be8d531a2a3264029834502be06fc4cb8979133e266c28284e90c661bb48ff45258da61b5c8e4918b163e0c8c56e40c78a4a2b4c0638af095a71b4c56982b5226d031e371811d0da62b4c03682b50dae098c13381eb0522149406380b508ba04a49368cc68a4b2b4c36b82b50da601b413381eb04c609a408e920f0322018c2928d611b0e350c692805304620d1405f91eb0591149608e86d315a60ad489b86e30da601b415a86d704c6099c0f5829103be149422e80c50169149637083630daa2d2c06280b508a2116c2aa910b1a2e358c68885251ac9345e37083631a2e37148dc4d1780c606449078c8f0e5621743ba86d323e6089411881211a7d2d2e36a86e10dae345c6c580c509ce02d422885551b1215045a58afb063e30b2569c6d315a6334e05891c2992f0fb402e4aeb9a22472c64b4ad3823a2bac5698af182523662569cd750602361c36a86e106c634941a2920b0daa1b5c56a8ae315a6372a575c11d15e22bac66986d5202e139c698c1291b3d33b63708ceb82520d7a575caf108a21b5429b8c9a837f064403186d50da635b464c8d1502be02ec1a281bf1336265c3b383fb15d532fe396809e9937047464d84e71b8a04846cf4c9b8dc20d8c8dc4c9189ce46e24c6c6e30dae0a340bf8cbf0602263464884e71a56472c6514c918daa1b5c56a8a5f068a09b4648498d8daa1b5c68b8c9b1b16057c273898c997f1b546b68c991a2a35e40af834509ce265a578caf1197e04a46ad4cbf95e2354c180811d1aaa1b5437086d706c634441a28ad509ce482c6b24af1823a2bc49068cbe99cb10dc89a4cbf80a6483c0c891f119d60c040f38ce51b9e10dc06680631b16030c04f872910da1d2c3c1824704d2446c863815b197e037409a4ceb9af233962738cd38252331e370835f23712bc608e920f0daa1b841b191f124160314029819100c6183c18081e7191e1ca4436874b0f06091c134911b15e2056c09c813501c2478a647cc8b1b1234a46e780bf2349322e21b809f0186030468b4af1818a445c88d460f8dc2155436a8d6d1a2a35e46bb8525868a117e27385411695047636986d7023a02a4057818508be33f46808cf500ce014c15191b72292342c8c4919704c6110c6798c8f04d200cc09980b919e20674663445f823a061405780a90d0a19f436986d700c6117c2928d5d00a6375c645860f1b6645745788d71245646241338d41005644842e58db1202a16841198dab017a438a578c525191645746d9860f023a35746eb8da908be0614051861115e2334c8df8ce507da42ac0298063193a02e404f872910da1e0c02e8249008209bc6a04ce5823a117c645867d0162028c34286e323e200f488e842b0b96336e1b983eb0795334e0d78ccf82523642578c0a3033a06ac4df45258a4a35848c790c90a4b322c22f811d015e02a4342867d0da61b5c29282670056336c5784c378172447a578c525232e47c2292c11d19a606846678c8b08be028c61b83ed215614924c7c6112341149636986d702fe14941808af10c22458c4c78add11c644ea66dd1210b964052667c11d033a028c05786e102420d8416d4cc589ce49348dd4cb18dde15046164c8ba36e047261bc1a1162b1b543708afd8aae14b24eac54115f513861808cb088bf018c08e81850162442c8ca91130c1e117c6d48d5d1b66369c6eb836f0b4e138466d80e113aa18446b8922b2312350401980170e0a21b439487d9013e441c05c91d293ab19f46ae80b1232a36cc6d385a70d0a174c36986d7186e2c5427381311b5a27546c881a1137b049c0be44e19aba02c48ca8db31b4e169c33e86850ba61b54088819d239e346c2738c370c2235c4915919702be05fc4de445f823a117c6b0918f016246546e68dbb0cfa1a142e986d5033a06ac6e586ef23f230ec18081311aea27648cb817e88bf117c08e80b1232a183c33e86850ba6444c8858063030a028c05780a90da61b5c2708cd303422bc457e823f2312465c131826704d2077c6458d5f19a234449178d3106de03840af80330172005c662807499170bb466f8ccb199e322c85c85a7017233ac11990e295fb19f434285d30da61b5c85c8afd1abe354c6b483010c224822669c4e1023a06bc6e281c92371138608e86e1033a06ac090836124da46e222fc67d023a02c48ca86850ba6117c6b08dcd1b76463c6e486e1033a06ac69285551b9615043778c5688bf047405891950c1e19f434285d32226442c031818508be13840d091f100e2465c5788afd21b648ba57ec2ed22320c046694af19ad60bb467644e188be047405891950dc62bc491484e088bf047405891950c1e444c88580630dc206740d58afd09c2462409083612372139c6a58dcf1a56465c22f8ca289c313846bc445f817a00cc88f411d823a01b4154919708be33948f85121819e007488ec3ef00b9339606b844d0169117e08e806d0552465c371845f1bba10ba22fc6d7023a1b4c03682a904ce339406780b508be0074236805c9bbb035c682c44f0169339608e91970dc648ec2174cc5a3be1c82177c027022d04ce88e8078823b)))) (q (q (ReplayFast.packedGroup 6 0x1b8c16c834f065a0a3a202c9e51a5d0bc608e80c705564512122c43f086e36fa08ec0c70e06435c36a86d3247e04746d48d711a3636b4067844109ce09146d991db0c2224b44df8da7080a1f9c3f2885d10da1f6c394809f0172327401e805d07a612dc92042459b5a110468d87032476100c6d589291b4e09142a08055013e1cb44268819096e148a08ec0c70e0604746e58d7506020bc46e686ef23ee031c3818d751a4a1b8c196834f193e05fc1478d4302be09bc4c442f19b96349436a86e10dae48ec2aa8dc923ee150457d851d15e50476063811d019e48fc155870321ae1b8c1a782f1065a138614782d8865b033c15586850cfa00f402e83f507da172411642f189c20cb469580c1086e0bc2270cdcf198a35da178c6e10aaa46bc36986d705e20cb46ec8d79060218440f188e10fd20932196c6e10aaa1b542738cc51afa32c468a411d818e1c0c91d832d09d2100c27284e102390cb614f832d1af235dc273824489d30aac89744e18dc2155438184e91b9e13846bb44e98e06030468a84e11a55139637085550dae01546b98dc11b7e348c180854111b5100e22d91b0823b48fc38190d7023a027a178c6d50dae34d46a58d0f0602139c4ea411d8e5221b43c1872710d61fbc1a780cf24760aac38190d70dc60b64134828f00e200f402e83d3219a077c8c38ca123b23452063c11d018e06fe0948cfa823b031c08e8cfd19f21b841b18cf1068a263c67e416180da400a063c0c7199e031c08e8da900c6346c0c3816122ba0bc40df43538d4e4012178cd831a3602fc6ae8053052e36cc37083630da61b5c178806d0806098c133826903d60d4c8944403815e02cc88242f1817e014c14b809f0e5221b43c186d31ae2079c308824922f6294a0dfcdb31b5236b427391c1037e0bc42018db30d0a19f42e592468807034437186d30dae0fd4861805d003a00f4148826485e336b46d98d1b030e018c6c180bf1aba014c14b915d013e1ca443687e5080635c20dfcdad1a361b543708dab0aaa48f20b0cd5d037e0582164c04100b906fe22e86d3238644120b0cd1b030e018c6d6844109ce05848f68d83017e014c14b809f0e5621743ba8d7101a211446c1829700a61b5437186d30dae196c5808c3d0b3a090c8848aa3051608d48618db082c3346c0c380631b0602fc02982971b5a110404f872d109a2064393886b1026139c32286e10daa1b2436b8dab0aaa13942a08afb185a148c35286f310fa220443f887310de1ed442b83030c16184c36f867102c211f428840c7837e2bc4063811d0daa06fc17890170342483c0c8806309d2110c3cc82c91ab6367402980c319ca1c9c43587ef08ce119429c853307b611646cb498f8dae25e656f832b16dd1e660948d808a4b1b4c36b8301131d13a60948da289c713a4271900485e306fc57882f1037e324469842f18dc204741af82c9825206fe063811d241e1b841b181bf059235846c38d2500a60d1405f89791b9606ac8c742c9837e02bc05486e1023a0d8c06386d30dae326c0d5852504c6091c14089c504d246e427184e9241e064403186c913360d1405f916507f60b2430686070f320bc4668479980a61e62164cd6b1aa2014c11882c89337468c6aa45258dc20d8c292899b138b34441768cca93370d148b286eda4b6481430882ed1aa5192e36a86d30dae2b5456e84e70c2237620dfc6e1023a0d8c063920f0322018c36a81bf1ac2361c6e68d2500a60d1405f86ed12f2372c3258537086a2d8a325cd871a4a02fc03186d50da6327c0bf824702be02cc4cf899b0a66192c29c8af692f334946e6819100c61b5436b90c50dde027c5a78ae30e4e04c4435876103751bb66c38d25068a1b841b186d71aea117e1808ade837f1b8408e8363018e483c0c880630daa06fc4bc845f0dda27146888d2f0a6e014c8d3806d0da61b5c059844f04c634a413482810186343c1189128938b483c36a8345138a14dc6b586850cfa11642e990f2938b02fc1a2819100c61b544e284430a6e2d8e029806d0da61b5c059844f04c609a41408d39059208c46a349c5868a064403186d5138a14da575c53903812716029806d0da61b5c059921504c609a414090cb0462354222fc6e1023a0d8c06389c515d6117c6488d6495d71b841b18c911a55117e062803d0dc20d8c36a834515d62d340c88063017e014c9078443013e1cac42e87db0dc20d8c648834516c6325c342867d08be44742e54b6389c613a422180530d0a19f436486d30ba637041b785a707822d9c5b186a51b8d2bae6ec84e7249d2b4e3778b4e938b1b841b1817f15a605fc6978d2b09ce2714663812722752b4e36a86c90da60d145698c911946265e0af8997133e40fc4cd4ad38daa376465384e702be265a22fc6e106c6155422f8d2f1a56139c923445f868a43cc36a8dd308be37624bcc6e106c6483c0c880630daa35548708d8f1922362c376803d018a14dc029844f08b236246c28c8b06de169c395885d0fb601741e983ba8ddb1b54909824780da1b8c36986d721f6098a0dfc6e1023a0d8c063920f0322018c342867d057a149464d81bf00d2031405a8435089e116488585d3048e0c043768ce50e5221b43c1897903ce47446b549798dae09343088d2f068a2b7a123cd7d1a2a0d1487941bf823a031c37083630a4a1b8c36b828d02fe) (ReplayFast.packedGroup 6 0x154c25c853f1681100e8688ce11976036c028845f1a4a440c875815b030606ec062876500ba21743a08115097211c46e543fb823a06fc38191b50dc20d8c063845f024e0fec0288195080602bc05181a700ba0f4c38786c9195a34ac06d84b90ce91b263708553032a1b2405f83450e151c3e22091b28e170144033806b0daa1b5c274815702b643b2364c6d71b1612e429f8b4115e60c7c60244e9804e089a201c0c7023a1c0c8da83fb032a014422f806b0daa1b5c875815903060364062805d07a6101420184e90ceb04543a1884d0e5a1f74364901b07da347c691836b077113a625c84711a55101621a80b5057213a41f691128807031c875815b023a1c0c8da83fb032a01440338403017e0d148764403818e117c8758183018a017436a86d700d60564013811d0e0609148e4916108e2362a1fdc067023a1c0c8da86e106c6031c8688ccb19aa0d141fd8405087e47842018cde87f71c0c369805511e2337c201925a837f047406390d1025a06fc1fd91671b52357468d8d830312117c0938067017e0a5c65c80db0cea43ac0d38dad0e1e1bb625c90e68ceb19d434384af1a3632e46ae8297031206fc342867d02b6060c062805d0c9636ac80d83f507da36946d88da70b9e129c2d184bb1769192e05f806719ca150c878872687f7031c86891c5018e4344370811d06c646e4907812d02aa06fc03383fb080a065432580a3016e1bb404f464b818e047433e86e106c646e4096815507f6117c33a805d0c960fd435f82fc8c9743440df920f00ce10140ca86c90e5621743a086ed034e192c0ca90d1037e01ac36a86d702ae0364176811509723592376d0eb0c97056c32546c980ce322c04f8d89017e34a2325c1950e4e21ac3b082ed1aaa3444385925e880b43446658cd5031602fc1a2809f0e4e21ac3b081c1037614fc0ad8ce7034e43aa08ec11d018e01ac36a86d7080a066c9294405823a031c2028da9025a1c0c6b88155219a18440138db3215202c490b461381920b6a202c11d0556031c342867d219a08b400e8027005642a4051805d080a404c91d83f50b911016063811d219a009c85481a721a204b40aa80a3030a02c436b806b0daa055c3708555080a34946708dcb0a7e12e4579832b180910160ad82ab0e06434489f91db24b6014416d83430c2613a4033840521d9184e68a86111a5d101620280c124b9183e03581a71bb90476063811d0daa1b5c035819b02b2006c869860b8dc647c480d8430865b0cb466c411d818e04746d4806b0daa1b4c36b860b232e0aa4133802702ae060c0938d908c17117c067805d07a6019c68d812d22ce062486881bf02aa49546b886111b6648ec6d58929086e027c393886b0fde10dc270c54308c507266b786111b45047606380cf00d61b5436986d7023a465c1548267004e055c0c188e305b50476063811d0391117e01f806b0daa1b5c58341c9825a055486886ed2389047691d86e32452031c08e81c8865b0bb46ad41c9819e0abc0e482d9055e1b4c32f80b1011a43aa178c2091ffd072606782af0dc6138208ec11d018d06fe028805319a1047640580b12329031e0638703023a45240e481bf19fa33c467c83450dc20d8c15c90bd19f20ae43818cf70dc633cc145826b13ce44e411b85b91a11072608e8d01018e1c0c8a4840319fe0dbc21f82b919fa33dc14f90d724760cb46818d0907ba07240df8cf083930154369818b018247d208ec1c91b2204a408e41c985e2047406381c90252182c22f8da28c170ae48dc914524dd072608e81c919d914960f482458572089a0e4c11d048a0bc40948da30392117e2928d98839304740948d99018e047438182f1069e1b8c305828f007a047c06990cd03be0aac116805d00d2072490e8435078e117a305c0d307fb0aac16c4245823a2bc406384032476047406982ab048a0bc41fe811f219a077c16d845f823a04a414f8191018e1c0c86b86d503b6073c296911b04d2461c3c3881b0ea21fac936924323cd0ff606982ab0e061b8c1a784e0865b0aac36985b90cb90bc6063811d0e0604a46b7411d85e236a406387031ae2435c08e832d1b66184436a86d30dae2c6c61e81311b2226f44ed432da4c6346c0c38d83017e1c0c8da84031b4e015404f872910da1f941b7921708ba36b427383fe85e31b8408e8363018e1c0c36b82f11b0e34946ba834508bd0bc61fe80d1065a325c063811d0dc20d8c17883fd0c160cb406887030cea1b54342867d0dc6406c02e83f50b92164c30784730a59183e33e86e10cea1afc180864b0aa62c348e48611068a34ba10cc1e90431182e06886e106c61c0c8da8d6d1afa34541a2860b07da42ac68a86d50d921b4c0bf89971931182e3818d6d1a2a0d143058d79017e110c0c890d70daa35cc02a809f0e4e21ac3b08aeb0a59182e36a84e715a513a621b84431ba50ff6063811d05e20ff2272c0a3014e14da1fec7030dc20d8c1fe86d515f90ff63078cc50602362c69583450c950bc606386d30572453c178432d8dc600f4021843085e3031c20182b9023a1b841b181910e0646d486b86d3242e02b405380b108ba263430784e5169600f464787290e5621b442e874b0f061f6c1fe865d0e06100c27281910b3a0bc41e9805c85e309141dd8dc11b7e348c27380c323a90476178811d018e2c5406782ab0e06)) (q (ReplayFast.packedGroup 6 0x7ac1304d2380ce019468d4d1f80c601840db816c9a37157430c4d1788fe13c268ac2b3061a456a688c0530fbe443c4549111001a0892687c0670886204a684c01b0429340e83480b500d205fa67ec41706ea10ca67dc04b04352d8e06a8b6299f31c7c3ec4cf383420354682407582ce01d2678c695043533b62b68624826702ec01a813299cf190c2184ce589ee1c3a670c59f0ca12b7603a8add0379337e39686c703b933660678cd580864092668c0e7033605cc0a849c58c722712667c15121d203d427e44718aea11c2665c4dd0a5d170e22785348b7f00a407480eb07a216fc2e18690998f0dfc1be8690998b0ab41a68cac997716741e64cb988fe13aa658c53908f132b606b82da994f10ec4094ca3835202d2650c34d05a932763f28468993718ec3154c918e7a43ba647c5670b25322e15782d4976b156c2c54b638a920772008c301053e031c3c08b63002209325b1c301032204d25a5c2ad05b52c5619a80b4961b0ab40d68ddc960f06b44f2484783c60924423820e95fb198432f8afb8ada18aa57bc36907712bce072811695e316741e54aeb80520f22571c1bd00ee2b7638f876295ab089400a83ba95a7117443949ef88b20f424f2c2bb2079275622c83ce938b159c31549bf8e6e1c824dec56d0b9d266e39a8100932f0dcc4c7c459079126363f2846a925b0b94494d081060523c6068903491c700ac10d48e1889a0f2246dc2e50f3e1f141a3487f8a8606f243ec11510f716ec3864287850e1baa43cc2970b4221de826822490eb204c877487385761982438c4a7020121be82a821490db1ce4386486b8b3a0f42432c45b0a612176389879c90b70da41dd48598c761baa42bc373075d215631e828c90a71b7c3e4834886f30de41bb869090a310f4232484f85760cfa426c2f510931ea43ce4793852a09ac0f187930491211e3b6878490830fbc16447798ef20eea41dc19313dd04ce03081329073014c871471b8d961c6a244c6a12295121e2438488906f01948c34833887646aa418c29923590cee365833a905f1b5c8294773853a1dca415c6d1226520a6368915090431b2c845461b8d9a186a30cc6cd0c31185e36686168c2b1b3430a44f38d9e13ca277c6cf09dd13ae36784ea826b018c09a407980c201e203ec06100f909260328248826f018c09b413b80c604ea1dec05507790eee02a83ba80eb018403a440180ce10021dcc05507710f0602a83c0877f01541df413980c604e2112c05304490456028811487ff019c1ff407780c201da03dc06100f50936032824c8de31b2c37843038da20c0a278c6cf09e113b636784ec903f1b3c7fb43098da20c22183c6d1060d0c1636883048de71b2c37946f78d961bda125c0650495207643288589037219441847ad90ca1eb240cc86510511e1e43987868f1721cc3c5475790e61d5a384c85d0e11205642e883690072174401476d90ba1db239bc85d0e6d204e43591cc8e0321ac38047e390d621223e5c86b0fc51f263e587c88f7b1f2c3de47a78f961e9a3c7c7cb0f1d1dfe3e5877e8ebf1f2c3af480f9042207a405c821101d1ff641087fc8ebb20843ae480790a62102402c85310651fee429882a8e2721fc38947f990fe20ea3f6c87f105d1f063e088508fd71f0440e47e98f82201a3f2c7c10ff11f563e087d48fb7206c42747cf903620e2245c84d09151efe42688188f6b21344024767909a1d9a31bc86d0c6d1c1643687048f3321b43e746df90f61b7a3c6c8790dbd1e1e43886de8f0721dc36f477590ea1b7a338c85b0ce11c4e42a86708c6f211c31b4511902a1442245c7fb0915005e38980168e1b1c3400b47098e12005a382c705002d1c0638080168c17061c30547518d9e46123a5c6cb22bd1d26357909e8e8701b4830474180da418a363c6930d8d1cc634990368e5b1a4c81c472b81a24042394c0d52061165634a85948c4f1b4c313426780da099a12fc06d04bd0986036826084c701b4131472780da4002132c06d04c90c4e36b83128d7f1a4c35f44af8d2e12ba27fc6d509fd18ae369862a8a031b5428045038daa140a27ec6d509f9023e034808e8b271a542c9459b8d2a166a2cbc6950b2d166634a859889671a5c25944ad8d2e12b2258c697096118a636986288c5b1b4c31646258da61892360c6930d811b1634986c48d871a4c36143198dae0c6218ac6d706290c4636b83108e1f01ac7f8415380d6054a0a8c06b02a1055e03581568e170dec82046ed8082409a364c0d1218519d631f86ea8c17018c06e815d026911c62b9802c88bf1bfc37544058f46100e429878c87f7190c145432d8dfa3fe20e4c6430855056640d87be82ab05640aa41bf8a322a3a0acd247240e1b4c09889da823b1f043f640c790d61d2204fc09f1b32031c04f8d90818f031c04f811d033604b40aa81bf0e061b5436b806b02b2009c11382b9039106fe06390d1013e0cb208ec0c708be027c868860b22a604aa04fc129023a031c09681bf0e0646d41fd91671b52346c6c180510312049c03380bf1972036c04f81a71b5a1c3c376409f818e04b48b38d1b023a360c05f8da900ce117c0c480510e0646d403590eb02b6060c32580c51b56017480d83ed07a610146d28da7013e0dac25d924b0e610fee370811d06c6031c86883fb1b0e34946708127017e0d1420181a71b96) (q (ReplayFast.packedGroup 6 0xc9e05680ab00de01b433f86af064d22562f8859286af1aac2b09004865309cc71c407380e6257c37d8357015602a4050834105b20d7a138c023044d01ce7378357119e01cc1948895114638b4055806900da008c035850902621b447788e131d6609c436f87bd060a0bb41138eea9213076c1b24895919e01cc1ab83291146225448882430c6601a4036850f1a56242471c815f03b63c32484c4c51235225646780730652228c368806f00da2254484893d0a1e271449d89078c6a23ee36f87a7113d225644a8359121922561ac86fd09a223ec449c1db101f11cc2ab435980de01b44e28069004a006431d835886533b7c4a0407380d201ac19488cf00e6203c73486d11132141444a86df0f4e224c44d889f84160b92449ce691132141436888950dbe1e9c17380f909a63604449489580de01b43198635113e271444d480f9dd2133c44a4329839e05fa039c4cf00e6132448340739cde0d5c46784cf0a1a1b4403986350dbe1ef47348329060a04c42648916865339a4194813112690ca67348935065639bc1ab88cf099e143436880730c6a42b483c8751124d0c9e330862c80e71434368806f00d2017c036806b12921e3440784c900e624844e2891c80e714341218e7f1de23af471c8f7906520c9c039815f211610dc2208544929301bc034806d0c5e18cc4a489c5121a0e9c2184e7d8c8a1bca739ce7d1ce6057c6f648b38f3e0b9a1abd1071cde0bec4af88b311ce0d5c4674359886210bc23983ae86af3bbc0558023044e0d641ab8e758c821a543754357869a0d5c73a806900da008c4a48cfb1e6e0a3a73ac06900d605ec4518dff991a39d41808dfe9e6f22f4350862f0c7a255c104855d117a17947ff4eef80d201b414682890c8243ca773c7fb0f4522ce45988e69dbf01a403591029cf703e40c04e719cf2057c6f24e4786560cea708c8bd0bca25226ffc06900d637fc73a48b3825222ca678c26f04d6391a459c2fb12be3ba44598cf11c22228c646813121da38b673489349c2338b41218e109c5b01bc03680ad015618ec710cafd0c5138468658e6921b534ce81b886099e309a400c80231a66441467882151dbd34ce0558269014201a4036806b1c1e3834773827305b23bba678c06900d609bc1358e1099df38b41368f3691671bf477491071166049c4518c8d048618ec4ab4ca98aba161a646c06d1ce232340af81631cf53236738806900da37a40ae8e20916701bc00c806d004601ac37586790cee439c67885030c5633bc6468931195222ca677c019004633c4036888d113e32a610282431a653236034806b02623234654816719dd441e05580a900de0d0404f510584d24342865d0cb113d440e0eb817e9dd302b405580a900d6073c6814e6980de01ac7344edf80d201b40358e0b1dce09b47744e69891a140a706c019004608526ffce0d05da39a475881671bfd39be0548021022d16be2d786909c1b01a40358edf1cde059c7064d2b8da234aa770ccf1051d39c6034806d00d6383c77081671ce143ee05580a105b543ce00c80230435432e0988930a18b1b443c34e7f8da24312725ce4b1ded39d6034806b1c4b39d48658e7f02c63892878d1750f5541ce83988829ceb39d477250ef8e3221a2876c0210032043a875c479085d439e01080190d2e043a871c51709d9438635082e710920bda86dc90d099e24f21b0c1cf06c1435e034806b03a205fa869c81d1105434605580a105b139d673a81671c29432e0ae815f1bdd392e725815f1e25432615590baa15f1b2c3198647215d43163198243215a44c418141f783ee07e434850c38d2207e418b50b980ca0a5439750ab88860dbc2d383c0a11703847fb4f258a7a150c79250638d461bca830c1a10169416622d83cea0a707ac12f50419c9e00c474d503f869240e63e290378f3e0b9281ac5e3174540c62ee85d7173940968a6885e9ffb3ff435a4edb8aba162a76cc7b309d93aee76c8edb0b423aea80dc4e707fd4066308840090e300e4438501780da0acc05a50118c76189a801c0db01c23782800c0f3214d3fde02890e69fe3013c0164ddd85a6190c042828c9bb318fc2cc4dd7852a078c13582489ba7111c2cf83ba9b9f02cc05382291b9b007402e4dcb834603b408b4d9d88a636726e4c30d0e810b7630b831b047e0c4216bc2dd014a0b5a6e3d06d0f8d37166e283649b33076c6cc4dc5961a155a6e0c55b0b0d36fe37d86ea9b77039c0a84db1873e12ca6d6c4ad0d16164a6d5c48d0f6136a6159833e9b4f12342564da588ba19826d1c6fb1b3f0bec3614d9d86f60f2a6ccc5570aa60d9458683609b2f1afc33f85949b2306c42a94d8f891a12ba6c5c6311a4513ce28e84f29b1312342584d87863e0c1a6c2c08d028e06026bec69b0ace104427e8d7d0c49360e1d384b09b030e942594d7d8c8a144c3784d7986460bda6bbc783100e18626b9c3a70b3135c63db8d6fa0da0b9a6b6c257062d35ae2b386249ad3075c1b04d65882213f26b1c387095935860a384fe9abf0e9482c4d5d8ad600b2277c51709dd3556159833c9aa704342584d518ad615a40164d1f8a1a347a6a5c48d09f9351e33f85989a2f141c68b4d43a0320d226a0c1d5038e02d269fc109095d34e607f816e9a6b1e3c13c4d31a2621d52697c2570c4d34ae8569131061134a612b83109a4b) (ReplayFast.packedGroup 6 0x11e294ec6af0ba54a6e053841697e7309c2648bf2a5331a9428e871aa52f105c2258432a52b02c419f52938052105a948c51917dd354e1d48d52a2a7454c2cd528f8552099a946c0270052099c0598416a4cf02bc0589266a517069419e528981a20172943c12d06114a1623e881ca5070c6c17a528188ea02d293fc6930df21baa93ec4c91765346e3188d1aa4f713046064a558bca295293cc6a706461bca93bc1c3016949d607c812d030149ce09f817ea4e30e0c20b5105a20a0c0a937c6d120fd49b61739099214549ae22b82b524cd07e60fc81eb0b29499e133802b082d48169028882a4cb133c2688b94a4c713142688b88a4c313445cb525d90ba0b9a92dd0830de549661d08894a4ab068c07681528f431e8417351f98d9647e2927c5ef0aca493a929c0ff13ad46262f79188a49f1abc2e4524d93b603fc5f1524ba0da0baa924c79d05c9491e3238ba2a48b191c62a52438c8e2f7a5b9c4c909a62dca920c5d110c148f607f923ca47f14745fe523d836e0b9c6e3834aa47714747ce523781864252917c55d05e31794178522d85d648ae836880ca453007c10d521f8ce61baa90bc2d3052136fe3498dbea42b0c2484082e4a4270ed42d4461b8ac2191c30d520f863e2be2906c5d30b9617cc1e4520b88e6153a904c3a10b31481e02784329d3b0e8c2194e998756084c2cc4e959d2a3a743778e98a40b218c851520393be03fc5f45201833602d28ffc3ab086547e63c38861214535de3668d76a3ef0c7c41551f585520b6a0b5c1b702d547ce073810e9717133426784c1171547c61958829220b45dc3794fd98c622f5a792c6cd0c6215746bb4e839fb214f42a18f25094e3a0a7ecd1051fb214fc7915105894e3a9c29f8e8095bb02e456e4d7d8c7635f2244c6d109112b8e05c8ae29dc31ba47704cf186d64412677ccf119dd245e2ef8916a3df030c1674ce1888e33822dfc45b0b7d21e611a887893cb01a44f251b78c7a46da8d1c0dd2345462e019918aa1b7064c86d51ed83a2154a81ac5d72069477e05e807680eb00c403a44f3890613ca277c50509dd20de14f8836906703044194831817e20c28e0c6c70a5946e60f9822aa34f10dc8e0511d834e46e276dc1a7236534ae01891a69a1718f46954d018c623b6a1fec0cf07f933fe191882099ef06b44274b6383422d8a67ac0cf22391c0e03186d30daa019c680904f19fe019467b870319ea47bc68586850cfa477a0abc6d50dae055c01486d321d202c420b81a5013d35ae31c8d6a81eb069c07a50a18b664282672c1a719c91c9e1588726a3d7051c28051e7828e13fc3478316a3c7018c0328308a3c3117415a80b4a3bf169c2e9894aa3bb0c341b151db8d060c428ecc20b04f134d60a391c69a4718fc4a3862f00c20194321863b12aa2334691820b1a6a21128eac6e7095a1a0436151d38d4a1bc28e8c5db040e18d46e051cf855608b28e6c0270036086a8e5c1e90455472634685cea063159c31c8594877b0da41de4f7d8096043a5cfcfb51f8218447be4b9b819e0b6a27bcb9f20622e6a07ac0f509ed279606289e4a16300f41fa90b0a38f123427f51c5834e36ea8e1c571005947061b583fea37f0c5c1a051038b6e440a3a1c1f10e8546ee07a84fb214d46e622a84f90a65260631d8573081e18924b8c971040a08244c0497192ce082c4b8465d83520cfa32dc65b016619728dbc2570515428633f86770d0a1a2c85082ab045146d6024808ea20f169c883476d8e421db41074ae380622b8a8b1c1e122c546ce27c8152a363062405f8ff6a35f08542cc51ad832e46ae25f8114a34f059c8d2c0b900ed468e01881630201468608091978e6e1d32571c16715c544e601880b9227146562c9918f8d1612c28c5c27300f146262b28592a30f148c3f58746a30b1e9c175517b83ce20e28b3cee70b19448e14e9122a04b4094851516584e644a28b1c231222d45860c481c0a25744ac173515f8fba443c2dd91110016045211dc7a30efa08ea8aec55d0c62161a8adc5650b29454e30085ff0aca166261bc063186d45462ad85848ba31e7c17545cd8ba219fc2e6513982ce44e28a6c69b0de1452e2088624a293190c0468432a28b0c7c84d513f86de0ffa845c18f211544ee10482e4a27301dc4dfc9bf02013f9e282871a99f333e403b4fe390ba0b927f0cee705c93db63cc838a9ed73f847b68f6b0b3e3dba7f0cfe71fc216847f14fe78b46169c7f351379f5e169c7df513586462084899c347225f1f24444511f828e05f288dc5650b9d446631086230b91445e14b8838a113063c0c89088a2271a2c34781faa2170da41eb83b8a2130784883c2a50449441621b83ff07161f443f3510388b60f2a316c56d0c5943b606e8163026d13de27b90a6a1cf428411350db89ce04ea865c051032e1cba7bcc3830d213cde0508375009a00b2786c0f1022d3bc60bf818301ce429a777c7f90f393ba61148023016905b6404816c9d7b1b5c3754eb38dfa1baa73fc55d0b093346246854909fe33446c74e39833e405a716c6d3043a0aec32e4d81882210c244ac565112934ae2b382510c4d2bee373840b085d2526282851709d524ee321808d0519249e31a8207058609ea490c32306912476037806d15f5246e7a78f590c223d8248bc2211ebd24467be8e4f04da3e32039c07311cd))))) (q (q (q (ReplayFast.packedGroup 6 0x309c3a78c590d9a4cec3c3888116ea43ac28989410d4e1bc25bacc2725a64dc45bf8c270e9e3164366863f26761e1c44093670bde21bc922859907362dd418d906318a91d3e3a7936b21d6144c9978c60a5a718fc96983a10756340c9ba532f96aa2abc52182c32269250631f9245128217bc8c483ab26e9309e9c1874f18b2051c613933b0f1a202c0968c2918c211fc99784eca707051c9b5874ea703029c29a513d81f244f29bfc33f20dd4df636586cd19054ca60969328a6f71b9c2cd47018e021f341c650af8aca165a16ed0af0c8e158416e413581ba04d23a7d359179904d609a874f0e194de623f881e984f1b3c3668c2698831b3462050e388fe438a9bbc56b0ad23c7a9bad3670c7e164c2ca839b20aa3c7a9b9cbe30c662a228ffc63f011247fa9b8c63f003e02241d59296a6df464410a936d85be0c429b5c50718514da635082f4a6cf1a342b59310a6cb142c2838c2a96eb0c4c5ba82df1e3d46be161834696ff2dfc0a390eb25aa18fc29a80ad0812116422e91af0a060e6c1d083ab0d021a2c3478495005a0c5c3a181f90ba617fa96ac0a9261546be2278409085543ae31f92d523d5340e034806f014202b48754b8b80d602a405580ad1a052dfe9ac91af07422dca5bac06b26a52dce5ba8b8b16e62dfa9aed2cd00b949869a88310973307ec12c80b496eb2dd49308b98a6b714145e24b7597622f3c2658b74a69301ac05480ab067e4d4a601c06b00464c425cccb990986300a8d7d35926b618fc8d792590d6218fc94b935d00d202249a48f1e96ff2eec2638b7ea6c742d42cc53618d364c3a9afc5190a2e2fd29aec68b0d1e125c2cc8143105d4d6e31f935b235f00ac00f8569235d4d6e31f90df252d4d661d3924aa6af115429a5355833e05f29a9c313062a01b49a84fcf80d601b418a4f1fa6a200b40a193109e3b3c747e785431e3d3c7629f853d1e394d4616f82e100594d3e36786cd187d4a5e94b8430a69b0aa4130534b820225fc0de53498d2a1b5c16f856b0d214d1e640863315954d1661e863315454d0e63f863315914d062f786c4a67f074c1b152ed82124bb2999c47b26652cfe28c8b3ea67b1a0435f5133a2661bca8e9c51d23a54b4e2c992d30b354cee3198aaea67311ec25653378b9e172c99ac45b07914c2e05781ad20dd496631f925892931a5431f8ebc8cd349e419191328c33141436690ad20f21e0c403851709de2524096866f0cd2186438d823f26154cce37a84b0a663410c10a532f8a3a3002620c6cb0d9e310273dc7750f0641b420182e904f201c473d532d81f24ca60d8817ca64b082c367900ca3cf1abc0a391e7081a102427f874323d21a2c9064c17840a0b920b5cc5902d62f8c2608c169783202c4438cfe970f142c2828bc082d74c9469a848d09fe04b45c3932d18b24ca49938697083e276c63f816b0df63af2996c3a72653369c9924b87a64a12345c38c58a64b4c9462c8c3d264e0fe428293290906305a995cc6b0bc62e9a994c6cf0f1a202c7f5894918354c9e635863515854c961d39325082e0e042565325874e12b41d3863f089610cc053806f0d161664023808f1fda41540bb84b2a64701140474b878992134c3d88b86a4970424259416b8a1a492c365877520da05ac5ae9321258229aa0b5c50d0d961e343ae932102d5492e5b58ac718de082c990924b02d54c8607c8d8ea497492c3ac531f9dce37020b5c50d02d54c7624184eaa523145c948531b86461d2a4f8c20b041227c298cc89f15494c5e08484b093f7082c10489faa62b147428b8c02a6274c4c615850913954c4e282850d13854c4618b8313056609824b6c50512d94c3e34e869f18294c36096930b86360c527eac3e707ca0f7c7ea53098d1a0c42980d06d10320ba4980858aa60f0e1c7fe4fff8bc63ffa982c4cb17f54c0e1028a3ca6030e1c07c84b0a5ff02fc8b152fd836e248297dc04f009612c2807c323201d18563238615114e418a538ca8114e2131c53e52f994fe141454052ad8a0a4ab238bc7170d694bde19188da9ffb18c47fe8e7ea5970afc96552f589062eea979c6350f0d4bc623e8bf693cf082c10489e6a08f411c73f52ef8fb61f7a976c1cf03054bae44392e98c8e1a8c37852e78a3a2fea616c5070a1630b2972c4c518094b8e0db85769e5b088479652e18ce619dc2e447cf8f9e1f7a3d0c7a11a0127f610489fca5bf007486652dd8a321bc296dc6ab0e25484e2b08647242535762cd85950756357284bc31b212d4b6693e8bc89457179451552d78a321c6a96ac409028e479c27f868b0d1e20bc1898599084205fc9668e38a5a71a3441752d18a163c92967c55d0d9a1a9c17287a30f3a1fec389849d1a01402e36b814720154b3604181cd02fd4b2e0d8834aa5631a7495852c983b6154a963c4a71a013de61c08f78a58b461436f52c3898a133c5fd52c184160baa30ac5610c8e1852805d00b09fd4afe26489a4a57b06dc42947a1a30a20b22bbc3230f410e0e1c18576a5771a742ef912aa5731ea417a52b783fa0b9295ac495029e13fa959c4c513654ac62eb86b48cdb1e943d387fd0dbe19b425452af81fe0b9a93dd27b189d34ce69990a2a55b120c80252ab898a26c2954c311034a054a953c6cd0aba18c4952d0470b0d4a8e7928946a543106422584ad091e123420b529f8896) (ReplayFast.packedGroup 6 0x18cc1ab8c6906a71abc6d1427b82d62cfc0b5827b0f064cbc59f86fb0d260d4c40ec62f1d790d4e1a986cb0df61e1c3ba888120da207428b88a710411d4636587871102145c410831b215a41e437d8751103e04b4036906f05520bec1af481d913e2a821a9c6cb0c621dd42ae881d0c322a0c5dc847f06a52076836855d16fe1b2c6cf8bc28f0709ec365816b028e4e2c23d868b0d1e12346018313105e0c5c988831b066a1d0c3c1850b153a41a45db8b990d4a1d2c2048883103a47ac2ad845d08b24a745ee4a9d828e0c5c3a1823f06260cd418d9311105e300c34986fb1d7a18bc8348b99081247ac289845d08b21bdc94e92428f07051c9c5868f062e08fc189831b02d61a4c37d8ebd0c5e09ec365878711021d2c3c18e7b152d1e0e0a3831306361b2c34986fb1d7a18bc3c38881062e08fc79283f923d6144c410427b82d60b745a48b3f188206fc13d8c1b09822f9a13dcbc70f06100c85690790eea1bec2ae900717f20bec0e78365057e479c9bc812d09822a74105827aa3cf2ef424190c38d5a20725e3c50b0a0a2f1a803c55d0eea2fe478fc515183d2fe65fc8bc71b3f1ab49424bc18e36229e18d88a6969305ac37d938b0d02367a59fcda30d0234fa453c2fb06c11bde71c88a70ded2a0e28290ad20f21a942718750903f1d44986874a82d70b740b581bfa64e18cc3188ab682d706fc096816b18820b7440f8a8325222d7c6188c0b17821d42541cc0f150630d240fc1bf025a05ac6208b3f16924d7c78f8505200e14143a890e3103e2ee423d8d3e9e3f4d7c551820b16d52d265a38a8316992cfe0df812d02d6430c62090ad20f22a4e6228751183d2a0e282935c837f0b740df8a9305ba05ac0df8c7316be4a443538a8306461c6a0dfc2dd25a605ac5a48c41037e0c6c18983150d1e08fc69f8323167d39ee1058e7a967f29b4105932f1cf506fe0b58b49167e479c0b58693037e3c7c3478d3f259a1414353871aa59b06fc5478a7f0d4a142c38d4f1f837e2dd40e1817d02123c7c34c871b0a164be20dfc517037d479e105935f16d733fc5a7d08305c92d260b58c4116920c6c18983150d1e08fc5a7820b1cf6142c2828d3f178d2d3e6208a9d154e120c3568505200a15745634b4998822d245b587c5069206c40be80f9169e4b325b5c79f0f0e0b94282820b154d09ee13d807102fd2d3e5a7820b23ce2a9a5a7c2eb0f421e9c1c386df24964cba5a4cc41169e2d245b586ad0a0a120c968c55d20094b368f38c3c967f2cfc5a38b4d0d4a3f9a59fc517167d479e282907ea18714146224e398aba185a6bbd1e924192a0e2828c3094e3191c55f49eb84124daa266c6d721864c420b5c14727161a3c541814727161a3c24692cd06260c6c18b823f13d60b7428083f923ce102471c817f00e205ac96b8a711aee13342608b8494e3051c28092d707f24b4468d88450f1e476453852d78c664dcc2608a989aef2f6c30a8bd295074b545ba49eb85ba27ac5418a93a64e18cc55b4a8393d6051c9c5868f06260c6c9ab82dd1aee2aec5418a930a164b5a6bbc9eb26ae0b746bb850b17ad35de9c589eb028e1a3c5ba814727161a3c18b8743047e300c34084930d160b74058930b23d2140490683f902d635dc36685611cf60814523538d8d1e4e2296bc6a525ad27ae16e89eb25a718c499349eb828e4e2c34789eb16e9411e2858a8899531b3482349eb828e4e2c34783170e8608fc601868109261a2c9ab86930dae02c40e1930b23d205fc280920d084210741fc816b25a6346c1fb883f0baa2064654820b04124b444f55389828e300c5ba81c326164e229c5c1470a06358420492d50a694e262809387884605fa997c50b265d4e162858505177d4e0e1059377841227e29bac6cf0d9a2a829b7c20b26d73f8465453678d9e1b34617535da00e1d429abc39f24954a062369280a677120c8fe4f1f8dae4c4418b80271e3d4b4e66383d09e3f00ac24b81f69b530ae48734c27a0f213b25bfca8f182e28b24a0c2fb0e590b765bf894105b92e962668b3789822e223fccc1714f11d3e6d48aa285bb0b743a7814725a51d3e16e8f1f184e0b743a7863f26e24b4c03587f907424d5a3fcd35918824b4c09687f900d64d7459b839b02864cec620863f1aba07f48064b378a0a1e1c3c6888110162cdc5f5847f099a0d5c5d24b378a0a145c87192e9248649e459b535da6e218fc9abd3770b254cee9ac850b1785309e16e8c270e9d3c7e5bf86af0aca18fc9b8925925a616542c98d03027e0e6c78f936f03d2213c2e54c27a6b24b4c096933b170e4dcc9a393450a2e438c3d98c26a6772e1c620878d10162f8c61e90e319014bae9ab8502a1d704943614da9982e28e216ecb7f0bea18fc68182dd028e43ac9b392d51b5221bc2cc839b26a22dd26d4c08923fe1ca40bf4b75862e36a418942dd96fe17d431f8d0316ea17bc3a7935926e24bac09682dd0d1a0b7c10a859907364d42975d37116fe17d49ae42dd85ba1fe636e9373268e4d1431990e30a2e2afc40592ea85bb1b3499d850b0f1a202c16e8acb0a16438c55142dd85ba13345d642dd8d9a142c85687f90f1a202c16e90e318714cee9978a8917d61b3485687f905ba2f7a997c5051785309e67f8b6896eb1d3c9ac8b7f17c617d42668ba68e9f2dfc3a789418df625223a7cc6116fe)) (q (ReplayFast.packedGroup 6 0x372c0bb8a4185fa04aa4fecb27154a2e02453c507178120fe2f289f88f072c9c2658b30883706fc4fe8ac918fe4df420d8bed17f2310c642855d154a2db220dc16b0dae1e0c20d86e70dca071c2a3854d18b61a3c6b0441b8f061b5c613883f0d1e19ec5ff841b0dd520fe0b5938914811e0e63f855d26fa20fc3c141c7828e071c4538b74838f05ac96a81c70aa1309e30c816a959b36ac61349fd82d61be436b927f23da074453a89fd271a2b3262ec47f0a0e29ca62dc16b0dae051c9c4817f0a8e10748f54b91a2ce0b925c6c6a10aba082c9b78fe30bc62e342418b90985b120c54c4c27873e11cc3d884b3091e309c3738433085605e44558550984f155c2a78179115610b260cc20b1a65300e2f18a7897ff051c2814bf982d6051c69a8313062e41ac53a8529202d2fce0a38d3514ea2dd25f6c68f095a354c1cc934926a12f9605280a3067d2f7630085c88def115c37b4bc78bb231ea5ddc5e30bca28725cac2ad067d2e4e36586cd17cd2e1e19183469677179450a4acd828e4e1c281483f907e128c2838775200a41b4353889f1599229e3478147114d1e0e9be8a8b17ca2cec3c18bed0aba2fe247dc50711f520fe5fb847d107d1e0e9a78bbb15162f945e284830f052a9610586a7201a227c5b587a709be19c253ac13f25a929ce61390ac9483051c8058313062e41ac294852b202d24de357893693fb1be48f68537127b11bc2ab49378df2427a486c6f9101d0cd60a3831306660cd4601816b028e41ac05a84090a5247aa3c1c89f0aba1e0a41fc783263118660e885568b17074440744a388fe4bd21abc47708de02d216ecbfb09960d5a0b5c16b05ba2f721abd35717250b7616e84a306ae05ac26484d326ae2e12251c2dd02d60d5c961927c86af0b745e3816b82d60d5c34782df05c218642c58c5b155a082c17287a710d2128c350893d0d6a178c25784ad14e62e52251c6190945162e486883f0aba18c430c83570d1e162c5208a90921b05ac30c8c5e907f2ffc30c8a75107d18661ab868f1a7e24dc1ab868f17fe133c4fe890d17ce2a1c36588fb170e051c30c4a8384161e82539c10d072e00b249bc937150629cc36686a118312a0e1ab868f271624dc53e86310d9a082c5418d0094eb30b41ab46db8d1e1b6a49bc16b0aba18c43668357126e2a6c3568c2d255a2a9249bc16b17fe157431886cd06ae0b8416f868f04164c043ba850514ea24dc6a9802d15630e6498b4a7586ae1a3c5ff86db828e140c08484b1084206021abc6db06ae31622c3cfe10b0d2906265935714e90d5e2ae86cd14823b6436d83568adf15bc8e14a418db62ac4556820b17fe317469985e514812f0631886cd17812ac62ae863117fe1b6c3508bf2907f20fc318855d1b3d20fe31886cd17a22ac441f8bc18eea41b440c8bc09b3f1a6c5f9c2f1144213145174bb7870e4ce254ec39909611b6e5db8a9d09921b6c28286cf120e2a5a5dbca9d0db614145db8a7389a613245398a7c976f18c49924a73a6ae29ca36dca9d05ba2edc76c81bf0db61a6c2648bf30aba0bc45164bb7953a340454e8d9f0d361b2c9c5847b0992133c53e8bb7041615747f14d018992133c5d74a7d8992133c53e4c198aba2a3e10586351fc611ec2c5c20b05ca1e8c3fd8d630b151b6e6cf8a9d1db24d1454786db15461a84105810917e615747f1847b09620e1c602cfe11a012a3e60284c9151d30165f986cd11f52a76803816b153a04b473d4a9d8a0a1b3c26e8c05153a451c8374a9d980a19bc2ae8a9d183141be28286cf20dd39ee0b590070a0a1b3c6028317047e39ec2ae9115228f082c99d8a9a9cf7301473d8ac4a22b1414367816b20df30148065069a0da227a803cbff02d6310c76cc48d271538e62f28a589b3f2ffc2678bea97ff05ac16e8bff18e135de967900c97ff05ac62f816b15922ffc0b58c050a164df447d4c2d8d1e4e2a602c6350c622b125ffc16b17d12fe6105889f0d4e2dac3ce87130a2611ec6b04bdd85ba31325e3c16b18e12f0610592c725812e668b7846296ff030c2324b4981860a6c8944a9f8a0e451a54ed34f23fa15749ae8c3e9507141480644a3979a2a0c54f86cd0c62128c54e4a9f898a2ffa251c4a30416131454844a3894612943d04a9d8eea1314836889f15212a0e0b58c5e8c33186428149fd8c6a18c454348a78a0601bc30c485d984e1e723c7d33f01690d5e3c78aae82d705ac16e8c4d02d60d5c62c483f985a2f4240ec6a50906147476c908486af05ac1ab881d155d207e6148507179920762ae86cd0f1f30a4600820b09061ab47f147838d5a21723a8c08903051bde03780b48c33051c206911526a10d5e0a3855d0c621b340b58357271611ec345868f20d2300c189831706360cd4199823f0e8602d420491eb0a26117422c929d0c1a1bdc71c8c05218620fa1abc14727161a3c6018313062e0acc1ab937e8c1b49146304357828e4e2c34783170e8608fc189831b1806124c345868102d618c405881c3261635dc0bf850100e20fe468d88450f1e47645588615155509ee10589fc82d705ac37d869305ba09ec5a483570c1a30bc6048505103a1d42306c2dd02d609ec5a483570d4e310459f86930df6207494893850f0618643c388810de218345418c0a8f071bec54f863317810d5e6208c0f186a31bc55d84830a0a) (q (ReplayFast.packedGroup 6 0x4f1e00f805ca787111c9e153c59be2379c6f9844703c24f0e1b483d70ef1388e711815d1c254efe01481169dc7058c77153bda77e4ef452b53bfa77e292c2eb8a50a7830cac71253bf8bbe1794633533180824cc29decc710bb631ea3b6c5e718e100ce01982730eda462a138c27101694eee0708114a77317944ba53b783ee097a9dac1a5061a333a84cd099182d4ece0f885b904514ec629180d9275f13740a94eb583163ad29d6c4250dd54eae1518812a75312ec26a4af383562bca9d3c1ab1e194e960d38150a7471c4441853a180ca018c70750cf8536433c8f7539fa166155a9cec7d50e494e6e020821b042a19042c953998c7a49fa9cbc0d107ea11e486f844b08614e5637c855690ff030443f53938aca17bc2ca539183e20ac41135157819e455a9c7c45306f60f4264bc0d7192d4e3668883bb2717003c00a8838a7130abc8fd902089c30f6c27052efa5de194296ac63925a91956224865485f3014402982f8a70f43d438484851fc54dfe2088502a6df0ae41164667a25a199c2c3536b886e11929aec0f9095d434e8699084902f148c09b90ff102d4d3e369863b1b7d4cfe1958b04910b2014442533b809e3fd299cc6f90d7d41ee83d84eca6574d4c076802c90931a9c42453278b4e16847d850738d4e41cc41049ed84b6093c0b540d5833601ac06a89eca64b066c0a853198fc2005a987c3d1005608aa986c19709723f8a985c44522154c1e21c84bb2215341606881ad1a094c0621f836f07714be606e8187026d4bd60768edaa5e30da41eb92d7894e0e2a8f4c62123d14b562b38626a5834b043e252d38ada34ba967c6a520e61d2a841d08305cd4b367d085a71f314b1e22381e10ef14b068ba8304a55b49e45c69056a50b1b44389527d863a0bd293bcd2f04ae4c22697c63d1a5d22561d28894a3df0a6c8f7526b811a339a74cc6431d314996310926a9cff18c473f4d738c7e35ca4f2c1ad13c9462e05d918a9b0318ec6c051ed8df247b203ac0b900e9470e32091c296071b2c5814b1f8d962c7a73dc6d71cf542260c390889b331bf46cc483b80c620ea8afc05122bd1de62d38779220d350e0c48fe285a70b4c16880b49797350c35a4b7ba4ca2dec2698bcaa42f145c41040818102485a934c06900de10c292dc6810d0603da922c569073a164a902c1d7030547f62898552a3cf123424890a6a3bf35540cf81a502fd470e2b582110b292c965928b70a2ff00b40a1935281eb04240e8855302f603d42575177833e2dd2777c31f24b60b926c8c24304ed2ca62898d9106911e0e3c184c509a22ca230bceef0c2d459e0848d8ea29b0e9c2194d35840a34d28a3c26b068d2c7e36886cd163d2c0e36786d116053eae1ce848f09613dce3778f3a9e5f01ac036831686533dcc1948f2e9e633e5c7d386ef1f5533be6778f751c7609cc7984ff580de3fd288ac1ad0625437618e8304a1af0c7c1824a8f828a2a3a84fc6eb22fe05fa837c5350a0140e615482af0c4d300e2b385951806402e0278592a00f00d48ef4fff834a429a684c0271a113fd61ba802c8017045400588129fc7036c08a4fe18566099a76cc611049139ee01580270daa429c86e80b11857489404f41d58ace07525fbd31517ee14646154d9f856e08a2331c2bb0cc535e63538d789ac312fc8454b25863a2c926a9c31f069134d681c91ae978b10342154ae189464bc45e2484985ca21246bc4a1786462b82504ca09063a285a67ec20518b70b0c13a4239840a08e2078c0f10d21309e05280a30679300e2b3862b232216520eac1d50c4d27fe191832b13fd2b861958ae0860f0c7c8429177060d2fe60c181810386429a5f9c51311f52fb6046842e978307442a84ad186562b425d4c1410a052e363d68882970303a40758690839b073493b4b4f85ca0c7c4944b27969e49e258ac22120ad28ae18e8b2283ab18f42b3862b03aa164c2ca804f04220dd4037842112760abc16d80d3005a32ac22fc0e702fd075631e8a2b03aa18f42c88b1523121b4c34a863d08bd2c562b3863d0c56115c33082af127507562b3863d0c560cd40ea4aa7810205fa54fcd41016a02047784a8f892a13fa53dc6b521464c3a53bc10302f90756046893b08220abc16d80a303aa3bc2515c28f0516020493449fd863a236a19ac3350ace18f412b862b00de189c0468e991276103c14782af04220b6c069802d028605fa47dd20522990cd612b85670c7a18ac19a806f1d32103c9a848a786662c5236dc63d0da63aca19ac31112920d5449d41c7838e05ac37e81d70aa629d42ab846f0a6e051c19a817f0cf610a475e441b885e33f420388aa838f05ac20d81c7159a1b6c47d88a714ee132c54b48a78d36300c45348fb9fea29ea36dc41b037e071c0b58acd0db64cac60c8ba90996306a36dc6cd0aba1b6c34d8a8e914f042498384b28db71b340b58acd171a1b6c5f941c7883606fc45381c715861b342ae8a8911f61a6c54f8aa291f72a9c3508a9e838f05ac0e881c6914f106c0df816b03a2071c4538be3188206fc47d8c3c914f05ac0e881c7164e27f426888a7171d27f62ae86cd14561a6c5e1820b1ffe27f20e3c16b0dae051c0bf81c7085210745ff91eb0cf2151a593c16b0d6611cc0e38b26945728ac9b74b2782d6074440786e708e6154453a90d70a6e02cc22a937f085e) (ReplayFast.packedGroup 6 0x22f2451d12f19fd18b6034806d10a901ce039895e84e302b4054806f00d641ba039c073015a00941e880ad004a01cc1e485d5128202ac054862d0baa233c3578073015a028413885cb0d160fac256462d91821abc45f80ad015602a4050806f00d2008400c806d004601ac2ea86bf0d8a233c29a86e70c5a140416d828d042a50344688bf903ba323445148d180d2008400c806b021e04940bf48c18baa2304467c6af015a02ac037806d0d7e1b9c57e48c18d5e02b4055802500da008c03583170d1a089c90648bf80e602b4012895f079224dc1e8489d8c7a2472316c06f00da18b244dc6830d1a172244cc50d2579225e7388e6c8cc7387c76e81631cf10c9e31f8d03074249a2039c0730156028416d85d51282257a039c3270baa01cc44b889901563514054833f0046006410a80ab045202b44a0866312b223444b2894f117e08143238f2c913301a403688e8912f01cc05580230baa089c05580a900da01ac44e91be80e70c9c46f80730baa239c7e788cf11820c7c6a28e6f015a02ac05480a100d201ac13894150d7e40cc9fb940b0d5e04a4093817b1bfe226c44b88990a3a3d92460c06900da230447488d291830c746a2895b00da090c7ba82c31181233e6a280ad015601a403686e7051a197c9278963063e01b4467894d1efe255a473cfcf11cd01ce03988f491bf01cc46f88f680e701a40368fcf00e623a6320828c91bf3f3c474831d068602a405680a1015609c42ea88df129e0bf45b348df814202a405680ab04e2351432f85cc864f0c9c4af489d8d06472244dc06900d605ec44e89512782237a446cde50b0237c2193c0ab01520284034801900da008c03585d512820cfc16d94170d061abc1939413063204a4093817b04365034646889d1136176c44654178baa01bc03486bf0dce10bc8599268a82b02b4054806f00d6505499c906ea82b01bc03586810a05504e03780690baa1b1c81986e7085e49a41f88d029eff191c7bf541182be06f2a07d10f07755036034806d0512233e46789570486239aa05c0ad015214daa04c2db05114fde05680ab0cbd357631f8d5c847708ec17453f58c7e164a8c7c3a7231e35ca4f5c63113d54f5e01484932633140c9d284fca60709fc1568317034a02d28eec1cf021232aa850c25324c1407e016814f26a536f68ee828c9b6b190c16882d306ae10242174d4580da01bc4e24d2d8ad608446b940fb81f60b9a693c22f2142189a690c27f2281347615d86269a27115c43949b18cf61ba403680691e5e0a34039487b936221ec3498c1c90f721ec26793f699c713e481d4cdda43a172a514cbd9041228a2666c45508ba1892471c6a12259013e02788e3075d2aa64f8930315512ec680f8a2e93631a5c5dc487ba7ea1b9443d84a7176233346d08db7024242cc67485571ba2350c0c4854321ea1d9443f815b136133369fa887b094e2ec465283f307ea364c6da812119ba33266a1818921ea03fc3b2887e994b1a54349860097631b9434986971a5a34741f990b30aae2dca43dc87b0d2a1a5c50f8209176521ee65293f5199221ec6a68d3b0242333406d8d430e7e1d1c39a87e91762437c649803102ce04025d8c3d307ea13542a18d4490f74fd448283d310f636840908ce91a861cfc3a387990fd213542a18dd121660fb46db92f11b8521ee48286950082086c0f581df042e1b24a04887a920b1a54020821b03d6085c37490df0dda0a3243dc3d307e621ec0908d931b3636542a1843909aa442c481c7d70ffd21ee34b8903120a2ec42a18db51b7a338c01c836901b621ec9eb4cc98d2a1a4c34b8d191a5a343409082170d9201046648d270436014406d81df03d6344c03294091a422dcc1f98d1d00724c1c1b49318a8131ba41f78cf521be0a32652d3f50dca14e42ab8ca5281234b43648d0ca8130344a0582c921be017469d8c93005e048405c816726963332652c6e50aae14e49fa86950d2600dca04940b21be18046d08ca5024202e40b3934b19d1502e9fa83d307ea13546d087ff02421cf46a18ce8a8131a543498d2d07ea1802a03c6950d2e2f241048a208f1f0b4c3c746678c6a199aa02c1d70aa520964128584a8070784a00c29704494ffe38f8d2aa7fb1f5c3e64cf9817a33e498053fb832a3f8a654c63119514fe60d6855297971a845e548578086215a99fd33f18a14fde60081d101fe26da9faca330d26307434a93f38bca302a978c03925e126c634b89b101fe2ec2867c0c3219d34ce12183088fdb082469942399b7208e22d5c6ab0442305c2d587ed0f394fc6287907ea7df1b3496853ed8d2e1baa1c0c38109ea105a9f5c503238a13f2333c20b0ccd4fa61298316a7cf19042ca53e5874e12b28f5c41123d543be19586a10bbe41f487790a2a7c7117422a8ceca22b069c88a53e18daa1baa9a5c0db03124d2a615cc2b06ea027a9ecc04d09593b8e19583029c474f647718e22a09b09cc05d904ca7bf1e5416553dd8c7e166a9edc0e701d613fa9ecc1671c452d9e7cc85a31ea52b6e5b3832b15b54f5e25d8d42a7ab062c06091e4a7a70ad413353d18d56088493e53cf889a0f3a847cfd1063a423a9e6d3cd1e863e341188f5ea79b4f3411b82331ea14f3679a82351e5144be8978920a797143c3c3520f968e483c60f4eaf8b46169c75749bd8cbe26f433053c991c2)))) (q (q (ReplayFast.packedGroup 6 0x377a9c6c1f11bd200ac01182a11bfa4e345838df9097e37cc2e3895ea71b0a540678deaa6d706a408b52df88aa37e295ec43706d6100285cc03b06d210e402a87f3221e4c1c88583bb1bbe12dc2ce8df9045e06ac6f4806503c61c2406c81168bdb37c41b485eca02b0fb49e390148563167491c8df7056237a403282ab1bd60ae46fe8051052642e440987db0ec2194c05980af0dde37e429a85390a92378c1a281c0a4730ac46f48065055637ac15c8dfd00a20a4c05980af018610f48f2918d0f8243fc32886530c221bbc6fa8df90a6e137427c8de120060c0409d520d856e0b346f351ef85560ab48908de6a39309ac16540f1822e03bc07851a9869a33da8bdc4bf0ed544be21e8df6998b03441648de5046237b46f58cc522430bb46f75107a02637da005c7f30fde43d40055095803201bc05080731bea37ec02e83f51bee0fbc2708df2a0df033c05a4ff180ca0a7c8884f7f852e0a746f592391bd13d9666390128ef30dec809437986f23fc2270c4e11eca37aa270c779019e030402a843700ce150c27087ef0fea204c3b38293235207027b2c7791ec93dd66ff8dde9ecb325c02a8067086e030440987ef1e5b03045c24c9785260a5414b829b1bd2379c9d98dfc92830eec2d18dfa8edf190c147476b822e377a107c01d03e207a41448de92242325c6fb8ded025204846f18ddf0a8601440c4820f1bc603046fd8343128207043b0834d1bc603040328def053e4ef42e38813087a37f2107c1f103d2455c14441f5804607a46f28e7903e2007402e83ef1bf607d41f58597111a27cc90e8df100760fb46f481df1e5a09a4107876b0ede1e043b38f65033e066c6f788371bc13d960c28df71bc603042a18a3d038215440d68a4f064637ba796c1e903e200746f28e7900ba0fbc6fd81f507d6165c44683fd13e737a46f28deb051209ac4f94e7983ea07c46f481fd014e033c6f5828904d639cc1f783eb1bf6165c44689f3846e27ca739c02b079122a61e480a700b91f7e11885b50b4e1f7c45491089ce3030c23447cf8b3a08aa2f6c59f1be222341ec8dd30f9e17b2737d2df00b9384685e8de4870311541c0487987d6234a425c06522f51de60c481871c22377a130c0d104c20f4c164426184c20c9605f830b9bc60b3e0948dec84c31b246fd82a5088e169c5bf8e6f1096194430186530f2a034415f938d059e06141928def10f209846fc8779089e0dbc80b830b1be92dfe11a82311bf6379416686c91bed0b362d38447018637b40948de3170a0f6c3f9910f07760efc1b782cd096e37d45bf8df89cdf169c223910f21b20eec00a91068617112c6f58de9053a079c2d3822521b21e543bd87c1088e191410f806f01a21b246fd8653061637bc15e88310dde02d46f181a11bf10c2e3f085a7088e0c2c6fc84b707be0efa6e4c0bf031a1d02185c44b035a0c2c6e48b7f1bc51dce118826b0ee539b60d6844f01a2405c15d8b0700de2bf431d865e8617168c11a81ad00ca0864223830b1bee02fc2278de31b93152429a4b49969237a4891877b0f82194430186111bea341627c904e969311640d69017019a378c0c48dcb1bbd21e622487411073065c0c68ddf023e378a130c5a1046a01cc14b805303be003400a81e71bd20acc130826704d20c341658de10f2a443c6e98df3107237e42248193061520e61598459035a341480b8df7019a10f45a481871bc51d062d08235052e0c2c0328063001a37a46f08879044a0c3415982690ef6098c3e086030ca10c2e14b805310721cbc89481df03ce1f6c1348de90ca237243a0860306164c42711cfef14ad387e6fb843719c31c2c6fa4b7f836206240c38ddf0f3737843a1c18325e90b36007829b018610e402a909484330a6c061843900aa0f743cd821923de08d411b8ded1bce379409490bf1bc637bc0c582cd1ba6003c84a42cd8f3608648f782371bca37b40948de3046a379c85f8def0316030c14d82cd04d210e402a87df221e1f6c8888ce100ca180c3a18de88433086411a82371bda379c6f28129217e378c1a28dee8433167c1ee843904320eec8878b7e84330f7421c821916ff1fcc5bf421986d237c400a829b01861e6c16582690b3e0f7421c90d9102a08942f68de70af2010c10c8de504d637a43a1860319c21f8c3f78b7e8f370f7421c879b0fca2dfa708cdcb1bc137fe0908dec8b6b169c1b48447078116be2da85ae9b7712bc69f8dba991b1b346464b618a8614f47824b259c4639ca56dcadb063a2c62589cb61063a2c4a56cc32306562b62537c32315b5296e5928a5b065629ba592c323063a299a50bca1716492b5e1958ad6991b1b3c3688afe97f30da46e94b85887213825b3c01f07952cf625d887a95df01140874a45a6d61844518c7f124661002514c04d021d288e34a86931446501c2628c4f04122912511c6950d261a5c26084c9145125965118a4d098a28c24afc45b07a1256e2628b8488cb45bc23249598d260bf46d049579fee457c4a8c0130771253e18b81a5062125360e585528a6714cc13880b491ef16045bb48e995de0c7459e48e793ce283a46fc0cf11a7010c02e48bd803a00ac1d7407380e622f470848bf8af6401245ec8bf24b201cc45e85df129922fe48088bf00e52346037806d00d60c643478502919f03fc9f848c18c7e0e9c93448bf8bd2) (q (ReplayFast.packedGroup 6 0x111c65f908b1bfe47bc6ef508b9c3e37cc22385b31bce37fc6ef818f00c6422c65fccbf1bd5422e6ff8ddf0b66379c6f682ed196237ba2d9c5b31eff009c11545b3804e1e5c6f78f7f1bf616cc2dc8e1f1be637f42238dff1bbe063c0318051013a03640148027030a49446f58325044e4e448c680b31bd243fc180813b09ba404420b8df521b614dc6fc4f7f9bfe387c09685d51efe0ae42744f7fa4b6226c2e4868b01ed387e7bf859d1bfe377c01382cf1bc6062470f8def05da379c845822707da48e46fb4e1fa11637fc6ef82cf1bc6062470f8f7f004206141e383ed07de016c6fb8dfb016a15c415d82ad056e37f46f587411bcd422e014801b1151400e05383c89c3f400c70f8deea007026c7bf859d1bfe377c014802705da379c1139239220d387e21a80290042061470f80b5057637f4809912e9c3f016c0688e1e9eff00a41e88dff1bbe027406c843508b2114c2268df91bea37dc0cb80670ae23fdc6ff8ddf08b212e46fc4f7583120c2a65fc3250b4e458c6f282cd04c237da4a0c7791be9083e0c28235041d1d4e0108185016e15c405a84511bed0a961898266813b0a4c0138227052600840c28de7052e37ac8378de7054637bc149818506820a946fe84571bea116c6f9836f08ba37e465f8df7053a37a414b8deb054637bc04e80d905fe0c346f084e721b61d343a9910f023a469c6f88cd907b6250265fc2a51bfa06142288f7e946310f46fa8cbf0c220dac5184ed9831a467a757cdf307a63abc2ce85a71bce43246f290b910653abe6f9836908720f4c1dd910f0fe620ca736cdf11be60da421c805500de0f4c2b8818508aa39b46fe82cf1bc6033c837921d24620ab46f38de91bde169c0c5940f1fe139b60c28455198b0abc837446b87a6150c2b8846a997f15c46fa843708c51fae22d8185055e41bc00c807319ea37ea325c4b900a6019c0c6843b0a8615c40c282970c9647948458ff702b61fac9d88de09963033c8cc4af7859e378c1fa80d7030a425450d8dfd00ba007c66c8df10d9237946588de703c22bdc4708df295ef2bdc9e14cb181ae0fd47374a1b855e450a4f4c231046a37943648dfa8eef37c420c8df48bdb0a8476c41a981a2113c3b78df3059e378c0c289e91bf601cc1ef80b5143637ac05f85ed1cda0ae415a8def1bce37a40c583450352168c89187770ece32c40e045ed9bd637ec0688df31bfa42cc1648de5046e17b250dc44f01a206146fd8073016a37cc90e82af1bce3abc2e681a9143527a6068844f0ede37cc1678de3030a1b246f289e91bd6336484a8df1016a48741b483d7055e379c6fe92c715ef37fc6628dde93d342cc36480d1089e1dbc6f981851be20da41eb8af71bea01bc05a8ded192e0b3c6f180bf057e37940908ddf031212ec65084471bfa0ae415a8de71bd20a2411889e89943457c1dc4af78ede37cc6f883d7192e0b3c6f180bf00ce10fc6f681211bbe062425d895693d309ac4f44a0186f60dcc216476f931e0dec1b9842d131e03449e34319830a0a4c14d820fa0de37aa0d4c233046a37943768dea830b06141e983191bee028c46983e11be106161078de7063237dc0c2843b1bf206b46f781ab033b0bb46ef4185863237dc0c2819d1bc628046f781a9034a06b46ef90031bf212e408a876f0e8d280618c8df70ae22bdc0ce8de3041e379c0298185054632fc3b38a011bbe06ac6fc85410382028c0578343068a0b6c6f54af7841e4ecc6f3476f8fca20ca0cec20f1bce06740cf91aa8ae30304185432d87aa2bda18cc20f1bce028c1968dfb0ae208cc6f68de5059204841f6876f1bbe37cc3ee85bb063115c665087471bfe377c18c8df307da15c218cc20f1bce0c648904ca18fc215c43b7c32d1bf6083c6f383d307da0fc46f98df10b460ef425b84bb1eea37e22b8c0a300ba007c00d82c9065a37ec859888d01523574525432d859e378c1078de71912321c1968deb052e02fc2b8432d87ea02c405180af05b232b419684788ae30fd41078de7194237e42b8876f2767018c6f081a3034a46ae8908dde994332847bac1ab1bbd32860d68def1403083c1768de68ae311142b88df28edf083c6f38053030a32fc2dd8dff1bbe1dbc6fc81ad22411dbe1078de70ede400c0d291208edf061425c81148ae311242208dfd1bea0dec88143fd83ee099a18cc185035206940d68ddf200646ac6fc420f841e4e44057822703e602c40fa8df30632377c25d8a32863337a40d481a3035637bc6f083191bf20c0425b8a00841f3dd49c88de900ca02bc113801d045a014405182cf00ba378c1e9820f0b8e0fb42b88dfd1bee37bc150843d0182150c64e93d4841f02bc11381e91bca08b410785b91bf608dc6f580af044e4e440f4876f07f9083e6f980af044e0074051805d07a60b3c6f193911bd201940f4822d0b3a06146fe820f088e0a846f793b31bf612ec4ab83bf01821f746fb85bb2166045444690af2006328460753b387a60b3c6f183f51bee12ec0608956994712fc1df4ca18dde069c6fc45718b8e083e0f881e9056e15c4011801d059e01749d98df30b7a0f1c1f58dfb1946165c446812b041e32844f953b3803a01741e981f11bd237f415080270b3a111c9d983bf27824dac6ef53c1859e378c15b81110312457c05f80c11bd637dc656834d02554ece013936b0976) (ReplayFast.packedGroup 6 0x377c1a79391217e06246f58de91bde0c947f843198c8a06a40ce85cd043237dc85990af272206a46fd82191bee42cc4468de5033a37cc2238df107b20da41dd87d9224a034403981851bd227cc0f1921d0556112c6fa82d904d217b210cc219129606746f981a91bf60f742b8844700aa01cc1678de3170a1fcc3f2910f07760efc1b784b7097637d46fc8ddf0f36115418c91e4843306746f981a91bf608646f580cf07ba15c4223864500e60b3c6f181850b9a48745c287f3221e0eec1df836f096e4b7c6fa41f5819e39ba0cec19d014e113422981f5033a11346fb82cf1bc611646fc85410aa231520fac3c711a610b20cec1a91bf601cc04e81f5033a37ac11a82371bce379402081e9005a0dcc1bf939a833b06a46fd8073030a033c837921d055a06746f341f5835237ec039818507ce379c0fa8deb019e48720fac3e71bce07d41678de308d637e43cb8def03160d142da8df7087a37dc45d88b9219d11ae0d48dfb00e60c641678de308d61e5c6f7446b88921bbc41886530fc61e421f3c1a91bf601cc18c82cf1bc60f9c6fc818d0e8237bc32a8deb064a11ac418465587ce37e43a08def0dde0b3c6f1818d089206a46fd80730632061406792311bd2448c425877b0ae21f046fb86550c2225023a0c449035237ec03982cf1bc606146e48deb055a41ba1f3c1a91bf601cc18c82cf1bc60f9c04d818b030e37bc5a48de087cf06a46fd807306320b3c6f183e71bd60c9423588311bde1d0421e8df70b6b0fb43b7446b80a606a46fd8073013a1e543c890d91a1e08948848df503be37941bd804100590f9e0d48dfb00e6061486d906e833b06746f742b1852e10e41ee85a31ce21fcc88790d915a9026604c82cf1bc6062414b8053035237ec192807307ce467c6fc876f00b60ac421e8dfd160e11ac6f793a30fed0ac614b80532045026614b81a91bf6019c04c800d1bea0dec22983e71ce21fcc86c886b044906a60d485b51bfa0ac46f983ef1402440a158c2b11bd6325c6ff8ddf035237dc1678de30ae2192e21c818907b612ec325800f12ad16d61588deb192e06a46fb8571059e378c6ff8ddf0312014421e85b51be62e1425d800a8c970f6c3a945b587de16d42de8de707de33841588deb035237dc6ff8ddf059e192c6f145bd87de16f4270cdcf079d0ac61678de3212a13841588dfc89c306a46fb82cf1bc606143f587e11be613846fa42b1859e378c84a82b119b237c40d48df7059e378c1f78df31d5e13846fc8e6d1be90ac666c8df11bfe377c15884bb097237cc2dac76f1bf10ac60d48df707c20b3c6f18543087a15c46ff8ddf03122e0c2a8876f1be613841b48ca11bea115418c41a983522bdc6f541a983520fd406893c88353325c19285d5056237f41fa8dff1bbe0b3c6f181a91bf211240c48df311e212fc00e804322be37c42da83691bce1f3c1e047e188ae33123cdcde3031a061c3cd8df88eef0b3c2a18de28ea7062425d8ca08b6710e41ea885a89d30b3c6f1843908ba37e41ed85411ce10b366f98de7052e01542b88435013a06141668dfd08ae11746fa8df900ce0dbc1ed88392222443c8bd83b88617159c2cc42b181a237ec6f682b11bd60c2c47883f519aa007c0908df12206377c6f983d709762862185c451030a0c2c4f48de686170ae42dc8ee885632bdc6fd40d981ae286a04ece1f1be616cc6f0809d088a10fc21c8df91bea37dc88e8473035102761858777056237f46888d611bf244842748dff1bbe027406c81891fed0ac66b08df90eee44842748dff1bbe027406c8021030a1d4c6f582b11bc6062483784551bea019c7fb42b18eee1d4c6f58dff1bbe0ac485c8de68ea7387c6f982b11bce169c6b08df90eee44842748dff1bbe02745bf8f750ea51dde27482b11bce387c6f98dff1bbe3dfc6fe85a705da37bc15682b31bd637a45bf920d224637dc3bd87e1215616d43bb4f7f8562422a274cdff1bbe387c25d8df2856313a47bf82ab1bd60c946ff8ddf056e37bc0ca82b099c7115467151218042061405b8571016a113c6fb4d61804e35846f387971bde35846f392511bd60c946ff8ddf032e009c11582b1044d35866ff8ddf05da37bc6b08deb21b632c46f650db9bfe377c1569120a1730bb46f78ded069a45c2688c5b31bc200a4013806500ce37a46888df49ac337fc6ef81971c3e37cc25f809d01b20c9485c8dfd1fee009c03280671bd237d46b090c98c424f4a85cc3251bfe377c0cb8e1f1be612fc04e85a716fe1d4a6b0c5b31bc237fc6ef830d2241344622b862104ce053c20b47539a224e2c1e045b39c3e37cc6ff8ddf013a018c3a98deb064a16cc6fc8cbf888a35822d9c5b31bde00843a98deb2172061419290db197e37f40968e1f1be600a400d912f087e37d48f490c8a25f16cc6f780210ea637ac85c8185064a436c05a8dff1bbe063c0318051013a03648c690ff06820bfc09d910789ba13922d9c5b31bce06766ff819c8ea732fc6fe85b31bce37fc6ef80631c3e37cc04e8021030a0abc3a990db016a035c6fb84391bda35846fc82ed235237ba86dccbf1bfa37fc6ef818f00c6387c6f98051013a10d422b845d08a247946fa8df91bee1f841b784bf07b60ee2864c34126a246fa85cccbf1bfa16cc845cde71bfe377c15d9120997f16cc6f38dff1bbe063c0318e1f1be6))) (q (ReplayFast.packedGroup 6 0x4b7280ac40d27ad36463198d908fdb17943f641c78af2071a69cc50f1a713fc621f913e9eff035c6504f778dfa4b227bac6fd28092236369888c865b10e41964c8b81ae322a799c069244d3ba636993989dcf115c8f44eaf896e4c2a724c15d25f100960128e489cf31be49054c8f8c72323a737c0612741068e0d190d49aef1b2c6bb4aa58d962a92736c63523b1392600c93489c83141c8714e2fa30e3f8a70fc70b22da10ba708d0ed232e468a6ffc04b212137f605c94109bf7063c9dd4df98bf64a743004df78aae1b9c2154df5817645926f9c1a5202d37c61aa86ea97f313e445543d987b22fe26f7c63f08e60e842154ded87ea0fcc8a44deb856e08b26f4cd1102d5379e3d682f49bcb14646e44de3844216b26f0c6ab20f91496357924f223614948ad4ddfa05e113c05185349b9f0cac9674dc9836e228a6e2c565223648642e447778dfa37143bb4397872e12b2539c509026229ca6b4c473085535862b28d729a23190c75e4ce184423d82663c5f30e613316622813113c132c663d864718fd329e31f840d073610c2650c45108f1325e118904c991318ac3128c87856a198262ec065220130969c88bf1845a0adc1884bed84ba07ea5e7cf4f06023d4a2c7c58f0bf52f1e84382f4970b18ec75e4b838d4240aa185c63906152dfe104900c96cf00d41c5939d00ed2d26235868b26fd1aa60c481bc8ce3156c354867095ef123420893eb09612b562dc936e94630e849ee4a1b8bae1a7489642cd88860b3250cc07104da0ca2500ccc7079127d6013802b1aba0eba4f9c6fd1d79240e222853f096e0ee448184d493d30c741958b2e92ff21fc4bf887092bf110480d495782fe01140be49418096011c0c0466b8eea19ac2c2488d8c7a36fa435c593191e15a494b485b81ce054a425c62b08420a3a41ccbf718c520c62ec85e114950ac615888310bc617746334831978e31c23f5c63b22950996015825f04ca0ad44c047e38412162417547e18c7a095c14747cf875212c22c4cee70b111e6e037845520c10c6618c8e491c5e09ac720479788e610ca3cacbf10a3230923c8cc2926be31123bdcc550a2e31f23bbc6fd1ad11dbe13a876b880a0b923a9c6410b311d068228c168cab0bdc25c88208ca71e7c44f45ed84863b8a2e6c5e5145d171619191ae8b83040c65545b58c761a049bf8d6502824f8c29a4571835a14d2293c63d04ae18aa27bcd81073213a6016857504ba11ae2088c9a87cf18ec321816a877f4d949ad8bce8777032c047437f8d9e3172192c64317d90c6618c8f7704de3ce218cc27304da3cca167c0c1194d0b361b59018856313dc81a8baa84c3196c33084570c5508a6034808922fd0896205820f8c7633b20d4c0a5044d06760f48378830b150429340f18992133c598409d87a61c2a04cd391069e0a3a007c2250b3a003c04c83191bd50266007819d1bfa06a46fd8073013a061404c8df708a202d415c82bb1bce37bc176876a8133003c112859d013237cc0ce8dfd035237ec039818508720f7413082b9016a115c2748df50fe60dbca07400f835237ec05280cf1bd6083c6f3800f046e3842007c225033a37f41078de70b8a17040c28c89190e003c0788dde801f083c6f381a91bf6033c6f580d11bee02646f983dd087202dc112859d00aa0b3c6f1809d031208a473887f30fee1fbc8878711077616cc1df8831001e0dbc6f88def102637d4021938d1fe908a60688df7014e0b3c6f181850a72150429a8df8841f02646f981a91bf603446fb80cf1bd6029c0528073041e0ac2112c0991be606a46fd8073044a379c11480a5014e033c068820f1bd637dc158c777056108a604c8df3035237ec1128de70b4606746fe8073059e378c0c28261045237aa130cde7013206746fe81a91bf601cc0c28261016a11441668df684c306a46fd8235013237cc2d1819d1bfa0b3c6f182b5057637a46f7826122450c6604c8df3033a37f40d48dfb00e60b3c6f181850453036415787e105b637dc05a8df5068615c421c83dd08ba0dbc6fc83bb031a15043ee8767038108960ce936f1bf9026604c819d1bfa089422d805b079d02660ce8dfd0fd637ac0d48dfb0b8e379c11a822501a237dc1678de31bfe377c2a18098844b06746fe87eb1bd6116c0d48dfb00e60b3c6f18185016a0a4c15c82b50576379c6f48def046a079c114859d044a098686c8795106108a61678de3033a37f415d8def03160ad46f480650fd637ac0d48dfb0572379c11a805305260c9410c8df710621e4440984371bea0dec4af419d835237ec039809d033a16742d0859f1bce37cc1178de9043237dc2b8843d0452379402081e9217600b4052836706f609846fa83d3148908a60d48dfb033a167c6f985a11bce167418c80a51cf208a218cc1a91bf606742ce859f1be608646fb843d0ae216846f3822f1bd20a8403982cf1bc6061413083d307d637c42a1846914621fdc2298711243a37ac11b91c884c301746e78b668433034480a419d835237ec0ce82191bee42cc18c8de704c2379411993c484c308646fb819d1be60c646f382611bd637fc6f68ddf05da37bc1568cb086330c641178de9035237ec8e791cb1bd60a246f2823704d627d218cc19d1be6111c0d48dfb043237dc8598df107b20da41dd910f00aa19141678de3013a06142e68319022e) (q (ReplayFast.packedGroup 6 0x4fde9f884af095a0e6480d53f1891e3fb480d83a909654f8e29a81a70a054f6614591ab05194f5e9ec84aea7a737fc25853d1890621729e4c39508552176284885ca44f1424913535585ca371c8bc4c6f8d961b34637532da5862f5a936c76d276621843cf9355173942562be8b8283730cac90b85171102228c89a8b6b22ea06e410487938f263f425bbc853212a1c6a4adc95b16ed44f6046817e891312245d54ba186563fcc89888210a262e841824fe78a2e3f9a5d0c12d238d2cbe28b88a289131db4244483b865604c49e2857f10551226244939915ca2eb419593b3204a21842899175060a04b48e393c889131db441d8ae5165e2eb4195848924da306409680f914f202340c04b2f97420cac244926d025a44f241dc15b13d24ecc430885f22ea1ea457286a1060a0c0c17b82f5025a0a745978e47204a11245968bcb0e2e02fc41d4b2f8d422cbc895932d17954f16098850927894f264d18131171d4f1e37e81d706c54e669cc8baa92131bf44845399a7322df29e2d0ad226220a23bbc1d71dbe1ddc7ba53c383a205f40d1812aa7671a8435a4ae7a7662e72567c6570cb202d24f4cae713d22b3a573c31d15cd4f061469043235505b60b684f0a7773fb425753b78c5e4fb29aad13b143940b6052902ca59704fc1694fe985ca0b9c0fe80f919564b2c985477f834a4d5207ac0f50212074425984270aad1a7e34f902a840f081c8e882c3105a1dfc7f453b58c622e9a9d9c63514f14ec66888b85038d333e667850081ab0234655914924d603540c053a3868e08fc15f893aa743190c6df52498412156c96d9248a73b07449ca5399898a2e229cbc643011a0a3a984c2572612149a27bc4f7075236029c6c6cb17592b4e569830d26fd2b4e31d841108d618a42b68ad2a6f735948f5868b26f54e2e22e8534a6f7104423593b50a014dae2b387ea89d34dfc0a784e8a6cb11c43484d83891a360a3fcc7f914394d6e31e86eaa0131b3c804534980d22bbc0168fed264b0e64256531f861a43a28fac63d2352095c29386290d1a253c06c40d381a647d28f0c0f922553f4e31e862691271bf44494fcd88720ee27b4cfd31ed2168c7e65147863a451c7e84ed1a3c23b42985c08d0c860a4297cc64124fd4b9e35786c2a5bf3cf479485a71e892a9e0e98aa6a5bb097418b4da9891a1c3a44dc68d0d061a2434785cf1b52226a967c6010b9d4b26312862b056a4eda8cac63f074e4652963c3a127e919b633682e6a58317d41d286bf0dce36b27f4c5db1fd1165e2fa937b0bea1afc33f8596a53b234c2594d5f8d02357a548c56b03d21652540ca7d152213145404897807e0172331c663112d48060e491409c1701ac90046638cc6059c0ae8e0aa4b71db46d052519c9e059c78d48a98dca0d92113c8a9003a089a3b6c76d17762e7491cc5e914951db65d5876d14ad089e11380b30791027e383809e9c570fac85b426b84d638aa91bc63f22b548d602183eb00ba400e1b983eb200543f60f4804121fa06a270bc06100ce385a779c06500c63bca4e1c9e3138614744dc522782622072912cacb05862dba8b7c2c3159101e621b846322de01e290ec6b3167548667f684b0997f018c65f51e1897212ec7e450fda396478487e91ca871f129c01c838e9db3030476c50fd808243f2906c4b71d89482e24a8493005947868f081e923fb010410d8565273543f60f490fca3ef190c3cb51ef868a2cea8f4c4c5099e28ba75fcf8709763afa59dcb5f16762db28f0c1e900820e8410d51d9887a11a28e4c041043544262fa91089efb03ac7be51c58aae06842a751bf8ace46d685c8c8894533df45148598a30b08248c28670a35f149c22b8d2ea357011c10d4ee59fde317c60e84c117d13ade6268c0b0a3231ca75ac1e7053a0922758c63d0aea095431341918322063c0c481951dc90646758818703223ada758ceb51d6146a612b8854a33f143c07f92c4a333183462c499f80da47824c9c4b91bf5262e4c5899f1325461e9738c50a2f715cc2ba901a835306a402e516d887a48da8b4d04b1bf532c66588c84a2cb3fc491a93009b7336e411e515f84ae4b52767c4b709723b3a8a5c1a708aa42a40149224a28b10bc8da842aa287082489d85db263d44fe208820ea25f4f943458d72a1c304b4870512da0620e842ff512581763fda5e3cbc70691448e86e90f127a144860d390e8a1030b9c84090dca21b40e465651098742323a573c32315cd44068599396a1db0334164469d8d3a177c35a50e38be2456a870d2c10691436e1d0830aa1b3144c86c50898d420c7487082e70f3a1e9c3cf87a9226221a43e29369060a45a41a48347052e422407080bf022a44343a250d98362228a86ac2bb0679433e31891f8a1771a8489550b98cb233b242ec13110ba0b9a855d0ab0ec941ee83d83049317267c4c550aba1ea37ea4cfc31d0656267a84ac1b123f906d6224829b031a06d48945091817201e2845cbeb0a163182843caed01fe2642841cc810c6231ca83ecb5f20c318c45b4504d8c461a42151c2a3053e3d3a822d083228940d60fe91f6908f0a544234b1382ba354a56ccad9162540be077936aa0474714992855094770cac3a54a2d946a28ec28c8a2c988f2fdc623501b820a042c0164dfd830e37f26f4cb851bd1328e2228ca28c97030432550198d4a) (ReplayFast.packedGroup 6 0x3c66118509138d005e00b86a1075a1ad4430879f11c60b9c0fe80f1225e122c5ed92af09a2268a245c6a10d6a217c897863f10ce20143669259074216642ac871309362ee46e28bdf096a378a078c6a101e20eb435a88610f3e0b9c07c88e303fa005c43487c90d663fa4245912f1502305c50f4bdb9772132c5be4bcb8c7e0e848a0879697671acc2ff4b35a1be3364148486da6b2265200bc3ad10da1a8435a88610f3e1acc00b82e7265a03e42458b35255e4aca59ac6a10d6a21843668fd917b5256e5d9895a90db2cd435083ad0d6a21843cf82e701f2302c6d8886c966b0eb400b470d82121c32190c1091e5e478480d41138642044c17b49998d6a21843cf88690f923fa2242c31d21ba05745e540f181e20eb495f848501e2265641e93e5091a123c31f83a71167450494b483d91821e0e69693f127c91216a1b80f1075a1a8435a88610f3e20f42428782907b26649578b34890b0f4c35086b510c222cc3508ffd0d6a2184413915d007620f46c5855d0c62217c3d486cd04062e0c17c91bd132a505406f848520b92ede366855d0b0a2edc3895437875a1a8485d80f909660e1c7fe8b5ea86b07f48c752bf8d421ad4430879f133a4abc59c5283874a369c31f93e51182123c9f892971a5a45028f0c2df04a62cae18b894f10b52ad627c81a721ed03c61d680f1043e1acc245486d899649b2386c1d11955122e0e88a411b9605f210fc6a123c103ee31f915281e303c49ab8b2a802f1a8435a88610f3e0b9c471803710be1ea417c883d0d9a18c42ae8d8b1ffa080c10f93cb170646f407d850906da1c3400b848b0faa132c1c5421f806e1ad4430883d0d9a15746c58ffd040646f406f836d10da21c20a4cfed0d1e0524129821f25060c42501c2e5075a280ca158c17257d280e4fb9147140529265248c17156950ce5ea913b144950c631f839b178950be0fe80f9231d50b649f8d1f114150ae35082e50e2e08c49b4542985862a62a13ccab284b4c2c0699396a51f0a3c9478290a84745247fa8324a84318cc536541181824d2a0a4cfed04a6444a010c02102914fbe3598488a3b3030c8ec49f5804627d20c2c43b030935769c38d5ca0eb1bf483a531f834a4c7a9c3c5692821385e0318e16953b123c54e46558d4a1952071c0e3270d325e14b8c96948b10dc52253038c624fba869c6cb21a535de3188d7680170144005516d853645b280fc0692605205e0c98816954b18d455245258bde1492435c63f10d5286615f8a1893eb00744fa42cf831a0b3a0c2c18d030913de73484f69b77479c6dd48d191a2407a995cfcf2655300e31c8c0283ab18f40ea52619f9e498295fc31d14c5269e4d384cf257d507600f808b009a4a5a6fac0611be950562ae8ffd093a1c4a5edcbd7279627425d7cbdb0a1631424d2c9a50a122eba5e4c479085926ee282850d1375297e4bb850914bd2cc69c28bc8932b2cc49e5899488bf075c22f9204a7d728142f28b0e97a31b9c14543ada4720eb49ab8bd0a5cb1bf4859907497a34fac1d6923917a248e492c92e4a81b25546c58946a7e74fcc5194a73890614745394dad97ae179451343ad8baa50346d69239075a0e7c6d88dab07ee413c0918df6a81b4b9491c925927d543e637e90f8a7d72b442f28dc49b5b50842e6940c94ab275c2eb89d0917f18fc6d645cd8c7e4faa1d6c5cd24720e842ea93f50ad628c431f9423075a50522e6c5cd284629540df923908e60e7c45f8dab283922fe35086df0f4e50641729333117d173691c84730b99508e91c8473247250843208bbd281b503491c5421a8321794a0fca43099228caa0ed41d13921424614541d899214344db5419989a13246055415a47211cca06c5cd24b25032a05d40b135614345e6540b8a16143c4e452e5a8163712568cbd7098a302a474caed11d20c7c568484f834a213a91fcfed072f12bc1cb901aa30f4a448c34b339666133c9724adb829a29bc280868f222929be0a68502829300a400d926126a6093c0a480b4942329bc56d489b8cf6226a3cac7950a2e48fa507ca0f0bae179450843ad875a0852637c04b0059295636586cd14aa31ba91cd2390bb949b6359926ca47348e42ea94150d66506493652d9a5b2363aa0dc64327d948e6a0a85d5247250662b29244a473178c91c4d33826234caa0bc69b0de550569318b7d24c617a45135413974e18cc53c520b8f3a1ea482b414ba416052c2814bb3899613445d95077a0ee17b2a08c39b27e9503e042842ea81b287ca05c5df182613145ef53d3808e012c0c152ab8aca446c1b99336a48b0e9c9fa51e98c823aca857c6cb0d9a32026e2ca27098a28ca1f4d15b0dce42bc81885570aa60fa46e251959486142c51345dd8bba28742ef8ba28bbb17a42ee8a50943f47a450f43ad80360eb4a0585d5248a1a5403985930d161a1433f93d297a30e949254bbd874a4652599cbd109922ef2078c0f11682131459949a7a556269a86ac1a521a946562ea924500e64652a05c0730baa166c2ca83ad1aa136b61d38daca80f43b409553eb80e6175492283a7232b46542c9856b20354e0605380b103b9283e5ad85df141d461e8c38c22a51304ac01f9288a5b312349f552c381464e02510c6970daa123434845cd8b9a287c2f292d8943f287c2648a208b9b4b0c26284cf0b9950161d1808b252d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ee367883aa5931b4c96440e380a2038a9a4c01f280905b6284816ca37f01149a44a4586d629120a5c0a902952b4e569937aa04702cc8df501f81ce408a064c0c9203d50de73f915118f150d61108c54a867286c55e40878c7a46dc3f0808100d2021c96588a7235e1a3423881431ad948be34d8975245e276aa15c6970db5505688a8534a597095c984831524ee115c96554098c7a095c697894f159e0ad29e2c6011b4138e671c8c72907f20fc55b50efa166049c2594a61a1de29829c2c2051e6901e605e807898371b2c3668c1a8be33ddc87c92d924210fa62f883e8a6eb2a249578986a6cf289c9578974a6cb2c245d08c60a6bf10443f58527191211740588cce9097095c42549e9a41e27a41da8a10a68b069c05a532f9e763d4c1188f82a5d7081447152e791a6033409552bf88221fac6448d0308a24512959c6eb0306074437f529f8dfa4f8294ac5d520620eb2717c1971c5d49ee3699364a2df32b427d8324a08f411c5574e75a2de295a540ca8114a529f65e48e7514fa133c5eb462d814202ac16d862ca49b01b403480a101565022923c129273d45be8b78b6ca487102c05a40fb873603ea8c1c23f228f0fe44e2512da4f62f6286bc68b0c4942fe896830a9b074e3c1fb40cb9b06032a4e5c9cb135a13044dc49bb8baa323c1d640f1937603c273ace75189942561ab842ea0bf095c595505d98fe18c46384fed87e612b27efcc1b098a2f9a5edd26317b53f6e2ac825e9fb311746444fd7877610aa53fc635157d25ee4bd850f0a1229fa53ece750c6a29f27eacb0f0c6a29924bed0dd16923f424bdc97b0a0e25f27e0c50b16093eae584850b15d9207e997881e961729b431a8b5e95af2c2c1918ad6969308fc0968b489ec734946cec311129e0cfa432cd9d10ca18925e4cbc915913c7e26189ac9ceb18d455749af8a0e143c4d74de7a53e10c26b4c3950c76103c6b44de381664a52549ca9318c137165f5924317c52d662d0859f1ec509962b98265187d2c2e585831d16b1340e05280a70cc12fde35386f31bce220a3cac79517ed323612d8c3e99073f546418fdb07b63f5a641c3e107ae3f7a1e1c37b0786322212fc63b1936097c3124c4788e618ec21948598da62162620ccb11f7d30d68c18c34987f103c64d4c2fa5d613fa615c35d02fd1e563ca8c3b0a2a30525fbc79518ad2f2631a8c7090732fdc41c8c470a2a3082598c289052218f41fe4b1f8c760ad258ec6e3185610ca589c40f13892bfe034806f014202b45e44aa18c76340c2384a879d8e3e6c1768f5a950318c45254a6b80520eba524c63b086127766468c8313ba2c749e28c3e918312b44608fec930b26145d34a358df64b9a512ca250b42168c7d94a259eae167c7b04a13803e0f3215ac2610c4d097e15a825e9407189c314806f08e1273e7ce8ec905da3d724ccc34f217e0d7a4b9c0b321791e464b98790930b491c5d647919802318428e879092e74d7c78f879092df11f460f493180de10b2423cfb31ec2168c7e0466b8daa39d2065c0cb231d16a62728550819723041d3863f1f564a5c02392191a5a023c05380cb082e417a28fc5610c8e4ba425b85a8891335044ab43a992de142451a4149828a00b207ed0d716260b9a00bc0fd0cd6122400b86a1075a1ad4895886101f21e7c17281fd231e2a041d4814917c50ea61d6857907521a8489580f90d6a21843cf82e503fa463c0e88b1b223e2f8c2838c3c81fb122400b86a1075a03f4471912b03fa03e48c7924c82934abc4ed40fd802e052433584890d420eb442386b510c2217c434879f22ea1ea43e48a030d420eb435a88690f92217c3d48ff310c21c5489580f911c607f48c781d1223e05f4620812d17064d149a3937308fe345c19192791af22e1c262851f01fa019c1a4829b2361211e53586a1075a1ad4430879f108d19ae335801702921a841d686b510c21e7c43487c910be1ea48ba8a0312610ea635086b510c21e7c17288690f9245d48a383a8926329ac423cc17142519ae00b814909121a841d686b5225603e4430879f05ca07f40b5866b182e211c49880170292122435083ad0d6a21843cf82e503fa44ac07c866b182e25ca498d2af1449211e1d686a1225603e424486b510c21e7ca1a82e48cd72ab4267918f150d12263508489075a1ad4430879f0292005c471912b01f219ac42389cf255e2f546c79367185e14240df8b82908f0eb4350912b01f21ad4430879f0cce26149578a871b1e12bc550937508f6142484a91bc8cd719ac1d686a10d6a21843cf81c7149119ae35083ad0d6a21843cf917510be1ea443487c91405122600b8b1e8293266400b86a1075a052441e924d22550ea635086b510d21f2442f87a910c245d43cf88e3225600dc18e8fd1068e50ac4234149802e266435083ad163e1ad489588610f3e052459880ff2865052635083ad0d6a217c3d4886122ea209c89580f910c6238c0fe86b31b622cc46c784af096611ec1c383a9126246f40a4848915fe19ac2be84cb18112bfe284816521ba2bfa0a4c68f1e5e05225aec47b095d2cc61d686a10d6a21843cf89cf227625ca58fcb5d0d420eb435a88610f3e44ec50949318d9e2c7c49881488cd70eb43358b828cdf437c148466b8cd64d9a254c66f0951266635083ad13322a0600b8b6889172cc49c285071845) (ReplayFast.packedGroup 6 0x1e4e2ba85730d1a18ec18882290c4610c237ac41117fd175e31d90110c4a27b4921445f88221fac8f58adb2715050631d84110fd605045678c88828310440a085008837011476f81d70dfa175c046864302fe117c7ba81a70dea3bc420d8dbd05a20d5a37ac1d7011a05fc0d386431dbe36d427c893b278e0acc84a445f811a190c37e906503ae05fc22f8edf14923dd40d38341214e36d49e345d7808a15e483a847324da13443338a88868306b41a082b3057640421cbc02b24510b16576917e836b104496c41b39f96169c7b34049a7e20e5a022c0490af201140d985e50bae005c35081b50dea0b1406481fd05ca1e743d482f91c7209a419192f710922c9c5b5903f0312191414d8449017e4b4c4a59128858b0b144f08acb188a1b3c2848906858b17942eb8579058a20fc19186cb113e241c3ce85090abf50e45fa42c5864622844e08987113e082c552879d25ee21245938b6b207e157c3d482c50312112488b82f48deb06d402485e30af249b402281b3002e104427b8dab0dea2fac2628c1e8deb1b2c37a820f0c8a49e459388810416297237ac5d70af2295453f88cf17bd06d60248579008a48720d9c6a10092178c2bc93ef008a005c0d981b50ada1bd43c98b030f9e0c7441d8cc5188a437441585090f7a15fc36f483b8bca20ec51c47cf8af24faa3c9c56d08d608fc9f58fd102ca1edc6d5906d255e2faa37acadf16de20ec1958b4d0fd611ac242c645047e44120dac045036601242eb80170af2283c58b8ad312fa10443db92d920da4abc5ef41b3a77201220b2c97d0fd61ef43229404825f2a7424687cf09d101260228017009204bc47181fd01920592097c0490d42011435a885f0f520be433388690f923fcc430879f002e238c89d81fd019250f453688cd19fe2e1c93c81b51241032612b91b70fc230fc034808b26a249846f180c88093011400b804904d21a8447190bb0d6a0824430885f10d245d47f987a90f921bd4097848516461a8417c8b8724f2248467f9057017e0a5c22481b311ca44a2097c6a10d6a218442f87a92176238c101820d15be2dbc8ba91e30da21a84301832b1c8e3b8c414936905ee156475a812f237a038c3c246f5808a1a8435a88690f9221848ba88e30412005c301898b133a0d241a380bf0f262642024c045002e1a8435a886110d2209c8ba87c90cce296c85d8a6d06921bd44c3848502d2012453346f5a176199c2bc897d1faa25dc0b486f513112d763f0932501164d42595c55b25b52bde12b8d9c95db09749304ad38bae31f461c8b171076275a022c045158f178c2f2857924da224ca0f414b8ada18ec27b896d0822405485c820f08d60954016814b159e4a04a074a5f84ba2caa52ec79f26e90e06239839f0a9e12b425985570702431c2164045808a238c1048a5894931b4c32183591d6619ec33b83a892f7199c9bb88e28deb12342088af726320e1c0138fdb0b090bc63338ac682cb09ec4714045a1462184524897b0c861e7c02281650d2e27cc86788d10dea363a0b2ca490c62428c430855d0f3e1a6c1789366808b011434d8a491ffa0e1c4bd90a30c6221848ba879f10be1b2c8fc93cb0a1a059452e936511a1297637e8ffb09590596576882902ca0b9a022ca490c6201149174a49808a428c430879f2276294a4fbc7cb233925ee2bc8045037e30644bd90a310c21e7c413885f0d362edc9ba497b9832011485188610f3e44ec4fb496d81160e8c6c044f78822149c984868b15a50ea612b8d29235e3774453404592f6428c430879f008a13dc89d83a90a1a25b2468c8d10a0a14244e448d1985214344e044f7808a428c430879f0d361b2c8fc88e3227615f48de8a39090628ca024d1f92146218436592f30d362a8c471857d185a46f2022c63b2146217c7f9886122ea1e7c34d8411008a01242468d4b26fe144c096908511f60c6c32292770c5208fc184913b14090126022897b0822428c430879f00921a2c2938e47210e0b9a024d0a310be3fcc43091750d364dfc6b2812d0a2620a484288fb0636191493b8b09099e2bb2022c97b008a15b45f9848d14b90116208897b0c76428c42f8ff310c2209c34d92bf0d1615642b9857526fe359428990850636297402486dd0b0a0e1c57b8a49096201144684049a146217c5d088610f3e1b2c2bc91f914fe3f5496d814f11a213dc024933294bb502c85188610f3e1b2c979937492f725eca1590a310c215e452e889324d929763cf84d12276289a4bdc6cb214621845ae87870f3e297c2b6897b27da143c72382e70cce03e452e53ed9c8e26424bdc6fd0c761b4c4f993ed0cf225ec5f9c7eb1aca19145f94e47a14621848ba8e471dc6191411f901094bf1b2c851886116ba1e1c8ba879f287e50f428782e70cce03e40b2882914bb29746c78a5ea87f1bf431d86d313e64fb433b92bf12f550f62bc943c96bb18ec31a90a310c21e7c42f869b26ea2d7434b89f314c950f64b888e2a877095c96986591b3950e67f987a90ca95016444927896bb2d741735285870e369a5aec2e501f215f45ae9284a64b34a484b91b6931347e43328a8d01fe2622332d07f0cca44aa4bdc66712f52fb62ba8bec91830e9c460414b8036052a811c639204532362b98c8c987f15cc61f52c1891e4c926afcd5f25814dee37086d5101e14b25bbc6cb16ed)) (q (ReplayFast.packedGroup 6 0x2e3635382f5171a208247fc64522be261247ec20525ed03f607e8b888a43088450e40fd9de22e8c5d686a711fe23f417d8a1d165a088458a8323178e1eac38c87ad1a6a1e7c8ba88890f8e29e48318cff26360d1c322864f0c9a261429082c722be21d407e8ae49de31abc2f786bf175a1b9c37d86f927262cb45cb81fd16d63b4628c8b888473088460b82c304713b3e1958de08c2f18cc121861705cd101616184049d6b2cd43a94ead8df63a7635785ef0d7d10161028d91080a305a723cbe5169538e65b08b5e9c3f2a8c1618a38833b123c340868b1abe17bc99b84910d1e1a1c34b86bf09661b9c0ce93929bff033466a4c978f921e9c3de80fc9397084c108802c934f269c4e54a698dce10ca528c1e1192e08c4a0049e78b4208d452848e793ce239c1028a689bbb1bec1b1428f851e0a446dec2a9173536ee37382d722e648c41474db58bde4f9a6c1cb5f13a206dc6264d69821a005a616c839021a303e6169187181d352e31d935f257d33de88a853695b735b434685268deb022410d40838daa18ec20886f523d62b6c33c868b0a8e020a4e2c9c52046414a669c3a10ace496431f8c8905e235aa662c63f24112ed61058bb498831a5433a4c35821207440c149518b6e4162222c73d0fae12fc2228951235930b68c38c3494133b3c76849ff93fe282260cca3317ff50a45a34bf3816647ea4c1c22113050a269c891cf05112f768bb831294d7006c535483197ba20c42f38c6697db0ab41884bdd906229425e2c4510cc12eee1d393dc974318e45564b8b8cb614b441c8c408d8317bc3604b6194960b0c55b4701995a24ea069c28f01a60a422e0d3870b822cea0f3c52d0cb632c441c8ef31fba3ab477e8f811ede00e406e805303ce1c0259dd1c3005a084c6ae4b1f8c8215ac1088598937f437c21643858daa4e821c0c4730a9e0e048e283850a6d139627289be960727549c783cd06fa13f2569d38f279e42dc2154ac78c7e159c95f4abd8da618e47594ab1870e07f41854aad8ace0ad2442c6a525d222149094a97881a2a5a552d42116d12a8631f909e953b3fd42174a9789262f142e184fc952722243a54a8d98be142c5f44a0f8c6a283a53fc209254d11be5aa850b16710e1631d80a7081611bc8a242658c760994207838494ef103c9354a67839e041a1ddc0470775298e3858e1f086129767eb843094ab35943f5846b26fe4b0c0d3899e943f2d847a54a0f8d9627c610592c4937f43dc8a24991959e40424acc06d00d20a3241dd0df05920344219482784a64db2333cd830391194e395842c8c5b1b4c9ad43a381160e8c8fb43c58c760d6620793c8867f010c1d741ed821a005c31d80450da61acc2bc83c5067e0234316858503da11cc3008bbb12b21534655817f27a6039c238910d107507b62c28325082218ec044808d03a22f048e6821b02fe3ac40f681a7214e33dc694433f878a011419f835908e611dc084929c86b30cfc1e2804502124d5c8b38bc10966139446940898112481a19fc3c5067e11cc5ed433f878a043400b833f1ad22f6a19fc045021a005c1e28bc106b2074408386530a261acc2bc82fd042e0cfc9e180f90cce2cec71c904527d5199e0228bc10a261a8435a885f1fe6199a19fc3c3058a4d4488a802d067e0adc5f64667821a209c262866711d2426a413d20f204a307a3e7c0891d391dfe86f842e8e4f09549cb40838c7610bc3128c9b0106267a329c63b082214a4295842f010602d48da868b08e205149bf44759fb218921e2c579008a11d42f1926d0bca0f122ebc40f00591616046863b284a4e5c9858cab02fe094412a8cad01ce0b6c2178f37086511d6022810d02b61acc2bc82fd08ea09a40468991093204249ab81811b9618047658e4f1d36410406d89bf00f911d6359810d05fa01142bc821713224d5c936860109a627c47a1445f8dea1a2c22f441b88ea4272086cac702190f169ab8a1e8787050c53b42f18c76102c228842a84c74a4c853410d808a106c8ee8045039e043437e841b008a1a5c9d880f4821b011420d810d1716175c13181c7058a123c5584265878a0f0a086c10d0ea1098e20d80450d6615e4131863b04ca283c0c185850ada0bc41cf8421041e18ac99a8727095e1a049674585808a283c0be87510306106c34b82632766218438a9175104e18ec5c586b30d620bc41c384210b0a4b2464480b123cd161609685790ab211c42c281451faa20a454942f1941e12cc20d42638836011435985792766218442f88271fe6098c50782f11cfe0e1c3bf42f18ca62ab45318a9714760bc23bfd3570d2e4c5c3bf86810d0e1a2c34780b119a628045ee4263a7662184413841b008a2e2c3e781fd141e1d4452a83870efe486405784b104c608b48894a558af206fc8a88e7f286e306455e4a0f88360424022477f941e05f22ebc41b008a2e2c084935725da041c0be877f0106297452a81c702862a842eb4a5d808a106c084817d1a2a041c9ab8a55038e050c1998aa1163d2956022841b021205f43bf8dba941f479c2584991943e08244714989872e37fa4bbd2cb235120ee49d930b03d633ea333c667151920ae068909c8fdb19f490f47cfa2ba199ca1947939302404412e802c8baf2b3c2eb4107820e1d4220dc41b143e1fb459942298d1a3cbc2ba8573045245fc3c9804d0305) (q (ReplayFast.packedGroup 6 0x72c2c8857921be046c87e83d324b217d400b81e68397055c0e586d7067206ba0e5c6d50a59067e0cf81cb0daa1b4c09480170f0649642fa8b8a833f067c67541d58b2219040a4c6c90865040e34a808d0b82040c655913d01ce05240ea8d111ff219ac5508fff1cf602bc0588b1d04ce1c020eac103195644f4073806b03aa4e5c10982111396508c364938683ab07543708103195644f4073814900d6023434a82a913960e6c653926b1ef20c3c93390008553040c655913d01ce052403585c126160aa49b88d510ea60e6c0168253064d0aa698582a9020644f465580e703aa1b840a485c10d2a051c8b783fc83ab040c655913d01ce01ac33f81d52616357466c875286af0c9430784fc864f45cc85341d583aa040c655913d01ce0524035808d13960e6c653926b064e499c8534327820632ac89e80e700d6272c9c386b7011a329c0ea85c1027e0d5c37f41d58cfe3a643418103195644f4073806b0b8202349cb893b0422272c8b99423194e32b45f690a6829305242b38e991a8a272c393802c82930e6c53b41038206075434a88590b82052437f41d58206351434a88590da6170404686410a9a075457d82511a81052608185c1221243b4a1241038b82023432081c3064e47fc8a4842f24ae0e6c0818181284a08444e58143028a052494680b322e224ea081c641064e45241cd925702062b9a193c56903a202340918181064e17040468641284a440485989cb028a21aa2b4d387073615a4364875295cf17044e594248293098c65381488b832b9c2e085910d924522596c6d724ce42a2573c5c115ce19040e78cab227a039c5338d510b322c4e1d08b348b831704573c06f014202b476f832524d60e8423c45c1839e1702276d2af0f3a41e48988d1723060c221b8c47f01fe49720f2c25304ba071a09ac6cf200a1b7c856907f20120dc43d3907905ca13b40f2803702692b9657280f905ce1e743cf91310f8a4e8c1814ae5811a32ac0c081b121c10c1618f808d15ca1f143cf917505ce49d41824ae59aa645e40d882bf227a4c2c0969034957b18f469482570d1a0ad2541d281064929e63d3913a8ffb1a9c1958fe689531ff42544a4d8d2a2af250ec23f228e13c24fdc6cb201d268e34a85990dc61a424ccca1703da2b624c2cfb920823ed403c8e4e929b180492d49298ec643fc07081371203137429648ff82be393a0e9c1d30169223610b8d4d0ff327ec526820515711e0e00f86d721be017405380d121822c7207dc6b301f51b066988d388a4306b480b44e98df21b0a0b2c6af268103f607e8bab17b603f45d5926d02ca4d644d14357866a093c129937106ae508a0b2c4e901fa2eac5ed80fd17560eb40b28b9d02b6032c07c85208ccb24a4173452182ca2e741d3852101fa2eac33285091b4e2e3a290c165173a240427494130f061482274c4e90a4303f49cc44e982ca2e742b380fd175635cc92283a983fa175447143538ace3a6412b8d2f0a4e2c4c93093511a260ea4a1d416582b603f40228baa81fb2eb43608165172e2e243a5888106a6268c07e8b9d0d2613a459686fb167e4d3c9d88b7d276a2b9428590c489d32eb43608165172e2e243a588890f9222043cf8353134603f45ce889f1fd229e21a9c165172e14840b28b970a1a2eb43538353165a4b8c0db80f91146363c28b8b8e86a72eb40b28b970d821bec6d18b890cfa14649db871a82cb03f40b28b2d05f60d4c2fd86c682cb2e245d686a702ca268c37c86c101fa2e7434989010ff22b946888a7915ce2ddc287850916fa2e3c2468d8f2582369c9eb80f909d20e1c5418ba68ff30bfc0b289a30df203f45ce8bad271a1fe4289851d0aa6153c4a68b8f036233446678d5316fa106420e87c5279636049da47f982ca268c5d68cff0eef325c44441658df21b0407e8b9d175a1a4c9d88ae50d4e1fe45c48777165a2ddc07a91ed16fa144c23e850721a62e3c2ac855d02ca2e9a3bbc2fb0eed1fe69da8ee915cd1b0607e8b9d175a1a4c191832b165a2b9437d93b1175a0c8c596890113461b045cb82fb1b311b0607e8b9d0d8229e41058ae7271a143480646c18d82268c5d68323165a287407e8b9d04120cac57286d70df64e343fc93b5233e506c5be47f9975a0c8c4468b2c8d832eb41918b2d01fa2e7437d832b15ca1a4c9d84521966e2df207ecb890a422b943608b2d06722eb419580fd28721e743e182e71aa603e40d8812b0222372c6e790731dee2e5c289815d23da268a360cbad0a422b9407e86fb0d822e8c6d190330cfe287476787ab0f3e0b9460b81fd14f2190475a452181fa1fe429086af0bde1b04373915b231243f49554521857e23fc59686d7174614846208bad0df23b445cb4521975a0c8c29048ff81fa2eb437d835f12121b045c4831b172e2e8c28c85218a422e323fcc0fd0d261fe437d86c111fe26644c286391d7923fe47f8a7901fa1fe437d86c11746287410282211e6a473c7944999971203f45d681fd05ca1e747f99019172e1bb448448ff81fa1fe437d86c1174633844cc8a1d11fe08847568f510cb640842b391ae8d831abc3604ead81fa3ab47788f6099c3190407e9393174623fc425865b1f1e473c6708a1c909719042b3884b06151fe65d686a7165a0c8c97b9133068e07f432287c50f3e1fe4320915f27262612778c2211745) (ReplayFast.packedGroup 6 0xfbc7b089e5080510161df83fd1eb6150c6fe8e31025a03048b08327221e4c1c7ab845907de15c4201cf5f070e3d4c18e83451ea2449c6908f2927ba0c542c08b0487fb3d6c193854301820f4c4c68768877f06247ad815b10fe1d8c38f90071c6205dc4948eea86f345a41964357883a38c21a0d20b05cd0c3e18783278002225a192c54304ed0c3e1cf8da70a5a1e447ae42e3a40210b2167c5430a7a3c1c8288f5c855320e40f68c0e853337ec77542958726011426d427989762e2213bc1231e0d09c68798988848b02f4232807682bf1efc3fa846880f72e648034009886e3d62000c00104ee03447ad80b7014603140668e311e0e150c0048f5500f6056c0b3815f1d123bac122885b04db3d6426e843713ee469a03dc0c51c6203447ad80091eaa0334783854304ee02dc803898d0e49002600490031ead00260688f5b0872033478380c51c62000413b8f2d0fe61fc488792330e3e34ac7448009000a0ee425d807982363ae2004c0c51c6203347839107016e028c69580771fe209c2000c0d11eb63d740008541001100067ae80011eae0314718800900c201540688f5b04ee3b6413680d11eb610ec13b80cf1ea20a6414a8f531e9e01e43f987f1221e48cc38f807b1eb20dbc980895f07fe12fc77584dd1d720c340d1407b816e0294310918b1e5207ac69290c904d20c34171807a84db3d84167806100aa03447ad827705363b64004400184da3d740688f5b0876000439287e504f100067ae800105523d641bd80a1019e03347a88f0705360a547b08f4f0c42413c8c58d2b1e523a249ed81eb18dd0b8e0af8eea855303447ad843b04f21fc4919871f05520b3e0678f50855303447ad8299052a3d4c7a780c51c620aa48018f548553469c80384dd09ce056c98f8eea84f309dc0688f5b016e118a000c00104db0314718407984ee03447388f5a80030004004c0cd1e0d000603080d11eb63d7421d8277014a09e43e582cf000200240678f5105523d6403c840104d209cc13686031e5234947a742a980b61c2a13cc27701a23d6c05b919c84ef03447ad80a707a60f841ed8f5522d63d5a138ce89048a3d62123c1671922350a122c15b02be3bac07391b284873b6c77541e78a7e3d720eac30d1e9d072e54882448283330c66086ea810302040e581408103502c0408269039605ac7d541cb83ce0204134940b103e08440e58fab08de07544be90690f6d079e8ca85670396020436e8205182e1e8c201881f08d608fc13b82c308dd05068ca814103960204202846e8397090c0f386b3039649645b941cb903e090c123913f0c8a079c08681cb175d091e0f383ad021a090c0ea925916f6502c40f808104d208440f38fab211641dc8514243848e46520e5d40b103e02041348211061e0cac0f394170396220412191750bd9091e84581e70102091c62a85df2132428a123c1e70a1613245dc41e783ce2a3440f86d50d2a1bec33a41e783ce0752121cc4b0a162f520f3c81f0daa079c6df8a8c83cf2a34040820b103e09a4a0582110c763eac0a0824303ce0c6c49641e78102090ca05881f04161b7412382bf1bba079c0e28c05242a1e8c1c3812d0806201c13c8d1b00e20fe421685c30a01091e040820b0ed636420f3c89f010105065f1850b18b1020682386432816079c15482470822117c1928271064e114404086790dca19dc6b28ba9236a0d043c7408188220c9422f8271064e11440468d81028a1b5432193e106ae11ac64482550b6a020417183788103190c20891b5064a023498580811856183c0a043578d1a19fc2ba861f06f24e5a193c08d1b02051420886d50c861fac75886290d161a3433b867f04a24dfc1ab837916610aa60f3940b208e170415483bf021a122a123c2a903ce091c0868a8c857b1e6c6798324848f079ca0590470b820aa412383ad05790c3e7e08ae8857b0aa40f3940b208e170412381cf043e32aa154d04703ce0e1440f4281830208fc943424797b2142c627421d863a2b920f3c1e7208d05160a2849526fd084622f816a83cf207ca05827103ce040c0a3913d284a2f741cb894126a1079ea05846f1f56079c285830518c1079e1828bea83ab2f5c2858c4c83971a9c19586f3110245d47718b491051067e0fe92948293085c16b8f3881ef1a1474c864101ee164c1d090df00ba237c0528247051903de32080f7033e16441408148833f1a24342867d0d0e190458989a281ef1a1407b8dd902ab33641fd40f78c8216440a486c903aa040c89380f721be04a492c8e2d06be079a07bc1d5033e43f432286d50da61644320842b209e040c89386850cfa1b5c34385d302aa03dc09490df1fda17d46e28339196224240e540f78c8210ac32280850206449c93481570d121a1c15e80b5080e272c08f812301ed07560428103224e067c36986410d9207541b190df24b217d40f380171961079e36986d721be49642fa80170cb6285c6d941d58b2210ac89381e70e0e075410e41e785761bda0eac6d50da61644215904f0d0a19f434386450ba6055486f8fed0bea203c6e28cb10397133c306419f8c82164436a86d30162067c01484170d9210aa0cfc6410b2249a410886851d32040c36989cb03aa449c0cf86c903960d8c0d687830aaa496491f8e2d145237140aa8e830c19072e893819f06ce055c36a86d30aae)))) (q (q (ReplayFast.packedGroup 6 0x3ae438580e91eba341427c8c47207503a605e843b097205e204dcf5701363d5420c8f5b07b603a204dcf570136047c75c80031d120f5c0f380e904db1ca47ae409b87a603a420c83f51eaa3d7c04d8245823e3ae204dcf5706d2000c74484a700aa00c4030800101b612ec0f38f5d0342091488583bd013628947f1887d133e1cfc3a38f4f0f321fa40f1838f1436135a122c4a700623db43ec41e7a61a412c75740e99eae000c7448f5b001602f40ad81631dd6047c75c81e719c63d7429e80e883cf355c29c80e91eba13e42a58edb0052216445540e9887211148ce401380063a2405c818d02ce14fc00581bd08321d947aa910f1d5e03a2005c0031d12004c06d8eb901ba002a009c013000221e40f34243823e3c1a0f3cf5b1eae10e40f3809d00063a240188244813b0f6c04e8f5683cf004c7ad80bd00063a24018800100ee1c8439b810103ce0f4c46941e78026000c74480311eb63d6405e80770e4a1f9421b800108c6130467c88791ead004e7ad8f5507c23d6c7aa80031d12401c3908737017a129c438801316cd05e603080031d12000406d81971fee3f8c149873f1c161c7c6958f0682e7350c9ff873e8273000c744815d01ba21c409c415f8002325422580031d121d34305815f1ea248c41568bce82bf000c74480dd030e1d3409b84dd017e06f429c844b0a7e14bc7ae413988323d5208cc1b1000604aa074c7791ead039605f925e80f3000443c80031d123d5401c8f5b094e0f8403c8eb901b603a47838551031211644bf815d1dd6069c07240e983a203a438582e281d33d540018e89094e0fbc7af86c701d20eb45f440e99ebe323c6d68be880f3047c7aa8f5b07c2000c74484a70072154422c81ab00f205f4072c53709ba13e46788f5880f315447838f551eb60f840018e89094e01e44d083ef1ebe1b1c4b489ad0bca0eb464789a880f3000c744815d1dd64bd41714003800601e203dcda7023215440d590a48017372c7754003801603a40738eeb000601ec014802701ca3d5c7aa8d571ab6048c78381391eb61544060815f07de3d7c2df89ef1ec216748fe88511e521fcc01d858121ea1f4440a83931bf613142f5415f81ca3d5c00181230aa211645754139801600a407290131ead03a607580e9005203947ab807b1eaa355c6ad83d307c20f9409c400b81ca3d5c03d800b0006355c6ad81231e0e00fc08784ad1b4e1a04347848f09d23d942ab855121f21b9c22c89ef214a280444a80af035a0fbc5cd8f531ebe47bc7a840e580f63d5400580030a720f5c0728499095a03ac08d8eb909764ea43ff87d70e7a11149808dfb1eba090c7ac40e58016057c718817301ca3ae20b9c0010016057c71893230c86000c03d8f5507ae12ec5c484731eb610ac1bc8eeb0246039c76d855082bf01ec7aa83d7000605cc7ad847302bd05de8558dfc82e701ec7aa83d7000614e421c80bd08c61fcc08d910f260e3ae20afc11b04f23ae203dc07b21663d6a03dc15f1eae10e41ed81730fde046c0918eb91e0e12ec0c4807a82e7057c7ab81231e5a3c1a09ccf5b1ebe11342d8400b82e63d540f38f5b001638c40bc8f0702ee3bac0c380030a72056c06081bd0ed21f943b190ff0ec215446fb83e11e5a118c7ab843d1ec227947738f531e9e004418086030272137482741e7801638c40bb8eeb02b6000c08d8eb901c214e46ab8d5b083a10a47ac85471eba139c25c8441102d05ce0058e31084e3d6c04a8f570872002c71881791e0e000c29c815b01820f6c0f34095800221e2004c4210012118a005c27702e63d6c00180951eaa002c0ad8539036215440d28f5707b610e40f3c07903121aa425d807b0ec106961f5899682e7025408acf5500020fc4469400b8172002a04ac095017209da04ac079000600d40ad853900ee1c8c3b386a9001707447834003864e0f4c00581a51eaa000c08a815b083a38c401a83ed02363d5c75c84bb012a01dc390871d21ea11146fd8f5d223a3baa04ac32700160454001841d1c6206947aa83ed1eae046c75c84bb012a02e48858f070fba05cc2dd8298822b0c3c0918f07064e002c1f68f5702363ae425d83f51ebe069408a8fef183a331c39686c50cfe4fd40f3826d17fa06dc4da426d8bb6360a0f3cb450bb62d0a08ac96b1c4628bc39681b71415000e08d800281cb039457740039d72002c193800309760fb47ab40039d723d640d28f5500160c9c1e983ed1eae4c043ec87dd0e3e16ec6fd8eeb0006056c0b981771e0e38c401a91a480070c9c1e9800b07da3d5c98087dd0b7637ec77581231e0e062408a8003064e0f4c98087dd0f6a1f643cc81a51eaa0dac8b2838d09ba011442d84d9034e079a0d2c00b07e20c9a005cf5b064a002a0c2c3eb1ead057e1f583268017048c0058f551eb60c9c1e98f0701820fac08d8f571d7212ec21c864b03120a4c03d87610fde4584738834317363d4203dc7d70e7a0ee4009811480173d6c19383d304da3d740918f0700f20634060843b0a7a12e40af81850a4613740058eeb132632743a3400b81ce01ec0a98463034a002c1978f5280f7056c0bb807b1c61057e060815e84db09dc1368af31d7109b67ad854301820c9c1e983bf07fa3bac07381a71db609b40a943fd87fa3d6c2a18dfd1c6204b40609161077e0c9c1e984050fe63cb42318f57087a) (q (ReplayFast.packedGroup 6 0x3a47aa400b8316000c7448167001601d407281bb04d23d441a18c8a8013030c7aa80091c6242cc005400981863d547ae8009018e03b2004c0c31eaa02747a982a71eba06947ab8055001203b62138f5a801300447ac80670182150c9ea87e50011030e0018e89094e030c02880071d7244e471880ed020300447ac836b00063a2401c838b0f9a1f4c3e5873907fe040426e815b02ba495477540c380223d64033809d1ea6062c15380031d12030c0768e3101724ffc8c640ed87a6437a061c09d1ea6000c74484a7070e030c06080b9017e3d6c7188f51216210a47af80e90f9a1f5c1ec8f5707da1bb4794859b096623da074c0111eb20dac0018e89094e00e41c540c380223d64033818b054e0dac0018e89094e00e488887d1071502760018e8901863d542538f5d000202747b089e5160e38c4035913901ba3baa04ec0031d12030c7aa80391eba06b4000809d089e405c7a781b1054203a4586806b00d23bac0bd8b251c62222c61b40e980223d647a786111eaa3d4407486c91e52375c3c4811d059903a67a782a100223d643088f551ebe0f940748f5707da03f2074c3d90b3e4bba061d0b3013b002c7188f5b0a8603047ae80031d12031c0618f57013a3d5409c92f0813b3d6c0008f5d001638c40348b071ec2031c060854301863d5c0088f5906de02747af83f3013502766e9910f0139030e0008069160e3d840d680111eb2116406180b5202e0a4c1568f4f1ea247643fb8a450fb63d54328837307d62bc2063c3d307c20f6c7aa89971ead026e005809a8187004400089e5035a405c48d400b80063a240b3800a8137437c7184079a7c614b200ac62102c1004e26e84168023004c718815f00f2056c00a8eeb00223d740c980031d1203740098e3110e21ccc39e930d1d7210747ad897f048501e606180131c6200447ae80151dd6000c744841d084212cc7ad8f5507c214f4253809b09aa136c25c86b300f23ae44d3811f02ba3c1a04dc0031d12037440087ff0e6a1cf4438930d02ba026a061c0131c6200447ae80031d123d5c25b841d08423d6c7aa832d27fa4bc2008c0131c6210847aa841d1eb6000c74480111eae4bc43e687d10fae1fcc9838f2d0137090c75c4011802638c404d808b011a000c74484211eaa129c01c841d1eb60f8425984230022005477580dd06f6030c79480c710e2268439d83ef0faa3d7c2c08392818f3d547ad83e100c6000c744815d1e0e068408f8eb900a2063c06383ef19ea440c7a8916d1ec1031e0018e8902ba3c1c7948f55094e12cc0008f5f0b36337c2c08bd915d20eb4098905b177d030e0098e31013602340018e89084212cc00a8eeb0002355c6ad82871082030c0ae8f070342152c66f8ee48187004c718809b011a030a04dc0031d12004c71884211eaa129c01c841d1eb60f8400a8eeb01ba000401e808f02b621c439d87d5072615e410b8003002638c421084b31eaa000474480151dd6037420e8f5b007a023c0ad809b1e0e108c6ab8d5b0dd6152c040887100720f84253873b0faa0e2c1b683930e66031c28983f91e52160c80480ed026d026e0018e89002a3bac06e88710e6e061c4bf8f5b01d206ac08c4011802638c40018e8901360044253815e8137004c71880031d1200e40af401185fe000c74480151dd6004c718809b1e0e04ec3a687370022057e2108f54802300043cd801100063a2400a8eeb01ba004c718887102b601bc01e9141049e10349a883168277004426e82ff00063a2400a8eeb01ba04ec076c18f0489004617f80151dd6004c71880031d1200042108f550072129c04d8f070f360044827841d1eae3d6c97887cd0fae4c1c122409b81ba05748d0860a8023180c0018e89002638c42108f55094e00e417f80151dd6037403780010526096c7a7809b02021ccc3c0801102be092c7a981df03c609a45838f2925aa423204dc015002638c40ad841d00de108c207809b007a4d4204dc0af1ada1392049c01b05c235b40474015802638c4037800101263d7422a84f9034e02d400a815b1db643a4013801b005203cc0478bf91a52108c1278b07055a342c9ec401581363d6c0098e3101263d7422a84f908423d541f080031d12129c01c81a7000201bc05a80ed1d72036c43887330e761e043eb87d5260e3d5c682838b002a057c89081751e0e150ca08415f8c060a4c17f825b049a3d3a076c0131c62024c7ae92f502ea3c1c27c81a301da11542108f55034e000403780b501363d6c01e842302be2fe412d82c5160e280a0afc3e100063a24253803906ce0dec1c58f5702731f4404ec7f31e59024e04d8f5b002638c429e8093027205d4783818d018206f43b487e5013a20ca09cc093002638c4061c0031d1210847aa84b3094e26aa049c0131c62026c7ad853d0876000c744815b08423d5401c84a707c2024c23187f30fa2200c14a409381363d6c0098e3102b60fe42108f5507c2000c7448039228214f421d812d0126024406080c31e0e3d4408f827f224e3ae47a78f290972078c717848702d9026e1ab801380063a24038803101363c1c05c81670026002c7ae81391dd610647aa84a70e863ae49a58539223904e604d8f0700263d740018e8902ce002c08c81ab01d21cdc09c40e98eca057a04dc09b06f6404c04d809508a601c40018e891eb6002c0b18eeb023e) (ReplayFast.packedGroup 6 0x19f435784b127420804418838727062e42121c1fd1466281401b8a4305ca1e747f98a3b14b1078608881ed1496463c1d381fd1376238a0eac6cf06e104465138a33006e130452140379466090c0888a57002e00dc0228a4b0c721314513912f03fa238c5de84cb01f9044652c8243142a044451c8a33006e25d428481e1140a0c8c0ea929882f31be40bc40c78106031a153c6d51659072e56a81ca854718d45da4289a3960a22150d42b14910a6634b8eb2852b141c65c42938aca36d2041c08308bd089632b8224850341744ee427f8c622eda13dc24b0be109e6351851e84ef0fcc59a426d8d9e29ca089c6ad0225078601b8975022228e42848243142a04c418e8a33090641ec28e8a588223296401b8975048628540888a2701fe0782088ca59048628546c780f903c100de136803703a2096c52b824d144e29641218a15002e0c8c34d86cb03c203e4095811110920bdc24d84a503fa1eac38c91bd0dbe436c2be8a4a83c30b9c3ce8ff30f52078467f426d806e074412d8a5701fa09342688a2684b71be4122424da6ae437c61a4037806e29620f0c6a706460bdc25c8a32806f00dc1218a1503a20bf437c8ee923da144c5b581fd2706292c9cf830a806f090c50a86a706461b2c0ad8539117622e4529801714ae47b42898b6b19fe44d45c69073114622040f08189017e1e7c35482e70eca036c01b80e30e12158c8de424ba5ca492a121c6fd03b6090c17d82458d8e4e542a983f511e24a2400d90488487295c44980fd099628ca120ca4b15021b4c100c62f021a36fc52b41d58dae18bc93f41c1898228ca0d2c2fb034906ee35092f7064607f40dd40f78dc203da0ddd2950e2d06b616f93d8834b1bec1b04101873e11cc256810114d2123499190c70b5106569128a5883274e1c59d41879b720b920c2c2051b72305a0bcc6fb15ad05d6642831f16d9058e25684b30d1e123c52f901a82c30e944dd415fa01616520accefb11fe3c6a09dcf731e8104e609884ec826f09ec5278205157504764b88aa9036e239a08cc29117a2022c129802c822b2b3c96941019b560e02076c4fb0e1d03a635990be81cb1a548f440cb849e0ccc18a40c78c7e1b5434a810304223acc00b40c3912603f2047c0cb074e18fc08592c1107a4a5c047929b14b90276230943081370884000409592b6224c9964077811a0a049cb4011875a1a7a005c1690ee90026005800900222adc9758a4a8023002c4bd80088017002410b883f05fa07b416b8e39270a292a004c2d71cea085c3fc82fd1e69001e0009327108d000e05282af19b90006004809500023d6c00480111eb2000c7448f5500720dac1f084a7071633c43e687d309ba1f2c3da92bd0c06001c1f78f5f075a136c29c82ce800f00444df8001a166001c78382451eaa00241f6800105923ca40018e8901b601440088f5906d600e40038f0700ce01dc382873f001501de0088f5906d6000c74484a7007201dc101839080ef000c74480071e0e1f3439e800ba61a09b2004c0071e0e047c7ab8eb90976000c7448eb901b600447ac8f5706de10fc02a80071e0e019c04d930100161cfc919871f1fe2100426e8603013a3d742738eeb0012056c0ba8e31006201dc05d807d0e0a3d4413481df04824d347a74009800e3c1c0cd819700063a2406d80111eb210fc03390e903ce0f6c1ef8f551eb63d7c66c842700123d448928e30813b3d5c0088f5906de10fc75c809b0782002c39f92330802180c04e859d0cb502767ab80111eb20dbc21f8eb901360f04005873f246610042b08ff10e8a056498083d3000235647b0891b0c921694303864705923ca404e84e31dd5027602a80111eb2019c0018e8901b60dbc01b870503be001c78381a1087e48cc20086031fe213740358f53032a02740618b6307b63d6a061c0031d1200dc38f80071e0e056c0ba8e31040201f204ec34306620bfc0e790e880d70c347f0400b80223d647ab8eb901364c041e9836f087e000c74480db00aa019c00091ad1bf64fec7ae8eeb1ea60b247948037001610043f3870903c634547a7400b800201ac58380110015026e0018e8901b600447ac836f087e00043ec87dd246616ec20091ad1bf64fec7ae8eeb1ea601ac583800b9a2a246a003c007013a026a003c007013a3d6c2a080c100223d6422080031d120f4c0058f5500720dac23187f30fa24b5a005c18507a600447ac836f000e02747ad85410182110423187f30016443c7e6409d80063a240088f59000e42cc7aa809d1dd6372c08c409d81ba05742738871232e3922005c4b7000d00260358001052602d42288f61054e0a840ea8f52800f3d740088f59000e10fc7ab84371eb60fb408c81ab277e2382003cf5d000e00240638f5a801304540048f61000e0f4c1eb83e51eae25447af400780123d8404e8f531eba06c4001800101ca001c00582a30186267a003cf5d00063a24028800700aa3ae47ab81a51eaa129c08040e59eba06c400180c1017202fc7ad8e311ea201a406c80c3835604aa005cf5d00123d8422e809d1ea6062c0088f5900ce000c74480012222463440987d10e3e1d840058e3100d200f4061815d1dd6069c05a82af1ea20d140e085390a8601747ad872b07e23d5c9788f548187062c0088f5900ce204c3b091110fa221d4072887f0a723d447ad8f7f07e2))) (q (ReplayFast.packedGroup 6 0x10a44a18515127101ae1fe852c809b013409f81c322790136046804d227a06040318061024a384a026c04d061a2e5449d404d904e050c04683fd00d6040c1f3804d014a27b49cb893b2676086c157838f24ee4d22026c143011a0ff43498de907ce100c8a4942301120134069440380d60f9c20c882b192901ae1f3805f00ce0184032842f1c7a385c8fa8253049e04fc035914f1506394c732901d0806398a1fec08d00be018c030806507fa051c70b8e0f049e051c0bf8409039910b61df88ea87fb0234031806100ca23cc1fe8e0f23be38544b0831f11c910a64768925063e235a211c3d501f9105e149894a87fb24fc0318065028e23cc4b088e51b0e0c7c49187bd15250a9e34986f907fa3ba41538ff8880f38dc73385a71cbd1016933928d214d0a9e033806100ca1b5c36a8703011a32641538c9e87fb1be4033806100ca0ff43819159193235d48aa841d22961552201c6ef12c10ff6691927e87d3081445642a7a51a0a9a0abc1570e050f6668b88091a710f060d2895c877f35c48f143bd84ae18f49848adb109e18a21dcc5a714a10e4e87e8000872301b403780ab015a38821c7c08d1bce45221c6d3c105150e2e8cd8290870b313c6198c750ffa2c421c0c02d26a24fa21bcd2fb04350dce03785d686e3209c0b5436fa0ba040c9a1436d996a32dc37543678966010c9dd41a1834240f217dc6a70d5a30820d2c2fb03490d960f491aa86c3120c924435f8a7e287a1abc22d01664c3a192d391239e0a2a174c20504122ada16ec053275509ee11791b917e109961ca8264834b0b740d241db898603f20d2ca3503b6315451a81a5098e304a0d2c6fb206628d413d81a50bea1b0c3408b89098212b45bc41a58df61b0c34081db04f60c940d28a3505d209a410b835718d204dc31a8d3d20fd0d5e3658357189218d483f43578d9609a410b867f0d02283c6038a470a3208143a08f410c6614b452a8c64864b12b404042e9806e076c0d286fb2066175436186990cfe1a0c51a835f0412174417488810f461e743fd913122ba0c9462b8aab18a60d5c584832b060608fc73e8fd286af46bc69788731a510c961af86fb2066175410481a505d21e8c3fd915d0ba2220413d81db0d861a0c3408a3506c213041ab8ac118f22f8469f84b11b4e27643ca83251876417c42e8b1886af0d7c10486fb206617540d285d111020ba43d187fb22ba0d84260827b03b628d43a5901914760c6c1b28217150a0d5c09d43658df640cc2ea820922ba1b0c51a8c770d0634a458b436183b61bec3618683146a305454a8c1106c220841c2879486c30c6c1958d2915e90d7e51a8c6686af369c296427b8df60d5c81941a581f2069416e8a3524a628d416e827b17bd0d5e66c8dff06c90b7637d8a3505ba0cc6000832f844200da0edc1db04b50b766f591cf06bd09ee37d86c30d024d720d2c6fb034a073c1b2812b055a033c6e5913d05b1087e2ec80fc83b32c1c1b14011843e004400b90f921de004410f80171eee43e46cc80a91cd2484204ad0f9254209ea047c1d908ee155a008c095098a2f8c16e8095098a2e4c047863100210b7604a84c517260b740478bd5065e004204ac2dd012a35a46044095802e0b7404a8c1b011e0eb45c140958c620252197c63115a10b7616e83ad17b61a8492c86b510c2219c42f879f100a3fcc1978bb9255e26da197c3ad098a2fac5f1827917bd0b7616e8bdb043e074434a83ad0c5e0cbc239810317824dcc2898331098a4d1c81280c7241d0cbe7ba937b1d650b765ed821f011e0eb416e808f075a47e47ef42dd83a21b34815900d0d324d840fe83e8843f3fbc6b483ad2176238c07c81fd225e36c407e84d3065d023e6b482dd043e023c5669359066703f42658c0a86630e846f78455115649c49b142dd85ba2f6a047c04506620ccc1ab8361011e26ca1b0c3570a12023c5f74357935e2692199c331098a0ccc2848bc30a12023c61843339356023c4e84331802e087c16e8bdb1b4e1a5c36a86fd275a43e216ec21f1126005a10fc2dd11a202041d6821f1b1d0cbe98280fc85bb020408484b3065e35a416e432f89a613249ab8b8885bb0e9c16e432d85862aba193cb6b064644d41188b8c864b30ec2418c14861f183462942f7a70e0e5a171c143187e11c431d9261109e189a167c84d05cd067e350906d10c60b940cf86b48487143c07f824184120bac3f184a90f4900de01b8a43146607842608a2683c304d40e0811313f206e44ba80371486143408880f91b4629643408a0f27ca292a089c0371486044c088810b038206e44ba80371486143408880f914b21b2c83f82411a5a23020e0ca59006e290c08880f9037225d49718a14837300dc52181110212044e0e08a26822300dc0888697037207840898de90df604d61668a56822728cc01b8a430372078450a824314721414367815b05fe22ec45c86ad0906145416781350f0e1eac08942cf83c21b7450a80371486145452c832311464ca440e40d38dce034c0c142cd806e507a121cd850421078612181e114ad090e12181111b461a04257424392ea00dc5218111142a363c51c8a330a2a372452c4201a31e00220dcc111140a00dc52181e114ae28cc3568243231e292c1008a15095e363c23d8a390a0a4c0c0dc8a58840304448c78da3149604446d880fd0d02) (q (ReplayFast.packedGroup 6 0x3e7c0cc82dd27220002048c38b239102267de85a31f5d020e227934480cf1a9c8f84065811a4812031cab10cd9018607c8076809b15b4235404b87660edc5c4400d80960b344b0804b01a6013443081430d3a252c2b6800d11021f1493c85c50c8a34bc466400d91ca01940698fd10f6e41b4025908f009a218435086b50f5649f411a8091001a025c03092b1113e21da030c0650096034c7e887b7033e013443086a10d6a423c3d5927d046a22da026d03703fa0184026814301a60d0c064404da06e07f4026917500961a8435a92950111018681b806100c60fa446240638286012c0fe806321b6498a030c06100c740dc466820b128d01863c581430ace35cc0fe80d300c201944668c5b03c101368ba91e311ca1e7c95b804c80bf18ec20582f10c49013602f80d3009601343cf83430d660b9c07c820080bf034c43487c90f3e050c02f8257187e4adc5ae404d90be3fcc8ba814300be013403191e311aa019c1a9890a80cf07b4025406390be3fcc02687150096018c0338d17010602740f6892a813b050c27b9175009602260f681568107013408181430ace017c1a98088809b027402681fd027e020c0fe878b01a6012c359806100ca09d41618134827f1e2c069806100ca231413a82c3115902763c580d300c2251c04e88c5124e22b204ec9470f1601840328e6d0107019c03187151a2e231c8ba8757028601848f18d391186020c447404d8e2a45d43ab804b00c6019c030804d0f16034c0308065013a33f4456409d92c2019c03187151a2e012c0a1830b07360eac2b3917501a60d0c02f8933013a35f49a88681027d050e02580d30686005a09fc04b1442050a069c04b11e604fc02580d3006e1a8435a85e9137603f41d28143921e131449140d391e6034c0a14157a3c623720a1c04b027f04344a340d390c21e7c3ab804b01a6233460b82cc81a7018c03082e505ce07f407c8103231e228469c890e818f0d4c32d4089a2ea478c3cf875700c6018444882e51a7207f46b988d4809b23148f18d391a2e230c44780c7118d012e1e088f3009a012c466404d809a0f040e0406b840a00da026c06100ca0b0c102876e809701ac025806300ce01840698939114a01341ec8912809b257404480d312861be402588a500d624e4284806300ce0184492848309e205b440881b10ebe05bc07c804c81a7022449f80d31dd22572069c95d0df2034c035806700ca04fc42288430f7a202c0a1815703021424951418180d6257434983c100c601944778d871a2223620abc64112ba1be409f88450f7a1a4c1e08ebd0139050e0318067125e13cc48f413fa81a25544ae806700ca186c4a5813d8d5e17bc99c408981a60f04035806300ce0184044893911f206dc0b684831249022603180670112347c3aa907909de24cc035c13f00d625741e088f90286250c37c813c8287347c3ac906d05ce4abc07c8d8f122504f609e806b11d625743498d10827f012c03588a4827b034c09e9321077d04f6035806300c204f4489406b878201ac479413d8d82478a069c04b114101ae03584f711ca018c0328d870f761d74025806300c2228469c890f1b1e03e4840406b80d6255204ec06300ca23946c388f280d7027403591e311c90276035806700ca1ee44038d8b0c36252c472894712ba018c0328641272607f490a4089878223ca035c3c111e6257402581570c8649fc0448495092601aa044c089013a257402581570c8649fc170814f222a30ba04ec0890a26257402581570c8649fc04e808100d610341cc8a6f152d0276025806700ca228449f8955285a01ac0db875f1e4a208c4a3809d0a8902264ae804b02ae190c93f92b509fa1034035c95d0096017c0338065114224fc4aa942d0a1a1d6c7928807128e186c4e58416809b155c25984af084e10642a98ce51c2d012e4ae83c1054e23cc025804d128623241918d351169013602588f3009a0224463806b1a6a22c2044c9610646018c03384ef0f66485a035c32312710136026804b042101360318065009a258447988e5060e1a94491404d927e258428c89228097034c046804b1c2e018403380651c7a01340358e53184e37ca035c06700960184046813d1cca0ff4026806b0112398a09ec08d00c2019c025804d1c2e435472980d307fa068c702806b1cc610a425f8e5b027a01840338065190e38f209ec06100ce171c1768e3281a70ff4026808d009601ac03080670166385c0d18e051cc64a2c72980d308b6098c72d40d380ce018473180891cc9012e035804d07fa02343498061009602cc058845708a60cf40a1813d0346101480091bb0da6188c34886af01a6252c117813f080d012e02683fd011a012c0a18e6f030224ec8b981c284c712fc21441c3a14e039c8b88caa830302bc157885504c5050e026833900c202340328e4300d638fc02683fd011238ea025c06b009a0ff4046806124ca012c357833912964e3c117813d080e068c0a1404b809a0ff493286930096355409e900123761014369904c827b01ac02683fd011a018c0308e1b1c3a022470a404b80d601341fe9265011a018c030926723be012c70d8e1d0302385437780f90859012e4c08eb1011a017c0cd813d030600b402585848287034c09fc42900c2022473084bf1c11034e0308e571ca2380425f8919124a145c48a40898dde) (ReplayFast.packedGroup 6 0xda00cc5810d2a1a4c34b8964800701b400181f5000619dc3398019030e4cdc00f90268033069c00186950d2641642fe8dc321be1bb400c84512041069e00180fd0d2a1a4c0d385fd0562033c46f805d1b6e007c1e683d71b85069e0c380030cee19cc2e592e1019e017400f8226830f000c652406d80061a54349876c803303f434a86970dd237441ea8db714d627d40218a9c8007000c00c806d004601a477090d08007069c44980030baa0afc34986971c4603640c34249a65a44b20d3c1a705561a4c34a86e90012184c04c41a797360abc339867700061a5434985f907de174a00dc11f07de048c66b8d950976006a06cc6950d261a5c7118a2304124cb46064003819e000a03bc5cf2779000e33b86e9000640e416c80d90cee1ba40019039086e110403b86950ce619ec34993bd0b9e50241a79391009a1a4c34b8be915c2069c9cb843d01fe10e20d3c893085103660018437088201dc1e981a7086a03646ea842d21f210a20d3c42704d2370c33b86e92072180c339867b05a65024168859d0b9e0d3c9c890cd1a9a35ec0ef8423069a36bc14f83010492341c3c281a71b96443c6ea8ca319d10d361a68da088471a543498b110412281a168c69318f608b48108d670b4e376a001c437088201dc001842705a2108c21d865f25c1108e220842705a201dc3498679084608b4970845108ae117487c84fd10723752211c44100ee19dc33985cf0845000e21b844100ee1a5433b86730d2619e49de85cf25c2000c228845708ba43e427e8839087e43f46a4443f8d2a1a4c34b912d0412388a001c0770d261a549de92e1086e110400182d10cbd10de22084370cee1ba421f4441819e19dc37483c71126005c21fd03905b501de33b86e900ee40e421f917317e641ba21fc893081510e63498b21087a2174621440b8d261a5c77243c78d2e1a540f6932c80ef004421c83c7112601da1e3c6950d260f1c20540778872033c03b443d8d26277a03bc6950d261a5c5f4843b00060b4405a808120ba19dc339867b0cbe4df42e590bd2722253c590926f119e03e44ef869326fa1a5c040869520ba1b7c3de807688771a54349840a80071a5433b86730d26475c90d82d9084e000c9de4439819e10de5f991730d2a19dc3398693016a000c205d3bd0845036605880a7016619dc37480d9081510d633b86e9199910b633c841309f910a634a86931859109e34a86931119108e349865b1962376a20bcc6b0c8e31ca205cc950c49101e128903910a90e56321808d081a0e54218436b86460b9ca1c879c84c71e1c36f88810401037e11092f7164e09ac193884904c60d0416082c70c9a037c1b544058dbe1e9c3c388810f561a8c2ad900524f20b9c1918d7919fe214c4fd80df0c9e193425e81e6827704ec7a2440391c650bc85d440185ae3cd21ffc4cf01fe28f495d8c488753159c96385670752331216ec6390ace1acc07485ff05b90ff6022932c87d301b40378c9a87b30b7c96e43c1820e0b12133c4d104cd0efe544850715450ede54484c515310ca614a931d177109ae92486d9228500be194802f04d639121d9c5d5258e17720d9ca09182606cc7b4438f8a320c9a1b5c19703850cf632e932a860f40b49c08e0b17b9080693c8cff08920c8c3e487a70e320d1c1a482e520ae02fc0c6820085e3305c6e3917c83672d640d942dd82be464207bc0f701c90b568c98430854f147460c4275984e2c72137c63f2299099e2698bcc84c70c9c42484bd2491003600688748423003497f40e3801a038a100c00d22c5079e00691b083c3003486541c3801a3fda0e0c00d23c9068e006918c833f0034397419b801a1c220ccc00d2251063e7d285911e7d06064968b0882df1424898907902622874184416da3960c920acc7bd1dc5055e6f1857082a7103c66941438bea0e849fa867f0d8904fe31a900c81a718d41058586816f387c5a6409d9a020584471409781fe42ea03ac1ed1861015e05280a7153d00fe1b8917e805f0ca450c826f1e69006e43d8cb4800b437c727801b0146029c05b80d1019e03347dc8f8d012e015c01f811b005e3c6c76585431c9e01d40ad815910b61c2c26e8fb5086e00143f88466800b48cc38f83ff000a424203ac18915ba00d48b58fa8807f006c02b8097019a3c6c06780d121be3a6c01f92511c9e3a6c03a87230ece3ee42a1887f031a3ef44cb870b1f520f844c240979f62006c0688fb901070f6c07e403f9f1a393c017c26904e624448c88f4280370174469803f1f523a6c0418fbd00363ec41b484a707ae079c4818ecb023e3c6a00dc0831f7a017401f801b11a6437c0178fa91d36129c7278097023e3b2c986873f24661cd48d18efb0336054c38584dd1f6a0dac22083fe812f3a6c7278f1b031a14fc571402f80ba007c01783c88107017400f8083131e3ec2041c8d31f5201f61eb80fc805f017401f8e9b11a63ea486f8e4f02b600bc77d817b01ba047c0e884b31d96129c438818f1c221ccc26e873d13263ef48e08b72805f056c059805d007e3a6c4698fa905923d0c0178019003a437c72780971f6202747dc80831f7a034c3908d2b00fa462c78d82691f1a073c16a40d3a21e3aba04ec8d308463ea204bc00d086a02cc7d48e4f08a6116c22c844d1f6a3ef47dc836b017a401c38e87cb0802180c5cf8267061a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee0cc83a70c7e20ec06f41b9982e00da06fc19901be35845d98bba81bf03f4268803703324a54359863f22a6037c35086b510c21e7c8ad8c1704ee2a2206fc6b30bfe037c0cc419f854e06520ccc1ed06650446224800c821b02fc0cc40658006075c36d86fd0c8606840328ff9011a44f494f941d1cf6086c94740f5871600b206fc0fd01be22fc13340df8022037c91c86b305fa001206fcc8f016f42cc87c4075846a00da00bc01700ea06945a64017816e037c03a8111188a005c0cf8169037203d408683be8373076462240b780ea311437c80b7038228b20cfc635154502de06f8c45068602da06fc0750222311400b80df033e06e437c80810212070451688a3036232aa0dcc1b90646056c29c91ed0226144c172913b114644d48398b8d017e1aa43b89402833f037c03a8111188a0c8c35380170ab6067c0dc91ed022603d428982e721a6127c5e141b981023fec69f419f8ab61be40408d3f08f61e4486940df822231142bc801702d2067c06f81b8833f0444318862f002e0d0c49a8c3d18720874046856d044a2c0420381cd04ae44f408382e282d31b2c0fa4111988a005c0b4924b074e005c03a8169022203d669f868f0df2074407a91ed127a33da088cc0f022105a60b48c45033e2f0c2608bf4833f30a403a8343002e47b40818513016f02dc89a416982d2308c6229291022231120b4cc4500ea005c8f6851302230c9c51b410d8226227a04ec323207d025e69a803680eb01d404e8c43169a025c05b81bb188901d603a8c42813b310c0868c43186204440b490db03fa293404e8c2882d330c404b8aa3002e310c07e81b9040a05762f488e28223310c62283ad214621843cf8c310e9e025e0818016803307149394017802e310c0f086f9044e006462283230d4e27045bb809702260b9c0888169178d044e191879d0f3e3fcc3e28b2919fd044617382e501f208c40884097988a089c19183470abe1f0a00cc019012e02dc5a68c45154623f401b4019802e078400c86f9188500660d08097169a005c621815d188a067c089862f18622c0461c863104120c743538c3d26aa2d3c2b68018833f311408980df8db230c410480de82bb3a7462289c11602044c61c86a7063a448c110834102ba2f1a022c38901f9005e04b8b4d002e067c6228e1f0375005e0cf8097002e351402282691786270426280ff06a642245804045808a30c441e81e10c7e0e9c8978bcb1075089e04b8b4c83eb101413141e1988a025c5a681d9806e07063c883268343000c6884097834a025c621819f808a30c204bc1a51886270404b89bb074e0e849318bc2812f100c04b8bc2830f17e43334101820236c206cc575004e097416f83d908d64aa203bc077008a2d7a03bc04518e6005c02280d9030e0684191819f124202fc30186a1059a251411a82c100ed06865c3819f8f860c8ca1c93f2830f036419180170d421ad419d902510be21a43d487c9068e0a6c22483230c0624840c680bf0ca205063e087db0382078402982f281b3167435086b3277a0b3435a885f0f522c5203bcbf7178e2e342248651031a1f6c0cf405b817e006e0c681988033180c11f86270c8a3bbc3b98bf68007006409486e5024e000c2ab840a8007068402d80030d2a1b9434986e907ea0fb497093bd1b8633a459e81408033016c00186950d26006c1fa83ed25c2006200dc6e50dd201dc02d86950d261a5c06c8d93030e186400d81231b420db490184a71b59068602d86e503420fd4090811f0aae07d20d0c00300b61a5433b86730d26048408f8da101b24ef4872818680ef016c00186950dca1a4c34b83f307d64b849de8da1248e3b9202dc05b21661a543498ca50eda03f43748db707ae370c86f8a6280b703f434a869300b601dc652876d1b6e0f846e8405b800603f434a8693194a4b841588dc307b6374200cd3bd1b41000e00c800302521b942a9840a80070064093812900b6000c37489050cde437c00c812703b203f40d086930d2e060c113829f0556343464981671e3e21ea155c1a10d2a1a4c3fc429f800632bc6598273001d089e07e86930d2e2a2c2618a9a83b304a400c41a1803204a40d0822701f20a7c02dc05b0032048400186e50d2629044d881d8853f089c07e84cb10f5089e00c86950dca1a4c374822701fa049c268829f0c02050214fc6950d2e178c5eb42278032049c0d080030dca1a4c090805b044e01cc58383631481089e00c81270342144c34b86450dca1ba40a088fb07ea155c59941a1878e1b942a940198032068406cc1f51b42000c6bf86930d2e388c06c8235072634ea0fac3f31b260fbc6ca83f51b36000c6bf86e50d261a5c374801b1a3222a42a18bcd094e0db408d8cd71c46192c25d82c11681068600c81a11b4207d411389511b29089e6cd80fd044e0f546c942278d2a1a5c3748043075e0dd43bf41f581a232820d0c0fd03420f7c6ca41a181fa01dc1f28d9280ef1a5434b885680331a5434b80191b3601dc07e81a107c60f746c988571b29068603b86950d264f1203bc0190dca01dc6d0801b0aad01de0018d7f003201cc37286930aae153c06681a10572000411a813480331a5433b86730d2607d41fa83ed1b4201dc0fa83f51b420fc46c980031afe43f469d8237003107d634a86931299069e1f080fc830f1b942ab406d85d2) (ReplayFast.packedGroup 6 0x4498a427180224172133c011183909460088b56849300445b6423d8022277a114c01118fd08060088c5e83db00445b841c7802232120ddc011184106660088c6282bf0044590415d8022278a0a9c0111371052e0088be881ef004407b905c822300440e3894918e103ee008836e81d3004456440df951e005a06ac41718cd021e246801680ef02fc14d811080af0a1c175401180220354043807700ae07b435993bd18e60d3458740d58022015c0f68c6701aa00dc84c869c81ab00440438057006e07b455d8a611565004600880570ace0ecc53d88610f3e4adc074408780ee004406f808721b6035419a831d149a18e46a283a108e61e5c8ff919305c5035600880df010e1acc03b8d450ace18e413381530742017c20d86ff114e299c162408780ae021c06a82d721a2486c81080770022099c4c0835506ba0f0206ac05700ee09ec35985f9010e037c008803701f6085c31d826707224f341a8835b00b20f0c16280d504521e4c6468bc481f71acc00480878022095c03b8057006e1acc9de8a7b10ce1df407d8087127607f415f823c81f71acc02b93bd03da29ec42f8ff310d217e4008863d02da00dc17e89170401037e0cc807700ae004435986390ace0cd407d82dd0bfe2ab496a815f0576498203bc01100ee0ea402b86b30bfe004403b903103fa00dc0ae80fc80ef037c03b80110da60aac0dd83fc8123437c376809081bf015c01b81ed0d66052c12480df0bbe0ac44e68bd300ee224c1ff40df806e094410282490296085c02b81ed0d6617e400489d101be2f5c6a7889314fa467a128c3b70493052c02480df842e037a0a5c33b006e4bac008856700ae00dc35980e9157e261c0a581fd0d3a0aa4920414b809217fc9224145957e0b0c5b24057869e07b4a0c834f03da0ccc02b86b31126002206ac63b0f9e0f141624057869e07b419980110d66015c02480d50542092206ac0110ada015c96986590a4e0d3c36980c928764734347868305be4cec13880d500ed015e02b80110da60aac1a7834281eb0cac5874057828a0d3c0f6801106661b4c359807703821bfc0468251044a227431e83a31a820bcc02b8cab227a0b6c07380f4828b004444e834f03da0ccc2b6846b12da05140a542518ada0fa405280af04a2264207dd0b501f50d3e92c80fd002218e401b85e9276621843cf92b721c6037a13ac0a70dae09d21a6d0a310c201868ba879f00c10d0e0f69418867726ec1d09238837701240dd43218bfe22fa18ec94110dd0c0607c8d89002d0a1e07c828680af028c02b42fba4d248620a2c39504aa051401642f388e60d6216cd0f324990b4e15f838a85a313f400b42cda38e005a100cb5b040231a2032c10300c9030e26180c28583447c00b42ab8c86061a154c0ff15110a9e4c182c31339018617282e703fa0182001c00307190a7e001862c84e3000c138428780064aca140c00324f509fe0018f7884cf000c5c24227800637a20fbc0031be107d600189f283c3000c2d741d980064cc20e0c0031ff106f60018b808323000c266418780063aca0b7c0031d79058e00190e682c3000c0fb413180060a1a085c00320850416001854c8203000c81440f180061baa03dc0030d21012603d80490f621a046d886f921d6243203dc39f249601ea060c3390366483c56b8a110a2a3daa03dc049034a1ec4247868f08f636c46d58d5f073e01ec8ea8cc724d203040b183210381030607c87910a5a005c19c86cf1f3a483c56c89ff230a284203dc1271b61012603d935703b236ac00b839f1b6212b407c847b009218bc31f86430c76004498986cf215a1b7c3ba91310f4e030407882eb041615ec8618a9a81e327c407886ad153503c63ba8819215a27c413f8ac4818331b44e98b111a662ae2024cdb101f201ec9ab81d91b56040402486a10182058489540c1961207b400b80f117f6271c0988c51267e2072024c07b073e4d5c6d8810b009229741fc84ad08f603e46d580170a0a041415480c0820b04040b08402820304046d5935700f64c4c1cf8db10216012452e83f9095a11ec07c80170ff2041491684ea820b01ec6d5883882030e7c9ab8db10216012452e83f903b212b4345847b01f201ec6d58017132a35cc60e81fd13be0bac3ce907902de3fac5844049873e49a40248b1f095a11ec03d935703b236ac0808011002e1b3c17d9313050241749688384820301ec6d5839f163e36c4256868b08f603e49ab82551d62326c32283f90552005c08082fb262613ac40588870de23212080c01703da03c4060c4eb1ade203203dd357073e36c4239810500f62c7c080407b873e12b423d8db101f207642399357203e14e46d5801709320f4c87c81010672061c17e859d13323bdc7cd8f9700ee136c3ff88030fae1cf43b285b31f3201ec0918ec303223c4c5908993018221740de41d9a6ae36ac1cf81d91b62040425691f723c212448df41d983c218ec00881d883c336ac00b86cf073e49a40f09313107207d46d8810b009212b48f0847b14ba0fe4275880b17921e320facdab073e49a41cf816325050786008839f24d2036402441d99b560e7c0ec863b24d2058a0eccdab2626005c367839f1b6212b4960899501f21a3c1908bc920fd075e7828edd09ce3c02082d2c1020a406c8df893083834b041cf8da7249622ca0c0cad70301)) (q (ReplayFast.packedGroup 6 0x2d41ae835e8033022c00c805f02c601fc12b863d0722004404991b7008e036461f9351005a35b4a1d814f05e6156c11e81d50295024e045801902c6449c064408b81162f940b18b4b2351022e0b1930924ee187404591a904da2e6a045c25706220b7c170930901160dca03fc2570c7a0e440b5868d05c218ac08a831502fa024c051807f275e0d3c9a8417d85be1a3c1bc87e0822b095c0b5868d1fa646bc31e862b17ca21cc08a809322e646a2049c63d012505ae12b863d15ee34a44a780a5172a0aec8d486290127103c049416380be09c400c804d002209240b481c680bf017c0b1814a80bf04bc02f822882c7071c24c801905d609241b58266826b051c00b411d86b610aa088c6a7178d041601382df20aa07ac4a793ae815b239c5548137023a2cba055c6cb038d017e301886c80af0bac33240258dae02b40c38025025a02ac0a5805f00ae071c09a8201182e48ac72040ad8492015c0e383231a6a04d2055d35900cb019400c80ab0022015c10583e700be24040cc8635004a04b41bf814b0092085c3b686011e9902ae03780aa815302a42a940ab8dae061c03240a9927a0dd2037c6e7003218ec088405f828e01ba012c01902d60f6403780a9039e255c11282f30d5602ac00c816b044a009435883c308e200b4140837700bd02ae11282f30d9e0064012868f0d1a4d4402f8265070e0e6c1cc82b100220b8c2ad82a1104902a60378901003200940b581c502c605f48338019004a05ac0e28163016a229c08d81ae804b1b5c0128187072205aa037c6d7032201bc05080a9015602b40128105030e14ca0c8c6d701e206740e5819107b205740e9868f05ba0c4c18b802d056612220e9c15d07b2005c2a58957078600b20c8c01903a61a2c346867f0321074e0ce81cb0dae03c40e9810506be152c347817f06260c5c062852083a706740e586d701e200640e9801714ea152c4ab81e5062e0d349a841e5a0d60d3480b935283a706740e580190d1e0c5c417931104b207946a0801102fe10842cc41cb8dae061c0588343002e1a3c5ba419d8dae03c400c816b038a06741ac810506be117486b41c593da0c5c18a868d1a39067600c816b02ba0f640ce895722fe4d44016831701be4b0c290419d8dfe058e0e281d282bb0c741a7835e81970e6c1d5917e80cb0064004405781d2006600c806500ad006606581470c86023411386ff1856256400c40cb82ba089c06586fe82bb080411386ff020600440e3812d02ba08a42ae91dd0a2e1b2c0a586a708fe41c49bc40cb839e44f200cc08d0032051c89e80cb154e0af405a835d0209057612b863d0dae0234113893b0dfe07dc0ae4105828e0d8a02bc057038d03ce0af817515ca092202bc103011a190c01b86d7073e03cc3e2879f00ad03ce01b810303421bfc1cf86d7011a190c12480f3020a4bdc15f8cfb26150416129838b212e4db2079c08d0206190ca138cab036204141a582d30de902f605b862f03ea08f40af93d104cd02ee05e80bb1d2102de05b80f3034a0baa079c0f920ea11cc86f9204816f03e405b84b2813f0b441af80f3274901ce039819d073a0e942ea81cb0d5e1754955809f079225cc149409f8baa0f243859335255602cc90d809f02c50676255819c83971abc88d924f0aca226c0e586e30dce4cf403d43a380921db21cfc20900210a1e04384ae83770e5401b4199850e066428a81ba84bf0d6c12f835f05a2009c9d240fd87be03f21cac5e101f90e4e2f380fc871b0f9407e4389876a03f21c2c4c701f90dd626e853686df137424b436d89ba429a00bc4ff002d0d8e280801686bf140c00b435d8812005a1adc411002d0d662098016829b053400b435589f6005a1a8c4f5002d0d3e20a8016869b103400b43438a52005a19dc52b002d053e0a78016828f051c00b431d8926005a16ec495002d0a6636a8016848f06c41af40b98172091a136c63d080d045644e811484cb15cc13241b587d21e4a0aecfcf12ed04be6a28352809b01341a6833b069e005c6c78da725b2108420c90f9203e0ce415581270246392c11e404d82ba18ec097891d069a4fdc12e804d06a105761a6823d0a12005c246815d27ca00420aec34d047a142400b848d02ba20b43d382e726ba0d320aec23d0a12005c2bc834d045201243b6834d250a39fa097c15d025e0d3402480fd05e61b740af823d04ce071c13683b5002e2c0c0da82dd0cb60d520aec12f069a0a6417986dd074e03a40af823d04ce071c1368017158e36241a1822901f2158430b412f869a0c841a6804901fa0bcc00885d9025e08a40ae8b0305ba196c1aa83b504cd057600b850902ba0c744428152825f0d441a68e69025e45ec6a54299869a0124321829915a603f4179823d04ce14241da801709ee0b7432d832106ab17dc1588fe485330a641a8c017069f142411e429982be071c1a78229069a0cec32186d505320bcc36e835107f205d430a4351a5b20d321a7c1b5069b052c287823c868719149b582dc86430124190433b847a14341004335896e12e475d43339f223bd42738f9286572aa4473889912e10bee1fb8c8301f9075635581d481270364037808b084200b417d80e7012500460088c7082eb00440ba431d8022270a179c01118f50bae008920285c700445e442dd802232c2155c011142d0a8600884a2850f) (q (ReplayFast.packedGroup 6 0x3cfc104800901d200dc032803b0bea17cc01a8f3f00b23eec06a820516be2adc75880b11f1246dc118801100020c7c6cf8f9a81630024032803b0bea00d479f8205156e18f42f98c671a4e026a02cc00901d200dc032803b0be600d479f93891f1208c49b7800080773ee401b80e9006a3cfc11b82331f12455c00040358012019466380351b960024032803b1f7217d48e580011d8e0e5c10b80350082086c0f581ef01623edc4f78ab51f5a12ec02c865b0c7a11d2058c0011d8e12e402c865b0c7a098415d8a8680b3304c7dd8fd30442488201dc0e9006a372c8e5800100ea3e248b98b95150d00d60048065198e00d47dc803b2396000402c80751f11016600480e900ca331c01a803b2396000436286831f720b5c9c4827d22e63eec18b91810b4228447cd403b8012019401a8fb9198e3cfc01b8237046603ec7c44035801203a403285f5006a3cfc01d82d711ce3e249c18b608077002401a8065198e00ec7bd822f000200dc0748f3f046236f47c4403b81d209a401a8f3f00ca3be40f1803700b2000402982311f120fcc1f78b9b01623e947d682ad00760da47cd819b0f0a20da02cc009006a01946638325001200d479f80650bea331c31e865b1f7600e610480d4806b03a400480650bea43cc8e6839700b200b40f4800100a607ac7bd81df042e0e041348ef907e60fbc7d28fad06d202c401a819b0f0a20dc19c8f9a806b3be4058829d006a00e47268e970506046c0918f891d8e3c5c05f84bb05da32fc0f38f9b1f6e111c4f28fba8163038406e8ec702363a5a02cc05900cb002407480b10d5e059436186e721be0244147800901d202c40b286af0d861b9c0488f3f09d20b5c55480651f1102460488216816303a40aa84e1079e0f340588de30052045c543416388b619820aacfad21be03f403e8fa51c9a234c0748fb91f4a33647c480a51a0617ec7dd818f0b2209cc1dc8001045e05545d0819514e22b0a0afcc61070a307a0aec39518f9056601590a082a703a45f2805c829f0e4c639414b81d20654200413981d2085c09b819505ae34da096c3f9263a0d6a08acbb9022a2fac0748b391bca2f3208acbeb177200dc074800916720c9c28983230df2154c0d8892128721f0a07dd1cf000103de022824081e7001c3bd40e9834a0022072c6a7064602741198bc680e700240399188815f08b411580af05dd030e76684b91f7d02f600091370972483205bc519182502d628a84c11b8a3efa055c4bb1825027e16b8a0918320cca04ace2519de259a042cad90bb627fa036c2d71e72067c7a6406b8ef6315c1938a3e80cf1b3c5a38b51141a0d845a94065870a3062030c67f009b1a0c08040258012069478e8385241d006612381d6802300dc1048b0e801300440128009074e18fc024883b1ac10046012832100130044032800900320134030888100da056c155806715ca07b43a58250809b0094008870d00110066008806502bd0046004801107460092008c06b015602540368019004a01240268011038e17dc11e80b5010a08a41388ca924de0e1c1804085810e1b4c2b6808506b61a6404f807a816b489c13340ab80d601b40ba409580da006404a815e80d701b40354095812a02ac18f81c6815701b400c806d06720bf47cf409580da0922004c00900db02ac012806d03ea02f404390f9084a12b2036c025017a02ac04a806d0ada02dc01280bd010e02d412f40959eee0cec04a40b7804a02f40438299015602dca1580e50452004401280370412358c3d040bd816a030c13380ab038e147405e40c3809a1b3c05580b720fd02d6012824b0157099c0558385040102ae0248024812701bc3cd406d804a01242ff806d117e0092036c1c70126013436582f3277a17e403680110ab600941338037073e4a94317804915a60e240488f4881270bcc9de806d23ba0092036c0110ab601b4171858680df02bc8494063a7f202a2012c14b012600940a580c304cd015e365847d0d4a1c4a012c063004a013402b82eb24de01ae00c815e80c7015c012814b047a018c11486cd01d201ac8cf40638012009411e814b00ae018c055919e80c70094175814b009a015c0314025816a01bc01240b5855603cc124809701d1021631d835b0ada083c242862a80ff08845fb405780ae052c0ed826680cf2d1c10e815280af015c008814b05c6099c0e386a508fa18c411486d30db218bc03f835b0126061c2398019085e09240af808500ce33b431482f3047e056433840678db218bc322927900ce220409691bd06c6156419d899f0c55024e08a826680ff1b4c08a81c7030e006415580f302be489c11e40579dca01fc114863304ce03a407d80f7047a00640af81c702ea1a9404986f30c12015a049c777049101fe36e862f0ace01fc0a5826708fa024c09c8599038e14740a7864523a6220438a84eb07f210c421580b51389053e0a582671dca024c0e3851d0ace1b74317862507f20ca44058887029e1bf467f8248829f01fc0a582671dca076c2c58bca8273052c13383a103b5024e317809303b504562608200816b00941dd40938ace0d6c31583a105aa331203fc1031a8a18bc0a5812f047a01fc0af408b86b6322203fc5671d324abc09c879d06b644c4315823f04aa0c24096815d06be0b74016405fa7b207a45e8404785220464042814f05ba) (ReplayFast.packedGroup 6 0x34406680a7014602940158121041e018403983cb0cc208b417d833f13ea18fc00985570a6a00ba009c027003a07ac501820f04ea029c01581cf085e042c0098351005d01ce00a80d1014e00ac1e481c703ae1b9c17d8255067d0186026801d004e049c06880c504ea0334051802b00464d4403081c70ade075c03d86e703060c940fa4061803a083c015802321424d4400a80d1014e02941e5832905f60aac4fa404d802a034406680a701460294015802703ca07740b583c90a6a1b9c34182fb022e0cfc0fc82710031005606780d1019a029c05180a50056009c011801d044a00541438535009a0b340a8812726a201840f1820f045a0ca485082ab00db4f3401b406180560074011802701460054143804d014e034406682250a6a0b340a89351024e021c25683a7004e008c00e85fb0ade0402026c01502120a1a017c1b30496089c19a8f6a803343040128312802b0314068826f014e034406682250146332c367802b0792031400e8333002a18bc3738643083e00bc25781830d0236a40b18217024201349a9831b00320c243314019842e25c400c89c8809b029c0518ccb218202a404f402f8666005437384ab005e049c0308162805f0054373812703b900560178127005e029c01580d1018a10bc00980cd044a028c66583c9019e12bc3408183009a0e2c06c806d03e2005488c8121018101b602680c5019a028c00e802b095e060c05380d1085e004c06c90c1019e0e2c11280ed0d02008c013847119960f240528a03056a26f487e80ad00da198c03982590129013606280d1005e09d40ea80f0805f00740118027014e00ac06880c5085e004c23880cd044a0f2406780a5009a00bc2578183071603640da8a03056a16e40489112836b00ac05383c903e200546fc404d803a008c0138471014e028c66580a503c6198415a81b503e2045c060402f866612ac00e8023004e029c01580d1018a10bc009847104ea0294017935104ba0cac0f082b4805f0ccc25580d1003a008c01380a700560314217801308e20334017804d02c500be86080a3004e0db40688225018a09d406781cb071605fc0b0810b015a00bc1248f3a8667034406284ad09661a040938a6902c50cae0138023003a11c412e8626865300ac00e8aec84e711dc11240a9844e02a41c28272864b008c013801d0ade071c05380a3014a00ac07683c9266e17249c88afc864305e418ecba504790c5e0538e72862706941398a09180103a65d28c0080e70e4c0398eb7029e0c9c0ce409f81d2027a042c0e9010901b6074806c80cf03a403340ad81d202b2184c0e9065509d60748274854f03a415342d981d20b620a2c0e90289030607480c0830303a40c0430781d227a2180c0e9067904f60748306801304f400442fd81d225e20a1c14300110bce0748c1885d703a487d42e39d3a0022170c0e907790656074819485bb4ce4004425b84b60022122c245001105e60bc800885b703a45ca42d7a4fe0022149c29300110b560748dba85a713a400442c581d238e215ec0e91b0505260748148857703a45f942b381d22ffa158c0e913fd0ab60749172855703a47b1416582ca0022150c0e91549032607480c8853b03a4a1d429981d2418214bc0e90b090a3e074924c850303a4585427d81d2378a139c0e915ad09c60748d9c84db03a49c042679abe0022132d1090011098e97c800884c3165c004425f81d241f212cc0e913150956292800884a303a456c424b81d22842124c0e914b5091e0748b9a848303a4473423d81d223a2119c0e9271108a69c98008844f03a49074225a72a0022107c0e917c90806486800883ef24dc00441f581d22dd20f7ce79001107b68f6800883d3365c00441e78e9200220f2c6c70011078e398800883bb40cc00441d78d7e00220eac6bd0011074e37c8008839f1ae400441cb8d6e00220e3c6af001107160748b38835f03a447a41a981d226720d2c0e90671067e07481dc833b03a45af419b81d20b6a0ccc0e9066d06460748b68831f03a45b241878bde00220bec5f3001105de07482d682eb17d4004416b8d8a00220b1c6c30011055e0748a6c82ab03a45aa40fd81d22dba05dc0e915bd012e0748e46803f002400880fd1d521af400f80bb1d4637fc86f8cd502423a0400780a3014e39ac25d804b050e12bc2ab81830922332c9d78ea71cee14fc0bb404b802203f475480bb1d46007c0908e6b1bfe3a040c490df001e3364748805502463a2c14b81331d0a08c4528804b1be904ce2c8804e8247002466a80a5008606a411685ef117902ee07e8ea9003e3354053916a803f002400880fd1d523a8403e8ea30b7a3a2c0918e91052e437c00780bb00a61aec00f812900ba048474080a51cd606240aa837d06f63a940998eab0b6e058a099ccbd1a1e110c38e8133231609a40ec8e8482ab3a8402e80a700fa0f24751401f82463a4407e8ea91d42437c007807d1d4616f4745801f00823a1465d8a50824703a475080fd1d5201f47518cf5003e2fcc1e440fd824603f47514123871a48d4750411da73a002207dc1151355038636590ad0f520c8c6f0826281bb04544d440b1858a0dc2045c0e902ad01960748b46807f0b1401f405980121be42ab90d90a9d00ee31d808a806b18ec08e40118012019401d85f5006a3cfc01b8011041231ca008c037006a)))) (q (q (ReplayFast.packedGroup 6 0x941f983f500fa008c0128ded0c8601e403683f500220fcc1f7817500060a3c02f800100d200f403d83fb012600d412791b70136011c051806700d602f460040a38a7a02d489b8c12808f1b5c3218017085603c40a6834d008d026e480808b085644741a69352806b00440d280a3120200d404d40a3834a004c798802f02760c4c29e8faf1d923e2c25d87de812701a4019865b190e032413683130a8614f478c407b807a01e40368023004a0fd41f981750006046c03d81cb0cfa070203dc643051e01a40b186e117a210ac0b08ee7012601ec31183828127004c077902f005a045c1b9834d03563cc474a84a7179a02d45dc407980da008c01283f500220fcc1f78003051e017c00986810d0e1a2c34781630dce2f4414880c5007a10ac6f6827f1dce01e40d280a701264e9c0514093834a04ac04980ad862614f44e740a7837a043a03ccbd10dce1a3c127811904a604f418080eb025501b60248022804b000c02f806c8007008c034805f000607740b581e50dce1a04341867f015a086485984ad273607ac1c5893b083a11b464d80a700f2196c0d2802505a203cc7ce40ad800607740b5867f0d061a0437381e50082008c02f800100d2026402483a1043607ac1c5893b0842326c32d80a7034a00947cf8f8313ce3e82053c1eb0622041404582d0813301a417d938f0391000e020802300d2004c0ba83f507e60b641cb91cd043607ac04c86e70dc2072c0018049085637b47be836f06aa0d441ad83810cb60694051c0a31e61026601183f507e60262052c24b04420ac2051ce95094e03ea04cc1630cfa04c403ec6430865008e034807d000a074c0f285fb0c82008c122407d81461bb446f816303ba19fc3a985fa80d3071c0f1817d02c6028c03e405f80be4e4404c8069038e05940b1836517a101a602f8099272201a41158deb23960d5c9b780af003a3ac45e8815903ba026e04d802b1e7a3e641048251013f05d486f409b8056004c056809b1e76082404f90de8137092c1138307096a05d413580f48057488c0154099855a0aec799405fa7220a240e3816502c61b9c04c805e80570ac47d04013813600ac0098037239e00041108c7c813700ac04d815f03a607940b1867f014a004406b81770bf63a6402e40a5813600ac0d38083019e237c02e8a131f45026e0e3816303a6057a015c02b00fb071c0f1817d02c601ce0e98004809f020c03e801121663e12015cc7d005607940028143005607743738037009e05b404d402b866201cc15b80b3014a3e0c11581f3005608bc18883d1015e3afc11340a580e60adc059822b005607cc15c822f006e0654758831107a202bc0528175014e3ecc056cfa11d9a12ec11340a781aa420c8a140a5803a029402e4073845a0cc2027c217026e052a00ac22d00de02bc764401382fa078a002d0df0026013c0028083002a377c008404f8e16194a00ad0df010601f40088fa71f0a034425b847905e6112c673400580262bfc7d181a7071a004400288f1003a4fdc0564013a166234c00880a1014e0334961800f010645ac00993f70a8601cc00a804f17623cf2056c07301d22ee2054c4b705e5028e15d80cf0dda437c16a409f82ea035204ac51300c3074c2a9404d86460552019c06f1b4900c67d986ef1f3100be7d080c3044d00960ee8179044e130411e4019834a00ba00ac04321be234c46f80cd003205942c880a70a62007c00880150b1e09da00cc165014a007c00c81dd02d61b9c33f81530b2a07f410a828d047e00c455e8025030100c60ee86e7051a05ac33f85950d06006405280a1054a372ca0380e70325008e06681d303ca058c6ff82c91a8d007e0e9854e8033003c6e64015802a020c7c3401580e60bca009c0831e29003e0098015019e034406681df0056003c011831700323c9c788807d1e460cfc2c881230af23c0c0198f0a8033008c0688015003202a4007801f02ce0c5c018801301460334177822500e60134030818901b6350c05c873f174a266a026c01103aa00ac4a4833e804700ac05383c901a2003c06280cd1c52006417f80150152007c01380a3005600740119351044a01cc1778e071a861cfc87f860b1c32004c72e807d1cb20cfc2c881231aa207ec0268d151ca9003e05180cd018a034400c801501520bbc1128317013e003c04a80830a8601cc7018cc9179902a601380cd01a20074112810f041e024204fc0cd01a200640158225002a02542a180730106069c009809f067e4b9c0ea8948813f3b4c74f8189017102560098015018a033c0668094806708c4019409583be00ac0d380831e423c3c713833f0b2215e477f8123006608c478440918056008c00e80b0809b0314068804d1c6a0bb4703404d81a2007c026807383b60e145e6404d819e034402640619dae01f476a404d831605cc5718ec1174a0d140e24019814602940cc8013002a0344053802b0032061c19f83c9009a08f40ed8226809b01cc7e3807d1f89006600c8121002a013406880cd014e00ac1e5855700c101ce0d380831f85018605280a70146066429a8313063a3c7200cc01d002a034406680a7014600ac01383c9022e04ac087811d0a6a0062026c013002a0314068802b03aa01340b2833f14d10136068801303aa005406780c5014602940cc822d14d204cc01b8321265d004e0268015018a) (q (ReplayFast.packedGroup 6 0x1f1c17283470afe002c00d40138002004c10f800d0ab6191c351864500ca0e242d688350e32004417a40138002156c35186cb00260bd43d591bd009200c60e2802f88fa0192009c00d0c8e1914008c31b0322055c93b82fc801b0004365889f0c6a082c3d1879d20da1fec3d48b2b0546370423d83870b42415c3ba849d095a0712000c00d033a003400082690c8e19140c88d6b07f206e43ce90790f5200dc0098de1038a1bbc14a835a801b0c8c04b80018c8e1934327859d0c8a00dc110803106460c9c58a81110f561eb40c6879f22ea1f1c172834703fa07fc163823700020b14006894500662c3a006c645005e0352000c2c7057e0c9c1918111031a06c41a080f90a260004009801111960aa45328987001a145c16040018c82000417f884b04f6254c1458291034643fc3058035061a027c7764035813e3d9a000c1a50002254c58d803398ba3b8a000d2d50ace40c4185823f02ea2194181800114122be2018c19d0322055c96a812f047e0bf405d830321e23782017d1b724ee34bc12b82db0d1a253a015c34900560d1a016c8a3005644d2012c0650646193432786a3004a00b42ed85a105ea22bc014402d80ca1a8c327864d0646009419780268057062408640298e321eb444487c7210a0d2402d8346804f156c19186a302220bd45c6818d0f561ebc3d6879f100a1f1c89d85ad068e015408640258ab6227c069879d0b424ae2000c1210001008e093800080430754000401f82520002003c1c5000e2a2200dc55b003e080c10680bf0042082c19186a70d96006c029805505f20b3c3d587af237a201416585ad0e2215fc0b4853b093e137c288401b817e006c00f4021831a1a9c36584490a3649e444088830f3e46f43d682e71af2038c3b286a8803f156c19186a716d633fc5c6907321a6228c101820b041a22041118189017e1e7c17380e327bd005e10489d0802b02745b58849164e4bdc0c6805100ed004e01b80151a7e492c04386cf049a004c0ab81550a0a1d041d382808027005412680370026005c557820525ee318200bc015006e004c69f8087002e2a6428a91351595005e00a8037002634fc04385050a721b3c925820513fa4bdc46d890706362c8c4b18c730122032a00ac037002a005c00f8007040a0bc497b81b713c1007e03281af035203f460b850d0d9614643ce906d0eea41e431782a105024fdc09683a7003a297200bc015006e005c0aa8c1703a61e8c3fd801f03ce099c0c791d10339007e00b815503a606bc9fb808f1b99005e00a8007006e081497b8049002e17340a74017806e001c0c24015806e261c0008a9902ae2b2c1938de50a2614745578061024a0a1a009c0070026093455740139a7e021c15980070a2a0c9c56540118002001c0088aaf063e0c9c28981ed130e0acc04a9227036204942bb82870551004619385190565001e1618036800b05d49634003833a27446058de518e50006002800103ca0fd40034001800a001c1fa8069000e05ac341801100260ec425b80150002000c227808b0b8600cca0a81ab0041000e00b8069000602240118f8a802b004400984b7097601a400a401382d61a0c0ee86e700d2000c009801f00460094116822b1bd60d5c9b78c2500de2a440188fc9010a3ec2012c01f0002009403a8fb0804b01a410c8006803f005c034801f000d004600b8069000e000c60982f31f1a004400fc2191f0d004600b80690b46167c000936f1f1d001600b80110009005e001817680230044001817700d2005c027801f0712008e0a28036803f000c17940178006001c0bb8069279e005c1798f86802f001c03493cf1f5e074c0b18681002612e428e8ec51b96005a008c0070a92096a003c003000e071c0f1817d02c605dc0394007800e000c0088177000900661648e0d216a3424020800f0059004600880070106069c00c8fa313aa007a00cc1e503a637fc2ab40078006004c0bb800703ca05d410b80370032008c9c18f35028a450c02c82808033074c289854e800f00440a18019000e00dc001821702ee004c01193831e823cd40378033028a08b496f4023858a44d40ce4019800605dc1ab801907a242d401b83ef2799006622d845904fa00640ba81dd02d61b9c33f8e2b0b2500660018013042e04ec1208aa9064614f47ce40078006085c0bb853d15523cf40548f348007008c034805f00060ab415d8233019e0b6c91880070032009401083110d060b7c0b1816b05aa05d48e440258006008c15d806919b60fbc10c8098804300040528ec3259a02ac7cc4019800e000c06782bb055a0b6c034823300be000408d8dcb023e045c0bd8b250052008412c83d1259a275a003c003019e008c15d82ad24620b6c123806904660bac02f8013007a0a1401281ef0032046c786811f1b96045c74a8315004e00a41e8800707ea0fcc7989219094e2f3411e8f1c800f004c0038c13049648ec00b401980060ab415d8247050a0094067923105b601a4119805f00563364715816b23b60062015c0230006033c01e82ad0576091c142802503de0b6c141805f04c200ac0b583ef07ea01246f68011033e04ac0878021015900ae001828300d208cc15682db00260aec1238285004a04ec06792310d0619fc1888fd3005e00e4015402580de074c3f682d28007000c0e981630cfa190c16b40038046) (ReplayFast.packedGroup 6 0x400a800f022a03fc3558221255e0d04167879d12c600cc1a98c81215e15844b792da802b00540058c728023076c0324001800200dc00185d50b3a011a000c0370002002c11092ad033a004c008800104424ab400185d5002e16ac2b08033032218e40b740178002088495681568023000411092ad1bc21eac3cf8c1702ad002e0078011038a002c00ac009006d002e0078011038a15e401b8015042e05dc103800a802b004c0078037053e176c4f58be6802700840014011806e156c2ed8209003609ac11082090bb6128411d400b801e03ec9858a888013000411092ac800f05f4001400582ea000e0078003001200dc0028007001a0712003c0070006002401b80050d9600340aa82dd00ca071c23e9249031d001e0028003001200dc006802a8007000c005800703a2080400c4007801e000c0fe80050022071400392f68023000c0fe801305ca1e747f980370056000c0fe800525ee4c6c159400b8022004c00181fd00160b92009c037000607f4002804d02aa0cb446d40118006085c5e580188013003c008801301f6000c17b81fd002a06a417280ff0f3a3fcc3d48017001249645d28154802f003c0d780030426470c01b8005031e08ac00082211d9e418c05d831b26a6031c8f98e8e802b007c007801101f6000c134803703fa0054002400b8f3e1f1400540158d961a9c1938b2705ca4bdc424809d0a260634224829b0f3a41b405f8051002e068c3ba86370c0a1c4c02b84810385004e01b800303fa00140ce8327013a144c0d880610579004600181fd000a056c081808d033a08745b58015013a2c3c28b81b1005d000e0078011000600dc1c9801303ee00740e2802b02a900760088037001a0012009c0370bb60014006818e8023004491b8011038e0b7401b8005033a3adc1934011806e0044002801318ce000403f4013801e00dc00880050d9640c400e81c5031e06443538de10ac2004c3d5401d800a40c401b80110006039419381b10a2634d400b80e10c5e165433f82dd003a19a411b8b26803b0014000830f157e06dc08189d6802f003c03080808023000c0088017001e00143658037033a40c400e818f00120a4c0408038803b28c40dd4017801e004400180050d9615e401b803322760e4c2ed906d031e07dc040877504be0324140401186460012001c037004e00cc00181d303420044001800f05ba071c00f8023040209cc02e801d04561d440148115002d00a60bb82dd038e007c011820104e6017400e822b002e03fc7468e8704623a4a00bc01700520a9c7954027801e004400182dd0d3219fc0e381d3000a00dc01381a5041e012c13e81a1003e008c100806100c6437c289852100760b0418c81bf01f61c6c2878986804f0b7433e81d3038205dc7a38f9504120b12008c00303a618fc0f440038006056c013802d007a001401b83270a32004201ec00f006e000c04080050d9606745bf8299052e0a02016c00f006e020400286cb206200b401c82932386063c32d822b044200047b8403985421d040ab402d801e000c0ad8027006e020400280e1064e18bc28985170b2a166c06f868b0ad60b440218ff4804f00dc002804d02aa005469a8209155e31341499031233250d45fb4003801e00140018bcd009a00dc0aa89c901fe34d41a08039155e50d41498c4c8007000c005c037000a00b4005838f136d002e97e80048007003c07d8081000a1b2c3e287c70f861e7c3c3881b1fe618bc001903104524abc4eb89db04f226da001c0372276000a002c0050d9e1b4400590af164604bc013400b807a002c07e403d800a1b6401b82dd038e31cc8a18c7c8017003c00281390da21b64367803717d6318463990af164644ec8a1863d04ae002c3d2879f18fa1d743e2829d0cb2012434781ad033627849618134800b003c5f5800f007a0204002803701fa318463989632276082448387a50f3e4034565875d0f8a420c020804913c2023410e8b2305c2002c01f91a908ae0abc0e64049801e02040db923d01fe0d240b882bf006601c48d4404181fa032414b803313c206dc81f403f872e190c655808d020e33ec01f804b071500f60078beb05ba071c0028037183e31f4639847d24910016002803d05ba19f4131403d98c200d42608c1e800b003c01b8041000a020402482e30dc200f2024c15d15961d041329346800b0b74004867d008200dc002815c808301040048037008f03f463e8239159501060bb81951b1a00f60af8005800a28c4345867f03b100e619182e706821e743cf8ff30f521f1493c8cff1af20d1c1a4800108920a6c0cb80bf042205046bb8650806b003c5f5403385fa0c8c5154031872603da017c14702fd00b600780fb00571304032402992e20522013c35b1805009607d800f8092009401188d30142003c1b34025804612ca008c037181600361048b270646000489d8209064e1e7404e92f708921ea40c6829b017e415c0a0823513d61942005ceb10c7a095c93b804b27b10006005800d0c8e1914008800b000222043d5865500c9006e2c482e4802700bc8de40018002002c35186cb0ab646f43cf82e701f200c40328483050d002e005822100a60034000855b0c9a193c35186cb064600a46bc802d00561f148de84bd0049002e00680010c9a193c36580130646415c013834102221eac3d685db0f3e))) (q (ReplayFast.packedGroup 3 0xba497b400f800600dc2ea800f008a082400880090016003c01b801f0062241c07c800d19562b2a008c6dd0b1a29e4416400f806a006401b801f0012003c0308513064d003e10486cb000617540078a7f027e004400e80168027004c089401d80260a7a007c00f0101006e00981a0802f003c5f14015801e2f7a008c00f1511002e007800b01ba076c605400b800617540048037004a0114121800d13c100260ce80370012000c0078013041207142ea817d008a27ac5c88191053e0a02004c18f00030024000800f000a00440e2400980160674000c001006e005c00489e08003000408180148033003c5eb4017806e) (q (ReplayFast.packedGroup 2 0xe0008009000600dc0c3800f031e005463e83270a2607b44eb8013255d003e0048003030e00040078c550012000c0c38001031e00240018187006e000405b8326801f002400181870017000463e400980121b2c09c801d215d0026007800b001231cc00b8b610021005e00d8305161d004663980370012) (ReplayFast.packedGroup 0 0x18007001600040c78005006e00346334005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36835 : (runProg 6 (evenMask 217) (s36835,get4 s36835 0) p36835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h94 h102 h107 h110 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z869 26),(R (R Z5106 u84 84) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1894 u38 38),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6908,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨(R u57 Z2093 57),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),Z7077,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4504 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,(R (R Z5563 u56 56) u120 120),Z1461,Z1461⟩,⟨(R Z2345 u110 110),Z6272,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3317,Z7405,Z3317,Z3317⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4931,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5671 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z6496 u28 28),Z2576,Z2576⟩,⟨Z3517,Z7686,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z926 27),(R Z5150 u84 84),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u102 Z1957 102),(R (R Z5816 u107 107) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2761,Z6934,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4111 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5288,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6084,Z2145,Z2145⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7147,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4608 u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u27 Z1559 27),(R (R Z5584 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2420,Z6322,Z2420,Z2420⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),Z4992,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1750 102),(R Z5697 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2620,(R Z6562 u28 28),Z2620,Z2620⟩,⟨Z3566,(R Z7740 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1030,(R Z5174 u84 84),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z5834 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z6980,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4188 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1187,(R Z5306 u127 127),Z1187,Z1187⟩,⟨(R u44 Z2243 44),Z6162,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3119,Z7243,Z3119,Z3119⟩⟩,⟨⟨Z629,(R (R Z4664 u56 56) u120 120),Z629,Z629⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5618 u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2463,Z6368,Z2463,Z2463⟩,⟨Z3425,(R Z7528 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5033 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5764,Z1791,Z1791⟩,⟨Z2652,Z6644,Z2652,Z2652⟩,⟨Z3613,(R Z7768 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z5229,Z1072,Z1072⟩,⟨Z2030,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2030,Z2030⟩,⟨(R (R Z2876 u120 120) u127 127),Z7021,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4405,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5519,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2299,Z6212,Z2299,Z2299⟩,⟨(R u126 Z3195 126),Z7295,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z656,(R (R (R Z4727 u56 56) u120 120) u127 127),Z656,Z656⟩,⟨(R Z1655 u94 94),(R Z5642 u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),Z6428,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,(R Z7596 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1829 44),(R Z5782 u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2676,Z6885,Z2676,Z2676⟩,⟨Z3651,Z7830,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z879 26),(R (R Z5114 u84 84) u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u102 Z1899 102),(R Z5803 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2723,Z6916,Z2723,Z2723⟩⟩,⟨⟨(R u102 Z291 102),Z3886,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1123 u94 94),(R (R Z5274 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),Z6032,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2960 121),(R Z7097 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4564,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1472 u25 25) u30 30),(R (R Z5569 u56 56) u120 120),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u62 Z2358 62),Z6288,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3321,Z7416,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4936 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1726,Z1726⟩,⟨(R Z2584 u58 58),Z6516,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3525,(R Z7692 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5155 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1966 102),(R (R Z5820 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2769,Z6941,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z324 71),(R Z4123 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u58 58),Z6106,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3032 57),Z7165,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4624,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u27 Z1565 27),(R Z5589 u107 107),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,Z6332,Z2429,Z2429⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1756 102),(R Z5704 u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2634,Z6580,Z2634,Z2634⟩,⟨Z3572,(R Z7746 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5179 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z6990,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R (R Z5310 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u44 Z2248 44),Z6174,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3124,(R Z7254 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z637,(R (R Z4684 u56 56) u120 120),Z637,Z637⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5624 u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6390,Z2489,Z2489⟩,⟨Z3441,Z7550,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5039 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5768,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2660,Z6656,Z2660,Z2660⟩,⟨Z3619,Z7779,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R Z5856 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2940 57),Z7037,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5545,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2313,Z6226,Z2313,Z2313⟩,⟨(R u126 Z3204 126),Z7309,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z665,(R Z4911 u84 84),Z665,Z665⟩,⟨(R u1 Z1663 1),(R (R Z5647 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6444,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3475,Z7604,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z840 65),(R Z5061 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R (R Z5786 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2686,Z6889,Z2686,Z2686⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5122 u84 84),Z897,Z897⟩,⟨(R u102 Z1905 102),(R Z5807 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2735,Z6921,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),Z4067,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z5278 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),Z6044,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2964 121),Z7123,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,(R (R Z4580 u56 56) u120 120),Z493,Z493⟩,⟨(R Z1495 u94 94),Z5575,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2370 u38 38),Z6300,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3326,Z7439,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4976 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1737 u38 38),(R Z5686 u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2602,(R Z6536 u28 28),Z2602,Z2602⟩,⟨Z3545,Z7699,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R Z5159 u84 84) u107 107),Z971,Z971⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5825 u56 56) u120 120),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4159 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5297 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2187 u110 110),Z6124,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7173,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z609,Z4636,Z609,Z609⟩,⟨Z1577,(R Z5608 u107 107),Z1577,Z1577⟩,⟨(R (R Z2450 u107 107) u127 127),Z6352,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3390,Z7503,Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z5022 u107 107),Z758,Z758⟩,⟨Z1765,(R Z5754 u107 107),Z1765,Z1765⟩,⟨Z2642,Z6596,Z2642,Z2642⟩,⟨Z3579,(R Z7752 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z5842 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2848 u56 56),Z7002,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4248,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1210,Z5511,Z1210,Z1210⟩,⟨(R u44 Z2256 44),Z6184,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7262,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z646,(R Z4708 u127 127),Z646,Z646⟩,⟨Z1639,Z5632,Z1639,Z1639⟩,⟨(R (R Z2502 u108 108) u110 110),Z6400,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5044 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5773 u127 127),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2664,Z6682,Z2664,Z2664⟩,⟨Z3635,Z7795,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1086,Z5248,Z1086,Z1086⟩,⟨Z2061,(R (R Z5860 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z7056,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),Z4453,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1360 27),(R Z5551 u107 107),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2320,Z6236,Z2320,Z2320⟩,⟨(R Z3232 u64 64),(R Z7333 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4915 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1678 1),(R Z5652 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6460,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,Z7632,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R Z5066 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R Z5791 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,Z6893,Z2695,Z2695⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5129 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1951 102),(R Z5812 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2744,Z6927,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z310 7),Z4092,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨Z3018,(R Z7134 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z573 76),(R Z4595 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1499,(R Z5580 u127 127),Z1499,Z1499⟩,⟨Z2407,(R Z6310 u28 28),Z2407,Z2407⟩,⟨Z3339,(R Z7450 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4985,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1743 102),Z5691,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2611,(R Z6548 u28 28),Z2611,Z2611⟩,⟨Z3550,(R Z7734 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),(R Z6972 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5301,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2196 44),Z6136,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3104,(R Z7217 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z623,(R Z4647 u127 127),Z623,Z623⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5614 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2454,Z6360,Z2454,Z2454⟩,⟨Z3417,Z7520,Z3417,Z3417⟩⟩,⟨⟨Z778,(R Z5027 u107 107),Z778,Z778⟩,⟨Z1787,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1787,Z1787⟩,⟨Z2646,Z6628,Z2646,Z2646⟩,⟨Z3594,(R Z7761 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3837,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1060,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R (R Z5847 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,Z7011,Z2864,Z2864⟩⟩,⟨⟨Z387,Z4391,Z387,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),Z5515,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6196 u28 28),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u62 Z3181 62),Z7276,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z651,Z4716,Z651,Z651⟩,⟨Z1650,(R Z5637 u127 127),Z1650,Z1650⟩,⟨Z2507,(R Z6411 u28 28),Z2507,Z2507⟩,⟨Z3454,(R Z7591 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z802 76),(R Z5050 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨Z2669,Z6708,Z2669,Z2669⟩,⟨Z3644,Z7809,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3878,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1101 u30 30),(R (R Z5255 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),(R Z5865 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2952 121),Z7068,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4467 u127 127),Z440,Z440⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2336,Z6252,Z2336,Z2336⟩,⟨(R u126 Z3302 126),(R Z7357 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z689,Z4924,Z689,Z689⟩,⟨(R u65 Z1695 65),Z5667,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6484,Z2560,Z2560⟩,⟨Z3505,(R Z7646 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5795 u107 107) u127 127),Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),Z6898,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z873 26),(R Z5111 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1895 u38 38),(R Z5800 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2719,Z6910,Z2719,Z2719⟩⟩,⟨⟨(R u102 Z288 102),Z3883,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5871 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z7079,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4553 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5565 u127 127),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R Z2346 u110 110),Z6276,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3318,Z7406,Z3318,Z3318⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4932,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5673 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6500,Z2579,Z2579⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z935 27),(R Z5151 u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u102 Z1960 102),Z5817,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2764,(R Z6936 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4112 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2147 44),Z6092,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u57 Z3029 57),Z7153,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u27 Z1560 27),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2423,Z6324,Z2423,Z2423⟩,⟨Z3376,Z7463,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4999 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1751 102),(R (R Z5699 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2623,(R Z6568 u28 28),Z2623,Z2623⟩,⟨Z3568,(R Z7741 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1032,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6981,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4199,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5307 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u44 Z2244 44),Z6164,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3120 u108 108),(R Z7248 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z631,(R Z4671 u127 127),Z631,Z631⟩,⟨Z1606,(R Z5619 u107 107),Z1606,Z1606⟩,⟨(R u44 Z2472 44),Z6380,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3427,(R Z7529 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z785 76),Z5034,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1792,(R (R Z5765 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2656,Z6646,Z2656,Z2656⟩,⟨Z3614,Z7769,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,Z5231,Z1073,Z1073⟩,⟨(R Z2052 u38 38),(R Z5852 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2877 u127 127),Z7024,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4408,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5520 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2304,Z6214,Z2304,Z2304⟩,⟨(R u126 Z3197 126),(R Z7297 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,(R (R (R Z4728 u56 56) u120 120) u127 127),Z657,Z657⟩,⟨(R Z1656 u94 94),Z5643,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2524 57),Z6432,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3470,Z7598,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R Z5056 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R (R Z5783 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2680,Z6886,Z2680,Z2680⟩,⟨Z3661,Z7831,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z882 26),(R (R Z5118 u84 84) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1900 102),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2729,Z6918,Z2729,Z2729⟩⟩,⟨⟨(R u102 Z292 102),Z3898,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1124 u94 94),Z5275,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2105,Z6036,Z2105,Z2105⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4567,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1484,(R Z5571 u127 127),Z1484,Z1484⟩,⟨(R u62 Z2360 62),Z6292,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,Z7418,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4966,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u38 38),(R Z5678 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2585 u58 58),Z6524,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3528,(R Z7694 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5156 u84 84) u127 127),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5821,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2770,(R Z6949 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z325 71),(R Z4124 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5293,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7166,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4627,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u27 Z1566 27),Z5591,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,Z6340,Z2431,Z2431⟩,⟨Z3385,Z7499,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5018 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1757 102),(R (R Z5705 u56 56) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2635,Z6584,Z2635,Z2635⟩,⟨Z3574,(R Z7747 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z5839,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2839,(R Z6992 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4241 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2250 44),Z6176,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z638,(R (R Z4699 u56 56) u120 120),Z638,Z638⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6392,Z2490,Z2490⟩,⟨Z3443,Z7558,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z791 76),Z5040,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1814 u67 67),Z5770,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2661,Z6664,Z2661,Z2661⟩,⟨Z3620,Z7780,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5243,Z1077,Z1077⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5857 u56 56) u120 120),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2942 57),Z7048,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4419 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5547,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2316,Z6228,Z2316,Z2316⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7322 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4912 u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5649 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6448,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3488,Z7615,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z843 65),(R Z5063 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2687 u56 56),Z6890,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5123 u84 84),Z909,Z909⟩,⟨Z1911,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1911,Z1911⟩,⟨Z2738,(R Z6922 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z303 7),Z4076,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,(R Z5279 u107 107),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7126,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4587 u127 127),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1496 u94 94),(R Z5576 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z6302,Z2401,Z2401⟩,⟨Z3327,(R Z7444 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),(R Z4978 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u38 38),Z5687,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2607,(R Z6538 u28 28),Z2607,Z2607⟩,⟨Z3546,Z7702,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z974,Z974⟩,⟨(R (R u102 Z1976 102) u110 110),Z5826,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u62 Z2781 62),Z6965,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4160 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6126,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3071,(R Z7178 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z615,(R (R Z4639 u56 56) u120 120),Z615,Z615⟩,⟨Z1581,Z5610,Z1581,Z1581⟩,⟨(R Z2451 u127 127),Z6354,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3412,Z7510,Z3412,Z3412⟩⟩,⟨⟨Z761,(R Z5023 u107 107),Z761,Z761⟩,⟨Z1771,(R Z5755 u107 107),Z1771,Z1771⟩,⟨Z2643,Z6600,Z2643,Z2643⟩,⟨Z3589,(R Z7753 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z5843,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u56 56),Z7003,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4252 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5512 u107 107),Z1222,Z1222⟩,⟨(R u44 Z2259 44),Z6188,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7265,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4709 u56 56) u120 120),Z647,Z647⟩,⟨Z1640,Z5633,Z1640,Z1640⟩,⟨(R (R Z2503 u108 108) u110 110),Z6404,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3449,(R Z7588 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z798,Z5045,Z798,Z798⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨Z2665,Z6688,Z2665,Z2665⟩,⟨Z3637,Z7796,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z261,Z3875,Z261,Z261⟩,⟨Z1088,(R Z5249 u107 107),Z1088,Z1088⟩,⟨(R u102 Z2067 102),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4459 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R Z5552 u107 107),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2321,Z6240,Z2321,Z2321⟩,⟨(R Z3233 u64 64),Z7342,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z679,(R Z4917 u84 84),Z679,Z679⟩,⟨(R u65 Z1689 65),(R Z5663 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6468,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z7633 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R Z5067 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5792 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,Z6894,Z2700,Z2700⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5133 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1953 102),(R (R Z5813 u107 107) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2745,Z6929,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z315 7),Z4100,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5283 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2140 44),Z6060,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 Z3019 57),(R Z7135 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4596 u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1553,(R (R Z5581 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2409,Z6316,Z2409,Z2409⟩,⟨Z3341,(R Z7451 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z4987,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1744 102),Z5693,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2612,(R Z6550 u28 28),Z2612,Z2612⟩,⟨Z3551,(R Z7736 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5171 u84 84) u127 127),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1986 7),(R Z5831 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6973,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5302 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2198 44),Z6148,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3106,Z7220,Z3106,Z3106⟩⟩,⟨⟨Z625,Z4652,Z625,Z625⟩,⟨(R (R Z1602 u91 91) u127 127),Z5615,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2458,(R Z6362 u28 28),Z2458,Z2458⟩,⟨Z3420,(R Z7522 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z779 u12 12),Z5030,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,(R Z5759 u107 107),Z1788,Z1788⟩,⟨Z2647,Z6632,Z2647,Z2647⟩,⟨Z3595,(R Z7762 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3841,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1064,Z5222,Z1064,Z1064⟩,⟨(R u71 Z2022 71),Z5848,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7016,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4393,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5516,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6200,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u62 Z3182 62),Z7277,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z652,(R Z4720 u127 127),Z652,Z652⟩,⟨Z1651,Z5638,Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3455,(R Z7592 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5051 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u44 Z1823 44),(R Z5778 u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2670,Z6710,Z2670,Z2670⟩,⟨Z3645,Z7810,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3879,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1102 u30 30),(R Z5257 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,(R (R Z5866 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7070,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4500,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u76 Z1439 76),Z5559,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2339,(R Z6256 u28 28),Z2339,Z2339⟩,⟨(R u126 Z3303 126),(R Z7360 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4927,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),Z5668,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2564,Z6486,Z2564,Z2564⟩,⟨Z3506,(R Z7647 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z859,(R Z5071 u84 84),Z859,Z859⟩,⟨Z1885,(R Z5796 u107 107),Z1885,Z1885⟩,⟨(R (R Z2715 u84 84) u120 120),Z6899,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1897,(R (R Z5801 u107 107) u127 127),Z1897,Z1897⟩,⟨Z2720,Z6911,Z2720,Z2720⟩⟩,⟨⟨(R u102 Z289 102),Z3884,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1118,Z5272,Z1118,Z1118⟩,⟨(R u57 Z2097 57),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2958 121),Z7090,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4555 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5566,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u62 Z2351 62),Z6284,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,Z7408,Z3319,Z3319⟩⟩,⟨⟨Z705,Z4933,Z705,Z705⟩,⟨Z1706,(R Z5674 u107 107),Z1706,Z1706⟩,⟨(R Z2581 u58 58),Z6508,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3521,(R Z7689 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5153 u84 84),Z940,Z940⟩,⟨(R u102 Z1962 102),Z5818,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2766,Z6937,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z321 71),(R Z4119 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2149 44),Z6094,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u57 Z3030 57),Z7158,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4619 u107 107) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1563,(R Z5586 u127 127),Z1563,Z1563⟩,⟨Z2425,Z6328,Z2425,Z2425⟩,⟨Z3380,Z7465,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),(R Z5012 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z5701 u127 127),Z1752,Z1752⟩,⟨Z2630,Z6572,Z2630,Z2630⟩,⟨Z3569,(R Z7743 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5176 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4215,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨(R u44 Z2245 44),Z6168,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3121 u108 108),(R Z7250 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z632,(R (R Z4681 u56 56) u120 120),Z632,Z632⟩,⟨Z1614,(R Z5620 u107 107),Z1614,Z1614⟩,⟨(R Z2478 u64 64),Z6382,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3428,(R Z7530 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z787,(R Z5035 u127 127),Z787,Z787⟩,⟨Z1794,Z5766,Z1794,Z1794⟩,⟨Z2657,Z6648,Z2657,Z2657⟩,⟨Z3615,Z7771,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R (R Z5232 u56 56) u120 120),Z1074,Z1074⟩,⟨(R (R Z2053 u38 38) u56 56),Z5853,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2938 57),Z7026,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4411 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5529 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6216,Z2308,Z2308⟩,⟨(R u126 Z3200 126),Z7298,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z659,(R Z4732 u127 127),Z659,Z659⟩,⟨(R Z1658 u94 94),(R (R Z5644 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),Z6440,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,Z7602,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z821 1),(R Z5059 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u44 Z1832 44),Z5784,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,Z6887,Z2681,Z2681⟩,⟨Z3663,Z7832,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z884 26),(R Z5120 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u102 Z1902 102),(R Z5805 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z293 102),(R Z4052 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1126 u94 94),(R Z5276 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),Z6038,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7105,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4576,Z484,Z484⟩,⟨Z1487,Z5573,Z1487,Z1487⟩,⟨(R u62 Z2364 62),Z6294,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3323,(R Z7424 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4971,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),(R (R Z5679 u107 107) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2586 u58 58),Z6528,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3531,(R Z7695 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3783,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5157 u84 84) u107 107),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5822 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2771,Z6950,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z326 71),(R Z4151 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5294,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6112,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7171,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z599,Z4633,Z599,Z599⟩,⟨Z1568,(R (R Z5595 u56 56) u120 120),Z1568,Z1568⟩,⟨(R (R Z2448 u107 107) u127 127),Z6342,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3386,Z7500,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1758,Z1758⟩,⟨Z2637,Z6592,Z2637,Z2637⟩,⟨Z3575,(R Z7749 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R Z5181 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2842,(R Z6996 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1206 u56 56),(R Z5312 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2253 44),Z6178,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z641,(R (R Z4700 u56 56) u120 120),Z641,Z641⟩,⟨Z1637,(R (R Z5629 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2500,Z6394,Z2500,Z2500⟩,⟨Z3445,Z7564,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z795 76),Z5042,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5771 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2662,Z6672,Z2662,Z2662⟩,⟨Z3632,Z7781,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5244 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u102 Z2057 102),Z5858,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2943 57),Z7054,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4435 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1358 27),(R (R Z5548 u56 56) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2318,Z6232,Z2318,Z2318⟩,⟨Z3229,Z7330,Z3229,Z3229⟩⟩,⟨⟨(R Z676 u30 30),(R Z4913 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1668 1),(R (R Z5650 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2544 121),Z6452,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3491,Z7630,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5064 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z5788 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2689 u56 56),(R Z6891 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3747,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R (R Z5810 u107 107) u127 127),Z1914,Z1914⟩,⟨Z2740,Z6923,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5280 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4591 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1497 u94 94),Z5577,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2402,Z6304,Z2402,Z2402⟩,⟨Z3331,(R Z7446 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z722 7),(R Z4982 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1739 102),Z5689,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2608,(R Z6542 u28 28),Z2608,Z2608⟩,⟨Z3547,Z7703,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5165 u84 84),Z977,Z977⟩,⟨Z1977,(R Z5827 u127 127),Z1977,Z1977⟩,⟨(R u62 Z2790 62),Z6966,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4163 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1171 71),Z5299,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2191 44),(R Z6130 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7179,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4640 u56 56) u120 120),Z620,Z620⟩,⟨Z1582,Z5611,Z1582,Z1582⟩,⟨(R (R Z2452 u107 107) u127 127),Z6356,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3413,(R Z7512 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z772,(R Z5024 u107 107),Z772,Z772⟩,⟨Z1773,(R Z5756 u107 107),Z1773,Z1773⟩,⟨Z2644,Z6610,Z2644,Z2644⟩,⟨Z3591,(R Z7757 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z5189 u84 84) u127 127),Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2851,Z7004,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),Z4383,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),Z5513,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6192,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7267,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z649,(R (R Z4711 u56 56) u120 120),Z649,Z649⟩,⟨Z1641,(R (R Z5635 u56 56) u120 120),Z1641,Z1641⟩,⟨(R Z2504 u110 110),Z6408,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3451,(R Z7589 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z799,Z5047,Z799,Z799⟩,⟨Z1819,Z5775,Z1819,Z1819⟩,⟨Z2666,Z6702,Z2666,Z2666⟩,⟨Z3641,Z7798,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z268,Z3876,Z268,Z268⟩,⟨(R Z1097 u30 30),Z5251,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z2069 102),(R Z5862 u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2950 121),Z7059,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4460 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5554 u107 107),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2332,Z6244,Z2332,Z2332⟩,⟨(R Z3234 u64 64),Z7344,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z680,(R (R (R Z4918 u56 56) u84 84) u120 120),Z680,Z680⟩,⟨(R u65 Z1692 65),Z5665,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6472,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,Z7634,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R Z5068 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1863 68),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,Z6895,Z2706,Z2706⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1954 102),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2757,Z6931,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,Z6068,Z2141,Z2141⟩,⟨(R u57 Z3020 57),(R Z7136 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4600 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u27 Z1554 27),Z5582,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2413,Z6318,Z2413,Z2413⟩,⟨Z3372,Z7456,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4988 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R (R Z5695 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2613,(R Z6552 u28 28),Z2613,Z2613⟩,⟨Z3563,(R Z7738 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5172 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1987 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),Z6976,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,Z5303,Z1177,Z1177⟩,⟨Z2202,Z6152,Z2202,Z2202⟩,⟨Z3115,(R Z7228 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z626,Z4660,Z626,Z626⟩,⟨(R Z1603 u127 127),(R Z5616 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u44 Z2459 44),(R Z6363 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z780 u12 12),Z5031,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1789,(R (R Z5760 u107 107) u127 127),Z1789,Z1789⟩,⟨Z2649,Z6634,Z2649,Z2649⟩,⟨Z3596,(R Z7766 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3854,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1067,Z5225,Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z5849 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7017,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4399,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5517,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨(R u62 Z3191 62),Z7293,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z653,(R (R Z4723 u56 56) u120 120),Z653,Z653⟩,⟨Z1652,Z5639,Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z6416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,(R Z7594 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z808,Z5052,Z808,Z808⟩,⟨Z1824,Z5779,Z1824,Z1824⟩,⟨Z2674,Z6712,Z2674,Z2674⟩,⟨Z3647,Z7816,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3880,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1103,(R Z5268 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),(R Z7072 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4501 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5561,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u110 110),Z6260,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u126 Z3306 126),Z7396,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4929,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5669 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2567,Z6492,Z2567,Z2567⟩,⟨Z3512,(R Z7650 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z864,(R (R Z5072 u84 84) u127 127),Z864,Z864⟩,⟨Z1888,(R Z5797 u107 107),Z1888,Z1888⟩,⟨(R Z2716 u84 84),Z6900,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,(R Z5113 u84 84),Z877,Z877⟩,⟨(R u102 Z1898 102),(R Z5802 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2722,Z6912,Z2722,Z2722⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1121,Z5273,Z1121,Z1121⟩,⟨(R u57 Z2100 57),Z6030,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2959 121),Z7093,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4556 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1471 u30 30),Z5568,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z6286,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3320,(R Z7413 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4934 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5676 u107 107),Z1712,Z1712⟩,⟨(R Z2582 u58 58),Z6512,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3524,(R Z7690 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1963 102),Z5819,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2767,Z6939,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z322 71),(R Z4121 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5291 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2151 44),Z6100,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7164,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z4620 u107 107) u127 127),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u27 Z1564 27),Z5588,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2426,Z6330,Z2426,Z2426⟩,⟨Z3382,Z7469,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1755 102),(R (R Z5702 u56 56) u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2632,Z6576,Z2632,Z2632⟩,⟨Z3570,(R Z7745 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5837 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z6983,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z362 71),Z4223,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1199,(R Z5309 u127 127),Z1199,Z1199⟩,⟨(R u44 Z2247 44),Z6172,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3123 u108 108),(R Z7252 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z635,(R (R Z4683 u56 56) u120 120),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6384,Z2488,Z2488⟩,⟨Z3430,Z7537,Z3430,Z3430⟩⟩,⟨⟨Z788,Z5036,Z788,Z788⟩,⟨Z1797,(R Z5767 u127 127),Z1797,Z1797⟩,⟨Z2658,Z6652,Z2658,Z2658⟩,⟨Z3616,Z7777,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R Z5234 u127 127),Z1075,Z1075⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5854 u56 56) u120 120),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2939 57),Z7035,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4412 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5531 u127 127),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6224,Z2310,Z2310⟩,⟨(R u126 Z3201 126),Z7308,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R Z4904 u84 84),Z663,Z663⟩,⟨Z1659,(R Z5646 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6442,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3472,Z7603,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1835 44),(R Z5785 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2682,Z6888,Z2682,Z2682⟩,⟨Z3665,Z7852,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R Z5121 u84 84),Z887,Z887⟩,⟨(R u102 Z1903 102),(R (R Z5806 u107 107) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2732,Z6920,Z2732,Z2732⟩⟩,⟨⟨Z294,Z4055,Z294,Z294⟩,⟨(R Z1127 u94 94),(R Z5277 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z6040,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7106,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4579 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R (R Z5574 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u62 Z2367 62),Z6296,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3324,Z7437,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),Z4975,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,(R (R Z5684 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2598,Z6532,Z2598,Z2598⟩,⟨Z3534,(R Z7696 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5158 u84 84) u107 107),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5824,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2772,Z6957,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4153 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6114,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u121 Z3046 121),Z7172,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,Z4635,Z602,Z602⟩,⟨(R u27 Z1571 27),(R Z5597 u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2449 u107 107),Z6348,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z754,(R Z5021 u107 107),Z754,Z754⟩,⟨Z1762,(R Z5753 u107 107),Z1762,Z1762⟩,⟨Z2640,Z6594,Z2640,Z2640⟩,⟨Z3577,(R Z7751 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R (R Z5182 u84 84) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z5841,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2843,(R Z6999 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4244 u56 56) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1207 u56 56),Z5509,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u44 Z2254 44),Z6180,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7258,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨Z1638,(R Z5631 u127 127),Z1638,Z1638⟩,⟨(R (R Z2501 u108 108) u110 110),Z6395,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z796 76),Z5043,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5772,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2663,Z6680,Z2663,Z2663⟩,⟨Z3633,Z7788,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5246 u127 127),Z1082,Z1082⟩,⟨(R u102 Z2058 102),(R Z5859 u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1359 27),(R Z5550 u127 127),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2319,Z6234,Z2319,Z2319⟩,⟨Z3231,Z7332,Z3231,Z3231⟩⟩,⟨⟨(R Z677 u30 30),(R Z4914 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6456 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3493,Z7631,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z847 65),(R Z5065 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1854 68),(R Z5790 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z6892,Z2694,Z2694⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3752,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5126 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1923,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1923,Z1923⟩,⟨Z2741,Z6926,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z309 7),(R Z4088 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5281 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6052,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4592 u107 107),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1498 u94 94),(R (R Z5578 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,Z6308,Z2404,Z2404⟩,⟨Z3333,(R Z7448 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4983,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R (R Z5690 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2610,(R Z6544 u28 28),Z2610,Z2610⟩,⟨Z3548,(R Z7733 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z5166 u84 84),Z983,Z983⟩,⟨(R u7 Z1981 7),Z5828,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6968,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨Z334,(R Z4167 u84 84),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2194 44),(R Z6132 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3102,Z7193,Z3102,Z3102⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R Z1600 u91 91),Z5612,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6359,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3415,Z7513,Z3415,Z3415⟩⟩,⟨⟨Z774,(R (R (R Z5026 u56 56) u107 107) u120 120),Z774,Z774⟩,⟨Z1782,(R Z5757 u107 107),Z1782,Z1782⟩,⟨Z2645,Z6622,Z2645,Z2645⟩,⟨Z3593,(R Z7760 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3835,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1058,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z5846 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,Z7006,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),(R Z4387 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5514,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6194 u28 28),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7273,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z650,(R (R Z4712 u56 56) u120 120),Z650,Z650⟩,⟨Z1649,Z5636,Z1649,Z1649⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6410 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3452,(R Z7590 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z800,(R (R Z5048 u56 56) u120 120),Z800,Z800⟩,⟨(R u44 Z1820 44),(R (R Z5776 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2668,Z6704,Z2668,Z2668⟩,⟨Z3642,Z7801,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3877,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1098 u30 30),Z5254,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z2071 102),(R (R Z5863 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2951 121),Z7063,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4464,Z436,Z436⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R Z5555 u107 107),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2334,Z6248,Z2334,Z2334⟩,⟨(R Z3235 u64 64),(R Z7353 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z683,Z4923,Z683,Z683⟩,⟨(R u65 Z1694 65),Z5666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6476,Z2556,Z2556⟩,⟨Z3503,Z7641,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R Z5069 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1865 u108 108),(R Z5794 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2713 u120 120),Z6896,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5148 u84 84) u107 107),Z917,Z917⟩,⟨(R u102 Z1956 102),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2758,Z6932,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),Z4108,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5286,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2143,Z6080,Z2143,Z2143⟩,⟨(R u57 Z3021 57),Z7145,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4607 u107 107),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1557,(R Z5583 u127 127),Z1557,Z1557⟩,⟨Z2415,Z6320,Z2415,Z2415⟩,⟨Z3373,Z7458,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R Z4990 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1749 102),Z5696,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2619,(R Z6560 u28 28),Z2619,Z2619⟩,⟨Z3564,(R Z7739 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5833,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6979,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4184 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5304 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨(R Z3118 u108 108),(R Z7238 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z628,(R (R Z4663 u56 56) u120 120),Z628,Z628⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5617 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u44 Z2461 44),(R Z6364 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z782,Z5032,Z782,Z782⟩,⟨Z1790,Z5762,Z1790,Z1790⟩,⟨Z2651,Z6636,Z2651,Z2651⟩,⟨Z3611,(R Z7767 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1070,Z5227,Z1070,Z1070⟩,⟨Z2024,(R (R Z5850 u56 56) u120 120),Z2024,Z2024⟩,⟨(R (R Z2875 u120 120) u127 127),Z7019,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4404,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R Z5518 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2296,Z6208,Z2296,Z2296⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7294,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4724 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1654 u94 94),(R (R Z5640 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2516 57),Z6424,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3458,(R Z7595 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z5054 u56 56) u120 120),Z811,Z811⟩,⟨(R u44 Z1826 44),(R (R Z5780 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2675,Z6884,Z2675,Z2675⟩,⟨Z3649,Z7825,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1105,Z5269,Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7073,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4503 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1447,Z5562,Z1447,Z1447⟩,⟨(R Z2344 u110 110),Z6268,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7404,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4930,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5670,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,(R Z6494 u28 28),Z2573,Z2573⟩,⟨Z3515,Z7659,Z3515,Z3515⟩⟩,⟨⟨(R u26 Z866 26),(R Z5102 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1893 u38 38),(R Z5798 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6901,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36835 ok36835)
