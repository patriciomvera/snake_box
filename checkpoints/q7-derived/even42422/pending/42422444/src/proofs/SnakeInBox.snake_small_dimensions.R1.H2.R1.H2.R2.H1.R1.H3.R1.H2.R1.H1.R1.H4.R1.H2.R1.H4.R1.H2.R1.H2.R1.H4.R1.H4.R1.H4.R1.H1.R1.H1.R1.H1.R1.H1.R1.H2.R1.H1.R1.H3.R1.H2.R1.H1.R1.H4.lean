import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34303 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 118759068270624) (lf 90117)) (node (lf 53330676293649) (lf 918844280247222312) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 1026940568519524436) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 16443441328) (lf 679987) (lf 679987))) (node (node (lf 13490069641) (lf 5637570571) (lf 118760410579012) (lf 13490069641)) (node (lf 10847144907794593103878) (lf 94566456410156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 125352782151780) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 828744803935240200) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 126452897726548) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1117018059967332404) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844702937114) (lf 1130512367516958732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522845) (lf 7305604284502109274124) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 1026906483658752028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 918844280784126024) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 138001058627616) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 127557845549076) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597573) (lf 900805696441352220) (lf 118759068303396) (lf 1597573)) (node (lf 123705863938193) (lf 136347495596072) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026932878649892996) (lf 136347495776340) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1728691) (lf 134705074077790) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136398098442) (lf 102263641784378) (lf 118760544862278) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 981886979388424244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 1130484879457419272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3162371) (lf 792724803009429512) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 9060728918) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1116994970223018042) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 1103486372243030036) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 882802293383659532) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 1026906483659014172) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 109959619199048) (lf 106115691405487) (lf 106115691405487)) (node (lf 6912794663) (lf 138001058660388) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 118759068188694) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 85770967695388) (lf 127555161341990) (lf 4630585349)) (node (lf 12013838499) (lf 1035953265466703912) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1117018059967332438) (lf 1646665) (lf 1646665)) (node (lf 16712130791) (lf 1130514570432561222) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 105558888153099) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 1117002666804314164) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 134702523547656) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 127555697967112) (lf 3260681) (lf 3260681))) (node (node (lf 10134659209) (lf 123154363039840) (lf 10134659209) (lf 10134659209)) (node (lf 12819161239) (lf 102263037968442) (lf 12819161239) (lf 12819161239)) (node (lf 123160269373646) (lf 134702523662358) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391803) (lf 792716007721582612) (lf 3391803) (lf 3391803))) (node (node (lf 121506572181645) (lf 1026906485403975708) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 1026932871938080844) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108541542600) (lf 1130511269750145062) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 828750302701420570) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7231862348606289805445) (lf 837764092583575563) (lf 909823893161197610) (lf 7231862348606289805445)) (node (lf 55528357404677) (lf 837764095804915756) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044945627757707400) (lf 1035947768177016922) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9445854496202495295672) (lf 7231754255613330292744) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7600842271574581133446) (lf 109960223342664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 125351037157428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 693631316683603980) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 14563942537) (lf 8456585227) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 1035933474257289280) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 138000521707546) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3547567) (lf 101166882127892) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 5771788328) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 981896877409255500) (lf 5570650179) (lf 5570650179)) (node (lf 843823) (lf 1103503965905731626) (lf 843823) (lf 843823)) (node (lf 3375481) (lf 127555698114586) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 3506559) (lf 127555698163744) (lf 155655)) (node (lf 87046201075363972919820304) (lf 109958276907048) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342723) (lf 119855223881812) (lf 112713432342723) (lf 112713432342723)) (node (lf 2007267) (lf 16443572400) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 119852807651339) (lf 127556637818950) (lf 221195)) (node (lf 1035923583015338118) (lf 981879285223211052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 136347898544234) (lf 1679437) (lf 1679437)) (node (lf 1941725) (lf 1044917586049024008) (lf 1941725) (lf 1941725))) (node (node (lf 3422740499) (lf 9060728916) (lf 3422740499) (lf 3422740499)) (node (lf 864788446912544912) (lf 136347495776308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510733439131) (lf 1130525561656688652) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277089) (lf 828750301761896460) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 864795044787617948) (lf 9150503904843137646664) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1603345245796859940) (lf 1103490771094913056) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3342673) (lf 8191048005539336503318) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 85767544340491) (lf 891813892295540772) (lf 1597575)) (node (lf 8265006124671624773776) (lf 126450683002920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027664485213765386246) (lf 1026940568519524438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 958565) (lf 1130511271360757822) (lf 958565) (lf 958565))) (node (node (lf 95118293049477) (lf 1026922976333217803) (lf 122060287705182) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 105558753935412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097415308) (lf 1130488177992351752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3227907) (lf 828755799051681800) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 119855827992666) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703188) (lf 102263037804602) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 1130514567077117972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 882806691430170636) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305586188) (lf 85769021210652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 8412724213885960978504) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 1130512369127571492) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 999900282413105174) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 112159246352424) (lf 909828290939273254) (lf 2483200005)) (node (lf 15235080355) (lf 136347495776296) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 126452293746774) (lf 4899512329) (lf 4899512329)) (node (lf 206716307161204) (lf 134705745313866) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 105560230330379) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 981896874993221684) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151123) (lf 1103489669972656136) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149))) (node (node (lf 12416458903) (lf 1117018060974129252) (lf 12416458903) (lf 12416458903)) (node (lf 1107989974287270038) (lf 900825485704495168) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123160269275294) (lf 1130511268676403222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522875) (lf 7305604288900155785236) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939724) (lf 1116978477548781596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197630113) (lf 112158642438220) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459531) (lf 134704671277094) (lf 7181459531) (lf 7181459531)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 999900283755282474) (lf 319495)) (node (lf 125905692565637) (lf 864785693569187884) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1117012562812010586) (lf 1663051) (lf 1663051)) (node (lf 1007707) (lf 6051198663690790535176) (lf 1007707) (lf 1007707))) (node (node (lf 139277) (lf 109959619084299) (lf 139277) (lf 139277)) (node (lf 8707709976289488437388) (lf 8456421428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856248672278) (lf 1103472078054785036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))) (node (node (lf 972865490509791368) (lf 774704900767809564) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104749883086422042) (lf 8486484164185122619456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913040483) (lf 1103490770692259866) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 118759068172308) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 126450682724392) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 1648386739964526638) (lf 12349472891) (lf 1648386739964526638) (lf 1648386739964526638)) (node (lf 3473785) (lf 8191246166121964421146) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 136348502523915) (lf 972886381901168672) (lf 286739)) (node (lf 106113677910173) (lf 1026932871938015272) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342661) (lf 1117015860944044116) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023651) (lf 134703329247300) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 7113965579) (lf 909831590682116158) (lf 1269899)) (node (lf 1333088032240467976) (lf 9150593961442522431532) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1495237412451287052) (lf 137999447662624) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800671) (lf 7453178234893030866952) (lf 8523800671) (lf 8523800671))) (node (node (lf 10403111059) (lf 123154362794070) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 7527172404258653405242) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224371956933029675210) (lf 1130491477332590612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 792727002301153292) (lf 3211559) (lf 3211559))) (node (node (lf 6862900449933387776138) (lf 837755301054070812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 1035937872303784008) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074085041039229124) (lf 1130525562998865952) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473749) (lf 7305631311597431685142) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 1008892087498440732) (lf 1044942876695887908) (lf 1335443)) (node (lf 6644080675) (lf 1026940568519524392) (lf 6644080675) (lf 6644080675)) (node (lf 113812943986883) (lf 119855223881814) (lf 113812943986883) (lf 113812943986883)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 102263910383674) (lf 972886384317087812) (lf 6346382602072256233604)) (node (lf 837765199679471754) (lf 1116998268757737524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122059683872966) (lf 1130493675550572552) (lf 122059683872966) (lf 122059683872966)) (node (lf 3318163) (lf 118759068073992) (lf 3318163) (lf 3318163))) (node (node (lf 1252017190627065862) (lf 119855223881739) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819308711) (lf 1008908578226700346) (lf 12819308711) (lf 12819308711)) (node (lf 69825364451415) (lf 1130488178931875862) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 7453340366678639755276) (lf 3522861) (lf 3522861))) (node (node (lf 103914386186389) (lf 9150566931048665137180) (lf 103914386186389) (lf 103914386186389)) (node (lf 21475369022) (lf 9150611991234194735176) (lf 21475369022) (lf 21475369022)) (node (lf 1108013067185963174) (lf 1130496976098770982) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3318163) (lf 972886381230080022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 123151745089547) (lf 8191210143922015158310) (lf 11074084997)) (node (lf 1351717) (lf 900814488306352172) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 8412724223781565628506) (lf 128107668906183) (lf 128107668906183)) (node (lf 141303956300009) (lf 16443572440) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433739) (lf 918844280247222283) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 119852807913524) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531287650685304900) (lf 134704671031304) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3162383) (lf 8191264170624869285896) (lf 3162383) (lf 3162383))) (node (node (lf 14564139159) (lf 1117019160485757030) (lf 14564139159) (lf 14564139159)) (node (lf 1581241) (lf 8486421113790339317824) (lf 1581241) (lf 1581241)) (node (lf 193520556818464) (lf 138003206029334) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309887) (lf 7305649324896429572116) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 900814488306286632) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 112157300277324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676941) (lf 134701986955306) (lf 15906676941) (lf 15906676941)) (node (lf 3539307) (lf 8191120065332397817882) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1368199) (lf 94567060717612) (lf 111063023878218) (lf 1368199)) (node (lf 125355399856260) (lf 8412634126500250615852) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256454401242972170) (lf 1026943868799320160) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 25502367860) (lf 7010429355525432049672) (lf 25502367860) (lf 25502367860))) (node (node (lf 9731940489) (lf 112157300195339) (lf 9731940489) (lf 9731940489)) (node (lf 385067) (lf 119855223881780) (lf 385067) (lf 385067)) (node (lf 16711885001) (lf 1103475376589717516) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163))) (node (node (lf 972878685320413320) (lf 1008892084880736284) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 102816351084699) (lf 8412724209487914467392) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024035) (lf 1130525562596212762) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 7305766418486741418004) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 1035930175722176552) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1117004866230616140) (lf 15235342531) (lf 15235342531)) (node (lf 974947) (lf 134703329181764) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 828753601639006240) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 85770967089180) (lf 127557845647392) (lf 1106053)) (node (lf 10805813393) (lf 123151745450024) (lf 10805813393) (lf 10805813393)) (node (lf 918844288368394372) (lf 1117018059967332436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056403) (lf 138002266783818) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 8456142859) (lf 118760410644548) (lf 42334217805837)) (node (lf 58827831877675) (lf 1035922479409578028) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 16845766773) (lf 130305886871693) (lf 130305886871693)) (node (lf 17249018081) (lf 7305631303900850290696) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 9060565078) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 9150503897146556252218) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 1103475377126588436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424553) (lf 972870987395973132) (lf 3424553) (lf 3424553))) (node (node (lf 8043618172539877081226) (lf 900805695837372444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608856825886) (lf 981894675970048072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003074085041038983332) (lf 134701986906148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408215) (lf 792727002972241942) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 85769020735499) (lf 828755801064947750) (lf 1089541)) (node (lf 3422904355) (lf 1035951066443415592) (lf 3422904355) (lf 3422904355)) (node (lf 8486430125394151096454) (lf 1117015860944044118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147479) (lf 1103503967650562116) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980775231620) (lf 900825487650652224) (lf 127557845991498) (lf 7527046286980775231620)) (node (lf 164929764409380) (lf 1008916274136809524) (lf 164929764409380) (lf 164929764409380)) (node (lf 630801) (lf 1130496974085505032) (lf 630801) (lf 630801)) (node (lf 3383707) (lf 891813890416492552) (lf 3383707) (lf 3383707))) (node (node (lf 1237139) (lf 123154362876000) (lf 1237139) (lf 1237139)) (node (lf 16577405095) (lf 1026922978078392378) (lf 16577405095) (lf 16577405095)) (node (lf 12913288357932668993566) (lf 1130494776001740822) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3473717) (lf 1044943974596919308) (lf 3473717) (lf 3473717))) (node (node (lf 88521223348365) (lf 1008892085552283676) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 1117002666804592712) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608659657) (lf 134702523793446) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440993) (lf 999917874599149590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 7113867275) (lf 999917875672891430) (lf 13221601413)) (node (lf 55528357437477) (lf 94565113954348) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502109321) (lf 1008926171754922074) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835801273) (lf 5903588682303826657288) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 136347495596084) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470535) (lf 138004279656456) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 12416360585) (lf 136348502524010) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 105560230494272) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 1130493676758532122) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 8191102047635353419796) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8412697194487219961932) (lf 4765294659) (lf 4765294659)) (node (lf 876647) (lf 1130511270018580522) (lf 876647) (lf 876647)) (node (lf 3359091) (lf 882806692369694746) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740061023700435124228) (lf 105557411659787) (lf 891817191635730494) (lf 9740061023700435124228)) (node (lf 10846892702916925472774) (lf 1026915279752052780) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120410416455883) (lf 123153758896224) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056381) (lf 972858892499451912) (lf 2056381) (lf 2056381))) (node (node (lf 11879456905) (lf 5772050443) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1117015860944044084) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 134702523580428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 1044917586317459468) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 774704901304713244) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 9150611986836148224064) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789635) (lf 1130496975696117792) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 972886381095862292) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627843104918) (lf 1035933474257109032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7114244180) (lf 1613893) (lf 1613893)) (node (lf 1007699) (lf 108863463317574) (lf 1007699) (lf 1007699)) (node (lf 3441021) (lf 7305676353091263610912) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 882806692772347936) (lf 155653)) (node (lf 10625612834976808796176) (lf 109956800512040) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 1035947767908483156) (lf 55531042086981) (lf 55531042086981)) (node (lf 111830139851395718072385586) (lf 14496956539) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 900799099506311300) (lf 9060401204) (lf 127556503601220) (lf 900799099506311300)) (node (lf 11745419427) (lf 8265123224305089069100) (lf 11745419427) (lf 11745419427)) (node (lf 981897982156300426) (lf 1117018060370149476) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007277) (lf 7231799291609604079624) (lf 2007277) (lf 2007277))) (node (node (lf 3422724115) (lf 7114227723) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 125352782102580) (lf 12819226791) (lf 12819226791)) (node (lf 12765696388194831515674) (lf 1130514566540247052) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178785) (lf 7453178237092054122508) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 85769020932124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 8043699260418551283784) (lf 12953559213) (lf 12953559213)) (node (lf 1603345245797105732) (lf 1103486373048336416) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3211601) (lf 5903651740395191353366) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138823) (lf 900805692213133323) (lf 127555161325604) (lf 1138823)) (node (lf 123708011454621) (lf 8456405032) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 8456585300) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 138003608961118) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112709673787525) (lf 102260353220619) (lf 999907981276201030) (lf 112709673787525)) (node (lf 102816082665643) (lf 102261695397940) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062962225558880396) (lf 675614718748180488) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3187075) (lf 828753600028393480) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 8456421387) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 102263037788218) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 1130507970007253012) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 891809492638416908) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 1116978477548601372) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405471) (lf 8265123239698251857992) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643271) (lf 1103486373316771876) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 882806692101259286) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 85770362912779) (lf 855785095410728998) (lf 1409392645)) (node (lf 15235063971) (lf 1117018059967332392) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 125352782102614) (lf 4899528773) (lf 4899528773)) (node (lf 2040055) (lf 1130525565549002822) (lf 2040055) (lf 2040055))) (node (node (lf 9961448981879765155846) (lf 1008911876090232843) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 103915728511147) (lf 109959619084340) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 138001058430984) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 12416376981) (lf 123153758814219) (lf 12416376981) (lf 12416376981)) (node (lf 16577454231) (lf 1116994970625966138) (lf 16577454231) (lf 16577454231)) (node (lf 1008928926708908190) (lf 138001058545686) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 7305586274501646270484) (lf 3440955) (lf 3440955))) (node (node (lf 6936696433977169445004) (lf 1035913683316555804) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557105825) (lf 1035940071327039564) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117020816129425608) (lf 1103490771497566246) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457381) (lf 7010483408616565243930) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 118759068352554) (lf 1105927)) (node (lf 55528894275589) (lf 9150422824656682041388) (lf 55528894275589) (lf 55528894275589)) (node (lf 8560262138234951729288) (lf 1035947769519194202) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2056315) (lf 7305541231908302716936) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 109958276907019) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 126450683002932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65427317907479) (lf 1130488178260787212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162391) (lf 792714907673067532) (lf 3162391) (lf 3162391))) (node (node (lf 14564139169) (lf 136348502573176) (lf 14564139169) (lf 14564139169)) (node (lf 11585104751532957909034) (lf 105560230510656) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909216) (lf 138001058578458) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178821) (lf 855780696156258324) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 119852807651368) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 1008918473831350348) (lf 6644392003) (lf 6644392003)) (node (lf 1040431) (lf 1130525563669954602) (lf 1040431) (lf 1040431)) (node (lf 3408249) (lf 7305766421785276301338) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 7305766425083811184672) (lf 155659)) (node (lf 10625756967207516225552) (lf 109959619084328) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571876035) (lf 1026943867054456916) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007251) (lf 15570698363) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 125351036878859) (lf 118760813232202) (lf 352267)) (node (lf 22542605918217) (lf 8412724198492798189612) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996997) (lf 137998105485324) (lf 5167996997) (lf 5167996997)) (node (lf 1941693) (lf 5903651732698609958920) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 8456405003) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 8456585268) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 127552745070604) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326241) (lf 7305631306099873546252) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 8043618171436002656284) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 918844283602698312) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 1130512368859136032) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375445) (lf 1044919786011836438) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 85770967367708) (lf 909828290805055524) (lf 1204363)) (node (lf 1335331) (lf 7114244136) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1035947767908483158) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 958549) (lf 1130512370872401982) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 1035930177937129530) (lf 15571026104) (lf 112710479093893)) (node (lf 783720904639398026) (lf 981890277923356724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1103469878763061256) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 101166882029576) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 119853881704459) (lf 10537312389) (lf 10537312389)) (node (lf 11363716796102272647188) (lf 8412697184591615311930) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 1130525562193559572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440941) (lf 891813890684928012) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397525) (lf 1116978477548617756) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 8486511190180933402696) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 1130514568150859812) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162463) (lf 8191210135125922136086) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630683653) (lf 112155286634507) (lf 118759605190694) (lf 4630683653)) (node (lf 12013887651) (lf 8456585256) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 136347495776342) (lf 119310502125765) (lf 119310502125765)) (node (lf 206716307161204) (lf 138004280197194) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433745) (lf 1116998269764829248) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 1008918473160097844) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1103490769484300296) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 972886380290555912) (lf 3244301) (lf 3244301))) (node (node (lf 14563942551) (lf 125353386295396) (lf 14563942551) (lf 14563942551)) (node (lf 1107986675349635222) (lf 900825487046672448) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610177917086) (lf 1103490770423824406) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162431) (lf 828750302298767380) (lf 3162431) (lf 3162431))) (node (node (lf 8117414155484147122316) (lf 85770363551772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7121298999747529801888) (lf 981896874993303628) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181459499) (lf 138003206160422) (lf 7181459499) (lf 7181459499)) (node (lf 3441003) (lf 8191102050933888303130) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 1035922481355735084) (lf 127555698245674) (lf 581639)) (node (lf 94569074278532) (lf 900814490588217388) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 8486529217773582450784) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007675) (lf 6124985639985762959368) (lf 1007675) (lf 1007675))) (node (node (lf 2214731785) (lf 112155958018059) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1008926169741606964) (lf 1433647) (lf 1433647)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320429716) (lf 85765396955164) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103916399583387) (lf 981890278997311552) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 1130512368456482842) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 999895884232376340) (lf 3211591) (lf 3211591))) (node (node (lf 14966595743) (lf 7113965608) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 1035940072937799756) (lf 15235326147) (lf 15235326147)) (node (lf 958563) (lf 16845832368) (lf 958563) (lf 958563)) (node (lf 3506553) (lf 828752502127362080) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 9060728843) (lf 8191246169420499304480) (lf 548883)) (node (lf 123705863954589) (lf 1117004865827602472) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 123153758814292) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023635) (lf 138001864130628) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 136348502523956) (lf 118760007991358) (lf 1400971)) (node (lf 162730472669192) (lf 1008900882987483180) (lf 162730472669192) (lf 162730472669192)) (node (lf 121509793849541) (lf 137999716098084) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800639) (lf 792721504474497032) (lf 8523800639) (lf 8523800639))) (node (node (lf 12013723795) (lf 123151745466379) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 900822188511789114) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224371956933029675162) (lf 1130493676355878932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 864776897476165660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956079) (lf 109958277005384) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041039229092) (lf 134705744969760) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490133) (lf 1044925283570057238) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 1026906483658555403) (lf 972886382169604132) (lf 1597587)) (node (lf 2886000675) (lf 119853881704488) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 1026943867054456918) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023543) (lf 138004280098878) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 1116994971229945914) (lf 127557845942340) (lf 7526974222789667537028)) (node (lf 1417261) (lf 918844280247222324) (lf 1417261) (lf 1417261)) (node (lf 6510190665) (lf 1103473177297993736) (lf 6510190665) (lf 6510190665)) (node (lf 3350935) (lf 127555161096200) (lf 3350935) (lf 3350935))) (node (node (lf 10256777031044682629126) (lf 119856096591962) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308695) (lf 1008908579568877626) (lf 12819308695) (lf 12819308695)) (node (lf 69825364418591) (lf 1130491477466808342) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 7305793435686459179020) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230805) (lf 981870489130188828) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 1026930674659786824) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076843046387410583718) (lf 134701986922534) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342687) (lf 8191246163922941165590) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 125353386082344) (lf 7305793449980110340134) (lf 13221568645)) (node (lf 29139809902627) (lf 94563637559340) (lf 29139809902627) (lf 29139809902627)) (node (lf 119310502125705) (lf 8486511200076538052698) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905775456473) (lf 15571026043) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695883) (lf 109960223162440) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 123151745450036) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685304852) (lf 1103503963624030216) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3211535) (lf 999917873659625480) (lf 3211535) (lf 3211535))) (node (node (lf 10805747849) (lf 126452897923174) (lf 10805747849) (lf 10805747849)) (node (lf 16711688377) (lf 918839884214009920) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212121) (lf 1130525562327777302) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 1044925283435839508) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 981879282806915112) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 1117004865827684428) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906676909) (lf 138000521838634) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 101166882177050) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 94566456066059) (lf 14497022128) (lf 1630343)) (node (lf 125355869642884) (lf 94565114216492) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328511995280900106) (lf 1035951066711900256) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2105595) (lf 7231790284410349322248) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 1117004865827602443) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1026943867054456884) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007624) (lf 1130496974353940492) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244315) (lf 1044916486805815308) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 1026906483658653724) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 8486511185782886891584) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181459523) (lf 1103472079396962336) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 7305793440084505690132) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 102261695397928) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 123151745466452) (lf 14161633475) (lf 14161633475)) (node (lf 974931) (lf 107763951689796) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 7305658338692754096160) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 85765396856843) (lf 828753601907441700) (lf 1138821)) (node (lf 12953329821) (lf 125351037141032) (lf 12953329821) (lf 12953329821)) (node (lf 8412634141899923931268) (lf 125352782102612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056371) (lf 16443441336) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 864793387331960843) (lf 999906881764573252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1116987273641803820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 138001460928574) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249018049) (lf 972865489569316872) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 7114244107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 918836587021303866) (lf 1532083) (lf 1532083)) (node (lf 15101305051) (lf 1130496974890811412) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 8191120057635816423436) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 918820091662532636) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923834398) (lf 1008916274136924232) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 96768030105636) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 101166882144278) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 1116978477548142599) (lf 101166882275366) (lf 872488965)) (node (lf 6644129827) (lf 123152416636968) (lf 6644129827) (lf 6644129827)) (node (lf 1035937878814244998) (lf 123153758814294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523800679) (lf 1130525565414785092) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 918839882200645643) (lf 127558248759390) (lf 139275)) (node (lf 164929764409356) (lf 1026930672914726964) (lf 164929764409356) (lf 164929764409356)) (node (lf 794697) (lf 134701986676744) (lf 794697) (lf 794697)) (node (lf 3178761) (lf 909828288926007304) (lf 3178761) (lf 3178761))) (node (node (lf 1302679) (lf 123152416636939) (lf 1302679) (lf 1302679)) (node (lf 12819259559) (lf 1035930175990972474) (lf 12819259559) (lf 12819259559)) (node (lf 12913288357382577635358) (lf 1130496975025029142) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3506485) (lf 8191264172823892541452) (lf 3506485) (lf 3506485))) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389089) (lf 109959619362888) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835915977) (lf 101166210834470) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 127557845565462) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 9329000488) (lf 101166882308138) (lf 11074183301)) (node (lf 29139809902597) (lf 1116987273641361452) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595131529) (lf 1026940568922259546) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445854497302812360888) (lf 6124949611188743929864) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 8456405044) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470487) (lf 1103463281961631756) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223))) (node (node (lf 14563844233) (lf 136347495776267) (lf 14563844233) (lf 14563844233)) (node (lf 34638576115755) (lf 1116998268757901376) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564942040) (lf 1130494776270176282) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473729) (lf 792727002838024212) (lf 3473729) (lf 3473729))) (node (node (lf 4228112411) (lf 94566456066088) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8486484170782192386124) (lf 5033730115) (lf 5033730115)) (node (lf 1040491) (lf 1130512369530224682) (lf 1040491) (lf 1040491)) (node (lf 3424627) (lf 891813891624452122) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064116) (lf 118760007925822) (lf 9740205138888510980100)) (node (lf 88859811084653856798556166) (lf 1035922479141011500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1117015861346893920) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105589) (lf 8191020976244990836744) (lf 2105589) (lf 2105589))) (node (node (lf 11879587985) (lf 119852807913483) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 123153758814260) (lf 11879702695) (lf 11879702695)) (node (lf 50033349713947) (lf 138001058463756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 8412490002516081475612) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 1116998268758081600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 138000521756704) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 8191246162823429537812) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 105560230330408) (lf 1318945) (lf 1318945)) (node (lf 42336097181763) (lf 136347495612500) (lf 42336097181763) (lf 42336097181763)) (node (lf 1007667) (lf 138001998282822) (lf 1007667) (lf 1007667)) (node (lf 3473789) (lf 855780696961564704) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 891813892027105312) (lf 286725)) (node (lf 10625756950164884652048) (lf 1008916274136809512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 119853881704532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023669) (lf 16846094512) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 5771788299) (lf 909835988191756358) (lf 1138699)) (node (lf 15503515811) (lf 981879283881033772) (lf 15503515811) (lf 15503515811)) (node (lf 981896882577490058) (lf 1117019159479009382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007261) (lf 7305586267904576503816) (lf 2007261) (lf 2007261))) (node (node (lf 5570207763) (lf 136348502523988) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783085) (lf 126450951569460) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825607806998102042) (lf 134704671064076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211553) (lf 8191048000041778364428) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 1116978477548339228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 8486421118188385828936) (lf 12953559197) (lf 12953559197)) (node (lf 1603345245797105700) (lf 1130507970812559392) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3244369) (lf 828747003898052630) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 918820090991050763) (lf 855785095276511268) (lf 1204359)) (node (lf 15100813457) (lf 123151745466408) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 136347898544212) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007157) (lf 16443572408) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 981886979388424203) (lf 127556637884486) (lf 95118293082253)) (node (lf 102815948431523) (lf 102263037575220) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097464460) (lf 675614719150833672) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 1008926169741606923) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 1035930175722405946) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832738461) (lf 1103490770289606676) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 118759068106764) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 1026906483659030556) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575599) (lf 981894677043822664) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643239) (lf 1130507971080994852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 891813891356016662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 94560953106443) (lf 882806693175001126) (lf 2483134469)) (node (lf 11476983971) (lf 125352782102568) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 126450951569494) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 134705745281094) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 1035933476472012864) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 112155823800372) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1103486371437723656) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 972885280778911752) (lf 3326217) (lf 3326217))) (node (node (lf 14563860629) (lf 123154631475296) (lf 14563860629) (lf 14563860629)) (node (lf 855785096216887446) (lf 7527172407557188288576) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123160269373598) (lf 1103486372377247766) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473723) (lf 1044917586854330388) (lf 3473723) (lf 3473723))) (node (node (lf 8117288054694580748428) (lf 9150620974244193681436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 112157300260940) (lf 106115288670369) (lf 106115288670369)) (node (lf 136355080093896) (lf 1130512369261789222) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506533) (lf 7305631313796454940698) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 900814492534374444) (lf 127555161374762) (lf 73735)) (node (lf 88255274378863047984037892) (lf 864785692092792876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874296258696) (lf 1117012562409242714) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1040507) (lf 5534689829625983565832) (lf 1040507) (lf 1040507))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 7114244148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 1103469879031496716) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))) (node (node (lf 14564139145) (lf 136347898544139) (lf 14564139145) (lf 14564139145)) (node (lf 11585104751532957909018) (lf 105561572687936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214430691488) (lf 1130507970409906202) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195205) (lf 882802293920530452) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 123151745187880) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 9150593979034708475980) (lf 13356277955) (lf 13356277955)) (node (lf 8523702375) (lf 138004279935018) (lf 8523702375) (lf 8523702375)) (node (lf 3424633) (lf 8191210137324945391642) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 112159246352395) (lf 7305793446681575456800) (lf 286731)) (node (lf 10625756967207516209168) (lf 112155823800360) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840311491) (lf 1035951066443415636) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007219) (lf 16846225584) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 126452897726516) (lf 122060287639646) (lf 614411)) (node (lf 162730472685604) (lf 8486511174787770613804) (lf 162730472685604) (lf 162730472685604)) (node (lf 5167996941) (lf 137998776573974) (lf 5167996941) (lf 5167996941)) (node (lf 1810621) (lf 828747002958528520) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 119855827861590) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 136347898544180) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245001371) (lf 1130485979774369812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 1044925282898968588) (lf 3195173) (lf 3195173))) (node (node (lf 120409073885339) (lf 837755299711893532) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 1008916274136907848) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307766132933) (lf 1130514567882424352) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 792721505414021142) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 85767678558219) (lf 118759605174308) (lf 1335435)) (node (lf 2617548835) (lf 136347495612456) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504451858438) (lf 119853881704534) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 958517) (lf 1130514569895690302) (lf 958517) (lf 958517))) (node (node (lf 112711552835717) (lf 102261695397895) (lf 127558248497246) (lf 112711552835717)) (node (lf 837765199746654346) (lf 1026926274868150324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1130491476527284232) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 882802293115224072) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 1117012562409111563) (lf 85771907383428) (lf 85771907383428)) (node (lf 1387172460461588500) (lf 981886980462428218) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701911) (lf 134705744871444) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 909828289194442764) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 8265123215508996046876) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 1008916274808094792) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805189808295) (lf 1103503965503078436) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244383) (lf 7305793441184017317910) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9463472261) (lf 9060384808) (lf 999900283486847014) (lf 9463472261)) (node (lf 15235113123) (lf 136347898544168) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 8456585302) (lf 128106595147973) (lf 128106595147973)) (node (lf 206716307161204) (lf 122060287156318) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 105562176995392) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 1117004865827602484) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 1130512367248523272) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 8191246156226359771144) (lf 3293453) (lf 3293453))) (node (node (lf 12416376969) (lf 125352782102539) (lf 12416376969) (lf 12416376969)) (node (lf 1107989974287171734) (lf 918839882737614912) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 7305631310497920057364) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615890572) (lf 1116978477951549468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545776) (lf 1008918473160179788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181262891) (lf 1103503965637296166) (lf 7181262891) (lf 7181262891)) (node (lf 3457387) (lf 828755800259641370) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 94567060553772) (lf 107764488994884) (lf 1122439)) (node (lf 125355869642914) (lf 900814491930394668) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 1026943867457142880) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056411) (lf 792714907404632072) (lf 2056411) (lf 2056411))) (node (node (lf 139273) (lf 981896874993221643) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 119853881704500) (lf 3154468903) (lf 3154468903)) (node (lf 15101272265) (lf 1103473177566429196) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231))) (node (node (lf 972878684649324680) (lf 900805692213231644) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276699) (lf 9150566950839874437184) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 882806691967041556) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 136347495333928) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1117004865827848268) (lf 13624729795) (lf 13624729795)) (node (lf 958547) (lf 134702926528574) (lf 958547) (lf 958547)) (node (lf 3539321) (lf 7305649331493499338784) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 85764591550475) (lf 1044943975939096608) (lf 548899)) (node (lf 12953329823) (lf 112158642372648) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 1035953265466703956) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023603) (lf 134703463465030) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 136347495333899) (lf 891820490707484740) (lf 1663115)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 137999850315814) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523604031) (lf 828750301493461000) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161207443) (lf 125353386082390) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8486421110491804434490) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1103473178103300116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 7010528436916257636364) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539944263818) (lf 9150449837458353291292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956063) (lf 1117002666804412488) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003056068993060733092) (lf 1130494776941264932) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 828753600967917590) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 1044946175230820388) (lf 1597603)) (node (lf 3422871587) (lf 119855223881768) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 1035951066443415638) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523817079) (lf 1103490773510832196) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 102263642112058) (lf 999917877820375110) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 109956800512052) (lf 24741897609229) (lf 24741897609229)) (node (lf 630857) (lf 1130494775062216712) (lf 630857) (lf 630857)) (node (lf 3449251) (lf 855785093397463048) (lf 3449251) (lf 3449251))) (node (node (lf 1252047977422446598) (lf 1026943869403299936) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 16577454265) (lf 1026922976736215098) (lf 16577454265) (lf 16577454265)) (node (lf 12913153249393756520478) (lf 1103472078725873686) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3391797) (lf 1044942875085275148) (lf 3391797) (lf 3391797))) (node (node (lf 103914386186381) (lf 8412724189696705167388) (lf 103914386186381) (lf 103914386186381)) (node (lf 21475368992) (lf 1035937872572366920) (lf 21475368992) (lf 21475368992)) (node (lf 1108012517094375590) (lf 138000521805862) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375457) (lf 1044943975268007958) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 126452897726504) (lf 972886382303821862) (lf 10000375941)) (node (lf 55528894275619) (lf 981879282806980652) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147913) (lf 1008926170412744794) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303956185305) (lf 5460866824533992112136) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302663) (lf 109960223178824) (lf 1302663) (lf 1302663)) (node (lf 130304007577765) (lf 125351037141044) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308434414017740820) (lf 1130525561388253192) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 127557845450760) (lf 3244303) (lf 3244303))) (node (node (lf 12416458901) (lf 126452293746699) (lf 12416458901) (lf 12416458901)) (node (lf 2039993) (lf 9150503900445091135552) (lf 2039993) (lf 2039993)) (node (lf 141302345490649) (lf 134705744887830) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 828753600833699860) (lf 3375425) (lf 3375425))) (node (node (lf 4228128799) (lf 1008900880973791272) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 112158642454604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906480301) (lf 138001058709546) (lf 15906480301) (lf 15906480301)) (node (lf 3309935) (lf 891809493577941018) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 102263641554996) (lf 122058140155998) (lf 1122313)) (node (lf 1368103) (lf 1116987273641623596) (lf 1368103) (lf 1368103)) (node (lf 12175328519691929477130) (lf 1035951068054077536) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2056429) (lf 7305577260705321746440) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 112158642372619) (lf 11879456909) (lf 11879456909)) (node (lf 385063) (lf 1035951066443415604) (lf 385063) (lf 385063)) (node (lf 1794139) (lf 134701986709516) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 792716007184711692) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 1116978477548240924) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 1008911876761583680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181459491) (lf 1130493677161185312) (lf 7181459491) (lf 7181459491)) (node (lf 3162443) (lf 8191237155624174780436) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 1116994970222805032) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 125351037157460) (lf 15235375299) (lf 15235375299)) (node (lf 974899) (lf 138001864065092) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 8191102054232423186464) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 837755296490422283) (lf 101166882258980) (lf 1204357)) (node (lf 15100813469) (lf 126450682986536) (lf 15100813469) (lf 15100813469)) (node (lf 1026930679425286276) (lf 126450951569492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859795) (lf 14497022075) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 900822184887795723) (lf 127556503666756) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 94566456573996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 138003608412254) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248821441) (lf 1044923083607244808) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 136348502523990) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1026922976333430842) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 138000521658388) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 101166882062348) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236565) (lf 918820093004709916) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832476190) (lf 1026930672914841672) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913024071) (lf 138000521789476) (lf 6913024071) (lf 6913024071)) (node (lf 3490135) (lf 882802294054748182) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 1116978478555529244) (lf 891809494383247398) (lf 1409359877)) (node (lf 11208532131) (lf 1117015860944044072) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 1035953265466703958) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523800663) (lf 134705745264708) (lf 8523800663) (lf 8523800663))) (node (node (lf 253969) (lf 105558753935371) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 1035937872303685684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 598033) (lf 96766151057416) (lf 598033) (lf 598033)) (node (lf 3211529) (lf 118759604944904) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 1117015861950873696) (lf 10671546515) (lf 10671546515)) (node (lf 12819259543) (lf 1035930177333149754) (lf 12819259543) (lf 12819259543)) (node (lf 123710025195727) (lf 134701986791446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 999917873928060940) (lf 3522869) (lf 3522869))) (node (node (lf 121506840682637) (lf 1008892086894460956) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 1117002667207360584) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899593) (lf 138001058676774) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 1044957169407737878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 855780697632653354) (lf 13221666949)) (node (lf 55528894308389) (lf 94566456131628) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906121) (lf 9150612001129799385178) (lf 128107668906121) (lf 128107668906121)) (node (lf 9445854497302812229816) (lf 792710509358055432) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695903) (lf 1026930672914726923) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 119852807929908) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 1130484879725854732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 14564139157) (lf 136348770959466) (lf 14564139157) (lf 14564139157)) (node (lf 34638576115739) (lf 105561572671552) (lf 34638576115739) (lf 34638576115739)) (node (lf 1013431976714764448) (lf 765696607303057434) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506497) (lf 7305676346494193844244) (lf 3506497) (lf 3506497))) (node (node (lf 6375596059) (lf 105557411659816) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 981896876067078220) (lf 5033746499) (lf 5033746499)) (node (lf 876591) (lf 1130514568553513002) (lf 876591) (lf 876591)) (node (lf 3506547) (lf 909828290133966874) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760605864921497911300) (lf 109955995041803) (lf 127556100948030) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 94565114232876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 120410416439491) (lf 1035953267077333092) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105581) (lf 1044916486537379848) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 123154362794068) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 1035953265466703924) (lf 12819243183) (lf 12819243183)) (node (lf 12765696389844703002698) (lf 1130507969470382092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3473693) (lf 828747003226963980) (lf 3473693) (lf 3473693))) (node (node (lf 50031738707987) (lf 9150359765465805717532) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559227) (lf 105561572851776) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 134702523744288) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 1044943975133790228) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293663) (lf 1116998268757737512) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 8456421460) (lf 46734412161093) (lf 46734412161093)) (node (lf 811091) (lf 134703731834954) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 882802294725836832) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 118759605141536) (lf 548869)) (node (lf 10625756967207516225564) (lf 1026930672914726952) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 97926681079912863791333380) (lf 1117012562409111636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056437) (lf 138003608895582) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 119855827861556) (lf 118760544796742) (lf 106507)) (node (lf 15503581351) (lf 9150566939844758159404) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 1117019159881777254) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007229) (lf 972859992011096072) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 136347495596043) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 126452293746740) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 1103503963892465676) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244321) (lf 792721504742932492) (lf 3244321) (lf 3244321))) (node (node (lf 102815008792731) (lf 7379535384781250838556) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 918844282260521032) (lf 12684992669) (lf 12684992669)) (node (lf 13134604253569890156580) (lf 1103489671583268896) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260753) (lf 7010456384819777716246) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 85770967351324) (lf 882806693040783396) (lf 1335431)) (node (lf 15101075617) (lf 125351037157416) (lf 15101075617) (lf 15101075617)) (node (lf 56630687883331) (lf 1008926169741606998) (lf 56630687883331) (lf 56630687883331)) (node (lf 991349) (lf 16846225592) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 1008908580172857402) (lf 127556906319946) (lf 112710479126669)) (node (lf 102816082649251) (lf 900825483422728244) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 1130485978969063432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3219847) (lf 1044926382142177288) (lf 3219847) (lf 3219847))) (node (node (lf 10182981046450943836164) (lf 1035947770123173978) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 102261695627322) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 127555161128972) (lf 3375405) (lf 3375405))) (node (node (lf 1279038238836817932) (lf 1035913683047989276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 981894678385999944) (lf 12953575583) (lf 12953575583)) (node (lf 135805324288199) (lf 1130511269615927332) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 118759605059606) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 109960223064104) (lf 891813892429758502) (lf 4630618117)) (node (lf 12013854883) (lf 126452293746728) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 1117019159478976598) (lf 4899528713) (lf 4899528713)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 105562176831552) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 112155958018100) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 1130507969201946632) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 1044942874816839688) (lf 3178765) (lf 3178765))) (node (node (lf 10805764233) (lf 125351439925259) (lf 10805764233) (lf 10805764233)) (node (lf 1107989974287270054) (lf 900825484228100160) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008928926708908190) (lf 1130507970141470742) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 828747003763834900) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939732) (lf 1035913684658733084) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695665) (lf 1117004865827668044) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080077512) (lf 1130514568285077542) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539301) (lf 792724804217389082) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 94563771711499) (lf 909828291207708714) (lf 188423)) (node (lf 125905692565667) (lf 8412580083304722071596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874296242312) (lf 119855224012890) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1007723) (lf 5903624711100845686792) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 109960223506504) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 136347495612468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672326) (lf 1130491476795719692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 828750302433935496) (lf 136348771008632) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11585104751532957843482) (lf 8265123235300205346880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859683) (lf 1130511268944838682) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 891809493175287828) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 125351036878888) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1008918475173527628) (lf 13624713411) (lf 13624713411)) (node (lf 8523702319) (lf 16443179184) (lf 8523702319) (lf 8523702319)) (node (lf 3449251) (lf 7305793443383040573466) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 9060401163) (lf 1044942876427452448) (lf 548875)) (node (lf 10805829789) (lf 1008918473160097832) (lf 10805829789) (lf 10805829789)) (node (lf 125907840344261) (lf 123152416637012) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056439) (lf 138001461477438) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 7113965575) (lf 15571026096) (lf 1155211)) (node (lf 1333088032240467976) (lf 1008900881645305900) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5167947789) (lf 137999045009434) (lf 5167947789) (lf 5167947789)) (node (lf 9445858999802391134396) (lf 7305604282303086018568) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14161191059) (lf 119852807929867) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 864793390150582330) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 1130488178797658132) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 828753600296828940) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 9150422815860589019164) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 1026930672914825288) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474179749) (lf 134704671227936) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 7010483406417541988374) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 981870486713761803) (lf 999900283352629284) (lf 1597579)) (node (lf 2885984291) (lf 8456421416) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 1117012562409111638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040053) (lf 134704671473726) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 102261695397899) (lf 127557845893182) (lf 112711552966797)) (node (lf 837764100167843978) (lf 105560230330420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 1103472077786349576) (lf 14966972615) (lf 14966972615)) (node (lf 3285391) (lf 891809492369981448) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 119855828156506) (lf 1237015) (lf 1237015)) (node (lf 12416606375) (lf 981886981804605498) (lf 12416606375) (lf 12416606375)) (node (lf 69825498701855) (lf 138004279754772) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506477) (lf 127555697999884) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 981870487788011548) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1008916276150272072) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963206) (lf 1130525563267301412) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3277151) (lf 1044942875756363798) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 123154362794024) (lf 127555698212902) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 864785690750517292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 136347898544214) (lf 110514274869385) (lf 110514274869385)) (node (lf 25233924212) (lf 134705074339934) (lf 25233924212) (lf 25233924212))) (node (node (lf 1302667) (lf 105561572507659) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 112158642372660) (lf 130303739125901) (lf 130303739125901)) (node (lf 119860928987282) (lf 1130514566271811592) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326221) (lf 1044943974328483848) (lf 3326221) (lf 3326221))) (node (node (lf 14563860617) (lf 126450951569419) (lf 14563860617) (lf 14563860617)) (node (lf 1107989973884518550) (lf 8412634137495366893632) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510338081) (lf 1130514567211335702) (lf 6510338081) (lf 6510338081)) (node (lf 3277119) (lf 828752501322055700) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 1035940071327055948) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13355992207350703931434) (lf 1130525563401519142) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506539) (lf 972870988335497242) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1237127) (lf 94565113888779) (lf 108864000622662) (lf 1237127)) (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 9150612004428334268512) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056379) (lf 828743704423596040) (lf 2056379) (lf 2056379))) (node (node (lf 270353) (lf 1026932871938015243) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 1117012562409111604) (lf 4228243499) (lf 4228243499)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 972858892767887372) (lf 3162395) (lf 3162395))) (node (node (lf 972878685320429704) (lf 85767544438812) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911211163) (lf 981890280339488832) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 138003206062106) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 891813891221798932) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 8456142888) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 112158642618444) (lf 14161600707) (lf 14161600707)) (node (lf 1007735) (lf 138001461411902) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 1044925284241145888) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704900767711243) (lf 999917875270238240) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 119852807913512) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878649893058) (lf 125351439925332) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056419) (lf 138001998348358) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 9060728884) (lf 909834889216999492) (lf 1155085)) (node (lf 58827026571307) (lf 1026915281496997932) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 138000118751274) (lf 112713566560397) (lf 112713566560397)) (node (lf 14093884496544902398014) (lf 7231844327605877866504) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 126452897726550) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 918836585679126586) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 1130494775867523092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 9150485866255372320796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893935505438) (lf 109959619182664) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074083391570215076) (lf 1130496975964553252) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 8191102048734865047574) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 85770967531548) (lf 999917875538673700) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 1026943867054456872) (lf 6644097059) (lf 6644097059)) (node (lf 927851487757353094) (lf 123152416637014) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121147495) (lf 1130512371275055172) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 102263037575179) (lf 127557845958726) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 981894675969933364) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 794701) (lf 1103475376321282056) (lf 794701) (lf 794701)) (node (lf 3514795) (lf 882806691161735176) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 1035951068658057312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416508055) (lf 9150611983537613340730) (lf 12416508055) (lf 12416508055)) (node (lf 12913288357932669026334) (lf 1130493676490096662) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3424565) (lf 972886380558991372) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230797) (lf 8486511165991677591580) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 1035937873914544200) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 101166210785318) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408225) (lf 1044946174291296278) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 9060565032) (lf 1044943976341749798) (lf 11074117765)) (node (lf 29140078370853) (lf 1008900880973856812) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 9150593986731289870426) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303956054201) (lf 5682227753418909384712) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1433735) (lf 981894675969933323) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 7114227764) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531287650685190164) (lf 134705744773128) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 14563942549) (lf 136347495776263) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 1035933474257272896) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 1130491477735243802) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 7305658332095684329492) (lf 3408193) (lf 3408193))) (node (node (lf 6375612447) (lf 94565113888808) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 130307430383788) (lf 1130507971483648042) (lf 130307430383788) (lf 130307430383788)) (node (lf 3482023) (lf 118759068221466) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 102258474123275) (lf 15570763952) (lf 40134926016521)) (node (lf 56628003282983) (lf 94566456393772) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328519691862294538) (lf 1117015860944126048) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056413) (lf 7453151213295266594824) (lf 2056413) (lf 2056413))) (node (node (lf 10805715081) (lf 9060401236) (lf 10805715081) (lf 10805715081)) (node (lf 516143) (lf 123152416636980) (lf 516143) (lf 516143)) (node (lf 52232909905947) (lf 138000521592844) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 7305586270103599759372) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 85770363011100) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 1008911878103760960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504023779) (lf 1130494776672829472) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7453376399873705295892) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 1026926274868150312) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 126450683002964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007715) (lf 134703463399494) (lf 1007715) (lf 1007715)) (node (lf 3416479) (lf 792727003643330592) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 864776894657298443) (lf 891809494249029668) (lf 1335429)) (node (lf 106113677893777) (lf 7114227752) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878448541828) (lf 126452293746772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859763) (lf 16846094520) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 102260219002891) (lf 909835988728627270) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1116987274044571692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472097464516) (lf 1130480481410842632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303889002688) (lf 828752500516749320) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46732801122323) (lf 136347495612427) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466515) (lf 102261695610938) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 138001058529300) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 855780695619387404) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 109958277021768) (lf 12953575611) (lf 12953575611)) (node (lf 7986798663) (lf 134702523777060) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 891809493309505558) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 1116978477548142603) (lf 118759068319782) (lf 2483101701)) (node (lf 11476967587) (lf 123153758814248) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 125351439925334) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798679) (lf 138004280148036) (lf 7986798679) (lf 7986798679))) (node (node (lf 253963) (lf 105562176667712) (lf 253963) (lf 253963)) (node (lf 164929764360204) (lf 109958276907060) (lf 164929764360204) (lf 164929764360204)) (node (lf 1513262256455483408) (lf 138000521560072) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 10805764245) (lf 1117015860944044043) (lf 10805764245) (lf 10805764245)) (node (lf 12013854871) (lf 1116994970223198266) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195679) (lf 138000521674774) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359035) (lf 127557845483532) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 9150611967044938924060) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744817) (lf 1008918473160163404) (lf 141300197744817) (lf 141300197744817)) (node (lf 136355080093924) (lf 1130507971215212582) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 6272613645666841002010) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 9060728872) (lf 891809494651682858) (lf 13221798021)) (node (lf 55528894341157) (lf 7379535393577343860780) (lf 55528894341157) (lf 55528894341157)) (node (lf 972888033719779464) (lf 1026940570264436826) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9187586568371679461560) (lf 828739306377019400) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 123151745466420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317907527) (lf 1130485979237498892) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 12416458889) (lf 9060728938) (lf 12416458889) (lf 12416458889)) (node (lf 34638576050203) (lf 1008911876090413120) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005191840) (lf 1130496975293464602) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522881) (lf 8191120062033862934548) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 109955995041832) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 9150566957436944203852) (lf 6644359235) (lf 6644359235)) (node (lf 1040487) (lf 138003206193194) (lf 1040487) (lf 1040487)) (node (lf 3252619) (lf 999900282681540634) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490004101) (lf 9060384820) (lf 891820490170613828) (lf 13490004101)) (node (lf 10847144907794660253702) (lf 1116987273641639980) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8043708269824413548682) (lf 1117018059967381604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105565) (lf 792716006916276232) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 125353386082388) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 125351439925300) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002650) (lf 1103490769752735756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490077) (lf 7010456379322219577356) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 981870486713958428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 1116998269160849472) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 101165808181280) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 999917874464931860) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293661) (lf 105561572507688) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 1008926169741606996) (lf 55530505183301) (lf 55530505183301)) (node (lf 811059) (lf 138002266718282) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 891809493980594208) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p34303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f608581af032d27ae1b2831713d51b7e36f87f10d7948ee6af85cd1ad9456606480f722b115162a28ca8a39b041c09b51af80ce378c6ed91cd03c246ba91cc0f123f948de085917ca46b08f4135515d8192033c8ae5233a46648d466e819d19c548d60d1819f1a1d48ce6888d570342339a918c66f246109263168248a4630d441d64249862e092290ad2151a620744699522f839e35e40e881d31abe474c69d522d8262041c07f8d0ea4570a74914c0c3231a1c7a913c66d1bba44646ed52258466168414052238fbe1c4a910c1311a75487e38386bf8fbe1afa90ec66d199e446466651e18cde0214044808b1ab636c40f791e0a437019c098413780ce030c8df8136a42f03f4083921684930c9c1248364a433200c39f5217a2fa356a90ac1d303b2355a8bfc61b0c1e45fc1a552139b8e168472052118fe21b22907c66d1ab635b42d091191ad54366301867121b21f6235cc6b90d2d483631386b92299482e2ef92098bb2319a903c057016148163f8871ea37b46f4389520384460f528f5c06923d5480625791e6a3ff1b443f786c6a3fb023c02680b0a3f719bc59e85db167546e633c8677028e1da60a081c68e1f19e433b804d009e072a351c03b0d6201f413d86bb002a1a8c3b4842a8d671dcc06186b30db51ac638787170d461ac435d877123711aae35591f98daa030a8fbc0c30da21b5435186ab0d761db48dcd1b900f947d6061842b0daa47ce3ef876ca3e301a40358dc4a3df08ac15851ed8666388a8f5c23304f547a61ee84e1085d479e336854aa3cb168421551e38cde02240458d611ba647868a9830123bf00c415851dd80d219bc13c91650456374c8edc301056147668d08d7aa2c707440e98d6122c634fa8ebcdff223237ea8eac5cd07ba13e423b51d38122458a8e8d1191c85473e3738130a39b03f4083917d1abd472e08391c2a39301e40018130a38f0cc46f551c5a37e030a8e1c6af018547063ef86e6a37f1b9c8dec7df0da91abe35786d6a37707640ee8d52a373001c21551b78b9a353a8dac0890116357a8d9c7ef0dc51a9e03386a6a36301e40619161a2c21aea8d7c4e1026d46b61988dd48deb1f4c37a4da79b4e32c42228da8a35719bc12282b0a3530ebc10151a7a3221c0a357c6af0dd204c28d2d171018545d68ba870ea347076409851a1835a46128cfc5b904e146763f7870ea3371fc437851998cf219d433782e505d2024c1809194a32f0ba48cac23f0561464e256854aa3231fbc3b4518f80d6077406186d10daa1a8c35587810eda12fc2948428a31b1fc4369518b83d219bc17e83bd075946263818204a2e345c436c51598cf219cc3379158a30f19bc1d683af0406030c8b08702a30b19bc3369183812206528c0c61b0c1e01bc038834aa2ff19bc0f483bb07591a9e08380c30da21b4c36a86a30d4e1aac38186f10dce08140c08529026545f60f79152a2f71ba43e98714a2f304c403c91778dc645d63f786baa2e71fc436f4273812609ca87dc09521f545c613c916f8d621c5a3e4c7f70f9145b617e916b81ea0c328b4c71701861ac436c51638cde19b48b1427386020ab2136c26d003e09ca8b3c09122c545961198278a2c704440cc51618fde1b428afc6a70da603bc061515d80aa02c28adc06d0cf219cc337808302ca05840649159819603e41ea83aca2af01cc1f2843a900300d413546b990021ae43f9c7f30ce1455607c830ca2a719bc3369151812206628a7c4af0a951cce06e83ac84931ccc39f4247848e09243115127870a149489346b78d6e1faa8a6c6352265452e3f191498fee1cd235ac7e50d6a1d641d851478cd645168a286b50ff2189c33851458c72189c3f2864ca28718ac26184d2a28318fc21284e6a27f07dc1d6913d81be152289dc643227318bc34d83530cb944d689a8550a26f1ae43aa47b98aa218ac26187b90f1e134a89ac78d0fee1eda899c6650d2d1cce4018732a2030ca439bc67122021cda3c7c7e70f1d44c63c5879f90061e7a3edc6030f461f9c3ed512f8f161e5e4018796a25b19bc1ba837706420aaa895c7e70e6d44a629280a704420722893c21f014e0722892c3850d1d448e17f82aaa2431f943f387b8a23f18ac26184d0a23b007401984188483090411f9116a2370dd488b8093047e0c0415550e587da439288cc09509560fb424343798cde0dfc1bc51178cde0de288ac0c9019a150a3a5c7ef0e95444e1c1868ea22301cc21b510f8ede44363e986e8a21710e4884c5a30b4e188a883c0d301b200da882c6290b12440e33887c122031f9c3fc42438482090c31150ff80e612ac21b50fd812a335487dc4ad090d43e60f58542a1ef190432f50f5806604b23d5c7ef0f5543ce29084a88cc318bc33050f1862243be06d8228a1db01b407c8082a1d701b422d8082a1d303ec1e28310a1cf12fc3b487ef0f01439604a84ab08fd151666784f919a915062a280dd0a81438e33883b10fea1fdc3ab50e18a4a0e1c34750df8a4a1a3a86ec66908da13f486dc6710f3e436640187f2a1af091415450d58c4e192c2c287e30f7f1fdc3df50d38cd2434615c90cf8ce21cb43eb87faa19b148434750cb8cd211b428150c9821e04640e350c790062002862c6270c721932861c11903254306313864ea17f189c32685f5064d42f63348529098e13f2324c6270c91) (ReplayFast.packedGroup 6 0x19bc0ca91531476042c0e682cb15460d3c91882eb1b6a35ec6e982331aa12a8e34b83bb0e460c9432789eb0e6a1cfc3f487d70e3627ee13a828c93d7474c04886790c36183c33a81e5234249644f583488e7f189c8cc464d8d2e1c8c048864d03ca454c8d0803113f519361928c930e46474c34b864f077601d430d860f0e6a49ec31a8aa3069e09d4326873f0fd12a8e33c867503de48c418082fd05c11a5e192872300ea2a8c34b927b06a237ac0f7923105fa36726f5d1d30c36183c1a78d9d161f024433c86770cda19bc17d8309019203d40ca8aafa2a6042c0e646978e46474c1928aa3012219b430d860f0cde07940ca821b04322abc1a786971b392abe8c58d9c95471c8c3f2826b23a6186c3078031047a45f41a747e5812219e433b866d0cde007402d8057032e06640f281cc8c9f2c2c391864f03ca454c01891a10cde2d0419291d30122186c30787e5153a27ec551916306912a8e33c861b0c1e198c33a8249071627ae1a7926505ca03ec1e289828fcb07948a9801d0062474c30d860f056609ac6ce918b01f60d241a783510d2f0bec18443258e4602441dd8251064a193c0f29153234200c44fd8b0b04ae2a72192c6970c4e1c8c03a866f23321f943f3875913d60c9493d835115462abc534c391076127ae1dd86970c4e46643f287e70eb2094439191d3012207ec0f289eb22a6468401889fb248629a412b83b5155e49041e28dd294d31c8c048825103ca46848a9803113f619bc8e989eb0cc62964530926d06a229a234bc3bb04a21c8c8e980910cc619bc39a81fb03ca454c8d0803113d61a5c12b89fb153a298454d926d06a629a24fdc6790cea19bc17482e70e830be415846978cc619bc5858b09154627ec1a98aaf076a0e443ab875f0fee1d843a0880b06ca17d434b49eb8c36183c1a4918b1bd51cd639180750e6a49ec1aa8b088e6b193c391807524f60d541a886630cde2dec9368b3e864b0eec12b82510e4601d493d83510c5a193c8e980910cf2186c30786750cde466439a87e5062e0c943f38b0f14c21d641d8838b069e499493e82e7247a346a39ac3bb0c5a1c8c03a927b0c9e46643f287e70eb21f8c3fb87410e6a095c129825106a201948e980910c36183c337832913d603ac93c83b1071607541c98391249a0d3c457927d01861b543ef86e724ca34ec07f9220a4cb19bc932527d8cea19e493f52798cc619bc4648b0f06d20d94177829d03aa48a289bc7f116fb1b4c06149eb8e46474c331866f1a660ed407f88c9161e0da41b2927905de27aa327c3bb0e4601d493d866f16822c2c8e9861b0c1e49f41a78275062e18b432783270e721cfe3eb871b0519193e33183bb0e4601d493d866f16820d445be8b0b06aa322489b91d30c36183c93e834f062e19e433a825104ae493432788030e7e0da493fc29505c20b9c07a89828c9f18b43f0864ea26f0c5c89b527d8cc60e2c19881ef049248c414582fd1b6949ee8e9861b0c1e059c91b8348a4f307840ef914d06ca49de40292758fee1d02939c06501d6074c101813123821c1a938c0c9062149be33b866d0ce635be2b285409a1f03ec18846cf8f121d4c36747239ade1c8c687815d1ac548b61f28436a35735644c9c0f505a60c22391cd630e46058c6b7498385f60c42391cd631aae1c8c0ea921506663592391cd610cf219dc08e81c71ac60d444c19233240e356407a808f13263594937833705f634c48d5830900ce48b46af91b505661ba4177822f0fa61c8a937cd630776356c925828b029a32a24c9cd610cf219dc08e81c71ac60d444c19233240e356407a833106660bf46ad8d31061201a4116922d05660b143748d5f236a1f4c17687238e460a724c1c6630cde260c4c989cb131a49b618b8391226d481e04780f505a6481a935d18b1ac149a61138564a4cf49743ac5265848a0bfc15852638a9a1502930c6951aa5192e325925f8ce21f8c3fb87f4a4a31f5c38d51618186458403d51e38cf219cc0a1813f079d1ade35b8792a24344842a851998c6a192a8b1c1e9231645f48d08031003a46641354d51a3c6458c6e98cbf053a03ac9144a3b812219b43378199032a19e433b8031003a042c13582d3039928ce40287a18fee1e824fdc66d15da14c457249eb853a04c48e08720877719bc4f589f3077627ec525839103f60ecc9288756877727ac6a88a331aca0eec6b14a339aa227ac0fd866d1466292c42d86630cde07940ca8223147614ac2a8852b0f6e1eec3fb87bd0f42202427f85f30d2d35466a8812f13d607ec337866d1466292c42d861b0c1e0e2c1a48353078a292431386351ac207940ca8223147614ac2a891210c9949763f387e4a4b71b6406152559aca474c6a34d5193d649540a4925513d6058c6a85259a31646624f5c66f13e6292c33c867313d60e2c1c889fb24af0d441e752559a8628ae8e98d6293d719bc4f9866d1466292c3318a2b0c7a14c434b88050fee1d044f5478d8fee1e32928c7f70e824942929c62d062e0ca2928c66f13e6198c4f5524f890e38b2926c66f14c22a741c88a68a497186c307834ea4930ee46b1513786ca0ec489b873ea48f18f42968696a48b0c5c1935243812219bc15782ad0062036c8a95241878a468467b82b51b39474e0f691d2a47b0244336866f247948fe048866d0cde00ec01e8cfd1a46)) (q (ReplayFast.packedGroup 6 0x10ac3b5876d0fe21f7c35286d5002e030c08080eb1a1a34cc0aa8d42a39f186c30781f703ea0d3a8cac0db019e19bc1158233056234ea14bd19501b604bc14b917f0192036c6c092831af547260f581f71b0946ae21c844100f9369e1c5834e99f708cc1af86e385660a6a14bccfb052e4654371921723c204246ad80eb039e036c0328d5124e61ba40cf87d319de1b5c94080c305e236c267dd195052e1b8c6da480187ca1062371c1090dc635846b183b91b4d1b8e0e780eb00ca02240838d5124e61b8c374819b033e1fbc3e98da70d761b5c8d48801077233ea8d4c065051600fc03c4cfb99f6481c6d05195825e492a6e0c107011237040bf51798882037406a8447089238ac9168e289b8319b437887f10e0a36569318204852f0ebc0758109039e032406d8065052e369c6ad80891aa21b8c37487ef0fa61b1c36b80c322f2365401f8db51b7a0c2494282b31b8233ba8bcc1091ab602241d780eb0192036c6da9207061233bc159914b807637026d3c1090192036c6d383111ac1369e0e78da701d601940448d510dc61ba43f787d30d761b5c3268cf7100200ec14580789b83067c04d4da781d6073c06480db00ca369c0448d510dd21f4c36b8dc105160c44400c1cf01b6452c6ce4297875e07ec08486790cee072414b8da7011219e433b81fb0212072403281cf1b4e35446e0828b0dce1f7c37981070336036c400818102fe13e48bc8d9d1c0e0a540fb9278a2f3036c94089931b5e365c0fb91951b49369e0758109039e036c6d386c305da35849408d5e9b4f042406d828b22f120060cd80eb0212073c032866d10021f4c37487091aa204d41028d6d0a9a44642a08d6b09c235c2400c1fb01d61b046d38800a2f346ac6b04da78dae19e433b81fb0212072407581cf01ba036c06780650cda19bc0208da70906125c05782ad1bb2452e17680c29b4f00fc06d8da69b8303ac0e782f50d85200633c8677021207240e380db00ca01d403c807b051620046d3cdab132637fa400c05501ba033c33691190906121c24b8da7015e200214bc6790cee07ec08481c9033603ac09781cf01ba033c032866d1ab602240838d510dc61b9c3f787df0d761bcc0c082971b8e446424184971b8a3704223804100f50a5e30d860f09f2373c0fb834e8213186c30791d303de0d3c8e481e503e249b494e81090cee19cc045808d1af2489c27085610a9e244a084d26d239207940f781cf00ca0a5c6eb8d7901d60bdc06186d502121f7c00191ce821347240f2926d1af203ac94e81cf0192036c06780650cda19bc36886d50fde1f7c36387030dce04c494380fd075e065c6e9819b06120424159809a852f03b48e481ef039e019414b8003247e04c417791c4852f03b48e481cf019e0194336866f052e065c07e81310dd21f4c36b929e852f079414b917903de0a5c688819b253a47240b9819503ca073c03280c30da21b5436b81090fde1f7c3e992a10e061b9c3a78299026a35ec6f782050a5a0e72688c2ef1bdd0a5e0cd929d039e019414b80ed253e04268e481e503de474c0e780650cda186c30786d10daa1b5c3f787df0fa61c0c3738131026a03fc0848d11251e0814296834906aa2bc4634862d0652452c8604d1199ce48f46884297833649b40b9819503ca073c032809701ca4a841598297056a030c36887ef0e0646a411e87e504d54a8607281cf00ca026c36487f10da64a7e17880c2a53b49b48e481e503e207bc0e780c901b6033c032866d0cde38c46c88de301d6022c17780c30da21b543f787df0d8e1c0c373928702620ebc07e800301fe381c0cb8d2b0612066c91e82b30136342294dc5cd1c8d4a6606e80cf00ca01d43368dab2232121c6d483d707ce13846d38428a52f111421552958b360a228e4d1d31a7e474c0f88d5303de351c8e48d3924da34ec17781e51a6603ac0e780650116030c36b87d30e9e4a4e0e780c901b61a54948c39b23df0ebc18851c983de474c30d860f04ea0d3a8bcc0eb1af5459606d80cf0cde459413c91ef1af11b0e03286c30f621c5c13c8011000a45e2361c0650d861bac8e451bda37a09fa947c7090dd2073c06780650cda19bc098813501fa14a40cb819b040935d66bc92411ae94a1e0e780cf00ca19b43378131040603f4943528d875e4a2e1598308a5134a0466f52878336065a8d4c1cf0192036c33c867505ce35d48d48308a32b041c0ec808b06be05fc6a891c10de5463600b80c3231a1a92392c7b10e4936763378d9d1ba6024c8ca5241847e49023b3c7df0ecd1dce3a98772a50b0bac07a92811b620bbc6df928387720c42940c08f0cde0b1415646f78ea21ec437b527fa3fe030a93ec057059608fc13546df807a0194075819d00f61b7c09252799ba60d7c6f7526d8126499292cd267076949360cd819f240e33ea920c66f01260b04157519986be05fa8b1c06501ca458a689c03b007a344c66e92071a39458e04d807b1bd71afc3654d51820e04c2551c35f053527ee263852909fd27ae2948c708c9f03ec32747358cde1c6e0f7869785fa0eb2327d1d30c36183c8c58983069d193606d92708777022c14d4325a4a21fa20cac72307760c94327869713d61cd48e9861b0c1e1cfc3f487d70e3606540f789fb069d0656391864d00ea1a5c4f5927b0566474c04880650cf219dc336861b0c1e) (ReplayFast.packedGroup 6 0x10a42228dd8a3ab365c0e7866d0da21fbc3818d491b2a47226a4c6d50fbe1b9c0e780651aa2473c14b80dd01b60354067866d1aa613e46a7848725560f9c6a451cf9b2e042414b926d236a073c032812f03e6473c6eb82f101861b4c3f88777258e475471652c782120a5c93691b5039e01946cb8dd705e2030c06e80db01aa033c33691e5890e4aac1f38e2882eb365c084829724da46d4336817902ea4b1c0fd81e703d24aa46a38dd709c20bc461685cd23c94b1e8e881f723a207cc14b926d0cda4af4962c2f11a76378c2708c2d0bce30c295ed1d103e60a5c198810924da46d40e7806501861b543ef86e71a864afc2708e22a3a3066c6cb928902120a5c93691b5039e01946eb8d8505e206740cf80c31a4633f4369920722ba1fc46d282b30d4a1c7c8e85261a36a19b433792bd165e06140839260a57b0d7c69d8de30d2a138429d529982120a5c93691b505360a7c1178daf0b9a4a626cbc0db052e4a241c5810924da46d40e7806505ee030c95c8d9703ce186c30790e906914ae614b810901ba036c06a80cf0cda4ad424392ab07ce359a6cbc109052e49b48da81cf00ca0bdc06186d70fa61ebc36a87df0dce365c6bc92b9255e4a766f186952539365e6cb8109052e49b48da81cf00ca0bdc06186d30fe21c7c37892890192036c1af817f00220a6c159830ca573042414b926d236a073c03282f701861b543ef86e70da21fbc3c080dd019e19b46bc8447255e378c27c854f1bba12fc24484829a3735e40ce8d1a9b2f4af4084829724da46d40e7806505ee030c36987f10e3e1bc46cb835f030a004414d82b32571365e0cd8109052e49b48da81cf00ca0bdc06186d10fde1aec9448d79088e067c67992071b2e00fc03d52bd852e49b408491b505ee073c03280c302f24a2436b87d30e9e4af2961c489097d4b0669d8cdf1a6e4574371c22f0dc54afe0328132a57b0bdc0e780c901b64af226fc4df21b14af68f78396a577032406d830ca573042414b926d236a073c03282f701861b5c3e9874f2512032406d8309075e0e5a946c29b251a0e5a95bc3af06114ad614b926d02124ace91d8194a563173423b52af82120a5c9368d5f039e01940fa92ad9aa234ea955c6d50fbe1db41eb803500ca111494a842aa553472471881e91b214a9e1988d42a54b1afc3c252a180ca4a82944c29725124a8e8e38deea5431384099910f08594a5e11d823921b111be177835f002600540c2846f05414a26084829724da46d46e982ef039e019406186d70fa61d3c36a87df0dce04246b08297039e01949448e0703ea354469f5289a4da374c916c2ef2459493e34a839ca3ef138434a8b2889c701948fb44db8d2a041c27c85c9030a14ec1ae84e309b643628f2c1cf0cda38b488c8e2b09c204da8e8c29724da375c08491b501ba033c032866d007e08bc00b829d07ae173492751cf9c6207d46a351ab8da2030a6bac3371c1d0a5e14b81f31aea459617a82f71b7d38ee14582789aeb03b414b81f3239e04246ba8dcf1c6235c48b28de306be38ea8d2d1d11c8d38ee8b28de3046604246b88089039e037406780650cda030c36986d50fe21f7c38f876d054217347239119090e390c1eb83e70b424a5c71d5165821235c404481cf01ba036c06a80cf00ca19bc1588035045608fc6d7828b007e4784061859b0b421b4472187ef229535d60768d7522ca46ac6da80db23ca46941458d9ca3cb036c1168d9ca34b073c0328089234946ae0848d60a2cb35d408491e51ac135d60768109039e037406780650cda35d40ca8d5b22ca46d46af923b0186173488c84870daa483c6b583d707ce1f7c6b3876d252d459608481cf01ba036c06a80cf00ca19bc1589281248200d41158ce31ab2021c01d828b01864784368859b0b421fbc6b5914b8d7646aa6bac0ed052e079c0e780650112030c36a87df0e2647948a58d771aea0a2c8b2514b81da073c032808901861b543ef876d23ca4a2436b87d30f5e1b443f786c7052e07cc06d80cf0cde4a8c34a92a109f2377415692810566452c68152a38112036c067866f1bae0ab494082b3229633f2950c1cf253b153c29b44d989be136486c528981ba036c06780650cda19bc2348487006a0f5c1f382b11bb236c49439226a3cb03b48f252878b424a5a8f2c0cf01ba19b414b81f303ce073c032808901861b4c3f887770dae1f4c3a79287090e0f5c88c86d50fbe1db49448d771b16111c8f25289a39e0a5c0f386730cee1584067866d01ba07cc0e780650112030c36987f10eee1b5c3e9874f250e120c24491190da21fbc3c0866f25121a541af928f8a9e2cca944ce2b0a9e111c25f52878112073c33686630cde48b464d8e2d09f217345968c6708ee4a161b092178d22485a916c695232b0d7c1ce4c8d8cda19bc6468d849a6317345964c8d9b1a0d7c2e684f916590a5e14b8109039e036c06780650cde34c469c8089232a323469d82b1006a08fc69b828b05ea48b48f080e5251234fa916c0dd01aa166c2d0843f1a9947868b4827a991b0a5c69c82ed239e354c0848d31011232340e780db00ca19b4331866f23c2353c27c85cd18ce2cb4348869506c2351c8bf8d3301d6030c36987f10eee11dc90bc3e107c643628f0d195021234c404481cf01ba033c032866d2232121c6a683d707ce16846a48041088a))) (q (q (ReplayFast.packedGroup 6 0x452e032866f012649941588dc7004e00d4115823f05ea36ac061828b007e1b448f087ef0b36452c909517189f203b40ee80890212019433780cd0962108c8b88ddd05e2030c36b87d30e9e46646e091b7a36e0eb28ddc3311c3146de70c83b91bfd466627c82f103ba0d7c34a8399075e0c446ff518f83ba48b28b8c0d309f2077404480650cde49941588dc7045608fc17a8dab01860a2c8b8515d80ca0f748ae517980ca4576223842a9b2b47b48dd4d2b8772388a14bc0650cde49941588dcf047e0bcc14b8dae9a4701943558d229a4f039467b4d2380ca1db421584451be9347e241848709120f5c2af4c8d800601ea371c06504560054119842b252a371a353d2271a76111c950455f811203b4223918e852f030c145803f0daa1afc03e410981da04220fcc66d1bae34ec6f184e10d2a30c20bac66f23ed0426084866d02ea07e46b59119256907e60ba8109052e49b48da81cf00ca157c0fc81e703d207ac68680c30da61b5c3f887d30de21c7c3bb87af0cda1a9c88c86630dc63234083818506be0d8464d8e311c5a1734958921718cd1a4634890d88dc719b43318c971bae489c69d8de30d2a136c63346a79a9a376c715810706be06120fcc55f02120a5c93691b5039e01940fc81f703ea343435386e31a3e44dc3784d1f8302060c083835f1a8d1b8e14b81f71a1a042493691b5039e019468f80c28d4f1a9c14b817503f207dc68681f50abe4a24084926d236a073c032866d01861b4436987ef0fe21aec378871f0eee1b8c88c8c8d020e06141af8e2d22f24ac468dc00700f532366a38d4f08de4ac2371ce2b06be1b8a353c29703f207dc68681f50d4d07e614b926d03f2343417891ac83f30a5c94481750abe042493691b5039e019406181f90662346c646866d2232042414b926d236a073c03280c30da61fc43bb86d10fde1aec2af8d2325623862691c0dd01aa01941eb8007086e110403d4d1b82ea385a646c29724da37520fcc6d70fa61ebc36987f10eee1c7c37891b5039e19b40fc8c8d030606040098d1b06be38ac88c92b11c59346e36b87d30f5e375c94e8d78991b073c06480cf0cda066c6468d1b1c56361488c819d033e38b46918cfd0b9a015423a84890165346e336866f06be1b8c5978b2d22321a5494d4c8d8cda375c6bc8d1b1bc61a5429b81ff23c62dba36dc6db0185157e0ba8109052e49b48da81cf00ca19b42af81e903d637046868d4901861b4c36b87f10fa61c7c3a78c8d22320d7c64e924f1c8d32761af86630cde173427c84fb16820a8464e8693252d32369368d4906be493c721455f852e157c0fb8c8d1a1b0bc493682f71bad3236646855f03ea07dc0ba8109052e49b48da81cf00ca19b406186d30fe21bc438f8d0d2232347c693817f0022041c8db82a09a4f157c6468d1f0da21fbc38181f7039e19b41af8d951b09347e36a87df0dce4aba686cd4d1bb638ac08391989a07110421b4c8d8abe07dc14b926d191a337e17b92c8991b157c0fa8179033605d49448109052e49b48da81cf0192033c032866d01861b4c36a87f10fbe1bc438f87770dce1a9c3719119191a47246c6846f0b9a11cc14f848901320acc05b8ce6991b05e40cd81f52512042414b926d236a073c032819d033e35446868cdf240e4b02371c19b1b1606740cf8d271a02481c8ae86e31b511a9e084829724da46d40e7806501861b543ef86e72559157e0ba8109052e49b48da81cf00ca35242af82f101861b543ef86e70d4e35446a946a7991a0a5c93681751a9204242af82f1236a073c33684f91a0644646c686a71a9d340e0ba8109052e49b48da81cf1b161a9c6a64c8d82120a5c93691b502ea073c0328d4905e2030c36987f10e3e19b40cd8179191a05e40cd8109052e49b48da928902ea073c0328d490abe0bc406186d50fbe1b9c3b686d30fe21c7c33684f91a3e44646c68d4f033a067c6948d03240e457415992989a3f05dc0bc81cf0cee19cc3378d4d257e14a429885611665157e14b817524da352408491b5039e019433681f31b820d7c17780c30abe1b4c3f886f10e3e05fc008829b05420acc68f8e4322324a6a68fc109052e49b48da81cf00ca030c36b87d30e9e4a2406480db0d2a4adc1cc455f83360a5c93681751a9207cc6e082ef06be04248da81cf00ca19b406186d30dae1fc43e9871f0e9e157c646ce431b2244640ce819f1c8e34ac68485cd22ba0acc14f455f9b820bbc1af866d0d2a0e642af8d8b223232322afc6770ce619bc0ce81ff1666157c0a881451a3d37063368e2b1c62446427c8e2c9a93489c27c8de282eb042414b926d236a073c03281751abe4ae494f41758cda05d43378d491b2f2cb42ed8b2e9a9305d48e78d97039e47446a481f7239237046a34d49a39e042414b926d236a073c0328d4901860bc495581071a7547468ea91cf02ee47440fb92ab257947568e78d97052e49b433681fb03d24aa46eb92c71a8e138471685cd09f230b20bac175239e365c084829724da46d40e7806523aa4a9c06192cb0cda4b12953d1cf1b2e042414b926d236a073c36987f10de2060408392a71a8d47560ba91cf1b2e042414b926d236a073c032817d23aa030c95592cb83ee4b261788dd6a5570a5c93681cf01ba033c032866d05e234ec6f184e109f24afc6ee86e9090e1f4c1eb83e70ede) (ReplayFast.packedGroup 6 0x12fa2afc0a10abe19b408491928abf0bdc0ed80a101120424032866d01861b5436b87df0fa61db43a78ceb24da37742af8d2ba4da36546958dd29b2b04248f34d2b85f60bdc066915d0bbe4a42675c2f703b6028438b817719d634aa6a4d14f1c8134ae05081090cda453c6fd4ceb85ee076c104cdff011236d403280c30daa1f7c3b6846a82ef024c044806501860284084866f05f2490459e82ad05620acc11581772402390436987f10d4a1b443f786c7011201946d48d01007e08220bbc08900ca030c36987f10d4a1b443f786c719d600fc6918dc719de0f740bb4d2380ca168414591e099d71b4c3f886a50da21fbc363808900ca36ac67583dd007605de0bb809a8e2f0bdc04481db00ca030c36a87df0eda04243368ddd1b6211ac2afd14f1bb511ae2d0915c81430284235855f1a3e1c5c7184d1f81da02240ed835f1c0e19b488c8e4305e2019406186d50fbe1db43898d1f00e21b5c3e9874f0da61fc438f82fb1a4645e42cd828904560a842f2839c9a470bec17880950cda0f5c00a8487054203342ed83989a3f0bc47218065244a373a2afc0a108d602246f180ed0abe38c40ed8e070cda4464721809505f2111c14b446b81da11aa64ecdcf0c2e183c3378e430b6a32462d08b3a967b0be4940446b8142391c2358e3101421c5e70386d9821219bc17e8d2b0759157e04480650cde024c93283011b9e0ac417a822b047e36bc14582790e2e1ec436c8d95018511ae050808900ca076c17b80c30da61fc438f846b24da32746f1446b814202240ed806505ee030c36987f10e3e373c2358de30b9a0d7c11982a088d7028404481db00ca0bdc0618e0701261b4c3f886a50da21fbc36380a10112019433782f925020ab41588d09056608ac01d8209a3aa026c235817782ee005a050c0ed0142157c59e92a30112077405091710abe2cf4178806501861b543ef876d0da21fbc3c082fb041219b488c86770ce619bc8f68b4123de2c9e2ec84f7888e0254032866d1a45082604481dd05e213dc0bc836105f6019406186d10fde1c0c33691190212347c03280c30da21fbc3c086d50fbe1db417d91ed0412167c2ce83df8cc6176486c862b18450826223806501861b443f787030daa1f7c3b68663164e0f7c21683af193614a4104918b19212cf60ee808906be03b41778b3c9a4745e421683d70a524b0c2424b3d80ca030c36b87d30e9e493a593c06501861b543ef876d012a19b48bc83d72332121a2afc0ed22e202842af8b27012a19b406f848707ce0f5c175911903ba022403280c30daa1f7c3b68b3d05fa37ec6918c998b4236d259ec0651b8236fc9438e28964f19b488c835f164d2ca607680c2964f183c30b85b50cde2c9a2afc0ed01420bc4307866d22e2446430b85b503ba022403280c30da21b543f787df0f022ca46fd855f01120774178806501861b543ef876d09ee198c3378db50b422cf41b08c9907bd157e3b6855e965302240ee80a116520bc403280c30daa1f7c3b686d10fde1e04307866d22e2446430b85b50cde47b46a491e2a3df38ac8c58d8b0ac24a3a6a4c08903ba0bc403280c302f235248e751ed8cda4464084866f0abe474671583ad0772385a6a4c6d10fde1c0c0848d491a3f38ac68f918b0a9e362a8e7c1090cde46be6df91af0759352636a87df0e260bc403292249a3f19bc71583ad23160ebc1048d8a9653183c33691712232185c2da80a10cde0d7c593c69523c5179e1f380f50951157e0328447012a19b4298852b085212fc1eb8489090902860ee8089021219bc050855f24da35246eb8303075a471c0768341075e462c69d8d79020e1384939813702f22c9c2f38b288abf02842af8d1f06020be46f74d1f8abe45c4084866f01da347c8b282f5075a36d48d7c3b91b79347e33680950cde0ac401a8485091208fc15682b30c1e446430b85b503ba022403280c30da21fbc36391d5239e125c05791d10d57176c2ef91fb02f2270a2afc0a10cda45c488c81dd011201946d88dd705ea03b435586e7235e34ec1998dd4814345c404a866d0142037c1758483090e12241eb8d1f24da157a68fd171012a19b405080df090e00d43378d1f055e183c33691712232185c2da8095090e0f9c241869523a319dc33a866f095202bc8f691d09a3f45c404a866d0142037c24383d709061224175855f8abe3522050d17101da02849368d4905ee0254336835d019a347a1ccc2f723de0e621aed26d0112077403282f701861b5c3e9874f0d2a4a446e940a187164594307866d22e2446430b85b5012a0774044866f0d2a0d7415682b1006a08fc24280a123db05e48f1cb410bb22cf28eac03b013d028624482b300ca030c36887ef0d8e183c30b85b50142473c05791d1939617644e351cf99de340467584df888e168414584e286bb1a5404481dd0716459403280c30daa1f7c3b6860f0cda45c488c86170b6a13dc331866f1a92325c6d885a1167a0d741efc065088e45e421683df09bd47261a78149068d46f68de80c2a3330334188518f8c2e183c33791c8a2e313e40ee808900ca03b48b882eb01861b5c3e9874f233237748c78e2d05fa37fa8e4c5b524262cf28ccc2f91bfd45c627c80ed03ba022403291712296377417880c30dae1f4c3a79198a36f19dc339866f0ac24a3c6c65199821219bc8c791b71c59)) (q (ReplayFast.packedGroup 6 0xf746778cea82ef02240ed806501861b4c3f887770e3e1b443f786c7095a12bc06f80d3014219bc0bb84471c82326423a84710b9a001c67d41778112076c03280c30da61fc43bb871f0de21b443f786bb095e12b405081771c823264237847082ef02240ed806501861b4c3f886f10da21fbc35d80a10d2202240ed806501861b543ef876d0e2e168492084e322ba0a2c6d5414381420224032866d028605dc1f08e311b7e38ac0ee8073223238b48b280c30da21b4c3f787f10d761bc43bb8d0107ae340c14b43e182ee050c050916507c219b488c808903b6019406186d30fe21ddc050866f07c610dc69186d70fa61ebc36987f10eee076c05080891a1110de220807307ae10da1f1c6d30fe21bc436887ef0d76076c050808900ca345c1f1869186be32340c243e38cda446436b87d30f5e1b4c3f8877703b602840448c950d2a14dc5d383e305f2452c25b847087c7489c6ef84710896122c6ec43e18cda185c3078e430b6a1a541b0d20918c505de0a180a101120194336866301a6037c0bb8e31193638ac0ee91191c5a459406186d10da61fbc3f886c70de21ddc680800700260f841f1818519fa375c1b085cd0d22319a67ec66f167a0ab467e82b3091a027a680d2b108e2375c2468b3d19f90a5e33691191c5a028404480650cee19d41eb800700260f6c03e81811c520a2c0cd8e331b4a11342c7805f240e129420d41778286028404480650cda19bc0ed916501861b4c36b87f10fa61ddc3d78d0122320a5c0bb8d091a470d7c9588b2f0d2a391a684c6770cda19d464a86950a6e12cc2388be1244e2cf42524c959c8e378c2388b3d091a34220bbc14300ca028404481db22ca030c68086d30fe21bc436b87d30f5e19b488c8177052e110436a87df0e2603641eb80150876166c140417783b602243368663192a373c6e3869518ce14dc2a784db02ee35da14bc66d22321b4c3f887770142345c14b869518ce2e9c21a85d918c50a5e0ed80df01a6028404482971c8e4ac46f1453b8d2a14ea68bc6d10fde1aec6494d1398b2176c62a4d01814219b43378e431b8a1a54597835f1bb649046d4828b146933ee6ed8b3d055a3404159809e99330bcc06680d301121224245848d1c6e340459e80591bb633ec05a446f83b60224032800708de01f46ed828b248236a20a1c0a10cda185c30784230b6a050c3648dbe8287050c8b2808900ca076c64c80c299df4ac42468db1167a33ba673c69518c5326636a87df0eda1b4c3f887770da21fbc35d80a10cda326404a848707ae482c8bc4c99888e108c0508089192645e490985d908ed324e0328d1a8287108c050866d0c2e183c0a18dbf162b16d4364c5a118c6176c630459f99fa2cf46eb4143888e022403281db22ca030c36886d50fde1f7c35d876d0b3e1b240a1813f00f6001c01e91790b42345a0a1c17300ca19e433b861b0c1e0d1c0a1807b038e00fc68946c98112076c03280c30dae1f4c3d786d30fe21bc406f80d3014205cc3379261052e490415884e11a6e08ac6918d388b3f1b543ef876d0da21fbc35d83df888e01941ef41779a72052c6e540a181da0284336810902ee152a1efc07b000e10a214fc17303a248541a08d84853703d464542098cda05f604a848682ef028425781771bf6042406f866f0536028425791d102ef0a6c0bb92a3014208240bbc29b014212b43648177237638b20bbc17d02ee0bc406680df011219bc2e68b41053e177c59d429f8b3645743b5830d0fe20acc38f829e82fb1b2405084ad01be0a6c084866f02f205f41ef8e2d075a462c1a083af1b1a49cc6a743df811205dc178806502f6030c36a87df0eda0d8427d915d0b3a167c2ef83de8d930a6c0508177095a037c084866f0d922c5471683ad0772386258ac0a10c1e12bc30b85b50536037c084866f0b9a2cec2d091ae8d930a6c0bb82f101be0224032817b01861b543ef8713244a473a0bbc29b02ee1b2493691c71bad1b260508177041312b425786170c1e16d4104817b193247ea104c20908d70bd46da4177853605dc93691ad1bad05de14d80a1095a12bc04480650c2e183c2da86c9229e2c540bb8b3d1bae36c48c582f508d648bc3594177853633f40bb918b03a2339a58ac6770cea025c24684a50cde2c5c58d85e516291b2614d80a101be0224084866f02f605e464986c902ee2cf46eb83ad077237520bbc0a1095a33cc0bb8cee992702842568ddd1b8e05de17a81768d9300ec246809d0d921fc43c18cea853703b414d4c8b80e20bec07042398de21c7c3bb8238853719b4050810923260a6a371c449097d157e04a866d090e0f9c01484830cea0bec07080f521e50a6e2af82ef03b60284044810900ca19b406186d30fe21bc438f8777053608e46a4469383b602248e6429b81420424336854b0abe0bbc04481db00ca030c36987f10de21c7c3bb82391b5e01c436a87df0eda0d7c06f84470dc60a6c1598dff0477033406f830c84730d7c17781db0112198c33784fb08de173423982a111620a7c5a08489002208bc11d823905661a4c0bf819b013243646458c9300ae02e26d7c4230abe0bbc04481db00ca030c36987f10e3e0d7c30b860f0b6a36bc8a7d21323f536be30784230c2e16d41af82ef0112198c33784fb0b9a0a8459d8233047608e42cf8c9521b133ae336844724c6) (q (ReplayFast.packedGroup 6 0x30c8df922086b703b406f80d301420654032866d0cde35ac88c923b1ada490459e82ad011a356467182b3018600fc24691ff013d07e606f80d901a602840ca81090cda19bc1ad91d3033200c408582b105ee1364144859b03f212b41cc844701da037c06980650d661bc4694808b007a45820fcc35b23a6136406c866d0cde034c08481990062037c144859b05620bdc22380ed0142019436484f703f2022c06186d10daa1fbc3ef86bb0eda346c21544f7884612c405086c90cde034c336810906b6066417b80fd23a603b4032853b0116030c36886d50fde1f7c3c0876d0dce13dc0988d528a7719bc06f80d30cda04241ad819900620ac417b80ed01421b2435991d301fa1a9c6f144d9a3a6492a1ccc1df1a9e173469d435b81da033406f80a1032a01943318c8f05ee1a8c93691b51abe48ec2e584ad0d9235c406186950da21b5436b87ef0fbe1f4c3c0876d0e9e1ebc59383990a760d6c26c46a381420bdc223842301da065433686170c1e16d46ad85a10d4648ec2568d71191a339a351c0a100ca490459e8d5919c60a2c3514c8d8142356c2d084230c1e185c2da82f701da019436484b11ae21a544aa80c30da21b543f787df0f021db427b4c6385e636c2618c091230a0664012810b01c203d407d81cc962b464435d493381420424336866f1aca375c36cc0910db11c5e05081090cda19bc6b586d91bb51bc605081090cda19bc6b68ddd0db3477c0cc46c983be078c6a991d31ae11ace032808d0d664572050c0ed0141157e6df866d0c2e183c2da8e2b0b423182271d19b0ed50d7633691a4828719b48eb40a186ba050c27191c71bf611ac044810900ca36d405080c303ba480470340a180ca19bc36986d50fe21f7c3bb87130142374c0498301056236741158e3a814319b488c8dff014202242e692b108ea0f6c25a8df51c1a11345d244e382860d74050866d1bde37ec27191191bfe157c6ca8e0703b6022403282f701861b5c3e987af0da61fc43bb86d10fde1aec05086950a6e12ec25b8c9308e1157e0a1809324ca36d414a82f703b6028404480650cda19bc06f84af05623674703822b05161a5490491e086bb050c050866d0c2e183c211835d238e16d43648db486bb0d7493680a10286138a1aec14306ba0284084866d0a96108c30786170b6a19b46f78db51c0e1a542d08c6286bb050c050835d24da471c271c66d0cde49e46cb44df9c0e138469f435d888e108c0a180a10cda185c30785b508d6137c0ed81dd1bde36d4703835d0b4212b463085cd1bfd0d7606f80651b6a36741ae85a105161ac226fc14308d6022403280c309be1b543ef8713244a36d226fc14301be02246da84df1b39136e1768db486bb037c0698db51b3a0a2c8ee429f8cda19bc1af8695165d050e0a181090cda0d7426d81db053e462c2a5843689b7136c0a18341066249b427144db86ba050c084855f09b61b6471892011c551b6693680a1021219b42a586918cda19bc7218de322320d7c6988e4689b7022403281430abe343406186d30fe21ddc93680a10cda198c33786911936375c715911909b638b22afc35d028649b405080890212019433686d919be030c36987f10eee1bc46eb8e3108de151c2af8e2c8de31b4c3f88777028649b4084866d0a9602840448de31a3e11bc72346d986ba050c17d926d00e2028404480650cda337c06186d30fe21ddc3488dd708de38b404a91e48d230d740a182fb00e20284084866d0d2203ec070869512651a4636b87d30f5e050c93680a10cda19bc34a8b2f0a6e0d7c2a78d7886bb050c936835d0716462c198829f0682138e04480651baa0bc406186d50fbe1b9c6a88d4288df0f74958435d86ba11bc0ed8437095e38aa237c35d028649b466f80a10112019433686630cde030c36987f10eee11bc64d8dd71c5644642578e2d1c62136e2e68d01165a4a14633446f828649b466f808900ca030c36b87d30f5e1b4c3f886f106ba0284336866f08de136c1af8d9689b7378c2578dda88df49b4044866d0cc619bc34a8b2f18ce14dc1af854f244e325c26d8d791bbe052c69d435d82860d740ed81d91aea351a1aec14324da337c050808900ca030c1ae86d30fe21ddc2378e31095a38b41ee8d0088df050c9368cdf0112019406186d70fa61d3c36987f10e3e1bc41ae80cd05f60284237835f030a0044946446fa4da378c25686d70fa61d3c36a87df0eda49b46958ddc86bb111c0a180a10112019406186d50fbe1db41ae8d750cda351c2708c2d085a1794618435d8112019406186d30fe21bc436887ef0d76111c06680a10d22050c17d835c886f076c0ee8e30828710dc0a1866f05fa04241d683b908de480470b446f89c6462c33b86730ac211bc36c44e382120bf433783ad0772462c6c0446f814219b42a78d12886f050c08482fd0cde0eb41dc918b086e07446c04437828619bc17e8109075a0ee46de810902860bf433783ad07720ebc8c5808900ca0bd42d080c3237a1b4414587ef1b023684381924d040505de6df866d0c2e183c2118b14828705dc6df8143021219b42a580a1011212bc2568e2b1c5a16841ee915d1a021dac1f1c7f10eed05de0a181090cda05dc2a543e181260be40704297812a120a0bbc1db028602840448065095e12b48b280c30da21b4c3f787f10f021ddc0bb8dc51b8e) (ReplayFast.packedGroup 6 0x121e25785b48733030c36b87d30e9e0e6a0a1c14301420e6465f4483812619e433a866f232e0ab221bc6d701850d763b491fc8287186c307834f0276050a14fc4f9053d065627685648287186c307834f02860284654814d1ac5050e337814301260be415880a1032a331c1ae84831c650d760a18295032a167c9208da5008a36fc0348e2d01124594337809305f20ac41158e2b07ba0d746a3810703b2005c35287f10da603a4061435d81420d746634195811219bc0a1809305f20ab41598b3d2482186c30781db086e0652241c0f9004e007c22a8082832b028466780a1196a01a40ca443786ba0d3a211c4e117950e66925835d8c36183c0a68346832b028465a8cb1193e0bcc022848d01d205de93f809e8287185c307866f028612c40ed84371c5a36fc6eb92010b9a16d4715855f0b4205ec59d41438c36183c1a7819509620e640a381950962120c0bb92010846050c1ae8e2d1b8217347188d850cee19b433985610a9e31521aed201084612c48da835f09b6121c1ae44db86be4804336866f0b9a22b459684f90472457c6c841778732051c30786170b6a0e6433c86770cde136c7168dbf1c5605dc2d085cd167605e43b489c289b719b41af84db231e1a5437844db8cda152c1af866f0b9a2d0434a8c9c896348ec3914483832a0e640a381950732120c0a68e188907183c30b91b5032a0e6424192010b6a050c33784b11b7e38ac2d085cd0abe2cec0bc91b9138512c6336866f06be34c41af860f0c2e16d48f8866f0b9a08e459d87f10da6030c0778d770b42362a241c4b10846120c7168e4706be121e34a91b6890719cc33b85610286120c7188dcf1b221a4403480ef226e08e2241c66d09f20a7c6c2854f0b9a31521ccc0a10cda185c307866f196a331c667835f0b9a2cb42a292010b6a324466641f9814203bc6564195814232e40a78dde8287050c17782ed1b7d050e6318dd6821313e471140a18cde04240a180a103f20c0c1d683af06820e64241918b242a0654256853a890707e48e38142873307e426d814283f3050c084866d0cde07e404a84df23a60664019848701be12b41d6917f075e06520fcc143021219b433784df0122066401891db03f21b220cac66d0cde0244084819901fa46140cd91d30142065493981e11b21065669981d71aa502860a180ed09ee471c0a1819501da13dc084866f06060d041d683af24da0254336918b014246140cc8483033603f417883988143050c07680a109ef065404a81090cda19bc0fc84df033200cc24380df08d6179a0cac143032a136e084866f06060cc41d6926d0cf219cc27b918509b61a9e10d83d489b713dc0a18075231649ea241c66d0cde0244084819901fa46140cd814306060d041d683af24da01948c583990116461c06186af1a65028619880a11ac506560a1861b0c1e065426d91d309061a8e39a83b90695136e0758143014249ac6ab419582860424336861b0c1e19bc0ca82eb075a0ebc351809123a646140cc917f0696066c01880fd07720ac426d83988d4719bc0a1810905d60eb405092491ac10656050819503f2050c26f85e706021a9a2f3c66d0cde0244084819901fa00c48c2819b23a6050c03283ad22fe0ac41d783990116030c36886d50fde1f7c38186e7040604c469944df8bce07e60a180a10212186c307866f05fa0eb41dc8a2b0695050e0fc81431bdd05d60328714828707e437486a324da11a40a1866d012a042433787170bce46140cc80330216121c24284ad033602840ca8e071a7e137c68e8dd30d2a05d401e808b088e0a648b18a81015e33da38bd1d30bcd1c5635780c28de3152c72346af80ca1aba374c6a324da07e4364c0a1032a1a9e6ff85cd1ba51a8e0fc84d90bcf02846b04483821203ac8ec8d2686b734446e941f98142065408480650cda19bc0fc8d6524aa02440cc923f00660d6c04582f10b9a38b488c84871c5612b40768e31088e07848b0435b83f224cc17c8dd683f3042433b866d0cea07e41ad926d05f614ec27b80950906121c2f38c8a86b707e405081090cda19bc1ad86a3012a44642438d6b00660662351c35b22ca07e4084866d0d4614ec2a582f90cda19bc0488109033203f48e980a1032a019436486a7244e371c6a7823302621ba43e987150bb20a02353c66d0cde0244084819901fa474c050819500ca02342e68d3b02621ba43e986d7018603ac0728d79234233ca351c0a1032a04240328d6b1ab635b427b808d24822cf49008d5919c61b24116828b01ca17648f0435b83f20424336854b0c1e185c21185b522ca07e4050810900ca19b4364835b08d20254243803307ae0f9c8a98d671ae2483c2228695085625543b687df0daa2ca21adc0a10d92459430d860f06b603b40508d5b1ada1684359453b8cf219dc336866f186113de05092b2873334ec9398d7886b7474c1a741f981be036406980a102120194336866f01da07e429d86c9073249b417b835b23a6066401880fd051213dc93680a1032a12c42d58de50b9a392a1ccc0a103f214ec3649165073114ee06f80d3014206540849201095a1c5c2e68e40873303b406f80d302120194336866f06b6474c0cc803101fa0ac41cc84f788d244649138d4d0116470a1ccc0a1032a01941cc808b01861b543ef86e70b9a04c46a7439981be034c03286f1011a))))) (q (q (q (ReplayFast.packedGroup 6 0xfac1f4862285bb015c16e849d01691ff603c834da2ee1dda1a2c3450c2a0d323fdc02121e905de04381768ff301a48f047f780d246f235cc6650d711fd6039910a8d6301ac35847f181162a8a371c0ed0dc511be046846e8d270bcc34947ef80d6489236fc1010dbd1f9e332920c8fbf021c8b147d98cde446a3ebc0fb21e104c60e981308fab074c95f47d3810e4752124c66b0491151605085448f9b19b487e407d80ca01f203cc06500f101ee032807a8b9f199c2e745058cd21412280c6690a0113f633484fc8b0f18a42c3417f811205fa13cc06904f1027e043809e853b022c14e4181811206020c2c089030910ae035842a8137021c04d4473811a11ca214c06b085110be035842e885b01ac21641838112060a13ec06904f90a06034828084f701a413d427f80d209fa099c067026504d6033813488e302342384475811a11d204ec08701390cae316832a865318b4194432d8c5a0cb226bc62b09ad135631584d489a718ac26943278c5a0c9a150c08b054111de046847686c719ac1b145038cd2140a27fc66909fd0da6335836886cf19ac1b343658cd60d92268c62b09a1162631485888b0718a42c145858c5216123cdc7e70f351c663f387188f831f9c3e047bd8fee1f62394c7f70e511be63fb86f88d531f7c35446e18fbe1b823bac7ef23551a863f786a08ec31fbc3ba475f8ec21d7a3a4c7610e911cf63b0873c8e631d84398471d8ec21c72380c7610e011eee3de87ba8f4f1ef43d3479d8f7a1e723c9c7bd0f251dfe3de877e8dff1ef437f47c38fae1f323bec7d70ef91ece3eb87c28d5b200c35647538ea61eca3c4c7530f111ec63d887d48e131f4c38446a58fe21a923b2c7f10ec91c363f8870c8ce31ffc33847dd8ffa19c23ecc7f50ce11ebe3fd86708ef71fe433846038fba180a356c7d90c05005e35680168d531aa400b46a58d4a005a350c6a1002d1dde083806723451a8e0e886a28edb18b492247698cd227ea3a8c665248d1d3e04991228e9b18bc87b447f812a11fa05cc08f017102d604780b48b2718c42c94481812a1202242c09509090a2603882888563024c15842a981260aa2155c09305550ab604982ac8e83024c86b42af81260aba1bac66f06e9144e33685128a2b19b428a45178cda145a288c66d0a2110e603984388167023c05940b1811e02c205bc08f016d164631885908b3318c42cc45958c6216522cbc6310b2d020e03680828cb718bc32d465f8c5e197a32ec62f0cb90dee337837a86ef19bc1bb43738cde0dca39ac0912185064e0488192832302440c841978122065a28cc66d0a3110ee039843a887b01cc21e410988d2042226cc09309b11cb6050921c8e470fb487f471f80a243b238bc0a119a91c560508cce8e27028466646f1814232e2377c0a119691ba60508cb08dcf028465646d78142329a36ac0a119411b4e0508c9e8da3028465446af81423362355c5d10d1d1a8e0448101033a05fa348c739038b1f5c39641c3838a1a340e146638baa0b82327c5d5093d106e2c7841a887f01cc21f44318aae10260f5854887a71ec43a843cb8e261f7c3a6435d87a61a041e541098186186c307810923a61a8a084c0c323160e2c33c86770c0e19b430d860f0cc619cc327834b0d220d7459e81c9028248cc0a7865d24de042439189af1396272427c920c821310240848d62881319b42ed89b286bb1a44061860f0c36193c1a581f32316185c1ae86af081248042da87230cf219dc0e4866d028248cc4d786ab139510268c587230cf219dc0e4866d028248cc08489ae86bb03e4061860f0c360d2c8c0918b0cf219dc1ae80c303e60bf407c808f01c201348c586790cee186c30b861905a60504041824f038e04e401b80b3086210241fb46c98ea61dea357c64f0b9a3752348c4b10c9f030c33782fd077249c41d6429f8d8e050e3f786ee8187050c061861b0c1e474c1a440c3818613dc0b280c31c0904c607f81308187050c8e9861b0c1e030c1a483c50c9d030e14f80c31c1e028466380f905f60662061c14323a6186c30780c30691179e173839b81ea0c42061c29f05f6030c07c819881870a7c0a180a10186333a0ccc3510621030e050926d1972173417791d3194e019c65681d5011a0bec0fc80c30da61fc438f877703322c3c159829d002a08bc2398cb1091a264c64f41998dae1f4c3a786d30fe21a9417780a123a6329c0338cad03aa0234048866d0cde0ebc1cd869519aa07c490081991476333407e810b19620f74650822f0092005a26cc66f0e8112c60508cc2853f13640a1423984ba43520a1c14324da12c411c861b0c1e179c27b82390286186c307829f0bcf051c0af8348853f03ec17d829f0621167e0f380e0853f02841e28cc284730a7c11c8dee853f08e414f8dfe8a7708f413844fb847a09ba14fc143047213dc9368dd306be13ec14f853b0cda157e06480cd0a9514ee9368673053e01c433b866d010635bc33684ed0a810a7e6e9829f1c0d13ee33b866d0cea19bc027804d0e1e014c91984a713162634236898889ef028465f42398286028411c84f7198d08e60a180a1047213dc6674239828649b48da823909ef03e417d84f68473076c9368cdf014219b43378cb90b9a0d7c59688ad04721fc436981f9018513de18886790ce6495a26fc06d00a2020a26dc4fb21b1) (ReplayFast.packedGroup 6 0x1b043b783de84f71ac413d526b85620aac933c31b24970dfc1ba429f81d207740d084f919320a7c92552658a3e0732931c22d04f949863b38778a4ab16ac8b8524f892e49361f3847ea49704040d08180a1bf0e0486f524989f20612923c06703c2496a922c3f50c45490606380c507ce017401b523f8a1a439291dc2ed050148be0788082a45b042c8a852278442484a3d2c7c30f4938ee1be8e3aa44b1f8c3df8582a44319bc1be868ea43b18dc32451138d3a444a90bc401242b15ac2c151cd8be617d48e652138a461582907c1e921ed483634586890392071c02a80b4a3db15dc8f6520b8a5613f2904c3870baa02bc17252018816104c01b51ff80b202e28fec2510e6f18b439b51fba072173482451f78c8247c634d865aa3df1dec8958326a3db16e42c851e785da1dd287fd0ff0aa14796113816aa3c7089c1ea46038c0647863c984d09e9714942524f479e963d1c0cf8ee4a3bf0ca439e87ed0c91369608e8da4a3bb1ecc39c51d5870a023c04891d4a3b704740e54e079c0e19c239bc7370ed94766313864aa3af15ac2c251d58a46088c0e44da58c4e1f743bd87931b49474623684fca39f11b42e751cd89a6471619487958e7a1e528dfcd3305cd46f63d787b30b0546ee00d802d04e146e638f83d4a36f0c5c88051b58a5613fa6f5c03b00f637ac3e951af84360f3a8d6c21d03911ade35b84d2a357023c04881450296070a8d2c0d1018a0c326d5cdab0ef5468e6ff84d0a343189c32487e30f7e1ef42fb8584a33b0bfc1228288a32f45dc90d519385f645c28c7c0590169462650d8a0d07fe280a8c3c5f10bfa139a8c2c24b049a188a8c0c6810cf619cc190917f8c46093488b5171847a0a22677c3e519dd45960468774a2c703d416280b4a2c307bc1b78190a2bf03ec0f480e0a29f03ec8a5c1eb01c142fe17c830c8eb30ecc3ab87592292497485f5137898a13fa891c56b0b0d446e87b80e10122445a695cd2b085128ce51984fea21f00ec246809c82ff0764083817ea217131486e50ff8f761f7287ec0ed026d43de049830101c143d607f81071db143c608b9150a1db0f9402c849d016a174c20f50eb80be435e2c78270a187017c01b4fe58afa3eae32286229f13165c2e885d301713c7e06f80cd0512007c0414e0d89563832725c1d3238a04d2723c38b052a0dca721c3ad06da331a189c0f501690c2e18980cb0615390689587589c770e7c71bc31b06e538ce29280af039935be1c58d6e9c6315a42c24e238986388a716c52d1c571d44714c5510f762022711c75109a61e3c4034e198d361a3a4aac10b0321253e4aa85db129d385e31587ae9c1f0d5c32e4e0d87da10e2703c701034d108631687ae882f105c01084209c0b016424b83e7083137fe3c987dc9bcb14ac2a84de38f1a1efc2c185fd09a1141629885049bbf130c6eec78d09a1376e1c883669bb3021c04582ba9baf06340e54dd58f5e1f0c2e74dd38c3a164c2c8805f07d210623a1c7432256494a6e7cdb109a5372e11183ce9b8f0e2c1ba4dc58a3e37060c685129b7f15ec01b45018a5614026d8c7930fd619226d7c4c50f4636ae3c784d29b530c041d64da5a4ba134c2f986489b3b15ec2bc80369b2f0dfc3474d958c72192493383b28443088410980e09b2304840d34d8d8f861eba6c5c38b076536160ae81c69b0319c42f7864886d31fcc18b921906d135e618b83689aef02340458d649aeb022404381ff034935c63b48d670f4535be0fd83ce9acf49743244d658ad6173a6b1c4c50a05356600e826a9aaf1494893838501c2023c0e44d538d161a3424f4d518a3a145a6a7c3e508964442658c2031962026a6a6c0590165352602d82709a8f35240ec8d469a9335247c381e11fc935260ef81db03c63e226a3c1dd03b63eaa6a1d2110ed52c562158b1500f934ee17b8f1e9a73443c0994d378086019c0738d37026246cc3634d378346026a699c63104e134c629181cc888b0104222842b1a572c5403d4d29809a02ca693c1ed02220642691c5d5094d158e276855d8ac619fc2ae4d1f85fa0c3268ec09b1962081268dc0f900a643aa68bc1df2435344e0748047091e027a688c191230604642884d0d80a211740414d0989ea150a681c2d70d1d0fc61f883ef0c450f263ff841887870f241e1868e9a030edc1874cfd85fa03ec1de830899f714a41024279845a09e48d44cf781f6333a677c44d087133ae03781f301c1339e2c785c687830f043474ce380761124247807b19bf37ac04e4cc7875a0e046634cd988ba05aa2cfc06f0b3d335617891f8999f0ef41884ccd86be076c0bf4cc78636445a661c3b905fa0c4265fc3d9085132e602f8418996b081404e8cb1a4221c12656c7ff083932a61a1833d0c45329e257843e994312bc21e4c9f8dc21b2a64ec4af2221326e1028707238204c264cc48f0139325e01a8270992b11348884c938b1e28ea648d17b0501005e8868016991f1e9c27e4c8d8e42318e8e08776986348643f94bcb87ca444259ec4e102652cee3ba9188965b066c0964b2987ca10fa593c02704d52c3e2cd843e95470f9421c42798d76467413c42e387b210aa16fc2e30d160b7a51dc3e5089a1072515c781097d27ee2c7841c93270ebc939498b8f3a180a4c4d1b30eed24ce36591c1243522b61f2841c900719c43af83b28fff)) (q (ReplayFast.packedGroup 6 0x1c47ab80631ee23bac24b8f7722ca1aec4fd91a91ea13dc6039806f1e8601b473a8ec503c203b40318087086e1c2410592871ecd3b1603880731eae0bcc7b38f71077249e2743cb2d02ba0daa73cc73d0659340695f90c0965b005459684410052006420c848900da0dac038806f088e39bc7518e81101a055c0f084e11d2a03bc03192b8965b0dac00a80731ede055c802854f00da01cc75c8b2d20090dae00a852700e6009c75a8e791d8a05547438d0104ca42dc80884490a9e0dac8584e878a4e3b140aa8e869d8b05542ae4e7980e639e42238f789cf301b473c4eb580e63ad422390a09c6b112471a4e87888e01bc0368e9b1d0e153c27089109a0301cc0368eca802b3b142238014871308cc3fc4015802a0e246808ec5237e01cc22090a1089242c482a9280a3d70bb48f54279851609e28dfc69d088e01cc93c90869d8b34041c4801500e601b47658eb500da11042218ec520aa46fc940c1550ac946fe036869d24f23ac282ac0290032148420c4eb580da3af2754ce8f1ce30dfc0c84d2580520064318841c9a03349400a806d1a02057475f4d01802a0e246928e710976110406b80c700e201b42ab85530aaa110c0ae84b11d46330475b8e951e921a3c82a82ed05e63aa475a8eab0586340282ac44300da3adc220802900321064244880d01de01bc74081d301ae031c03187750e06082c1d79280a067035c063830c8213042438a4f5d831a0c6c1ba4e719a4a0054039806d02ba3ae2692c389002a12ec0398d250aae39c40ae92a3165b006422080eb00e601c40378025088e3e94852904703a627ec81491a90d821c2459682049e9300a400c841d0ba21062738c07302ba111c8024d2580e6111c0ae90a287134a6c1c448fd888213ca1c4c38900da349447e84431d8923f625d8821127a23f40368d2500de3a1c1c483f921821f8c3c684d509ba2442692c447071301cc036838925363b2c22490b08e1b11042e3438989760054039806d004e1c341c482648e1b1104039807102ba411c85289fb237e213a36ac5f506510e2676590b706d74abc738903284cb01cc0389054802b12ec00a826500e601b473a8f7d1ce601c47ab844113f639c47a84265802a01cc0368e751efa3de40768e731a4a3dec0378f4300e23d5c36a84bb0882031c01480190aae154c2aa8f4d03a627ec950841d1ea21a3c2c0803f045a0a2c8d486bd0d821c343848265040a082c159819b075e0e240588eeb033e0ad47a4836b1eb94afe3f1878d09ad4af67398441250700a400c8418802b111c00a4e718516213a736c06d00e239ac06b80c705e639c49418e6c846f08dc11a86aca573168417a91f923e610bc00981368b17192435687e0802b01b473780151cce058c73c401580da01c4735806f1cca11040398029003207ec0b4929b09de39cc00a8443083a162c2d092b90c8a16d295cc9511202245c26e84e51b62135295bc76f23e644348fc800b02654ad62bb8592a567171c2e285770b2d4ac606b80c70b8e174c18652af8b1e3522956d149065927ee014801913f54aae2c782d304dd22e60d188b89f8b4aac7e281a11e154aae0d1819d1e014aa630085f509cd340e24d8d02a54f0bcc725529d8baa02bc254529b88824a3641084f2a5130f742384e8b81aa00940c990df22a139663f18e57a2920c9a64fcc9f1cb206847454c9f8346067472b493784be162245cc09d193e049a406c06d010e02344068e5f092e3aea410d29b10424a2449b88b8a5030c4475549378cb2035c063807300da0c44755844720dd23669518eb891734a6c278806f25364a2432c865300e20d2c18a83450716208445c88d910f6234c46a92810e761d74037806d065224dc1d94b1580da3b0200ac06d1cf9001600a800516293a26037806d1d1147be12b91eea50301bc03687930f76450c2a88937823a07ec0b3493587024a02410c35310424a348564821a536208408e84f1126a2364469893711a9461e020807b080e1d9435e493780e201bc1a288e70716388a49ac9350b6e208408e9187126e12ec47e4937897624da8c3c449254d44be2619140926f244449b84c3228244bc26a49358052006494d882109e2107408e806d253a236447e89350802244426184d50f221e2c3d987970b06461c2238eb6a53b13c408e84bb11a6236c31588d522861e443c787b3253a4aa42c285f70ef54aa612e887a90434a6c2788821005200649548e73083a16dc25d8073122224dc2128f6ea5532084037806d11b2234c0b388d503f61ee2410d29b255201b40378167043613c4039928d2146111c41088d2a553036406a806d0a923afa953c07300da110c75c4e7380e639cc22384491ee539ce039806d1cea110c73952a3888e112484a52a1805200642c6841ca3e3190c1a991f0a53f174c347529ba51a4a6a94ec4bb108d4a6e1aa90a8a5330c4475752978eae0ed2222c3d908894a56039807120794a461458eb0a51f47741934ed380da3b4a946c0d901aa15228bdc28122f604ca944c35525112086410812110f54a2606b80d500e201bc1a28643069647c418d83aca50f0ebc93c528587621d7c4054e33870e38ca940c51f031a071a93fc0ff026d49ee2928418a4f3035c0638310a4e7147c347527185164072937c07300e215dc2d951bf80e601b475c828b20511ac634391be87bf) (ReplayFast.packedGroup 6 0xf1e024872508360dac24a870d08823494038806d0aaa396c75386cd0cb20f1c750455580921c9420d836b092a1c342208d2502c601b448890551e9215541e08e928aab11041b5802900321c944888419002a0994024841b092a3d2482a84a509de1c3469280ff00da203c27082f5126602340448ed11d221554731868e926703bc0e980ff1ce5203e07781d30a9a018c407891d02664704953870704161ad4860491184ca1c9422084bb12221384946484f8912106224ac36b088200a400c841908820dac01480d9041234940248493092a0f04392841b0092058c0368e9306d6125c244841b00da213c72e48fd8a1a064a427c1d3002a010c07384bb1cd5212613585968e1b035c06a923101850dae132841b00da0dac20d87250092058c1328015088201b47348e6103a61964958903324f24acc15983af05a61c3402181a3104f039c658472584ca111c392480d86aa24723e9c12111ed1c9600a811d00de01b40b4804900da035c8748eb08093099400a806d0032009c20d8443162a3adc75587250086012472f92ab1d3d1c9640684890fa601b420d8441002a01bc74080ff04ca110c75b8eab0e4a1b949088e71162a01c47518cc10962035c06380631e9227ec74f822d0d4a0f7475d8493092e0f0c72f80e92516027a406c06d08361104132844325063ada3e9c41b00da09942218eb70882203424492828e4b39c420d806d04ca3ad400a806f1d0203fc68b83971d7e155c25d8821127a1f9c4a04721808603fc0e9893319351b3601480190936106220dc44704c90e5e0f08b3c84cb0e5c039906f072e099420d80d7018e333a20dc06f00e20d121fdc38b06890e5e1328073072e421c0b182648777078490d4397878a49e20ddc1bb0d1d099647e801500e601c413290051fe63ffc1cb903305b20eec1698fed0516031c00c80b300e6362403687130782212429184b3109d0eee81982d900e6362403687130782126c1dd439780e601bc7c880ff00e23fcc01e844100c600a400c8f0b010e03941cb841b0d96026c04e82b309122c9c7f691a9045a1af435283fb0832403220dc0731e1603940388ff308821afc8d48fed202a27ec1ddc44920190e5e0398f0b01ca01bc7c880ff00e23fcc01e80d701aa031c012819b1f8a06441ac841b2016077c1798d170d861bac14583d31fda0e5c1d7830905660b041dd8ff88837009406a819106b2035c0638073077245847fc928b077701c40398ff304660bb407280870882018c014801907761c8439286bf0d521b348d487d31fda12241fd901508364032132c07300de0994413899303a63e7a4c9c8fd002a03ac01e8441089212ec10287070d7e01e4665807320fe27ec84448279ce2110400a88fd04ca1124413899300e601b4389806f005200646a58fad1f623ed432c927b078d264e07f899324f1209e1328015023a01bc036816911fa112441884ef104e20ac41e84c30c7219246ee87e284cb00540d1819b11fa01cc03687130882031c0378019089209946a58fa51dee3eb47d88fb50166126c32c83c71f3d0996012819b01aa005447e84491ad2064c039806d0e2611040388cff04ca370c823905320ae196473a83c7207933fe00a80d50336009447e84491ad2064c0d1807300da1c4c2208e351e563ccc79c8cff1e6e196473a83c71e4539d601480190a3a106271ac0d5004a064c47e806d002a0474063806f003202cc05885d51cea059c28e807300da1c4c2208e351a4a0f0271ac07300da1c4c71a83c09ceb39d4063801901661124039849720fd39d673b80731cea02348424e7780e6009417982ed20f2458482f4e7583a603fc0758e7380c6470a6b4c19d033601cc0368713018e00646b48fc51fb63f9c059849b093a0f047ea4831897620c2738c015023a39b6037806d02cd398e06a80c7004a00640da8e710161332e03992950516407a593c019164d326e0d180e7013923f603680731d9601b403988fd1d72005422080d901aa031c01480250032058c6658c9b0aa6146c29085231d9a064c20c847f01663a3c7618ec91cc60a7e025829e999723f434e806d00e6035c063929899370054036807311fa153474c80ef1cda332c38980c700321a3c64d819b0346398c05985d50161326e00a806d00e603bc0378e8503a623f42a68063193539b6036807300de3a140e98063193601cc03681a31cc60354063807300da009400c819b033a3aa40584e6b834632d245cc04301ce22e247ec06d00e63ae41aa806d00e623f47654e6980e601b474b84431d313986039806d1d9e110c763470d888639821b5c4431d590056386801500e601b41b58eb91ccf110c75b4e6580de01b42218e8286d700541b5815d1ce5151629380d901aa01bc0368029004a19b436b820922a613842a2890c965b443409a470d889201cc00a8447212a0dac0ae8f728a7315dc2c84015888200a400c8419165a0dac0ae8014878f4ac41e0d279078e0f0200ac0151cea2cb41b5806f00da111c7328e7d09c21c3429c854f02c6399a29cc06d1cd6163c73484bd0a7139ae043808d1caa125c73b453980da01c4735822d1cda01bc73281e100c647e436d92230ea614e42ef82808e1b39d42238b2d00da39f41b586590e1939d6596836b002a3a1c25d80731efa11040b18f4d257a01cc0378f4300da39d476281e101da))) (q (q (ReplayFast.packedGroup 6 0xd2a917c37d06360e7c1ba4e5b806200cc72d522581321f743bf8490a3d3048473e51cd84ba293273ed1cd1cf946fe09087dd23520ca43c9860109a946de279904aa3531cec39e87930ce217e426a51958c5a192a3dcc52d0f71460e6ff84d69fcb19bc18d8fe4a2ef14b487f515f87da12ac24051318cce438a874c3ab06e542de31e86b8a163199c2b591030b09365e3378d96a12b19042da4ed19da21922844c63d0a621ae2842c03302f930a62968c289acf18d46b3507f8706386283cc6270c522c02835c01511c9417e00a88e092332464296895ea0af4acc2cc50558c4e18b4449505385f20ac281ec03100660ac406f817c9fab036c06e8fd4a0670c040f783ac9fe705cc6bc402980523fca80fc62f0d321a3a80ad2590c91403631c8c429ff3083c0704ff381b205f22c5c6670ada18dc2c54ddd8cd618b48db47a58f261f122f6cddd0bd617b42e787a50a0537763f98dd50f3e37727f6d0db1ac53f9e126823f0b253f56158803502f93de67bc8ad69f8b103c8f64fb586923eb60f68111032539f632487e322921e3473e47958f2a134a7c8d0bd2262450a72cce5921813df66448c650cca3d227bcc5db15b53dde92e90c09ee31f8c86046d58f7a1dec3f1912b0daa1922799c5b70aee3cca7abc531186d14e62db85389ea337fc26a4f49a1b63b3a7a1c6591d293ce61d583489e6719042d74c1d8bbe3072785d12b06593bde85e8bf89da34ab43f146b79912319c4e590c1098a048435b4ecf898a482a765c4d10886139a764c4c51ac644c42684ec58a6230d2761cc770a56319275cc02104e138663178e189d6b176460f4eb187222cda756c23f0b2d38ae296839103fe38aa754c12122853a9e2da85b10b764442750c4bb1775156e275855a9d33103c2cb4dcf8c72373a74bc05f0951104620884a89d27105413485969d23048426189a89d1f189c3158ad89d1710542544e4b80ce392a6eac6671ba93a261a8834484930e44124487b802a21ea743c2f906213a160b5845902cd234e00a88d285ff18a473b4245848a0bfc1584e83821604b273fc4bb157d39de3338e769cfb134c300832886d319ac1b44e778ad63752703c62b0242381a73ac6651ce718d43254e718c72192a735cd8f0a9e393a734c6650cce2c2a1e0c545078134760738d1c86d7039c1b546b18d061ac21efc0ed07bd399617791948d6703b43594d6d83ba492264cc0e9193135ae17e915e8a0b131c2824ce381d2338a3f8c2ef0fe11fbe17887ee9ad301ac8f447df80761f7a6afc51f1ad1244602f89108e4b07c43924d5b83e223f22b4c0f50ad1326e0218c9a8f9b149494e413180ce04c2050c0a10f99238e044866d011a35b488c8d6b0116357c9368d5b0c2e183c47147138cda19bc0cb8033230603740be81ef0185151606a806d00e61c4c33680d90a8a152c38b42478b4a091a731c04d245d1d0617f8740893312641678e6199c2397405a4dc1852e120401a83f31b820aba72ec01f0042396e15580df090100162d080049bbb17f42814d69831a14526aec18d0a26188488b4d298112022c6bc4ce18196033415580350901238e2d085b5129d1cae2578d4e834b069466541a7834e048448141a59a520224670872b0c5a1a2433e8087096e24ec471856512c207ec1118665107219c438081a499c3338472d8d2910723774694862d0d1219f404480870ce21c040d28d7503f624ec471856499c334a4395862d011a021c72e8d6919c21ebc3be84910806240a670c089010e022c334866b125622bc0c68d5d059e338272ecd290c5a21bc6ec87311bba19c272dcd29119138d633286691261377633289609b87097c15e48e39a521cac25a84ed11c536364378d698ba6251a6a5c223242534a66948d4b1aee176c6b44d898b6e196c19885b09ad321cc2e9894c9a97199c3168d8c9a53199c3168d25810e022c425472b8e56174447ac8f10bb623d2425d0cf05751cae3958845928e176c4a6472b8e5621142ea88f11aee15ac3e587c1199e212a395c08b010e097c15e872b22561cc431683270bf619c2422c86f1aee15ac3e587c1199e211267fc31b068d333e12e8584999722442ed889899631f4439882ba994b00c400e8270994718841a54c9fa2ee01ea13dc05124690016002827a976b08cc91d4b3d80b604b2593d0a70b9a41aa58ac4032245280631f86390c7a321a4fdc7a30f4e1f0440485850be244ca4c9c981176e17645dd49818bbe176c5da497b8c8a25e62bb85ae92d703e418849699daa111c85b493d88061004500493381e234a2488c2c10b1e08fc137483181d205da407c6230ffe15fc01b447187b6122c238474f848a1d3a392c4ad0a1a151a386c70d0e4a25e412e897a8e4b095c12c89808e1b25a44b9825f12d5091e30886090c2e187412386cd85f60a222b4c2c500b202c220dc0212221099631b8569244a192200ac72504ca111c00a40498a4a073200ac06d002a01bc6518ca50836012474484bb0cb224f42aad25f2181106e00a841b009209942aa844120aa3494037806d0dae3d241e08e7e8aab111c7324495835a02ca1e3c4c509a10dae0218e6a802b1c9400a8049088201b4014801902c6106c1b58d25092a1c341e380970aaa1a2433f90551cea10647458525193e20c22aac49506d60f1c04b84410052006420c8f490949) (ReplayFast.packedGroup 6 0x191496085c51fcd4b069608322a5f71a7c6ae52f9812200b497148498ba221246ae869f0a4a1744254808f01564be471d40298052127a97ccead01ae0a9c1914849806a00842bc8848a5ef12dc25d8ab295db19a43338aeca5e312ec55b52eb8a522b9a96fc4ad0a914b369668af10a522ba2966c52d0a562b72960c0d705554afe3138554a57b0dd41bb809306414abe048809306ed0c8e1c08321006e0624971432186420c8c01b52838122023c0e550fd811a43f2880c62d22014926334866718c936063f68d80a44b0ec45ba520b85f20aaa8edc7f30f3e432a8e5c3e7090146fe2368bd0a34318c433783210af6188a7e2c06723953bde0b983749d9f0e7c9664ea184ae0c9a748c5912506166272cc0db03ee44b2601c5e51805395e2e88fc49abb18c42e890de98c30e2c5d24bd18cce1fcc3cf87af0f8614ac280920b02e617f42f985cf0d720a5496f4ba58c860c6c1c092ea96a719943348c66865718b43bd87af225607141958b5305791d6e0e2875b07612d4e04b91da950b04740fd81c68d6f097c2c3ce59234106a60d48b5317a22a1435b83f31b8a06a42348587174a4afc20192c0974b32042018bee950b14941c08a85031a357423c85130c420dd49718301004e49641d5911a950b11a40d48b5317a2161c542862d25e218b433292bf0ef61fcc12f84010f821e7c7188ecf18c24af45d28dc78b760d54647c4f10e99161e0d48469150a11a4647858718cd323e33292bf04be44125f1c6211b8e1d425e8c62d14e6308c60b825f17c6147c6ae8bd11b812f8e33284691dee30125e8c52514e60e040c68d5d0a262fe414a862106ea0e2c3a888050e520ae25a9c1a91cae31dc5a986b707e60fd49674b538c5a11a46478c791372270e2ef8c7293731904292818d1aba11ec23c85130e9e187475341a9a5f206a41fc862d08d22d4c4dc89a9138618b45e892f693732a3c63c89b917c619949124b53a5f206a41fc840f237e2d4c750862d0cca1dec3c783f923463a4426b51bf8c5a303c63c89b917a319948df4bc58cd24aba542ca8515392e4e3de929696a712ec5c946b7890a147c6e08d5c83534be497d86b713522f144e181a9252a49120d4c62d0cca1f7437f877b0f1e4bdc0909143035212dc5a941a983fe06a453e809917a1491625b8bec978b48d44e1c4b717dd26a625b8bc48d6f1adc23c847b25f64be498089a9191214742e88539087e3a8425485bd247211824d4d2f90d6e14742e89301260618b433786650ef61e3c4d4837d1c322724090924493534bec97c86b70a3a4c04981862d0cca1f7437f877b0f1e174492485391386450c4d48b6303fe06a404b84a8938704842ef89c2a49327240909248a60717446118c210a72307297dd2f90c5a303c63c89b90cca04843bd878f09a6130c61b46b7a5f24c0c97d862d0c8e39d435b8c22a60718b46078c55137219a426281211b554c063168e7518464bfe8f489caa5fb0e2c8714ef78fe61e7c77b52f9a5f24a1e28f8d5d1b82174494352f9a5f24bf497dd1190c5a11a497d862d26023df479992fea60330847998c1ca5d70dcc3a792eaa5ff18b433287f30f3e307476785df18c14bf697c862d08d239d497dcc2325e3319c26292f0a5f318b42348c8f991e3152407c66f006e0c8440752f7896e267291dce3b073e48ea72bca8f18da31e412f86351cad323e6478c368b0f19a431692f10ef617f426387c1187e29f412f8586a5eb0f9c24252f38f361e8a647c4c70cd231e43ee8531191d4bc633487dd0f4e42f49058c4ca1ab18e48ca46d58daa17bc2fd91de9caf1cfc86a87e30bfe395a977c05501614bb61c592ca89fb131c27e4c298a5630a2975c35519fd275612f825d13a94ba6322857f0c454b9e12f825d13b130e6298852b18712bf658185e515f94b963a78372a5c3187430992e0a5c7445c1ba830105551b5631386d493a7097c4e952e1850a16d296fc38b06ed4b768908648a5b7095c51f52d98c4e39ca5f5c6350c6e2faa96bc257146d39662fa8e58a5ab0c6c1d48372a5a74534968c1731b8d4b3e317866f0636190c3114ead9d5a0aaa966c35119fd4b2e35a8648a42b42f45fd51e1898e2fea3e2d21523c21f12964c4c3185d273e12f825d139d4b1e31587bca58b06dc1734f49a2064852542c6650c562a147a48a8ea58319943158be31e922f7295fc6650c56316c7a48c6c9d5b15ec75652bd8cca18ac7398c64a54f1cf495352b98806468a958c40109a1437e33790dea55f13148d14de38806378a956c53118654aae12c90d4a54f17d419352a184be42c294ec69521c54a6e30286090b5d4a6614a8d64a52b0c6c71d839f0c860d4c3a7834693b709744ed479589861e526c5c1fb1b1536fe2cc8593082a36fa765c79d0f2618f4765528d8a5a1ae2765c4c30a5a3b2a943c3810a3a11e40c68d5d0a26187431087d906ea165c18084970556072492c8027241d4a0e30f87d8a5030c6c322834aa4f709442c951a38c56468a92fcaf915ce1d445865259814e08640e452498c563224332877b0f1e49168a18c4aa4771d3c67f4af595f6179457a52358c6a19948ca5231880618ac3ee877b1cee1dfc3e08491056a2c526aec51f0702357273cc3f32489396e73c86709b83396c72e8e610e9e37041c0818d039211f488385130396092c309813f02aa)) (q (ReplayFast.packedGroup 6 0x2b14191c40f1d16174457683810b7a3a442c8809106464b344104ac595da203c7bc862b16a64c845f94ab7895a0a5a014caed005216dc40791a115ea2bda014c80f177e203c9868ab70ba2149486a802907f2203c5e292f0956f2adc4078ac515952f6e3cf84fe958b2adc4078ac5156e203c564862b16a6203c3f987dd0f3e1e4c18d9324956f203c1c08ab7177f492457d4ab796a62adc7bc84b3177e2afa55bcaf115a22adc31587dd1d962b725dfc46d0c562f442598ac2928b01640e5480fa53a203c48cc18d0702212428f8f7d0a4e2084120831b0c864b8c988801f0cfa483498f81550cb5203e94e880f12322514316884918062efa5e1d2010b212efe5a987dd0f4e0e045df817317862f6c25b8be097b712dc5ed4bc397fe2f448da846d0bca2f0a601c919253a2514424838106364be401483f91d1617445a98c03183a3024497832324f530765e2912c80533a2c29285d100520c8c2c84c038702174418d931102e64be47458b530c5a3074601927b26120c8a93dc591259e0fe498e50ff86aa197a60ec38106364be429587dd10421e9c19184ff09824b3a5ffc76917aa4c645fe4919a53a2514424880f12312f762698a8521fd203e42486410aee0e04318866f06364b3c4078bbf03122f745ff867d0cb62e94267833107e216ca5eec577259e190493d8dd2901f0e0418d92f90aee17447458591081a203a48ccb530c5a0e0448c8bbf0fba05cc3d38c1d17ba2fbc9948c6697bb46d425b8bdc92330e0418d92f90ba23a2c8d0840f0b220c8c48c8820a6132084296890ca53b21242db85bd128a468625d8992a25b176c75a4da590920d541c0818d1efa21242de831b0c8644b433e858d241a19740ab93229b0b4c2418d92cf0fb213042cb83f923452b7e20985949387058c6c2494590924a541c08adf0c5a21244e1894516ee2f9c63c86671b4a0c6c5df837526223df41c5920d03f6200a6d2c5bd096a2eba4a2c5db12892fce1c08bbf8636190c9718035234125161c08adf261221242ef8c730c820c6c4a292e293872b7c42489c3177e250412085b7179b176463a4bbf90922b7c2ed89c3927231e412085b71385090629285d107023a4420a90d504812b7e4249295031a4c4c0c481730c5a21243378adf0fba1e9c6d28bbf17e60c6c3218bcd17ae179462985b71f5612d45d18bff24f719f47abc3550cb52ffe29c840b099d2f3626290cb09fe14c45e64bf397ce4c6462c4bbf97fe2efc86584c717e5369631693130fba1e9c6078c5518f213147ab4adf831a4c4c3168849264e2b7c33887dd0e621e9c6d2818d1d1617440b9809112822a4c62c83231ac617642e68c75057216dc93d4da58bb62b7a5bac3f917892b7e0c6931302e618b462a8c7916ea13143ee87a7253a13fa4a2c5df18e616dc14285b0909321244a28adf159a12dc57c4adf95be0e04576818d128a3a3c28f8f7d0a4e39a47bc8da51cd243fa906c381260e4834975c0cd0a912b7e4a28af70cce3a3c56f494595da063491789449b4b07ec6d281c6928b2514975884926354cc6332866719114c6e25b931797da176c5f852eb928a4ccc63b5287895a1202896d11706ea0c0498b512187fa447a72ec11f231925161c08aed031a147c42486310cde3df4293869f0d1e251472e838b224218b43f38c2322622d7272ec381031a4c1c1bb8093227a44b24a2c381031a18b472e894516ee31e433387bd21c61d5c1c583b5225a07ec065920c9cbb063428f83810cca1f9c1c5837706ea188418a85171cba440408e931ea24339f408e81c703f644848604f7d831a147c943851495db3df474792eb15de2bb47388adca5d73df498d8ad910922b3457c8e8f098a2c2497590dca6373df4747931b26620c6c1c088491efa3a3c99a8aed0fba1e4c3d39324a64305cc86d9320a66b2b148df8adaa66339d4585531b95da2b7e7388adea493176c57b4f7d90924cc47be8bdf096e315a90aca9b06360dd41c591330bea0c9c12b8a489efb485431692490fba1e4c26284d3023a2f141fc87a71efa4ccc98d817306364c8a999c5db18f53df65e28c7717da122c7be5215a49218b43ee87a7182230845e3846d24292f6e2f28bdaa66318b4997cb530aa94cb611f920aa65715dc2ca532986361314334862d0fba2f143c987a707f2134c08e932302e646d43b490cb18994c8e1c093229eaf3d5c27f53279826176c6075137a1b644da992c381098a4c845e284d302e60fe408e9323a6121f649718597003e1a2498f5321a36a358c567846d16154c7e0e381cb01e602d298ec4c123454c6e8da8d6317e211b46445319898a432a98bcead05564c5600f803508314c4e334866718a94c4698487d90b253eae31885771f552d4e3338b529b03360439e83270bf617d432551b5898a46d2987c5fb064d0c8e2bd8579064509061c093090ba216442c9840d04820c8a569cad3261b12ec55a530b8cd2199c6024e8b8a4a17440558e8a983b307461153098c3e15ec9715307819e3962982c479093d435604780950949239682f887b002a199c46a90d511c94c0e26191a28047024401192bca60340642a790ba901f46841918025099e203a8d0c031099e468297dc32106e54b06013824f054e0382407c631101e01c403985b49093174497d8849081e10542068381063638ec97c874f1d9e) (q (ReplayFast.packedGroup 6 0x504314933116e21fcc3cf86710e7a1ef4402893707020cac6448b0918ca14ac8da817324290cae314814116e224dc1c08ae917fe0cac9508acc86570e040a08b71126e2ba431493310fe61ef4402879f0ce21cc41958173236a2bbc3b4829506e60e2c3a88c2e865705045b8893715d24cc41954bff8c5246fc120825f15dd0cae3148381222e0a543de880506ea0e2c3a88525185e14ac35c85f50656497a574c62926621fcc3cf86710e620e045868c6904be2ba45f88525148329040b98a991ac5290688b82950ed124de0a0862926620e040c6893706ea29041c58a9f0f7a20143a88a7e926f188449b4a4182824cc431486710e6206341c09117052a29043b48b08948306341c0911725c6007c14a837507160504314933116e21dec3c7851f17fe30cc520931f0a4e04747118bd308061ae42f984d498670504998838125f206341ba9117052a4b8c5ff824d0e9e0e2c3ec851f0c5249641d592c108f235446af8527095e4b842f290b7188d2ffe3148b0d04be43425b8c14115b229d4610862925412bd63138e7118650986314877b0f82485c4dc884b180609840748c9908061b3e36784be937326e415c4aed84be36022aac6290aa92a3e0e287d1852a0ae2393cc7718ae2a445748be48c77131c57684fe82834a540a080290c7631b43338b7115e618b463090e28c774a540a087d10c7631e462a8c370c7a14c45d2838b2266202c3af92248c7718ec0a087d1186e147c0c68a8f15ee097c49c838118f22ffc31e8621222e0dd414a83010716496415c8727218e0eac899911b0a4e2bd260ec38b14652ba63338ae896bf0c6c9728cfe8fa34a543e84a338c7a131c2988a3322651f460a087d1174a0e2c3148b5f0cce2d9e31490e296bf2ddc5b3908916bd2f8e05580488fa3147c0c68141070224dc31d861d0c424be488b92e30fb21d3c92c87d1258211e46af84af25c22a325e6c7c11c612a362ed8bcc8fa306341c089370c42445c3a7829525f2147c5f184cb0c3a184c0a080dd041e396475381c90a2a025c2348d650fa21cc46e18a930bca2a325f1c1410bb62bea4edc25f13b5274e12e89d297c305cc0e34b6ba3ba333a57fce292265276e4ed8a5c95fb2bf462f476984be0ae226dc7f30f3e1ef4402863d0ea21da426d838b02e60c541ba4ae988da48c254cc4690c5219c439882bf012e1ebc3d9912314f30fe42504141953200a40a08b5314f205cc5748b6b00522d4c57f85db187d2bfe3b487a70fba18b42ed8afe96d700a457ec5db18b52ba66218c5f0ed21e9c3ee862d16052a6653c817302822ba43148b5315321fcc3cf8769236a176c5fc4a998c522d4c3de88051532176c6164ae98c5229e40b9814116a62ba45408be115112ba63148b530fe61e7c57e8af10ed22ba257ec62915fa1da49508c4c95fb18a49508c6695c3176c5b54a9998c21d4253cc141070218bc53c432b84be0caa53cc31b0c862122529c6290f790af612f82bd13732f8c8eb4141828218ee28f818d070224dc309862125c6445c00f874f263e29049838549019a0d5405a834b027e07220d4c66f22fe4b8a0a0c1410a3e0634014838117fe184c31084cb25c6445c00f874f083a06a49838549260a0d54570834b029605140e341a9870206345ff862125c6147c92c8375222e0a5401384c1028200a428a89b908f2483c0e3811d035218ec28f818d0a2a11a417f463b8cce2bf43168dab1836179460a41a9835239fa0a0c63b0a3e06340148381126e184c31084cb25c6445c00f874f09e24c7c20f8a41260e15241aa84af0696050422f4a418a3e06346e08514926f147c0c683811b8a145c98392de8c7718ec1c0818d17fe18841ba838b14a618b40148a41152e24dc53c4a4194a613c45ff8ae10c760e040c6862106ea0e2c88b829525c6009c28f9259098218b40148a99148243dc23c84a5093e025c1fc8c1d190219944254c1d8cce468a520c18d07022ffc31091170e9e0a5497c861309961874316851f0052037472c85151d4e11a40d48dd50cce17fc2b6832b04ae2902570c6130cfa0d5432e4a9998362fd449bc63d251918ee1c0818d17fe18841ba911709e2184c28f925907160a54971802714a62b8487b835508f2197c32e8d5f0b7619f42939305094a0fe404b89370c5a300c54e8a990c761ae2601c6671e9124de12f8937057a2f8e39887c695c306341c08bff0c42445c14a92f914a618b428f8e590a2a11a473b81a894a700a47348a5315aa18ac3de880500522c0c0c6838115c22f8c5ff4a538702063428f84f10636190c1aa92f925c6445c1ba865d004e460414a8301075619f492c84c101c211e4252849f012e0fe46018a590f8a294a601ce690c52212a5ffc18d070235446e28479260e15225f9d28f23ad2f8686d8768962b1e9c5654af588f21452576d2f309d11e462008bc4878f11b420183c71d921e440b987c32532445a575c40326052b4e2948550909319bc97191170062212248cc3f1087d212601a84cf2309203e31490b08483199c3159103162900a65758029031a203c424887f123209042de8ad295d700a40c6880f0702212457585d11cd23612575c0291233369448c4acb8cce1f72564c6391ae12b162bb8d888647189c73a4029901e2b145758029101e0c8c562880f096e2b22562cac5101e2efa562c029101e) (ReplayFast.packedGroup 6 0xe040488093019e0344663802281e303c405a4d858b32164c2bc84189ae3462c0614d678c3e18441a44d65a3361af26afc385044634c226ac4c509a916ce32285b29ab315ec13385929aa33f9c1584d2383ca4542666c0dd052e030a658c03703124af2500cda725950e8650083a085330a6415c425b84b61db25a0c66b0cce2d0264cc6690cd62cba630c695204931760488093222d316e34081cc97fb02545fe4309818e035c18445558316155262ac2f905592abe3478aaf0391311e2a4851485530be41544c3f808e326261bc23f055d30ce0f7915097ff00c46ac45458a8a07240e6809117ba042c91b805d01862ff61f3803697f312142bc83e70b2d2f7e07f8132853b173414e4bdd806a00c4336915122fa03745edc20901852f461f9847e974b30e4617852d18ad2e263168e8e97070d1c5b8c151069d2d9e18182888def040466686f71cc90ece1c883b2962b11ec24f48498a3e212257dd09315eb1a548544849899a062c42492870a2d212628f88490a2612040c59106848309049648c0695db184c2d84aeb8c8a2a1c3114ae9807a01ea565c2570ed92aa606580c907592a662798170950f0c745434a9180e2035c3c8458b8c4e162a543c31f006d2a16825902d05163af2540c18b0a2d29f61c8913324ee0d9a53cc941125e14a44904a7782b6070a539c0af1e952996310834686d318b41b44a59843a15724fdd03b24e23aaa4dcc523203d24de086810f0c45086610c8ff8914f07a41d6484b8a4a348a424c51f0a211f16453852d11411e4603780d5075a0d122aac4cd0a250e8631b8c48857b12ec25b8b8284c318e446a41ad843a15920a0c3a1063606b40a08b530aa906b61c080290a4605040c683750716445c14a81ad012e0af40cd854d04c11c9e31c92ca89b719142d842618c52098426d8665246a212c52c44db8c52136a130c6670bb609848a28a80857b1e4415e8ad714e6308c12f86350e4d0af62ed8adb057a29da3c8caa916b20af453245d78cca199c61143c788062a1a0a0c31b028106b60148523070246b20a0c1ad0bae05021d0c02906571a741118381073e495a0a0d3310702084c195893704824cc43148141078e2a120a0cbf102822f4a195c21326620cac62584c315090cae1c0818d222e0a5499886290052148c10e81c9012e176c4258a9e842730842ed8c24835b06b410941878702061c983421384260e84998862907020cac6258c8902823192195c2130bb60caa2e4cbdb0fe50cae014869d0446148c6278c2509862bec0ca8bbc84274cc431483810656312c5bd8c890282319454d80290a460e040c6837525c6445c1c582a7052a2a4410981c9012e1d6c15d432b8bb6313c61284c3153e2dfc99886290052148c2e48c6915961ef43c987a70eae134c08e832b02e6140c54c825f161917260148523070206341ba9117052a0c04548853f0426357c0e48469012e32c46b2455b870206341ba83a907562a420d6caeb035a190c1c086290052148c2e484f50c5e21240b987c50ab618a43c8866902822e7a2adc0290a461f1426286990ab6149c5d284ff071628cc4fd8a7d04be2b923e2c4c50cd21a6431487f3178a1e7c20084ff15d22eea2e4c66917f2050461141ad95d6190c2e484c509ea18bc0148523070221240b98187035a176c2628afb137229b20d6c6990a46156c576854b035a12b453c87c49373131457d86990c522bd42ad852713712bee20087c495eb1314334862915961e9c2818a9904be2b0a2e4c5c90c8244b22e4c4f5005218bc2918381109205cc2ed86690c5229dc5fe8acb098e1e9c28185c915312bae94a8aea95db1a64275856487471a642778e0e87430e040c6837507420e8c5484aeb974a0e2c1d483ab15222d4c5b38ae095d3149c2ad4ae195c22dba548c38125f200a40c692e32252009c07084790a7a357a543c40117112a1661092b917d926e658a84fe926f30bc5758bde8baf0e0401485230cde175c80f432b87020dd46c581c6848313148f041418a6224da014c32b00520904636866702822bd4637424180520504195824118fe320431a8c17070230fc261852d06362a144dc8c5a950b0c6c120832b0052305c61f84c31902050463f8381031a147c1ba838b1c5a2a146e7446387f2118a120c2410cce0cac0148a87232a48d48064a878c4e39cc581432b86360caa520c66723b524de26387dd21121e9c1c58ef709fd0cae1958937048248d43148aed152524de1958af70656295c5208a870c6a24dc4f24a8786562bea520c32b02822be24dcc6490fc61f843d090c725a613fa49bc56b25550cae12086291cea0caa403c17315911d663a88d67100d1c9e3ac8a851da1172612c8a2286570904313932f0482189c19584db953a2bb4585432b84820cac1c0818d222e0a5428f86270cce1dec73b878f08d2145c6af84c10a4e2f72195c381031a445c14a8a7718462b6c12f89b884830c6c120814100524cc46418c6f183218ac63f83810f7a20141958c5d17a2172426d8c4086570e040c6837507161d446204241863605041958a9115f2097c63b8b710c524cc41c0824118ae1c9c33887f30a4a1cc43cf8a40848305041958a9115f2097c63b8b71186609045f247d18ce21cc43b4c7d11c750cae0a0862926620e0449b832b153e2a6c543856b17a2136c53f432b8636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x804747445f802e05fc49c845f002a154441084f11d2115464b183511196154494287508aa3232c038838b07222dc418d88b288bf24e4037806d02ce07ec11b8e8f08bd118618d834a88bf258c038806f0aa21ed486383fb87f61d4211bc01712722084100c4f11d25005e100801700de01b40b640178402036406a8549127201cc038806f08c2199400b86270c6a1cfc3f090c708be14b43a890b520b23ee47bf82f309ba168407f81df243608dc648445f802e118410080d901aa15244418799121a23dc00a88d50e7e1fb43af87e30f1a01cc037806d02d207ec73e87d308be20ac1fc821b09a222fc26083b310691e6600a807300e201bc85a90591f723dfc3f385a1085a03fc0ef8d38802f118410080d901aa1524406893900e601c4037806d00c614b44108ed3216a41647dc8f7f1c9a204401e80ff02d207ec48284dd0c7a14b433285510f6e1ed43c690c7046e447c3a883d9002e345a230c17f01ae031c039806f124211844b1882122720c447d084e1210d118600a88e7124201cc03690c50fc61e343e2890884030804490811d127201bc036890922861e4c3c687eb0f6e11840b781fb100e1542230c921218a0d544b14201823a036406a8549127201c40128019004e04b40cd82010a5a3b4c41090592152055400a901701d611841798279211a40dc13582b305a61f7c79e44618a5a1f9c1e0ce23120908060128019025a24e408e80d901aa15240bf888311ee0f041008e7d1d1e0d5428f807100de01b40b781ab1946144a1e0c90d0403208473e891c82ff21c40bf88371042415431989630cca080448284c309ce1ef43cc420190e220dc410817f08c20f0406c80d50a9220f4038806f1f2e21d44b18893102224e40368905110e0e2c1c98395068a058c0ae8ff51eb2080408f8d2a910f38b4711905103f6047419a8166907b20dc410817f107921d606c80d50a92208453c487182fe20dc410891c906f190c0bf8e8f1271201e039806f214213847d343c19272232c403882082ff11841e0817f1272201e45f852d11990f060bf83c112191f1673d911e87831f140bf84611272201c28f86330c921f8c93a9149078247a447b852d12110f0629383c11055201e49c87c502fe149c23086130a2605cc40381ff1272149c31986490fc649d48a48837078314b430988411b8a0f0454848378c2620dc4a08834906f184c490839110690f061e0885e906b20ac6e288a0900f18cc80a47c582fe24e477b888282ff24e423080d901aa1f14322854902fe23142ef88cc82ff18cc32487ed0ebe201c41a83b10c6619243f587bb1b4a21046d887e10f2e1f8c93a914900e201bc1c5834510be0f0449784c7159213a40ec877710ea1b941c6817e878318143098dc50a3e22d4289876d159605cc128825d10e235e44a583870ba60a541e082e0906b18cc3248db10fd61eec6d286450fce0e541c8839310ea221c49388350bca20da493c6131b8a3dd2443c9270bca24a243ac6490fc21e5c2638ac909d220660448fc4900f18cc32487eb0f76369430a8613112e20643f38391071621d41c08dc506ea201c4434db18fda1d7c10083b4899303fc26484e88f8b191449085df122d11863e28e7f08c218cc1a88e8907161f9c4908db11e913dd62ef88aa9d9b130c3f187e10fd61e3486387970f763b2c8a1911f229a139c2a8812107b207540778203234e10aa744c07100de3a22738c07300da16847664941862e0d923e2ce7f08c239c44908f750f8a0c5c319806f00da477c08e87d3128220aa7bac07100de0e7c7444e71927214b423086271eea22d43358e709eeb118449c90c50fc61e34296890d0a4e39fc3098dc510823dd48a189089eeb04844844f4980de01b44849143023a04840b3821b108139fe49c888301b203542a488970a5a39fc0398351214539fe49c8883112e14b406c80d50a923d24038806f1f2e220c1a88e7e9e931684322888c88c324e423088931106208477bc52d112d3b460758203243e01ea53cc07300e229e273dc3f908bd118649c86431d1e036406a854900e601c42308a79a0b242d441ec5a10c8a2542230c9390c86258c74780d901aa152448e8905098620441d7863300de01b40318025003213cc230845714f244cc73d87b70f1a450c08e8121107a250610d89409cf70bdc2a880ef03aa10dc3ba87090d76080c0cd8121025a39ec3ea8f7494f301bc036880510121e343dd91430aa204740fd894186a2059a230c07300da2504402878d08c213424a0c63300e201bc4a09132921b24e453c852d0a562432749c0151d23235429688e69d1f258c296891c9cff01cc038904709c2413273bc07100de187c308834a9bbf377c3f145b380e601c403786450b66187c1a7494187163a2249cc9410bb624e273ac3d9230d11861fc8460909702bc4254d4b8d3a352a739c5d51d25155628f85549ab3174c6ac4c998cca32625a0c66516813996316907897bb19bc5ee4e598c861a641aa8dc29c630bdc9494d2b80ce470a562c067256d128e3208ac48943128c34484a097bf074c5ef47d58892010403d43df87be111c88687d50026000c6954e298c56460a707c307060a03826e7c12124a5370e277865c9b83017420c417fa33605fa6d3c2a306ed36960ff85509b170ba417383050561362602c805d0385331e09c834a8047) (ReplayFast.packedGroup 6 0x7962178e55088e004c76f806903ca3b5c0f38edb01de07b476c8089039e07cc77382f323f21afc8f985a1000f01ec003842a885f07947bf41e9888632fa0f2c0131dbe073c0f28edb01de07a42708ef103ee07c47738ed921ea0bcc81b41e983ca3b6c07783df085d07960098edf1ef207940f581e91caa3b647788ee701da1384349442f9e923952216cd4f1dd1106e8c282b087a73dec76d40139eea3d2400941fd8b560a22009ced700263b6c0f48ee703d63bc40f28ed90eee1bac1e98e3080273954009803f205a3b72009c01301d6073c0fe80790016465a0fec0650026073c07587fd23623b6417b81ef1dcd04f606e80c908a6106c04140139e92004a06ac6ed0ee610b2009c1cf01b639540099171233a3b747708f9701160bc476b8ee5066207f476d80ed03ca43d469540139de639542cd85ab0b523bac0098ed703ce3b6c07584451dd203540678cdd19b60a147cb833f027a3e1c76e40139de616ac72a80131de207dc0f581fd1db5004e77584e10b36073c09a86ed0ee6392c2178077001e004c695905185ee405a718ce311dc5392e270842c83fb3bcc72a80eb1dce037466e8cdb1dca392c77585ab03f9392e0e782f71c96138477881f11db243d481bc0891a55392e5628e4b0116003c770842f0b364672816cef31caa03ac06d823d24aa45c4775859b088a43ac774502585820c3280bcf591dcd405690d8eef03a6058c76d4ff981f20bec0ccc1991dc93fd611e90d68b3f03ec2cf43db87b611ca006c00b001a45ea03ed17500f93f9e1998ee4965b2cb43b74fc580da03e40704fc19dc23ee6160830a9f67022c17791f89f2f0a2c77283371dbd3e1e3ff90c29a1334242384f7f9e123b5a7bec3b91dc93dee72a8f7982c23bba7bac3371dc93d661988ee49eaf113c6df438981160e227a4ceef02ca3b92002c44700093d1e28691189e7b3b940a88eee9e13053477247438e86250277bc3b11c823a82769c8211e8d3ac67588b789d9b149424f4ea5891e122c7764e93891620f2748c6310a753a3e07f8d2a9bd703946f54e8980aa04b248cc0590c62246267dc05d025924661f389188267076488686f50e1204cc67d81809cff46748c982e691ff016447f4e7b826e2b14738c0130851151e2a38c4701c1393608b819093bb27744e789f69c5b190c7ab4ddf86aa0d12631cc630d95371607c8dbf80a6020a6d8c4ef0a8135b600f8d69806a10726b2c391118935260909100988f034c06780950122311a69cc08f012619f434082e6992f450c3158dfe992317548704bdb898e13fa5b8c31b18b92bce28d85169593067c1024a8b812602441bf837689c735a42718d6c94f317446df4a658ba216424f2c6670f79063e1bf818f054a4bea0c7c037031e4af24ecc66723b126ee4dd8ad893ab052c1a449bb88062b324b8c50d21f108d61168235064d09f6116828b04f9252e4f28af304b2295a49cc05f192e1072497c9d525ae2a2a494c25d12e917fe2ff83268f8f18c431785c68b1316243e3873d261e4412493c1d706d524868c887629233125c20f490da4220272484c0ed0fa924064dd8121182123fe31888ac91ef04844b842258d0a19ec1128564919719141a748c58cd6438a45fc937006d22d6311833b0b6922ce15283788173015405c458784ba161a450c6690ef5225e2e98592910f3acc820828b204521d6344868b039121c601a802d004e007c1c092fa909b146c2918192907b0f6c2399261080d03c602680f090572f6c1f380c2904320f4410882a908317442cc483d834620aa41bc61314c920d60ea80ef0db520ae784819d1df920860d08fc09027290c4f6825f13b1204612b82591601203601f807a8487090c6a44807870a07223f5c4ad0a1a49323e9c4f503251f160ea8f868f6b1c4c368479987ba10aa3cac03b00f51e4604580891df516ce0cf80450139159e028827104d615462e9859088c31a642b2445f8aee16dc2c9442781f2260a1f6c4ab07da10fa123c2472326165a1e0c6430cb509de30e85130a2e0fd49434253895a11fa11cc35104360d7211bcddf0e7d06f60f28190837706f40dd4201807a04040ce80eb0302359403d41fd865e0ce448c40d9820207440c040638f2a494a00bc17f127201cc038806f040208dc86287e1218e005c44b875107160d3c30f85b50bbe223200bc17f002e080411b83c1127243143f6875f0fc64524038806f00c6036442f895306a223340fe831b069e0e2c1d841fd802a239c06b80d5075a22d42d9876d0b7209744a540d9a18a1f84863807300e21d441c5823907222dc430f831b0b6a22aa031c17f002e080411b83c101b203542a4893902ba058c22f83c102c6057449c80631026217c1a888cd121247a442081fd121a24d48a388b483fb43143f1878d2286048c08f84c30fc21e5c3f492510c7236c496e84e909ce07f409884271a561b9413b86a504a60a3222fc01500e201bc036852d08be3e5c7fa8ea507f63d6222fc07300de168473890131f663dec1fdc0eb026200f464f42398a5a18e4766807300e2213448085b50aee159c11c88fe87830f0449c90c50fc61e347a490c50fc2431c038806f07f50f0606b807100de11843c842378402220c91a89208403080411b891c8403005c49c807100de117c08e815d040220844b1834507160f02100c0171272)) (q (ReplayFast.packedGroup 6 0x38c7a48e5500ca0a2c7718ef31dba03ec76d81d300161dd435d8185000634aa005cf3d1dae001407d8edb03a6002a0c2c00501c603347a48e550faa01ec7748447193d0046008817b82fa3b7a09bc557026d004679e8ed71dce077c00280e3019a3d2472a806504f23b747798ee300161dd48fc8d2b0d76488c00180110faa01ec1408ee9088e166c6778eea8017001479e8ed701c63d2472a808b00163b8490d8911221a3ba436087d482eb141c0c940059e9239542a1817b000a3b84176808b1e9239540f38ee3030a01940ba417b9dca3b8c661842e800b3d2472a800505160e22002c1e71dc60014039818500263b940cc83e102f612bc2558edd1de23bb4116808d24c60bd48b783330ff1066677281e71dc6001403981851e92395403280131dc2022c17691eb244645bc1af819901c212bc92d8ef106670ccc9238ed683333b8404a81991dd90d7e770808b03ce3d2472a806505fa3b9c21786928333173442d417b86be3b8a002c1991dd6061400980051dda05ec770809307c2322c76f86db00de3b5c7a48e5507321acc17984388733074c0ef839882f73bac0c28f491caa0014776915d0ee245bc0bd8bb51dbd05ee23f82951dd606147a48e55000a3bb48ae876b07c606640098c8b1c76024417885cd08de3b64359817b116111fe0028eed1dd611fc4c18ede88ff06147a48e5522ba1dac902823305da1acc772842f053a0bf494540059dd63d2472a81e703320194009809519163b7c00286db1dc20c4477282fd1dce10bc23f46db802649e41f040058332004c04a8c8b1dbe3bac7a48e5503ce019417a800505163b7477283c507723b6c77381d506be3b8423fcfb324461fba0ccc0df033110e67be8ee6800b3d2472a81e700090e6623f8ee6830b0e647438ef302fa3b7c2d08eeb0b3606147068eed1e923954770843922ae3ba221cc5cd00821124752883d0b0217021ccc17d1dbe166c7798399061a037c2d08eeb19de3ba40c28f491caa11244c943999de60e6421c8c951dd510e60be85a11dbd0e660be8edf060a0e642d08eea8733166c0be8edf0026383421c84af1de23bb404681e7075e3d2472a806505ea3df4773869503c60e62364c5d9149510e603980e1005e10e20becf4902fa395203ec27d007e01f22a1c17d1dbd11fe1de8eda87133b8c76e835f85f2409219cc4550b563c7c21e42e388860b8a0becee5066e0cc419c832f1dae1bac77341138baa0c32015ceef02c63b92006c1d722c900060f3802b1dd6044c76b8eef00023b7c0068ef106be3b6407e817d03a63b6c7bc85571caa04dc77685a107ba45e43b7910d202a3b920bec1131dae32fc07e8d2b001a3bc41af8ed90066023477684ad0a1a05f21bdc08b02eb45a45da4001800239547fc8ee28003044c76b81e7197e03f4000817503be405a09bc4ad12e100060158eeb088e0034778835f1db200cc009808d00023bb403d84ad0a1a11fc362854309121e242a684be801b003476f837b02263b5c0f0802b1dd613841af8ed9197e03f40f3813701163b841b7824486f7079c773802b1dd603f40898ed703c2138465f81370d2a248a006c02b1dd616840898ed703c2138465f80fd03ce003409b435f82263b5c0ec8089197e03f40f38d2a85430334888402b805612bc77881131dae07840f380fd197e12ac776808d1a55061664a8ef2805700ac771414981fa486a015c1131dae019c65f803300560bec17e82f91dbe3b9c77081df011605240f391f88057044c76b8cbf01fa00cc012802b0026337466d80e11f8a038c07d8e551db6074c90d8d2b221a022400086c11db201ec08b811908821fd47794149a4462c3c5da4113830a044c77182fb1dbe01a40888ed90712022465f8b7d1e123b9472a80eb029106160888ed902263b8c17e8ee705f23b841af82fb1dbe08cc1c480df197e03f4019920523360a840c285cd06f50e2608980df02223b64012802b03a2076c76d8ee71ad63b8a089c1131fce3b9a1bdc4f502fa3bb2137c17d09021474289411383ce09bc0888ed9011232fc0ed8f751dbe01a436d86c924b645bc019837b1de2044c2d08eeb1de60fb421d8eed089a13e42388ee882270e2c7ba8edf022604440188d17176a3b821bdc033194e3bac7ba8edf0b4201a40888ed9011232fc0ed925b22de0e2c0188bb524d63b82137c6450b36044476c81db07163dd476f8069011204540898cbf01fa00cc00e803119ba336c31185771a2e3b841bd823306be38c43f882a105661734776843707121bd40c2826f09ea3b7487d82591de21a5459c4e31811232fc9144d178562492c1554cbfa0a20bd476f4c9f9dd6353c777433383c60ccc7734c9588a23bba562c31d25c24ba2375c1df00ce079c3758ac50d761afc8d9921b00161a4a562c1e719ba336c3ea8ee90ffe01ec22084471dd63bcc2d5843a8dd7077c03381e70002000c90d91c10d270bdc8fc442f9dce077c76b81d50293052476d442d8b4210aa1e9ce71072d0a76178829c83cb2b14214413da2de2ed2009c13d0026079477580dd089210b477741f388a61c8a009c013027b39540f28eeb027a3bba009c1e700260224000800b1db207b40f78ed71dce327c68b401380263bca0e7c789097d004e0f381e51dd6004c76f8069039e037417a91f90d7e1f5477483e51929079e07680ef07a5) (ReplayFast.packedGroup 6 0x92414889e98bbe1b22124c29113f227c44f48249148d32166b3856695e702044ed49bf80d647d2040c23d137e1b340408d0d15e60cdc8394af3937e08f436680811a1a3e824dfc051137d297612282e4945719b431184cd899a132c01b49db883e08f44e2c05104e215dc2b3429f9f5e3be47c58f451f7a0a7c7db49bf847a467a4cdc043197d265669b8f668fc308f45b3919d00a22654135441f88b6107a271cf9b20de3f4c83884e320e916be4cf91451335158e11e897b04e114ee2b18af30a9513ee3f08202883f116411e841f0d9a423a20fc645089e01444bd853b0b5e13ec2ea857d083d265e159827a8a77265c028853a932f25ec22791ec932b0dfc71b48bf967a33ec2cb483f8936353241dc05704e11f16332866b16851d563aa81d903a6077c7e147558eaa07440ed8f8e8eab1f147c146ad8c5a048472d45cb8b7225ea006c0ef001a28aa2b9d2ad18e115be29585291741137e036804f117d0e3e4ed89ef04b2097452e41ed83da070a1b1c1c3039a147c61941eda4ca07b20d6c6890cfa06b212dcc85190d08260f884ad22a600cc104411f870e26ac08f863d1399047e1c3838f132e0e0c4ca89a3130a0dfc4c78317107620fc2b789c90ae615d44ba84df0eae452493a825b24a6047c2ee85cb097a46346bc81db06c515be1c389ab13460e0c4ca84c3130a0dfc4c783170cd618b4356875509bf29a44e6438f870e0e3c4cf837f131e19ac4c289ab09be18fc4e28e571b55137e1c389ab1346130c4c2837f131e0c5c335862d0ade26fc26f90d88adf0e1c4d589a3098626141bf898f062e19ac31690d9070e0e3c4cf8e57138a15b44e4438f870e26ac4d184c3130a0dfc4c783170cd618b441d883f070626546cb89c50c7e19c486c875f0e7a15bc2b88975076a096c36d910101de17841c78e5c9b2f0e1c4d189ab06fe263c33589850c5a1f743c99121132e365c6d5c9bf14e625d26cbc37f070e263c33589850d1647f46c04d8b922216d226fc3870ad6272207bc0f709bd36062dc92b49a2f15dc1c44025803200940368d16978735645e14aa588460c0c55f4991954a26440908b229927017c6494d17825a05b2677d11d19f532fe2468176876707fc1d94bf3862e09745f94197832e145a658cba518d12f5e25d8aed896a2f5a564c1d1159108060e882008b67039c2d94849806221223cac61d15d915163378544828316040a043db89160f6a32fc3550cbd0a6e047829a844b03943ca40d989da0892017c19d01b1008e01780228743191c1d04791810e1e420f6c1ed22cd180e31586028bdb19a42f64ca3870232c25d1c3831b152e663168d80965318ac8d44b158c823a9a424c01d10911bde0ed86f68a8b19e42a240238036008a31ac51d16290e8631a83a0882314840ca40a381461042585cb99174e14b45d14b098e46129257bc0f31a992b96313862d15dd125607984949593039c5644ad785120bac69543bf83de43da0bac1f1021606cc0ba43b7876e0efc3474abf8c26328a11bcae5161618f465f8af70a5a08da448c029111f175486f47e18e0e470409847978b0216fa3acc6270f7911962338b2908c9139e2dd91f6846f2b945858abf161232fc57b90c50fc21e5c2f185df0eb2223c4488ad7098608dc96e84e7106a2c163b982e2957f33bc55f8b0b0bbe371c5824cef997e12ec57b47f5870a1fd266ed19d06e5336e142824e88c30874291846087a30d4c1e8446189de1182661c69d0a4615922e4c1790b912f8608e8be0997f2b5c3158e690ef649745858e590e7e2c22653c5d51b2d327e318929e991f16ec6474c958b6e47c2642c5db0bbe3212643cc870bb23222645c51d0ba211ec20684a6837b0c6c08b81bc98b7026486782be976b0e0428f818d263d2ce6045922a9637017420e4b0f87020634971458d8b1a170256fc62b1b5529ce12e85858c5a1ebc33887b30e7a1612508c25f0f7e45242c2c5ff0b09281e0fa854893070e443a847219ea63fbc7868f93206a1234390497188b2105a49ecb1b096a2c4a458c1d30409065e0c8819703e2144242dc85b11622842488c3f1222122c68c4885b07fa281a42dc93d231120f607980b68ffb016465647f98d3a48823fac351235d1fc60e48055038d1fbe3bd85f70b051f5608581928edf015405946f5974a31ea375cd9d0b290fd61fa84848db718b4871465f89e2190c32f432582760c6c79c42918c920c9414846c38aee16e456f4543870e071a283c5ef257d11fe04a84ad229500ae0158f2688df19f434583cc887330ac2968c52885f0df41e744238c2618841a443d18d3a0e146e54399895e0b0a15bc2b70d220c9a1c4c5d30b2d0d7e0948e328667097451f42c383ee152213cc5d5005108b6334862b226d079e2ea8a728333187c3088346830b125c97a417d870a0f420bdc4f9084500ae83282b52045004e33f8c5a802303bc3ba400b8002001607a82c5217d000e24b918e800305ec7728f3d1dae3d2472a802b000a038c0088edd007e000c1798ee71dc60ee41768ee100160004009830b05861ff476c836f22c249948a8401180060bcc7738ee307720bb47e0400b80063d2472a817d1dbe0bcc176828b1dc63b9c7708edd1dca0ee47dc400380063b7c7ac801080073b8c0018f3d1dae00140718f491caa03ec76d81d30d85000e79e8ed7000a))) (q (q (ReplayFast.packedGroup 6 0x245219dc33b052209841aa828f06b2224c12e83b10eae107e3df91490bfe333a1acc28f067609842c3872711050cee42f85db10ad0986322807300e201bc1c588cb0c3e16d200ac01500e601c4423887b04c2097446d833b0c8a15dc2da433b85220d548358015108e21ec13085c5002a097446d825710ca174c128828f00e201bc44b92b50c3e184446f834f0c6e4bb2130c01504c20cec46f88e70bca238219dc0150c8a49bc46d880f20bd0986147829110f60d5483580150b8a191419c83270e7a1fb41308648867301c403783150bea280216fc387015e175417442cd870e174c4dc4291802e0a44164c4ed00490a860eb8204804b01bc036802502dd0a7e276801685230a7c736811d052241ac43d8e7d11a50a7e0378071068a0e2c0fd828f052241ac00a8d9511a9009610e8024852301c40378abf1cee4b3c548428f919a176c463428780ba251213dcecf1a4d092625d84b71621079659483290bf618047a841bd82324c7a0d8c57b047a164a0bbc0490a4a1a2c254416b925e252a0a6c9332472148432740c18b9a41c2040c0c10b5a003c04083391cc60a14143814d01f2109c1868083075e0acc1c1801d009e05ac0a781612222037425584af02ee0e7c1b18191051e0a7a0bbc383079e0d2433e831b174505ae15980c122220ce42d68081095612bc0bb90bb02d64c041a090af20323cfc8598f81091e078c1b54177828e0ef410d8349037a351c14f80671335053619c9077018305940a6815f02b20d440608e63001e020419c932b084e0b7c0158e630e46444425787210aba4c044978a568183398c0b2814d02be056419c874f0566030209ac41d0832174495a408180a6113c04183e5089e0a82007c051047a003c04180cb019a45c404083391796271207bc66b0e6d03067dd90191e7e34dc7c04081818202040ac815b21410206060800f1cc6020479b81651e5502060608135010201440078083019645c403680c5047a158c2d2864501c603dc748808702ee3d3407f8d2b03be078480581b1202505de060813500ce01440078083019645c42b18ff50102038c0e981e51ee6123c023899702ed07960e980871d1d0306028800f0106032c8b885631fea04d40408051001e020c0659171047a166c071871f01ee398c06041b1867628ac2af40c180a203040ad90011e4a42040e9808702f7110c4df40c184e216040bd80011e0e3c84060813082f7021c0d88ffd1eca074c747413580a2003c04180cb22e208f42b1859b0e3e03dc731817b026a3e3477a8fa102b609c47a0858f03463e7461f8d4305c506c6247804708860f641718921080d05ee09a8fb102ca3e9209ac00f0e3e0cdc0a790728103003c38f80f71cc6020413d82b3026a3e7c0a79086826b421c7ff8f2302b62652040c08104f5030658286ec810303040368051001e020c0659171018a08f42b18135059a0b2493682b30b4a191406680c90e3e03dc7318e9103620cec45a8a2b010227c426f856707d22974250836f0a9605ea040c051001e020c062823d00da032c8b88563026a49b42d286451d2222d419d8a2b0662030409782cd0592166c06680c90e3e03dc731815b04e2163c2db84f31a6243cc39a8bd114ba0d642a5808101fe138a040cf651ed6110c04041b185ee34ec7fd907b1a6e056c7b140c1801e0acc060871f05ee06c41a0814f20f506c6028800f0106032c8b8823d0ac61c7c07b8e631f423e3477a815b04e23d042db8043034613cc2a68d1c826b0acc007871f01ee398c09a82f11fee3c448318d3702b63d6a09ac00f0e3e0bdc1788f9906824172007c051047a12e400782eb233e45c206ac0d5026902060f084e1165a392a007c4b9047a0144007919f2339003e25c8051047a467c25c83390102107c0f082490522054c220823d00a201b4366828901a206c40f284e10dca003a0f2c53b03c220647eb41b18fc206c40d7826b04e2174c172400f9cf6003c0f247e182161fec01b4755810e02347814567812a188c1f984de883f12e4028823d233e107a29dc0ef1ffd107e148824902b2020409784b9067208f41448aa501be036c0688b670d9a054c20f80510a76159c2ae854b0a1a2d9c09787551fae02240838ad70dcb03bc800453b82b204bc6b3815300da0fdc01b810b0a76159e2a4908c897309240ac8081025e107c11e89db16ce3212006c54f00190a3e7f0909d20123cbc0ec828e865f31bc6208c191c46320a0bdd087210242348458fd7091605ea148c15b04910a3e023819f104d0926040812f083e08f4148828916ce032c1248d0d02ca321213ac37f06e50926147823d05220144144827101a22d9c040812f083e094403a806d09721f8432f8c85065e159c30e8d9d023605cc13a8248897308f4148805104e216043668081083e110419c8b67210e41ec0ef919d20c63da4840808b01fe012c1ec8ad7243612e43728765080d0a3e11e829100a20a2413880df01b62d9c3668081025e107c128827500ea0d441ae8c8502c2089c19c85bd0a92096c1d086490fd24944843907b211a0a3c34a84e1145d266e79f90af1f0242e407482f7133526fe1ec89be93e33c948008d371ed10a4611e8051233e276a040c41f047a020414889c5047a01440368289027209c40688d9d0acd0a460408af3047a2d9c20f8c8502ca3eea124c25b0742) (ReplayFast.packedGroup 6 0x18ac3d787b30802160c2fe91a295233a747a18e9a951719b428f8c9e950f062c01b47ef8c921f8c92e87bf0fdd29e61fe826494cb398c7514a6187f21f3252ec6470b89295e7318d1b05d1293e23684909083174495988409457138c1c44a0585be009414f4a018b8a42aa4fcc2e720a60ba24f9c7cd0abe079a4e7c667257d252e4e789dd04b2293a19cc0db067121263148c0286b314941ac43df81d60f7a275c57909d5005e2bf8016841b147c1064755806621222a2c6770a8915e62bc894a8e1f02243aa404d809a1c3a103c1d11ac2074c8e98d3e809f19e433a82e909b20b9a026c01d0e2619e433b866f0cda0134027820693e318b45c947ef8c521fba4f1c065236104ce08381328023075c008407d851601f20c7ca8b031d162e957858a8c2b184c30a40ad815a0174254426f84de127a4edce53257d0186055806093b32d0495f498d814e01224a9c66b0cce254c685898d01322c5a4e8c2230a46357c0858806837b1a2433a8623126e06f24e5c3810399271633e868105c10c4e16983128b93131c29885c8849f0a9412749b98d3a49a24cdc69d132f089c2084995844e05c248bc665122d25e626188d48ae730a42b9452b8cd6199c4f94439887214ac7624963898a47424afc6650cce272a19ac3350bf213424acc15702ba0f3a4a9c66b0cce29824a8c387193d252e2068a6485134674144494980ae016c0e6494584320732497c5770b612486291869d224924762e99112920b4ad4344867d265615944828560922f199c525491581963532144c28905f60b82482c72b12f123de1288b9891cf0f0c2b048e58cd62c8a470c351074e04ec1a2416d926e05b246dc61f0c22236a46fc52918e9236e1a5834903622d9a46ac12115bd234e28d868e919b007405a48558cd621522b9c57318a1231e3f880b5100d22ae10883ce912723dc50c488d832e042c28b488793a6278a441c0c925d521fe02c81cc87570ea41d580e090f702b4254486d85c220ec17247fd893e1ff4252486b803a02a41b1486586360e7c7da922e885f0e7c217431f863e331a42fc76d1c8229a242ec4ed0e6d215e3328667190121563338b3490a704e401b4847874e0382148c2911701209e585852b0a622e6a40cc3870fc302bc29281c882fb1a74111817c8f4b1a748f147378446330a39ad185055d1c9e31491bc8e43032c87746ed9a3e0f3a375c6eb091a122c79446eba12e123c7964207840e072a366c6cd13bd1b968a888068d9b097c4e846b58aba0d2a14fc387053d179e2f382e08c2b18743108d8a816f03d405b4015802a28aa266c015099917fe00a8bc2877f00541df45f5802a1baa23fc01508fd063e00a818e8bcb005457545ad802a36722a3c0150a8d162e00a92fa8acf00547074563802a328a10cc0150431157e00a8bfc8abb00545434321802a0c8229dc015257913ae00a8a7889c7005490043e1802a0f8226fc015229d136e00a90f688c700546b54221802a0882202c0151aad038600a80e0806f005401b43c7957229cc5024359994e050219dcb9d0c7209948ca8aba80c704840314339802a03749134335a34617cc8ec43098baa41fa164c25f0b090a7e2ea80af05cd0a4625b8b8c851f378c7b842658cca199c5dd4261972a0f1c5d8420d8702375a103cd23039901c62e890f2804b03ec7434017850a136a00ac01500e20d4c0388025002d05fe1ec840482d31a7411383ce81af42842d0904a818f1a741c2920280e301c447240bd9fd6153c81740739d2a153c75f4071802e0b241a8801480df083405e820680db13ac89d40278f4a160a012c4ef004900661c08f5c802b0a44039806d06aa0054130806f053e006442e885310aa16fc23182648033009c00c829100de09c4130835501ae031c038806d062216fc443406f84c201bc42a85df10bd01be037826112a617644af406f86720c24319828f0c921fb43af87e322920a4400a817f09da035c0638311066a1854130806f00da00642ef8a69111a22ac1da81fb02d20474196825104ae21ac2e9924b06fe3a0c0d782e8853f0a7c00a433984c20a441aa833886130a441aa830904c20ce64a885df12c50c2619d801506120984147807100de01b41ac888d0672137c3f187ed0ebe0ed41d881fb07160d3c30f91490652138c08e845702d1138e1938ea104a20e2443544df8c9218e448b44b988ae165a1acc4b9051e48743f6875f00e201bc1d8838b069e0c541ac44b9851e0cec90e87ed0ebe1f8c8a4863706120054038806f00da0ed419c92cb03f60c9c1948ea10716094408e834f02d2187c22b838913b221b219dc26105220d5419d430984c20a441aa83090677217442a863713b2215a184c07100de0cec184834f07160a3c148835520aa44c44ac430985220d5444989050032009c18a861f06122474128826b064e174c39d85910f260fe488f433b80e201bc19d838b069e0c5430f84b906120944193873d0fda487426f430980e201b444388970611137e13080d7018e01c403689170c7219243f19149064e0c441288886897301c4037833b07160d3c18a8261111a0d6643f88830986162c11b433b851e098419d888d0d6a487219dc28f07621d5c8a4828f01ae031c038806d06223acc820833905160c9a130c0150c8a09842dc926e84c30a441308355051e0cec4a492cb0c72)) (q (ReplayFast.packedGroup 6 0xac2bb81bd071219bc18d8fab09820fe486087e30f1a13442eb92be837b00ac10b8baf07f206f432290c10fc6091c014832a848f16e410e8904842f085c127411b848e046a127d0c10fc61e345e68b9682370ac495f402b8c8e046c01581bd0d3e236c1c38a8b066906b614182888237276413b81bd0056008c0d683810a46087408d824f071216b4095835c849f174c18d841309c616b4141824e82370e0418d8189025204e4864811a835b0e0418d833500320634587838b0752445c00f8bb5023a13b452c81ad0a4e3ab43f383f91a022e0213bc2770ba6191c82b81bd0a46191c13b8387043a174c1b285c51b0909de13b89d886cb04ac43f42778c8e06f419a831b0a4606345878277262a16521aec3810a8607340c480a90b590cd65a992be8657189c123832311ca1ef2170c6650cce3132158c66b0cce2c7a123d0c10fc61e3419a4217a57e17bc10b41bd8a0e06f210bc6490fc647645d28a790bad06f68ec83230cce39a497f85d6833305140ae8d66825b037c399402b805604b41c281990aee2ebc2dc86c31b02191444b8689042e00a41238273063a06f4048808f0436201a0dec40b0c6215740de84e285570e141a886a6848f19f43fa42178c8a16e41118904833306641cf82b08333085c1a8812d047200ac3fa8d390562174c71d922f054a46740c485630332091c2ff4217825a00ac42e8029056104b610b812c848f091c2cb429d8b2e116c2c9412d805604b414e8baf0896172a14ec12d053a00ac155832b06a20df471d922f05f24674470883703320d14170814b1f5a08ec18683cf0a92338433f851086570d441ae846f02961b946b384b8825b00ac09685b913b504b6015862706560d941a8837d16e238ec8ce88e103320d1409c812d054a28aa096c2f90476482c7e2859f003e04b40b8432b8c4e0cac1b2cb410742192a195c35106ba38ec8ce83a1068a051c582891723b10ac61d082b0860b0a240cc42e18712115c44b42b19682476214ec02b09da0a7401582b1073e0ef45a0832323b217cc319863717a2307c58388d5138d0ac634e8351044e0f3c34689b8853b2fa410bc39f13b1013e46681968063030c1dc84b080572764323804f005600c42e99057060e36fc98a911d042e0fe41c2866f06360e7c14e8fab098243043f1878d09a2255414884b50bb62f2214ec5d320ae4c5414485c5112e0d440cc42178ba60acc1c286310446248446986e90a8a13640c286f101861c54084822f22fa0d0436886d7191a0a72018c04f11b600c42bb802b0c62013c322832b18aa0c746a585270446148c34e823b234a0e143fa838b074a0e9c3f3830d0a9603d43aa8363100e04ac0b9875b062a43043f1927506ca24f205bc2230a460e1446340318056191c8d285c50062482c71d8b4105c1013e2bd85d3070602dc2bb838900560c1c6a682e71b7e0c1432286310c8e33bc98a911d0562013c10b922f06a20c9454c81930a120f0a10bc351042d15ee42680b685c30c8c8ec863917aa12d45d040b78056191c05b85d307060c143d285c505ce39fc44b8d510c3e18441cf922f04f60d3a155cb410646476431b8beb096e31d2123c247033102de01582ab016e191c2e28953257d0aae01586471c76482c98a857b0b2900ae318802b0aee232c1c282ab0ba60b8417483890152191420c83e907ca3f9412285b48557232c15588db80522762465c02b0aee18c446585d307060b84174838900b2236a48ad1110b69236e98a8419122a0fa47f248cb8056213642689d8863b0c7466d484d8c8a0c6c1cf8e3b245e1d3c13d88ca8beb2fe40614031803e00c498a85f48f4b171482b80591b0900ae1a88647005613cc50046e591b6164a0cbc2230a462744372402b832e00ac52e8598805700ac155c385018100ae34e802b0ba60d4457b402b8056065e34580c186a21e92015d11d262a18c4323819717f20aac64c92d9262a18c488e82ab055e47fc2e2802b06a2030454e42ab86360df43fc922f055621320cbd11d0c62191c469851b06fa17146c285931ba600840cb4be9844e0d441ae4509863614249174af787060ba457b83d4842f1a743fc922f085e085c4264bd18b7224122b1c4130816158a5e6c5f9257d2f0e4e78236975f16e49954ba58c4e1ef4191866717dd2e7617a883097371a341744b9789a20c8c5cb45e788ae13ca141d19d0506179a48acba3122a0ac25cbcbc9096a2e5a2cac5c50b29234e34e88d29353143c0f3475b8b5a00520cbc277032e064406e848086271d6c15c405780ae0c4a4aac9a9181d22365e6877a87ff2234240928701ba2554289426187fe09825caceb1190517b623685ec8557036c15590e8971b19b49394b819d6a308a1ffc3ff18320ff42008be887ff0ffc2008bc6966b1a6432e48d38cda234a596cc770a5a312a4f5c9eb18bd2bae0f08fde8deb2e9437a8cb10a52313a415c6770cda19d4061882b15d52ca60e881d30da2474c36b409981320afa4b4c96910022c8a019c0330839283e25d84b5141d2c8e85984491da92c46292841696173a8c2239046960b40fc948902095e7406c78782b520710306060905a8a1314243114aeb89520a5a2d3c5a712212b5e2478dea95730b049964827904e2c2c2b78bae800300f401d800091b32ae446c4abb8b6e47da55cd2a31ccd054e0a991b8954b) (q (ReplayFast.packedGroup 6 0x334244848d23964122165c19b033e3f2408588fc848b0894751422f8c521fca003c0ed097e1e148f986bf000d081e6978d2d0d1d030e2db80c283630e0418d818d0032445c1c582950625061631886aa82f7072c14a8ff282bf1334540803682132dac19340c38ba2190c317866d0a7215dc20a87ef0c4600540d887948143185c739820f0ba6028444b8591081e030c9038e6309ed030e33c86af01063714065848305c9028633b85d3018602842c782cb0951028633780c3048a083c33c861b0c2e183c30c84890ba60acc4be840f081a295c3da86e90dde01a40af82e90da6042402280a103ba2e720afc2c509ed030e30b8e730cf219b410785d30566057c1738f890cc6061468d8d710186042437887150dd207e416f8341045e1b5c2e682f100ce2ce20afc6770ba6163c254817b041e481c0af800f09ed057e10792070c36183c27b815f028e0d2a0bdc20f0ba605ec903835b0cda19dc2c7849f22321c4c47184f71bf635ec6fa8def001e01ac1ec8443106a36d43b9842c82f719b433b858f093e4464903871311c6471c2358dfb1af6081c6fa8db50b4203bc0bd42df96521b9a107c631070e02bc1078e330fc2042c16f888f1922091c4078c3301ba20aa16fc20f1c660e1c3f0810b05be0a7c134857a85bf13ac339820f1c660e1c3f0810b012202bc31882df120a1034645884b1cf20dc47ea90f085bf083c71983870fc2042c048835f05be171474585ad0712103401b82a5139d171616f82f9070e083c3f084eb0ce618c40c689a9083513ae339820f1c660e1c3f0810b012218c430986111ce6251427583890ca2103c20685e50b89273e3269150928b273c1078e33070e1f840858091015e24142068c8b109625147ea9150928b083c71983870fc2042c4a289cf8c2239cc1078e33070e1f84085829f0af7099c4f9420f86be02bc29283870ba6083c74587cd1e96435420689cf0396281413389050312062c2bd903d01be343c90449cf8ba61f34206852521aa04a41af8905140915ee2bd8c8b150d0d7e4e7835f0b1e1f323fac69d0fe9273e1af89cf0a4a18c405783870ba6086c71987e10216141c2d68597081e10342a28037061217142928b0915890d7e1af89cf812a079a1afc21b06bd162e1c5858a938f0a940a049c18eae0ec20f2c62b03c90ae612b82b893730d5c647499d81d62cea4bec6310b2e19d4311495d8b1e105a4aac50d04a505c6314817092a7022c66a494b89ea1502393c72714b5252634a8c7a9027087c07048119022204a135c94904d520464a5881125ce296a4a5ca4310222a5234cc6991b8525161528e8b13e524f633892a723b110be321869b06a610bc89d45798c8215e248ad0e31c8e4342348c26514e5172e5cf85db17410a6612b82990d222b2a181c3030b9524362238000920b09a41338036877703fc1dd4001800201ea473c9fd13ea0e4452648e580d602348fc4797891e1d9e22186cb0ece47cc1ec82e3080e166c3cb46378c6e2774556825714cd0f86340867d061619341f082e68d9b017c02c89f8855b00a4156425984b21b32443cebb1d7e13e47464573910e15cc62148e1805230da2c1c56b21961e8c3e0858291b7174474c48718d3a18c443848cd8c5a396a160c2c104d9232e24790e705c5231e24586e286db0db487848ab8116479a1e9d1b3232213841e948878ae627aa43fc0df233100ce00e803290e31744866484d8c862cd2388cbcb214109f613e80e5121a1c4232dc093164e25722bcc5b70cb50096173802505d10d7e2bc835f109921ae1c385d5015e1494557485399b2059a426cd59006e09a427548498b7a47c241ec66522891ad6336851d061102e691c883d017112e60908daf0971197e2de865e80a301440a786b4901f14942e88aae8d57149435547e793821f9c58147ef881a10542ae47e78242306a0b8c62b0c5a2b5205cc0b902e11e9618585c720451d6e4e4812118411cce0908a208e4f29d4090897c84b3097412c8a508dcb0e948b546d584ba203a013c027234517f68d185fd0e4d1b0e44389d304b2295212fc23704be275a353ce790909192633e868b07a917e61c283a7115510be18d839f13aa10ba283c3850436141a013c5f70bf2099401392b08c8f2fc42018c248c732cb464446378b02252a319c5db046d17fe322855d17060d2414288528bdf398c25445d7854a21c211ccab90471172e06f89148b5f203c11b459f8a4a02ac74b4595808a164e0738cb48aff16d422885b08af742148a845638ac62bac7c2456383b207747d4450999a21f7c682450782562f8a26cc54f02d5134601a8eb88673494c5f08940816f07c419c404f816e013c8a844b982f246d2237c6290ef50f0e52987e287430e848a283c287430e84015885687870c8c1d0802b18850ea60908bf487430e8432383a90786102e4ce86670b5d0f0e2c386d5024228321d4c2370cce451456343a19786161c1b28403139e287a1b2c6270fde17c42f791bc86bb19943bd431d8afe0c72195c69d11cd0a3e941894485130e1c4354283832e0b64490424f85060c8c1278a151446292c2018848849f093c2c38283864600ac42b900d23b109de34e8227042d093e191802b16062b3c1478ada842f0d4421741bd9ade379208dc385171900ae0158577037a0e241fc82170235091e1c38a8a842f) (ReplayFast.packedGroup 6 0x41140ba8489000e12fc2cd87850d7e413c112880d1e1e406c977849d0a42163c16d901f0b8505d6085904501da04fc083854d01e635346e08f0f07ce089482486c5091a073a0abc4ed020d042e09f81070a9a042c48492a50dc504fe083854d033604fc78781b9035e3fc47e481d102ae411407782050e0e1afc484817482af04fc78781b91fe206bc7e481d10336041c2a680ef040a1c1c38586bf0f12055c2078ea316162034961901b00ae40ea0abc0f302ae3d5c7514157827e3c3c0dc8ff1035e3f240e881070a9a066c07782050e161e2438386bf037e148c0798dbd02ae203480d82dd203e4b0c02b9077089a339a0abc3e5027e3c3c0dc8ff1035e3f240e881070a9a066c07782050e1206fc2208dc10fc20d7a09fc1070a46066c2a68097040641142078ea3027e3fc4072844103562c2c33e83e516123702072c0e5044a055c360904d0e120a820d5c5230aca484c3958b0a827f103c0cd81ab1f9204fc4c48ea301ca1b1c35d910f044a412422087231615080e825815b0336338c751419f98c602720bfc22501ca337a0bac40f1d45041e083904a82af03bc01d82250d7a1b049088709013a443c56484890405052607787850d7e08944068f0f2036043e903903a820f041c0ab815b028a3fc47518f95021e411c225904512121aec3b0817f209a05d40a48fc882ff242436287890d821c24077854f11621b8c0cd810a82eb12bc39281f11a1241220a4c34d1211043e083810f0267115c827410f828a3e540ab8ff102b63a8c1ef84e1209a041c22080f31b76411448486bb0d7a46cc908817f1e1e1ddc7e481af02ea1c94977864f0edd042e0798489091e1dbc7874107a096041c0ab8ff0820f412c08581451f2a074c0ad8ea3020e411417289090d7646cc08781491d11043e82289090d7a484435d87611b763c3c247817f208e1c8c82484a107b6176c5c5410ba096056c7518107208a066c0858ce31e1d042e172819b035e3f2404481d102b603bc0798ea300ca01044848ed10d760ebc3ba82eb062240ea083d04b020e12240ab8ff1028a3e540e9815b1d4613cc085904716160f7c270904d021e2c6c1f590951325043e82380eb209e163c80d880d0d761af435f91912422043c8248e050e4a3c3c2d98fc8821f23942f08798820f056c75181571fe203ac0a28f9509e6042c823806b00ba0fe408e8db91b7636f46e083d707ce41240468b0b07be138427284dd0522135c3c5879f209e2574329901b079200fc40683150d761af430191910ec208c48bc86a50ada041c27f8476821701746dc8dbd115a042c67d91570aee24dc32091b6821b043c08683e51b7236f40cf410ba096017445683e50832083c0cd810b1f921cac0ad814502ae41342b18ea31f2a3fc4075813306bf03ac032808901e640ec18682eb086d042e02e88ad07ca10642e88091021616b445f805d115a0f9420c85d10a4a06bc58442e58892056c75142cb82c2412a122c44b2095067e884843a8307114c825411782963e52079c4cd0306413427b8ff103ae153c1b880e3048a12fc3c38709040a045c7aa84f71fe203cc064819b033e0e32122c48f05ca411208bc183209a13dc7f8854f06e2038c02181a306be411417286cf013903ce27a82cb022e3f240798f0f033e15ea079c24509ea045c7e482cb033603cc7f8819d1eaa043474441178596066c12280c9022e0c6c0c842cb8af6120c7878183209a09141b880e30a9e075c1659043067a3e541af9045071214d43a9870b0409103e0ad904a8713060c82680cd09c210b4823435f891e1b3c61f42cb830641340eb854f01c608140c1904d03ae153c38187ab0d2a14da0c1c183208a0d7c75189090d7a48441658c3f09990b2e1658f0f08d63fc42078fc9033a3d54122810d07123a22207c183208a0d7c75189090d761d841c482450192045c0c98d5b081d0b2e0c1904508d60d7c75189090d761d841c48ff1048a03240cf82cb1f92412408b819309ea11c21c4c19b030641141af8ea319c613320c1c1830711137e0ea81d320860cf47ca41838306412a165c1a30595060e2358ff100ea1cac8238483030511ae06280cd0196137c81d440f89ea11c482442cb85963d52122c24520950e363ea8fc8848b0d7c241846b208e0914066818308623fc20c1cf0f1d4600ec1b880e31b7613ac36586f30e0e1de43c282250d7605fc8228183097e2b24244848d04073f243f590488307021c03580e31b6e153488a84f5081e1234824850d1f92067c0e8820303061dd41c688c4881f038c0648c9b013a4a24207417f844a1af43b286bb232200ec24781e91936325c0bf446b848a03346dc8dbd209e11442d38ca0848b4134122854f0af50916826846b208e120c1228f0e8af73fc427bc0fb207504fe09f8f94848b0dc4071903b01f23a8c1229049091a12fc2758784848b40ec07c80fb00d6091481d80fb1fe2075c07c8ea306e2038c06685e10bc6232c82284eb0f0a1eb425f8537091213d492644eb86e21afc11242459fe2021c1b880110d760912235c4cd07120dc407180cd09d61b143c4846a89d70dc411244cd9e1e120e07a903a88d712fc2479045085b353c825437186e2412a207cf55059641221b8c371019a103c6a79044881f11241c4c35f1d450dc6585835f81f240ea1adcb7d03a60c4e0a78f9485cb))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac035808d0bc21dd2072c0b300ce03cc6df4009800e00247aa40b3803a4124017904707ba411407480b30d7a0394215806b011a24240778ea30bc20d6a074d045003a41240038f550a9a03bc245810b097e3a8c3c1878724221c2464d8f0f029a066c0a788b11f29039600e90490ed647cc3c280b30a9a03bc24584be81670074824804b87c6012a033c13300ce04cc822801d209215340858ea308ba413a033d045003a4124827845d1d46242435d87610097252c238402f83f6043c08684af2222008400380f30106281c0b3401d800e3d540338ff1003a3c3c004c1a3001100760338ff1016641340eb80b30096066c00e80671fe202cc826854f005e411c07784892096039439184bf08a6052475140b3805e411c0338ff12096001c7aa87231e8e11042298fc91d46080427a91188097019c7f880ef209a03f42a78204805f001c7aa80671fe203c47e4819d03a2040404480e901660074244802f208a02540798db71b76012c17580e103ee0bdc821404b88860f6403580ef00961dd48fc918d0dba1d8c8f98125080e0b8c12a888c81e302cc07481f10a1a152a074c01d005e411422180671fe203bc244904d01fa075c2a78205097e066c3c2814923e603a475140b3803a00bc822844300ce3fc40778489000e3d542568479209a03f40eb854f040a12fc0cd819d0f023f241e98fad1f2900760338ff1005e41140038f5501e603bc07880dd095612b4823904d01fa075c2a782050336067449980b31f923a8c00e8909088a064c35d84f50f56177c29b40f181fe019c7f8904b000e3d5407280f1208e4394391923f09ea114c7e482011d4503c607f80672096001c0838ea3126603c408b85530a86143455b4117820e3a8c078893301fe019c00387250a86147c14b4107805e41141ec806b01ca03fc29380671fe203bc0038f55009611a46db8dbb1212111435d9191028607a431f81070a9a1c947e48089020207440ce86df03021a8c35084fd098e0c5c2b887da820f00bc82289090d821c2403580ff00ce3fc40778095000e3d54079815701c20bac0838fc90a1a0a5a083c08903a206744ce40ff80ce3fc407780f3209a075c2a780fd040a066c0dc40fd805e411482587070d7e242475180fd03e6411a07ec02f208a1c1c35f89091d4647cc82680e9822607a2072c02f208a11042218723208d019e8258067027e411a033d04b022e412c021802f208a0b2c75189090d7646cc35f80ed00ca03cc1cb904d0aae1c9423f8fc905d602240ec91f88087001c7aa80ff022d00be82580071eaa00bc78781db208e002407481a303423fc47e481611d462c2c00086bb02963e541e98137209900be82581331c09002681d810703ba0394159800908822c2c1f2823b2221002608380e505663a8c0ee806700be001c7aa802f02023f2400480fd01d2010c0bf82250912123435f904907ce157c4aa823f209a40e40e78ff119fa410c0f18952820f0774033805f020d019e0ee806700a6041e079808308b2412a033d03b00ce039675180071eaa00bc07f8f9502023f240ee80970fbe110458583e5209610ec888814b0c8a08ec43f8ecf04f601e61c381ec805f00bc82540678566025c079903b217e2bca017c1dd01d2001c7aa804300ce3a8c0179049091a443c0bf86cb08822c2c35f86e107ca1cac8278079024a41340868c9308764444279901b207616dc12e823b10fe15cc35a8416805f019c75181dd01d2001c7aa8043012e076c8238b0b121a05fc35d86bd2366050c8b98127005e3fc425b80e5209a0e5c08b40e5800e03a404b81db208e2434362878907ce02542ab81070e4a06fa017c0071eaa07741fc81cf01ca41342a68725178a00bc7e4406783ba0fe40038f551b76014c22c81611fe2053c7ca81eb208e019c82483e7033e074c427836a833f03a42a6854f209a1c947e484b7000e3d54021819e80cf019c0748043010e12341ee809d11721b2c36386e123821aa43b0812517be0c6423984dd09ca15d430141eb83ba05847f8814f1f2a074c0038f550e5641340ed854f209212341b541dd800e3d548228ce3187e3a8c36591c1209605840a78ff1026304c47ca41bf89ea06fc7e441db88961c8a0e7c0071eaa068c2a780e4837f001c7aa81a102021aec0a1818103ba076c8269043095a118c81d41b98166008424041af9f2a03fc1cb41ab893a105a089c4e10626412a086d04f021a324c1f282450e4641240ba9157222212bc06f80f31b7236f481d81ab0226105c01585b7262d044e2908113161106ae1f2805921da1064290832b062105d6244848d083201647874157800e3d540fa81eb03e23e547f88fc9033a22c209fc723021f1144827410da09641142a6810d021e0584751410f9212042c36290490f121b8c244915e821b412c822854d1fe20434751810b021e4122086c4530e460c4c822904909160234077854d000e3d5403381d306d63c3c0a6819b11622cec38283e30bba0f6a085c909254a231a083c4ad04a6493c2448f0f01d212fa003d04b020e001c08681570216411402e83e5115a370429085d11611042e0ad810b1d45043608380f3027e1dbc29092ef000e0434327810f89da1c8a086c10f027e015400383e5089633ec8ab810d0269043e09f810e800f03cc083813f02b63a8c2a68dbd208e055c58580ed0216) (ReplayFast.packedGroup 6 0x211a0b8c171177d07a64cf8b5503fe2f920f1c037064222ca0f0c4b122b2020a0eec3fb1aa9076e33891010e7a0c5c19689f504ae298a0ecc7971a25073e11e883a8373097412b8a7082e3494c087415793ca30b209bc4b70bb604dc0dc817102ae24ac0728c04826f176c41e813712b6039461041378cca073c31486710e7a14b431e85db0d720e441179219026e08dc69480e516b21ad4539825f0ed9073e0dc86650bb6305c26188d5046d06fe5398142837306e432f81370372395c41e825a837312ec0dc8391107a176c5a48bb9192a264a0dcc83d0a5a18f43a888051012452493a87bb1b4a2bfc25d81b9154e2b0434d83570af208dc2ec8abc837325040ce9252826f04dc71581b8826f073c09b81bf03a313c489d41bf826e177c0e781bf1306371c5a841bf8cca20144058a530ebe0ecc5a741378336199425d8ab3026e29cc09241b9839e06fc0dc84bb168906e664a81b8837f073c2ef81bf109238ac5a841bf839e14b431e81bf01ca022c0448a7d137222ea0dfc58103a21d44405875f037e0ecc5a641d1872221245a641cf907a23cc0728bc6837f21245e041b98976177c5c241af870e1a2496241a3951a31ca0d0c8f70055067e1a984b08327095c07b418f8a462542012c67d004a004a0a6c60b0299060e1f4841c830301a4455417f83de0db2080c6070e2619d433c86770ce62f7413582d3155e07bc33687e504e20404666417b88b6295a0a9c15902a505d6220896882af19a42e4414d8c3218520a4c4ef0e6d044e1ab81128287282c2ed8a08827f0e043378359030a049209bc96d04ca280c2e5897913bd04ce313893c8263099495f41278c5a1dec12b8f0a824b0cec5d88b8f1766237472c85cb01ca2ea208bc5b71c59044e34d91ae822318b43ee410f9666176c598410d89120e82083c521194d041609081e482070ff42e5410185a2028464f40ff98c240ba07ec38f148a2a5c12b8b0281e720446cf40f18e1a05ac0ff863681d71a3c306837281d32dfc63d81ff1399039631e852d098619943159177192e1f7435c81d501de1e7417b8e8f09d102ce318891c80f714742e8839f00f602c60c7840d0c6901ee2e8841510f5019e107831b0ab5012e1c59266808704844da402f8a4a0e1c057817b053d007600e8c13005e302c64a85df181900f63328a72805f2864539866518250076607866718224b64609400980120c2c00e85bf00790076004830b003a37a495f401d8012007431b830b005e171c01ece0b257d00be2cd90c10fda1d7c1da92bf1c16380c22b845102ca03bc6f98df9088a32f200ec00904da0c2c6cd92be801309b4408830b0f4a0024276902080130c2c13688110f4a11046cd8e650ce2003400e875f0e3a1cc439e8a951602290c63783b505260afc19684b703fe002200ec30b04da20446cd8e650ce244142c2800d0ebe1c7439889ed14b62be41da8293057e07fc67140118b0a16ba006c9fd156229cc5bc4009807a05fa003c68b0cfa1bb43244005a0960014087800c800b00748248005208a004475184491212042c35d86bd0a9a1d8402584710ade4132002d04b001a0f94017911122ae00247f8814b001a12bc826859b1f2a001c002903a800f07840088ea301da019400e9049011a001c7aa903923f6254c17886bf248e2df457487b107c617a429884b508e9001600684af209a3e540038f55000a1aec8d983ba800b0034257904d1f2a07840088ea301da001c7aa803d00ca00247f88ae90086410c17b84b50476001415988311e1d010e06f8cf6805f00341f280111d4600247f8801d20924444257904d2096010c0a58f9503c243f481d82f710fe0ef4821400d80123fc4006814b209500360088ea3001a2c2c0038f55007a0074824904707ba03b403d86bb23221d843cc85d908e500360068f94802300241658ff0801b122400e904900123fc4246848b1e1e411402c84951f92003407682cb1d4500360038f5500123fc482581611d462c2c01e834d00f500260038f5501e600bc0eb800901de153c78780e9208a00342448d4d0336081438391c10022411c03381ae802303a4822800d01ca007482483e502e900360048f0f01ca00340328a64801b00bc2a780ef003a41240eb808d000e3d54075800d002247e459d8703033606741058fc90162411c0338b0b1f2a02cc93f40b180123c3c074904501e620fc02c80b1003a00bc2938db71b760f948258d4f01ba40ec8718d110ad20b5c2c54067a08e03c40338b0a81e3007482483dd0d7e47cc07780071eaa10a40598ae91d4503ae81d82eb00123c3c074904500b203cc6dc8dbd05ee0bc4821903922c60b1424e849b076e0c3a074c0e500123c3c017854f003a41240858a6481cb00bc2a7801d2092039482380e9208a042c0c18ea281d30394122904681cb110407290450266412a072c01d20920f74017854f01de122c08584bf1d461e1405991f3085102ce089802e80cf053c825402fa09641340178067016600245858e631e1d02ce0038f55209a0394751803d01d601ec35d91b30262413405980091e1e016404780670b9600bc823801d20920f740038f5501ca3a8c01e80eb00f61aec8c8842b0c7e01ac0468db91b6e36ec6de80e903a2137c0ea8fc9208604441a187ff0b3a00dc11586a1020604144c584c881d3007482483dd2322)) (q (ReplayFast.packedGroup 6 0x216205dc0dd046d01ee3f180bb00f61f8c05d823680f71f8c42286310f42258409f837d02aa3634437807b1276234c081407b8f42022404684b70a0223c403d892a82ab05fc3f1413fa4ea037669488ae81771e8493a86f90112023404385db113234a445b839f121636446b18843003224c2012c00b1192199c8a288c0801702ec0aa800b0176009437d878f10f222f475488c08177009405d81a501ba04fc43441a5804a07cc043808b05761cbc37f8d75037a072c0d281a6839707cc12b81a6837b396442841a58c5a021c04581a4834f39645df402581760094043808b102e20a4315881b102a095c0d2c2b70bf634920aac02500160224043881f034e21e206ece5903e502ee05d80250112023404380dd1262210c4858d630f521c040e540dd817638d405d80dd0bb6040e044808d1256141448d40dd8f3e176c08189028177055444c81550016233c0de80bb128635d437d890b0f1e04848a18922817703740aa88b706fe07cc01280bb034906f60aa802510850376012866b037a206c31680dc837b05540448087121606f43a386ff0397364444c41bd82aa080a0ddc6290ce1069e6c888bc82ab176c0058155004a0224043808b107222bc4648ddb0e8e1bfc0d3823682ab07cc01280bb06fe06ec0de81550bb624ec0d2c51b034a407a0aac665039612dc0aa8824839712dc4784155811a022c6ba86fd0e021f0c0aa41bd801606f20ddc00b037606f62ed88c8837707cc28e802501760dfc2ea901f0bb620e449d813f83fe35d437f875d0769044e07082a325a9040e31587f2804b00940f940dd986234a2012c00b1cb20374012802881bb190c06e8025011a022c081838b06aa419c3a0834704960aa483841038112023408183551fb9040e046808b02061c6c8199060820702341aa909081bb040c29380250402044c01280dd0e82040c256817f0eae04fc1d8417f810e022c39482ba827f0e2c5038dde81bb040c392808901160372081c08b027e040c1aa906882270224045886310c221cc53e863d10cd040e0128113020605fc434852d10cd05fe0128113020605fc087852d114505fe089808901160d9c3a281c51bb105562e785eb0ce1040e0448087011621cc08188b68227009410281130a5a0552081c10306cd044e043808b10e622dc0898898827f05fc012862f248604fc28786430e6906262ef85d912c105fe012817f0e82022415688e1055e032c06f8035049a2c544a783ed031231543a08089037616847e341bb855e09341398089011a021c0458f011fc6126400186950b2e082a0c4cfcb0b423fa20bfc08901163f440c4817f1f9d0626012862f02aa1e4447180890116153c7df81a5037505fe044808b0cae3f320aac089010e022c4618943021e21a40818dda81bb0d547e6402581ba07d40bf870f010e02340458f17004a05547988aa9077d0556046817f010e07d40de802502aa062479d40dd837a00940fa817f0e1e0234043808b1e2e037c06e86d882ff072c0fa8791010e022c6798025037a18bc106871b02fe482432186a6841b021c0fa808b02aa3c6c01281bd03123c520e5c025037a072c6d4813f02aa00940de81f50112021c78281891dfd072e01281bd1fa9062634a8205128614a44984155837a1502012c1f5041a0e1c29280251032072c044808702aa3bf2012c20d0c5e22440fa8087011600941b78f130cae3c62012c5d7031207d410683870c5e224413c87cd13e6167c02e8024841b07d40468087041a0d54796420d837a0fd424283f3259d06f60fa8387010a0224043808b0a3e06f40c6820d0e1e072477d82a5054608ac3aa8219025611f4883422b8a3e0e1c0c681c908f208620dec1bd041e08ac2ed8089011622bc1b4823684570234045820b929a0bfc4b041bd840206f4044808b1286043c99386651bb618ac61842059182248c1c888a2840734a444c42018112022c44d836910f107d60fa893b0bb6250a0fac0af037b12dc47a413f9faa40f48a841139a52040e3a281c50575002e00581f3017f13bc89d40bb8e26238a005c1f50402002c4b2891f040207d40058103011a022449689071ac61e843db87a90e020ebc05d80bf010e18f47c88ad30c7622546c884fa820707d4100800b125a14a448f400b834a040c444913b11f613c446b890f06ae1a6c3178087011624c42a084b30a5a3b2c4768747101234a43a888a507160df486f83cd12b220bc090800b1ebd040e89d81a509e20d5c34d862f0112023404382030f521c043a482051a52082c08988f91d92364408190df1059044e1ab869b227613c410187a90e9234a4105837d0f421edc0448113121606f451941138a52131c1ab869b227613c410187a90e9234a4105837d0e021e8c3cd878f011202340438ec91b220fe409f894f2282208c4748c1d022504fe31785390456208c09f84b711a108ae958912110662244477420584061e8c3cd878f110a21f444084c70a524ac489782051115082e10187a30f361e3c44f88a3113a131429492b1225e22a4102c579129d080e044808d1ac642f447c420183ea24fc4928913098e02240468503177e1ea43a48d29085e043a0fac1f503e5040e08188ea83eb10bc34d862f03ea22dc332889f10ee02240438e07034a046c40e41f599960224045836883e725942ed895a83e31adc5e141eb874a) (q (ReplayFast.packedGroup 6 0xc1c2b381eb042a0f3a0a8c15d02a2364c66b81dd040d05d65a185db167d050e3ef8deb024b123c08241178c6246ec2b3826c81e718c4317826d01e503ee07d822881ff18c416040e5825604a417d842703361a1c34182b3073639fc14289f301ca057428484410f8e05d2072c6050c1a0d240a28e1a81870e44401409981ca39641328099024a0f1c04c80ff01862b0a07fc0990186050c55a40c3837e049204cc11701ca02642db8355011236c441390ac813303941aa80e501fe026408b853908be15e402f867f188e030c4008f32822f045c5db8bab1722050e00585ca81ff04940a1869101fd045e2cd89928133026407fc2370bb62b0a04cc0ff01322d2c07f80990bb62d2204cc18901ca06fc092867d0ba218b413286710ebe050c6b283b5076207ec1c581b10bbe026408b8b8483630394321868b0cfa19d43448c9f14be0d545af40998c5a1a2c34482650ef644ac3d781c504ae3a8415c8099057e233418a8295012e04741b981cd130d0626344868b0cea06fc092867d193e29b42e88b8b177618b4132814304ae062462d831b133208140d886010206434c52088cd0dee438a102c68b1dee0c9c1c58739151e0dca0dfc265037d063e3d9842081ff050c07f85d3024a03942ea83530c86063c1028b87096e2eb2102c0e5085e022c5f98130831f1a6407240ff831e03941a9867d01fe15e44c040ff831e03941a9913b0d1619f4092826d04b2172c10283cd079e08ec21880fe840b0e2c344867d0c7a176c11b8a6b1422201480e91330ea233f429385611759063e0a180e5085e06265dd8ac316260a645364131a5ee2efa072c13101c905f6102869d048e063c0be80570311086686087e30c4e087c10c822fa1821f8c313821f0f7a0d9433586670562100c58b421f90aa1ef20f2ca0f028502ee05d8f1c82670e1410f9127014e48b402440a185a6093a028c16500a100ae015825b15c618b486087e313ca3112015c355014204cc1288ae300562d8407b8b2506fe312433286db0716190c67f831b19b904ce1178bcf014204cc61e81e5134e08c444b8617059a12dc61a4231845e2f3c0998c3d0b7a12d42e541e5845e2f3c5fb8ae3026630f409082310b7a172c1fe81e484632b8c0508133187a174c2cc83f9020908be5718133187a028410789a717ee04846248665041904ce6248ae3007a28a2050cae3014230f453d8c490cca0b22050ca7b0142396409940a194f60284099c24904b5028661a865f0976172a015ca2915c6311411880a100561b5461e40a1989204cc571862d0cca47bc53d402b97ee00ac61a8c450d360e0c0508c9f046a08bc592423597ee2b8c0158c49048a149435a89a7097230aa050cc4915c618b433680a1185610e48858bce846302fc015422f885e00aa099cae300560c5c2178b2480572b8c0158c3d0462096c0158c3d21821f8c3df82348057096c571822f14f60e0c11c8c350c62174c4698c2b0cd208140158251026509261178ae284732b8c12d8bf7047230f41178a7b23d2269c1078245896e2f3a11cc25b15c643043f187bf1452097411ad1d7188908c612e8a28845f2e6412b8a28845708041158b5a843329841b2420184322d5c6e38b471cb20802115c32316b908662ec8b58841b44043008ade841745d414041a183422f0a102c521014202ca101c0ef03e5080625d932681cb2ef42ed8bb88017002c07241f5801626720f9c00b1675072e00589be837b002c4f141a780161a4a0b6c00b23f1045600587f6811709240874041808216e4322897b002e16e421985770b62395c8af81150896113c04541158b72429c72b85770aa2164484e874f0cfa122c593857917d9022e2bb85b91c4e18c43a684670826196c2f284e3022a05b2020c577011616e472b84410b0219142d8897b001e10d42198ec12156112c2a8909d0e9e12040208b271d26429a0d2c5bf03a217020c4c5d3014217d20bfc36f03d9055633f86608133095c04c413f8af219f422f4109896a2f62081c103066a31a4084865f174d042651a810918d243043f187bf027e317c578825d23ae319a09fc3610c8a166c51a810918d243043f1914902fe0d440aa8af1005630248f489b3041e2a2491d813e82ff2dbc5788a35021231a486087ed0ebe1fa492887e322920ed41d881d502fe094412b802b1512302410791e9136505fe146876d046a0bcc1ce83cb05010556128810918d243043f1914906a22bc43b68b2f10ca38ec1cf82388207040c62f413f95962cba084c4bb1cb23162081caf1146a29cc2fb85fb146a097408440dd83fe2e4a05dd05b056a407205bc23704ba31fa046c73313d9022e46d802a8113190c87f4087942e30049858a72810b27242ed89cc80f7088c291869d100e02dc0cb4067815e357a017cd490c022352012c11d005d00563158670801700540058025010e35da012c96100161cfc3f18665258e240a00ac00b00f6251c4b0873f0fc6019c00a8189129d0056005807b128e00ac01280890116258439f87e324ea376c457831b0e5249743188627010a19142bb8dd910de09a41338015114224aa03dc00b00f6021e7bb87ca80f7199c0058627011a022c2e785f10c95009600580252181019e481808d01121e846b1892b24ea1be40438237017636440338838804b00943f1807b0f9235dc00582370b0e) (ReplayFast.packedGroup 6 0xd5464785df16d100be017801100c6040c3328a530cca39641aa8a73075e1d5c1da83b101de0e4c1ca86950bbe0454002858504c606f42a09075084e3afa031c0111cb2018c57e806500ea026400e820f15da01d400e820f0579019600880650cbe0262032c4bb1505018e03180650206199400e8a3104ae217c59583810636017a032c065013201d632f801080cb040c332862d25fa019408182b3075e0074185907d072200a403a4065820600442de85b700ca026203ac4bb021d019625d85df18a5018e72c801080bf095c316891480bb12d404c401d866a017461789b1003a301c120812111aa450c2fd91c4803b0cd400e8e5915dd017672c801c80b7100404c401d803a26bc2ed8102803b016c00e402f8c66040a00ec1030cca00740178bbf155603743158ad0805f0074332862d005e2db406e8c56805f18b402e80dd005e4c9a02ec01d005e080202dc10321821f8c313883d02ad01560008106803b0074008cae50022430492e835d020500e612e841e803b10bc72c801d12fe2a845df8add026e040a00ece59085e007401689ad021e018c613402d83a2008625d8098803b074404c84bb0039004608185db18c9000601080110c6218bc000845d0b8d00060008e0080430084008c039000218c4008802d0c5e37446d98e090b8e016c02a8df080b7166c000805b1bee0b8c09e877080b7000402e4039800218c4317805b04da08fc93e82b31a6600e402f8cbb19ea37c4689848f089238243b380991bee01762288e0080b7016c0008d99002236cc65d80ed0c5e00b42cd86310b8e110403e405b805a004430486050b6100b600086310c5e00b2008c0010c6218bc008802d8b7e3822008c59b0002382465d85ab01da37dc223801119ea379c19883371bda34f417b81df03961acc0168df08023000470480111b32111c04c86850c621a1c3178683012e0ba4408824f0952015622b8e0080230004318862f00223a440e7826d1be200e467a82b303b100b648c8dfc8023017c748400d9442100c509400180220004318862f001a170c66b80219ca20594712400d801a004400086090c0a16c494d8cd701f2020c01080808023000401687230d0a1a0c02a8011161101560068001005a1c8c03a80990c6218bc20b8b2309e61534724810b1c7900b600086310c5e00b42e38e44805b000400dc4470131004647f849e801b1f1c000c0010036024c016808f0d624692000c6850c621a1c33d862f02a2058c000800d06a20f3c6be83410716214c08e805b002201541278195065d01561a8844109120194228845d08ae03bc70a8cc11cea3842008c00106a200340a881630d0e19ec1e782170682214c02d811d074e35f400884410d0a1a0c02a805d2182093c3f1899b229201940f8817108ba115c2a780b7093e3884256829a80bb058c00083511afa0034343867b079e085c1a08d4103a6054442984410d0a18c430486830c1603cc0d2859b0b560a1470a80d509c2386c71084ed08ae12b42a0849f07ee057c1ff4055803e015402e807f16ce07f467c8e111982166c70a80e70889016e02d8e90801b003400081510c620692032c3511c3500360a88065031201942cd80010882003406480cd01c6045c0028cc100fa367a006c16300ca00440068687000219ec1e781510b36027c67584351c3618bc2f38d7d1982384470a80ef0889027e30486050afe05ba032c3510001004600081630d0e19ec17e9256801b1a1433d81948003058c342867b032a054400082fb0c5e058c22086850c621a1c303867b0d0625ac18880090736038c1598065002203fc748805f0146036419880eb045e0032032c62f0c62002417d839b056621fc188896b00ca027c2f380df01b3036467c40df86620cdc0ae8d211b0633141fd8d4481b3330456b8e10813f38bc1988e1a80cb0acc05b825101c618bc1c5888300ca03640748045013e179c6c780e51c9d027e317809f0d961afc1128cab1992123c0f4409f81be027a074c62f19ca341c072c69501d1037e3178d13096e252471c40b78d0a18bc3418489016d0366342862f0d0604341d080b78952179c6828deb19a1019617d86850d0e039414740119ae6367c6578ce9066e0cc403282251a6a368c35f81d3034d0036318862f0c4a1f1433880110e7a2c043b68b36800305440068163088218c4317830b056625ac2df83110736166c07180d9110602dc07f8001195632cc6698cb703ae01a4176837a800318c465280011b9a3784683823305da082c11240018c5e0004735854f0bce339456b8d8680032efc993800102863392000c06503ae00040fa87df19da0bb467840018336048459e8d151a3200040c086ba816f0034185831101b2220c1cd896b0566058c22080b71ae632bc6d68ce90a9e37ac3ef8bbf024a4c9a05bc00d0622038c31781510c6216fc2cd896b08821824302857f19a201f46e4400d86161a1c30682fd05f20dcc302867b0c121a0c06f864d02c6054434286310c5e182c2df85b50afe159422684330a920d3c09c800d043208bc0c8826e801b0bf431786870c1a0be41b98b410c62189400690e3172a239c008825d016e176c586416382c6343c17e82fb0c0a18348e4418988ba386a0b1c3bd078a181430689d51c35054622086850d0e19ec3418e251ca205940b1815081e71a1c33d835101e6)))) (q (q (ReplayFast.packedGroup 6 0x6600c8237020200940ca8151072202ca00cc02500f6004411b819503be00641c586da80f7064403d862b004a06540808107018600a46b281508187030c11b4107820213d40f08025032a08dc1168173020e0e2c1c8926702a1041e012819503be1b6a061c025032a01ec0c781df034207fc4f8407b846e077c0808025032a064431580c302d21ef403d87570a9a06241da810703e2049c08d410787260e540cd820280f700940ca807b0321030e061815106360dfc0c8862b0202077c11b810d0f3e0614298908925a22f6a061c1910c5600940ca810103be0e4408381a1023e148c3f986710186486439e81fb067208da083c191020200940ca839102f2041c11b407b8c56077c871404580f60112100c07b120100ee03d803a83fb01ec109410980f60422027c07b009d05d603d8174810b01ec042408d80f602320edc07b03b507e603d872683eb01ec32341f180f61d6a0f5c07b0f89047e03d811e83d301ec12d41e180f63b0a0efc07b2661077603d8c3883b301ec4b341cf80f62fea0e5c07b15cd06fe03d8bc6837b01ec56641b180f62f4a0d4c07b16a9069e03d8be4834b01ec4ba41a180f627220cfc07b1561065e03d8ad8832b01ec5bd419180f630820c7c07b18ed062603d8956830b01ec625418180f628f20bec07b149905be03d8a7482d301ec54d416580f62a7a0b1c07b16fd057e03d8bf082bb01ec5a1415980f6313a0abc07b18f5054e03d8c2482a301ec59f414980f62c620a1c07b1641050603d8b0c827b01ec4c7413380f62732098c07b14fd04be03d8a2c820301ec64440e580f62612071c07b13f9030603d89aa816301ec510408180f6268a012c07b184201ec0588b3f004a2724644862b06ba44ac0404025846e01ec060802f18ee32240588b3f266218b41ae867122561d240129244816301ec9178173073e0c6c058801101820e0c644835102d2312c31c825b0c7a19141a4812f0c7502c611b807b01ca01ec06083830ba6038c63b92450182174c06081011c760a941cf838306a202c41348e73082a345c182410180f6040411b875b167e0c5c9989100820301ec610862b167e040403d80c1266208dc092c77b0fe644ac90c8024820301ec060802f248a31da072c10926620392060c07b046e2a6c08080c1167d046e03d8a48822f01ec0a08d5d0211040603d837d073e0d445af864504b503866d380e081cb29cc52440c183262922059c07b0f8a1b6a057c07b1536176c54f40ad80f618cc58640a186de40ca028c00f00a1026e2aa801080fb0ea44d2407b864601ec03e862721821f8c8a487bd0bf6199c54e8ea11cd101ee04d832300f6083c86087e30f1a189c05087bd12be39a475482e081432794611409b834201ea040cdcf046d01ee86087e300f6215c3ac407d922e4afa03dc07b21821f8c01c891714a501ee86082370cce0f0a037c0e5002101ae2888010808b24a44c2403187fa0262006c673055601143368011070a066c10d806f015e0b14006807b0dce0b7c37880310da21c5c27c872d03f201ac2a782f103e501ee1c2821b0cee00340e3815902b6387a006c385008a086c03780af0c2e19d4017923d23a601ec73181d1053a0d446d08e85001a384a03dd1d3247a19b401881670e2e0d5c05086f480df19dc33a866f13f22f740e440458cee0e1410d80450ce60aaa022c2d30202072201dcb211bba2b62018c66d156e00c2017c2230d3a148c1c2814910ba01ec017803b04c2093c1a880c10bf2028416a8080807701ec42e802f082e1a740a482230a461534159838503360ebc2e3900f1c7e01bc03e8705242202b46af8f3501ce026c022803b2062054c76340ad85b2420a03dc85d0d3a475429185d30166091c056807b02fa02a41a881e0801b094412781091376097400641098212320a08ac9350021043631687f28213176c63f410782421d0a027c107009e320a083c667184a18ac10789cd161a04843ee87932286313a027cb0d0cce063c8e6804e82071754290807c81ff16942d4805481e7426c84b84f91fb103be3448b9a81db2d942ed8b62804b1db49298251004903ae333820c8003000468140e98002203a072c0010235038e00088d281bf00043fe40dd8002442206cc001124103560008ca88193000420d40c78002224205bc001122102b600087f881470004562409f800222d2049c0010485023e0008c90810f0004656408180022aba03fc001035101f6000911280eb00041f8406780021ffa031c0010d1d01560008622809f475c644404d8a3a0042017c0010a46088c34e83830baa01540338c91015e20640568bdd04e227e200ec8d90131004600e801100c600bc02683850d36013c0c2842f06a617e403a80c707a2065c16686e4809f0074017821b003a0044031802f009a0d4c34d85f9085e0e141e783d5009e149418481331a3d013e027806302120262027c001003a0044031802f009a0d4c34d85f9085e0e1404c8c99009e019403e83d5050604c4552808680fb00bc10d801c809b0d4c34d913b070a067c026816122b60f3a032c00106a61a6c2fc821b10d5013e1368065005e00441a9801d0d3617e4217807d018e065c07a804e80fb018c03acbd7013101963618011005e0d4c6d0842f003a1a6c2fc83850a4a04cc70c821b000d00be0178ae080c7040c017801103a2) (ReplayFast.packedGroup 6 0x24e424480330c8619dc3468525009a124c24d80ef02f6007c43f803e803f105c2ea842f1746007c6b4403f929633ec2cd8bcb014627e418d80b5064a019c07d87d3032a3b4c44380ff00360014795803f20510156443801b21463f6c27c909e802f0d542588ec1002e02e485240179c5a19fc33e8355011247c4321872303c242746a783e522ae034c00b80cf094a0164456855d220e17fc09a857700aa0464096927d06f22ffa067ccb908be105a061c02b0a62237a05cc01b1d8102d621780a480db054c0ac806d2285029605281df0212041c23787c1003215ac0568ccf02f90296056804b010a077c0fe86ad020a09441fc8d1703d102560be812700da054a03fc15100d500a609e81210285002608f866917121fcc3cf802900fe025403f8b8900521a24001811f028608ac0a98391001102564b1801880ff047c3348b890ce21d7c34480030a4a05240d48a6902bd002635c85f3001100a629181dd023d002686e801880070e0418d8009222e0a541ba838b245e000c0fe862b0cd2008c87186690f5e0714014400982e607f431580030cd200247f6846916ea3b32014c19f0572038a004c173009619bc01480d90032000c0fe84c50c56008c1c08a41035200240de405f8cfa012c08b4023809602ba008c37506e605cc0b482950bd9002618d862b0cd2438c02f838b06ea05cc116869502f9000e0b4866f023e000c04a80c5019e03440698023018603642a3400380960e04001861d0c3e184403f4003809e047c00180c3031a012c33780d90012012c07281e88007013c052866f01b20e0408f80630096000c00881870ab207243f880b9222e044c19080cb030a02d205cc3811cc244a40c284db0a75000e02780a5023e012c1c0862102a2445c3ec92e309020a9c4e39129044204240e480030b2d02963378381023e012c0bc80110186188425592e3014607a204dc2111025013e014804b815a0294025838b013605a40b9804f005e02e451981628173012c04d838b02d219a436d40a580960e2c04d81690cd2013c01786db01d9012e18d8275052a012c084809b02d2029400c81730c5229042b586291baa11a40f38212814b13140fe409b809e02e4027821d009e148c1c081c90a86047405280970096026c084831b06f2006414a856b01c21f2c3e7878f0efe135452781be81c3473c10940a58096042408381f48137013c2918381235a013c01780230a460e0405480a5013605e4081816b01c1040e0278523005e008c054809b02f202941d5409b813600440a881e2809f041c086811f02661a7c0ef866f0702018c081804f02be055c0c68011095a0b0c2048377059e07220abc04b0212130495c81528267040c917410d809e055c00c815f08da02b4334810d0f3e42f40ac410382d205cc027804b021200640af815303ea080a027c04f0031012e00c85db0032199c081820f042602b431687dd0f4e012c0b990cb098e0562025c0190266199c056862d0ce21d7c0b1804b0761044e1c0911706ee07dc72141038266008c1c0866f02d2047c0818c9f0d3e05ac0bc8559039202940894133826605a491741339c7648bc107801904260a540b985ec8207047c0b483810186026c00880950c3a0fcc2e981e3120a0a1c2cb40e5870205a4310911706ea0c0462e861300521f643a7817904422f440a640c382d2047c0c740b9843a2062038c181025e002c0be406d82820484099404580e21a74113841109da01b40228209010204741a8821723ca265469389331041011634e8227042e01c434e8227082213b402280c306a2089c104811d23ca02e46938ed281870824038806d011a01140fc80e5032604f2022c07100da02b4022807100da0824090862b06ba04ca022c121225601c40368209044e1a740618251008a04242e98d8103d1030e3b68217027901c60ce80bf034a01740388103018602b2038c0bf00ba06940388121037e14840e78209011a07e45c482270d3a1584293819706ba054a0cbc25722561c643cd8ea10526006c9544071817e065c0e584c300ba06f41028209033a468c29083f900b6078404c810910e2174442080711aa617bc90387231d5d069610480bf0102030426181330cca069410a840a834b02fc10480e5011a067408182770349085601891a2834b04f40c981f8811b02340d2419d833a0824389860f023a0e8c113923301090676104869d042a06744cb8932833b089c10487130da201b40ce421584121c4c3078e630da20e8c113819d8dce067404242098d3a148c1118561023a088c2918385038e1cdc6af87f508c213b401783850446148c34e8e630412001c1dc82aa8413490c10486f10e2a173400c40f5832e05bc12b80b0800f0f5403180f505b2001a109c5db02bd082e58889ca840f042412e80ac83bb07740ab852902b108163328140840713142c14099888602620f8c4bd01310786224809880ef01dc04c41a1884a02620cac4f5099d064627a91508023144c008418f8a2a00420c6c5170021062e28c80108313142c008418588f600420bcc53d002105ae29f801082d3063400841518996004208fc51f0021007e00f86cc82370fa458d403f807e09f2000c2d90001041e2ed8018820304843dc40c3824206fa059d0050cb2404203dcbbf021e05ac07b40258316004200cc1df0322006411b81f10419)) (q (ReplayFast.packedGroup 6 0xa451f803d12ee149401d403d800e00f40148a3f13de27fc0ff8a2f226a3aa201eca2f005228fc294804d007712dc50a402f81d6292a008c02f00764c9c5df801100ba2f9a008c0110cce31e2008c00716ee083c5498489033618b433890e30ebe0ed496d801080774c9c5df8c7100b60ccc2c4402f977e26f4006812101d631e2006c007000608ac01d8e5906aa4c9c0ff800d005e29cc010865f191e306c2ef8c14801b000c003822b1cb24c9c0ff802100060d5432f8c8f143628742ef800c8077001c001822b1cb20d5499381ff076a1d7c01781bb15aa197c010402f800e35fc3eb8de880533964001400d800e08ac56d8a2300724a5a003c00306a6000c00381d10042000c21780bf001a4c9c0b8873b0f26134c261802b0bbe30ea003c00303a202fc0068007009600a40908021136e177c4de402d80424c9a014c003017e00b4993400d8006139c01080030052003403f852b017e289464b93268053000c55d84e7000e00bc0148021008a012c01bc043264d00a6017807f000e012c01e89910cd600a2017c003005e139c55d8007004200dc0238ca512722cf47b6805b0075011e0018abb09ce001c89d8f4f0ff6056c58d8e9f03c2409a01bc00309ce008401b803b817e4c9a01bc003009601fc55d8855041900be00184e700fe2aec003804b04ba00bc01b8021017e0094025403798362c744d0805f264e04dc5fa402f8006012c12e807f1576001c02287e7005e00dc0909327026e2c7201bc003000e012c12e8abb008a139c01089b4805f01f4025402980062aec003804b14e61f9a006c045000e224c02540078436017c01b804f03ca000c01b8007009e003420b858f23e1003600183850d360f5401b800700ae013c38f83cf05fa066c89d803b001a051421781ec801b000c00e87230d364954002800d1942327425184d0801b01a4375800d00ee07848018fa32136074c17a854f03e5003674a8eb71cbe3a04039804703a6164a003c00300e2013c01b8029070a1a6c1ea800d079e00bc16c80a9000e01bc0db81c102ce01d409c8003067a47c400e801500c901d620c83eb07d20352017c00300e2013c01b8029070a1a6c1ea800d079e01d408e812900fe00bc163907f0366020498a8ba28103000c1c2869b07aa00a4163806f00e2013c00683cf05fa44ec00e91f100ca194c00a8621019100be001804f006e00a401783850d360f3c1c5804b05ce21d40b98743011501fe217800280eb07340e1816702fe06ba038c003070a1a6c1ea8029060e013c1e7913b02b6398c041806d039a0a241b781ae8053000c34d8385079e0f5417e91550006013c01b8029082e0e1434d83d504760f3c8b6819b009602fc161801d00e21c8c42d86eb037201d405e810b205500a6001869b070a0f3c1ea916d0052000c1c2869b07aa4aec02783cf05fa0c3455d823b1546000c0278037223a4c542a2869b070a0f3c21791f106c6163492080d900de220c0c880548053000c55d8003070a1a6c1ea823b009e00a203acebf1d3e3a540398e5f03ae1652032c01d00ea3834033403780060744001869b070a0f3c1ea82fd00ca02fc15680c70a0e149411d830d257646942028089014e04a4074819104da47c42e08549063a00dc0c2807e80eb328400e406f80061a6c037407184da409c80184d9213501b67318a7680cb0194001405f817e000a025c00303a2012a027c1d10005012e00180bf00422efa020ce6f00363dba01dd1f1000500a621e801c804b03ac6364023800619042db892e8033000c21f83ef07da11540aa806a802b000c3208075032a0372005c0db2279000e056800b0006005401480228007000c05a81df003218b46ff80248033077c00c82b301ea002c0a1862d0fa2000a00cc0190cce00ec00a862d000604443d78793038a010404682570ed101064668257228604ba01dc2b300160054316802903b5002e316866b062e002c338873d0652005400180450401002e31680150cd61f743c98317008200ec0058d490181010600a806c8077020409b81ce804b00540b781f9228604c200ac015000600bc027802501ee081c107805f0076069c0af800b036100ee001804f004a03dc103835100ba01040f44025807604740018015005e012c10d8e330049017e99384b7037d013e00a8003005e01c4058403b802a012c011c03b03d6083200ac00300be013c01181df008a021412b832d0e7a00540fe40858162325c097405f8032176c0b2817d03260572012c10f096e0522008c62d0ce21cf43b6809a8013016c2fe4003800607f400480ad0c56006433386710e7a02142ed8dcf02b9002600c8667000602942ed80af012a0502001c003020e058c0a9815f0c5600640ef90e3071600240ae838106360042004c00902ca028c0be4009814a05740a08ddd023a03dc1288163070e00240f580150ebe18ac3f9879f1c2e1df40ec83b503f607340e38097015205cc1b480192632009402f81090ba616b42cb83f90b9a124202fcbf302f9000e5c48003013a017c056409d8032000c04e80a30bb60592051c019053202b204ec5db02f9000e0018174813707543d781c5119a434415f812305de039c04e839d0e961b1a02fc66b0249000e02f80028113033406580c5070a026c4c6406781e60784443403f90da08f44e2401f882e175471683551cb2) (q (ReplayFast.packedGroup 6 0x26c03f804f0b56015c7554001805e006403e800f002e016c0008e95000a16ac0014001802a001c00780011d56006403e800f005e1c8c00584b10086028c04e8549016e353c0a6831b1c9a0042000c043002a001c18f802f003201f4007801700b6012c00584b1006a01340b38e6f1272105c09d89fb0912028c02980010a920152003c02f003201f4007801700b6012c00584b1008616ac01e804d1d3e00cc20b800719f6175400f81671cde0cfc00980ff01be252c0c44015805e006403e800f002e016c00580050b5600543fd8b1b0039005600c807d001e005c017805b000a16ac0b380150081001600c807d000a0a2c010801b03c2008c8888d4f09a2409a011c01900fa013449c90288043028c4fd893903c241b200ac01900fa00bc00780170b5600540518056802b00bc00c807d001e005c19f85ab0276016c2a48013803201f4258804300b1002e00784b1005e010c00c807d002e016c009800b025600540108b1b023628ec2be809e804300640a2802f00fa003c00b805b0962010c00e87230b560e6455f8093004207bc008c011031500860028069005e4a04007859b00ca0254175907513f609fc014922300ba07c40b640158032004c0058145005e01f40078017011616ac00e80190026002c0a281990846021403e811d07f22d04714802c802700bc00c807d001e005c02d804b0962052c009808b0846359c2d58085003a105c0478014802700bc00c807d001e005c02d8021082e004a010c019005e01f4007801700b6012c258808f018e0056010807a802700bc00c807d001e005c02d8043003a07942d585a3009e0bf418184d113f5002e00c807d001e005c258802f0086059c09c800b067a004c00e8015016e04540534013801e059c0058019067a00bc03e801700b6012c2588043082e021c2448e33018e02ac02980a701063d846a780548017003c0b38139027600bc00c807d002e016c025800b0386004c6c48b11082e125c51d8183031a031c0224013803201f40078017005e007439185ab106e00ac008c01900fa003c00e87231296019a005c00f02ce04e409d802f003201f400b805b009612c40218011036e06d403181ab003a1c8c2d585a319fe20dc0c8806b0016220c24385468023003c0b3802f003201f400b805b0022082c588841703da12243458f4b16121c9402a80408023059c00c807d002e010c0098011003a014c2d5838719fe07b2009c01902ce46ac09c813b00fa005c02d804b0a4a38cc02480c704da1a2c0c88061094e06142ff401182ce006403e801700b6010c00e81e50b5627ec67f807904d9003e01780190022008c007814f02b60584731805f0076004c4b880ad004a16ac01f4025805e0044011800f0032053c0ad816100da02440288e630076017c021831f01164a041b180a1070e00e2011c07d0031004600c807d005e003c0108bbf00224c9c3328009006e0092007c0a9001e008a02fc089011a0bf40454051808600642688050808b252c0224059803a105c043848900b2015202ec52f0a662892017c01900fa00840174057803641ba02ac01900fa005c057805500363afc03989271cbd01568518f2b0a9e249a022c0451a4e0644292806a809f010c00c814b012d013600c807d0039011602a818a807f41bc04c906c8073017405d802114dd00d667d801c805f00bc008403183fe0402013c9e113ce130c013402f8bbe068a015c11f0319006601790730032020402b8075009a028c01580f90e3e398c052402b816a1c4405c4019803242a4441800b00be41ca00cc03120e6028c01f8019005600d40278464806b00d42938e1d008a2efc0388c6b18ea00e457a89c0808b14b45838a7318f90066839803f014600c401580c30a4e023400c82fd21422bec2708c751f4e051c2a79006807f028c21e90a1013202c48558d1b213100d6014852d147100c601a90a101ae177c855803f006219f4022403180620116021804c807f013c0d080b280631a048ce8031008a464c01f4035a156149c021804d0cfa1a0405f843d087e02f4027803509a22d9c0228afb006102fe0519072817b10f421f804f08aa134454289e8817342640f08ebc816b006c75e40b38bb23132058cebd03c2006c84c8aa32141025e1a583450636025a057c0af0007006c0598002815f2a440014017802e000a00fc01f0005001e00380f0815b0f0400140a9827e000a053c0070259028600380a0814b001c1f040a3800e21fa04ec0070c99026e0038720812f001c4534095800e1a5a046c00712d5022e6ef80028113001c2134085a59e000a041c007227d02063a6800280ff001c3eb407d89e2000a03bc4ef000501d6320800280e3001c5b9406f800e27da032c0070759017e003831080b716dc00140578b76000a029c0070615013e2de8002809b1974001404b8caa000a006c00d12dd011e1aa8002804f016c0134045800e06b2021c643000500f6001800f002e16dc2d58939003900ee0bb804900a600cc6b6868b0abe3d2a017c84d000500a651189ef005204840174029945e25dc2618029122e000c52291a325720fe402d8a1509e21f34018c00704da03f418590208053001c00184c312ee00a40188a150ba2083c185803b23460fe429c86c9148d00ee334852b1bd2380c1c08169138500c648b80030986468c32f80308053) (ReplayFast.packedGroup 1 0x23800100ee0062000c019005e003c005807d002e016c0008029001a19940048027144e25cc0378031146d0006017801900fa003c00b800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34303 : (runProg 6 (evenMask 217) (s34303,get4 s34303 0) p34303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h55 h56 h64 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u55 (R u40 (R u7 Z1987 7) 40) 55)
  have u104 := (R u40 Z2030 40)
  have u119 := (R u55 Z2825 55)
  have u52 := (R u56 (R u55 (R u40 Z2884 40) 55) 56)
  have u24 := (R u56 (R u55 (R u40 Z2888 40) 55) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34303 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R (R Z7440 u24 24) u44 44),(R u1 Z4 1)⟩,⟨Z778,(R Z5127 u84 84),Z778,Z778⟩,⟨Z1726,(R Z5762 u106 106),Z1726,Z1726⟩,⟨(R u57 Z2947 57),(R (R Z6518 u24 24) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4275 u90 90) u106 106),(R (R Z7708 u24 24) u44 44),(R u76 Z185 76)⟩,⟨(R Z943 u27 27),(R (R Z5284 u107 107) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1920 u117 117),(R (R Z5859 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3203 126),(R Z6754 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4570 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5406 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2319 u46 46),Z6076,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3458,Z6925,Z3458,Z3458⟩⟩,⟨⟨Z621,(R Z4946 u90 90),Z621,Z621⟩,⟨(R u126 Z1536 126),(R Z5653 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,(R Z6312 u28 28),Z2560,Z2560⟩,⟨Z3689,(R (R Z7168 u44 44) u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4074,(R (R Z7518 u24 24) u44 44),(R u65 Z23 65)⟩,⟨Z799,(R (R Z5155 u84 84) u106 106),Z799,Z799⟩,⟨(R Z1764 u106 106),(R (R Z5784 u106 106) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2963 121),(R Z6558 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z271,(R Z4386 u107 107),(R (R Z7750 u28 28) u44 44),Z271⟩,⟨Z1049,(R Z5332 u90 90),Z1049,Z1049⟩,⟨(R Z1972 u104 104),Z5960,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3317,(R Z6807 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z459,(R (R Z4618 u107 107) u127 127),Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5549 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),Z6134,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,(R Z6984 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z657,(R Z5015 u106 106),Z657,Z657⟩,⟨Z1581,(R (R Z5679 u107 107) u127 127),Z1581,Z1581⟩,⟨(R u55 Z2632 55),(R Z6364 u28 28),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3735,(R (R Z7244 u24 24) u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4118 u127 127),(R (R Z7586 u24 24) u52 52),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z5178 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5805 u107 107),Z1818,Z1818⟩,⟨(R u121 Z3046 121),Z6632,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4435 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R Z5361 u90 90),Z1103,Z1103⟩,⟨Z2083,(R Z5990 u28 28),Z2083,Z2083⟩,⟨Z3355,(R (R Z6846 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z574 76),(R Z4670 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1384 91),(R (R Z5583 u117 117) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6194 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3591,(R Z7042 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z696,(R Z5046 u127 127),Z696,Z696⟩,⟨Z1643,(R Z5711 u106 106),Z1643,Z1643⟩,⟨(R (R Z2715 u84 84) u120 120),Z6420,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,(R Z7297 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z87,Z4199,(R Z7637 u24 24),Z87⟩,⟨Z883,(R Z5231 u117 117),Z883,Z883⟩,⟨(R Z1867 u104 104),(R Z5828 u117 117),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3123,Z6723,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z333 71),(R Z4498 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,(R (R Z5384 u90 90) u107 107),Z1124,Z1124⟩,⟨Z2207,Z6039,Z2207,Z2207⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4719 u117 117) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1464,(R Z5620 u107 107),Z1464,Z1464⟩,⟨(R Z2504 u104 104),(R Z6252 u24 24),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3620,(R (R Z7118 u24 24) u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R Z5731 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u55 Z2832 55) 56),Z6482,(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩,⟨Z3858,(R (R Z7360 u28 28) u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R (R Z7451 u28 28) u52 52),(R u1 Z9 1)⟩,⟨Z782,(R (R Z5134 u84 84) u117 117),Z782,Z782⟩,⟨Z1739,(R (R Z5767 u106 106) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2951 121),(R (R Z6526 u24 24) u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4283 u90 90),(R (R Z7716 u24 24) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R Z5291 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R (R Z5871 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u126 Z3207 126),(R Z6762 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4586 u106 106) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1229 u84 84),(R (R Z5413 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2328,Z6092,Z2328,Z2328⟩,⟨Z3472,(R Z6936 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z631,Z4968,Z631,Z631⟩,⟨(R Z1547 u90 90),Z5661,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6322,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3696,Z7185,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4083 u106 106),(R Z7524 u28 28),(R u65 Z27 65)⟩,⟨Z808,(R (R Z5160 u84 84) u107 107),Z808,Z808⟩,⟨(R Z1787 u39 39),(R Z5790 u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6572,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z290,Z4399,(R (R Z7763 u28 28) u44 44),Z290⟩,⟨Z1070,(R (R Z5342 u90 90) u106 106),Z1070,Z1070⟩,⟨(R Z1976 u104 104),Z5968,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3321,(R Z6819 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),(R Z4634 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5558 u107 107) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z6148,Z2402,Z2402⟩,⟨Z3528,(R Z6993 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5025 u107 107) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),Z5687,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2648,Z6376,Z2648,Z2648⟩,⟨Z3741,(R Z7254 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u84 84),(R Z7591 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R Z5188 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1831 40),(R (R Z5810 u107 107) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6666 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4455 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R Z5365 u90 90),Z1107,Z1107⟩,⟨(R u57 Z2099 57),Z5998,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z578 76),Z4686,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1390 91),(R Z5594 u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6204,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3596,Z7061,Z3596,Z3596⟩⟩,⟨⟨Z702,(R Z5052 u117 117),Z702,Z702⟩,⟨Z1652,(R (R Z5716 u106 106) u127 127),Z1652,Z1652⟩,⟨(R u55 Z2731 55),(R Z6434 u44 44),(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R Z7649 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z5243 u117 117),Z909,Z909⟩,⟨Z1871,(R Z5837 u127 127),Z1871,Z1871⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6734,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4511 u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1128,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1128,Z1128⟩,⟨(R Z2212 u44 44),Z6046,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z594 76),(R Z4904 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1472 u30 30),Z5627,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2509 57),Z6266,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R (R Z7124 u24 24) u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5083 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u55 (R Z2851 u39 39) 55),(R (R Z6495 u24 24) u28 28),(R u55 (R Z2851 u39 39) 55),(R u55 (R Z2851 u39 39) 55)⟩,⟨Z3862,Z7380,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3967,(R Z7470 u44 44),(R u1 Z15 1)⟩,⟨Z787,(R Z5142 u84 84),Z787,Z787⟩,⟨Z1751,(R Z5772 u106 106),Z1751,Z1751⟩,⟨(R u121 Z2955 121),(R Z6538 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4299 u90 90) u117 117),(R Z7735 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z5296,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5894,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u55 Z3228 55),Z6773,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4594 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5521,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2342,Z6112,Z2342,Z2342⟩,⟨Z3500,(R Z6971 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z646,(R Z4978 u127 127),Z646,Z646⟩,⟨Z1557,(R Z5667 u106 106),Z1557,Z1557⟩,⟨Z2607,Z6340,Z2607,Z2607⟩,⟨Z3712,Z7195,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4094,(R Z7544 u52 52),(R u65 Z31 65)⟩,⟨(R u1 Z821 1),(R Z5166 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1792,(R (R Z5795 u107 107) u127 127),Z1792,Z1792⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R Z4408 u117 117),(R Z7799 u44 44),Z294⟩,⟨(R Z1075 u117 117),(R Z5350 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5976,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3326,(R (R Z6835 u24 24) u44 44),Z3326,Z3326⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4647 u127 127),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1372 91),(R Z5568 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2413,Z6172,Z2413,Z2413⟩,⟨Z3534,Z7003,Z3534,Z3534⟩⟩,⟨⟨Z684,Z5034,Z684,Z684⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5696,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u119 119),Z6404,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3756,(R Z7274 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4163 u84 84),Z7602,(R u65 Z64 65)⟩,⟨Z864,(R Z5196 u90 90),Z864,Z864⟩,⟨Z1852,Z5817,Z1852,Z1852⟩,⟨Z3102,(R (R Z6694 u44 44) u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z325 71),Z4471,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R (R Z5374 u90 90) u106 106),Z1113,Z1113⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6014 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3382,Z6871,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z582 76),Z4702,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5603,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6220 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3611,Z7088,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),(R Z5061 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,(R (R Z5721 u107 107) u117 117),Z1656,Z1656⟩,⟨(R u126 Z2815 126),(R Z6450 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3809,Z7340,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4250 u127 127),(R (R Z7691 u24 24) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z5262,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u39 39),(R Z5842 u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6739,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4539 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5396 u90 90) u127 127),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u76 Z2288 76),Z6054,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z598 76),(R Z4914 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1490,Z5632,Z1490,Z1490⟩,⟨(R u57 Z2522 57),Z6284,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,Z7138,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R Z5110 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5752 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2939 57),(R Z6502 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,(R Z7413 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u90 90),(R (R Z7484 u44 44) u52 52),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R (R Z5150 u84 84) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1760 u106 106),(R Z5777 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2959 121),(R Z6548 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z267,(R (R Z4311 u90 90) u127 127),(R (R Z7744 u28 28) u44 44),Z267⟩,⟨Z1032,(R Z5303 u117 117),Z1032,Z1032⟩,⟨Z1960,(R Z5910 u24 24),Z1960,Z1960⟩,⟨(R u126 Z3302 126),Z6786,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4606 u107 107) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5540,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨Z3510,(R Z6978 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z651,(R Z5001 u127 127),Z651,Z651⟩,⟨Z1577,(R Z5672 u107 107),Z1577,Z1577⟩,⟨Z2612,(R Z6358 u24 24),Z2612,Z2612⟩,⟨Z3718,(R Z7227 u24 24),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R Z4107 u117 117),(R Z7568 u28 28),Z35⟩,⟨(R u1 Z828 1),(R Z5173 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1814,(R Z5800 u107 107),Z1814,Z1814⟩,⟨(R u57 Z3021 57),Z6618,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z298,Z4422,(R (R Z7838 u44 44) u52 52),Z298⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5356 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5984,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3341,(R Z6841 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4658 u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1376 91),(R Z5576 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2426 u39 39),Z6184,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3568,(R Z7020 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z689,(R Z5038 u117 117),Z689,Z689⟩,⟨Z1637,(R Z5703 u117 117),Z1637,Z1637⟩,⟨Z2695,(R Z6410 u28 28),Z2695,Z2695⟩,⟨Z3760,(R Z7287 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4175 u84 84) u117 117),(R Z7627 u44 44),(R u65 Z68 65)⟩,⟨Z877,(R (R Z5204 u90 90) u117 117),Z877,Z877⟩,⟨Z1859,(R Z5822 u127 127),Z1859,Z1859⟩,⟨Z3117,Z6716,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z329 71),Z4486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R (R Z5380 u90 90) u106 106),Z1118,Z1118⟩,⟨Z2200,(R Z6024 u52 52),Z2200,Z2200⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z586 76),(R Z4714 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1447,(R (R Z5613 u106 106) u117 117),Z1447,Z1447⟩,⟨Z2490,Z6240,Z2490,Z2490⟩,⟨Z3616,Z7104,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5726,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6464,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,⟨Z3833,(R Z7354 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4263 u90 90),(R Z7698 u24 24),(R Z162 u12 12)⟩,⟨(R Z938 u27 27),(R Z5279 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1899,(R (R Z5849 u117 117) u127 127),Z1899,Z1899⟩,⟨(R u126 Z3199 126),(R Z6744 u44 44),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4555 u106 106) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5401 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z6062 u28 28),Z2310,Z2310⟩,⟨Z3452,(R Z6915 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4921 u90 90),Z609,Z609⟩,⟨Z1498,Z5641,Z1498,Z1498⟩,⟨(R u121 Z2541 121),Z6304,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7154 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z754,(R Z5122 u84 84),Z754,Z754⟩,⟨Z1712,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1712,Z1712⟩,⟨(R u57 Z2943 57),(R Z6507 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3876,Z7427,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7445 u28 28),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R (R Z5128 u84 84) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,(R Z5763 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2948 57),(R (R Z6519 u24 24) u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4278 u90 90) u107 107),(R (R Z7710 u24 24) u52 52),(R Z190 u84 84)⟩,⟨(R u91 Z954 91),Z5285,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1921 u117 117),(R Z5862 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3204 126),Z6756,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4575 u106 106) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2320 u46 46),Z6080,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3469,Z6926,Z3469,Z3469⟩⟩,⟨⟨Z623,(R (R Z4948 u90 90) u117 117),Z623,Z623⟩,⟨(R u126 Z1541 126),Z5655,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6314,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3690,Z7173,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4075,(R (R Z7520 u24 24) u52 52),(R u65 Z24 65)⟩,⟨Z800,(R (R (R Z5156 u84 84) u106 106) u127 127),Z800,Z800⟩,⟨Z1765,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2964 121),(R Z6560 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z286,(R Z4387 u107 107),(R Z7751 u28 28),Z286⟩,⟨Z1051,(R (R Z5336 u90 90) u117 117),Z1051,Z1051⟩,⟨(R Z1973 u104 104),Z5961,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3318,(R Z6808 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z460,(R (R Z4619 u107 107) u127 127),Z460,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5550 u106 106) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),Z6136,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,(R Z6985 u24 24),Z3522,Z3522⟩⟩,⟨⟨Z663,(R Z5019 u106 106),Z663,Z663⟩,⟨Z1582,Z5680,Z1582,Z1582⟩,⟨Z2642,Z6366,Z2642,Z2642⟩,⟨Z3737,(R Z7249 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4119 u127 127),(R Z7588 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z5181 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1819 40),(R (R Z5806 u107 107) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6644,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4443,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1104,(R (R Z5362 u90 90) u127 127),Z1104,Z1104⟩,⟨(R u57 Z2086 57),(R Z5992 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z575 76),(R Z4671 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1386 91),(R Z5586 u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2449 u107 107),(R Z6196 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3593,Z7046,Z3593,Z3593⟩⟩,⟨⟨Z699,(R Z5047 u117 117),Z699,Z699⟩,⟨Z1646,(R Z5712 u106 106),Z1646,Z1646⟩,⟨(R Z2716 u84 84),Z6422,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3780,Z7298,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,Z4203,(R (R Z7639 u24 24) u44 44),Z88⟩,⟨Z884,Z5233,Z884,Z884⟩,⟨Z1868,(R Z5831 u127 127),Z1868,Z1868⟩,⟨Z3124,Z6724,Z3124,Z3124⟩⟩,⟨⟨Z334,(R Z4499 u117 117),Z334,Z334⟩,⟨Z1125,(R (R Z5385 u90 90) u107 107),Z1125,Z1125⟩,⟨Z2208,Z6040,Z2208,Z2208⟩,⟨Z3422,(R Z6890 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z591 76),(R Z4730 u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1469 u30 30),(R (R Z5621 u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2505 u104 104),(R Z6256 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3632,(R Z7119 u24 24),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5080 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z5734 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 (R u55 Z2834 55) 56),Z6484,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩,⟨Z3859,Z7363,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,Z7454,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R (R Z5137 u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1741,(R Z5768 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2952 121),(R (R Z6527 u24 24) u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4291 u90 90),(R (R Z7719 u24 24) u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z5292,Z973,Z973⟩,⟨(R u40 Z1925 40),Z5878,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3208 126),Z6764,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4587 u106 106) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2332,(R Z6095 u52 52),Z2332,Z2332⟩,⟨Z3475,Z6939,Z3475,Z3475⟩⟩,⟨⟨Z632,Z4971,Z632,Z632⟩,⟨Z1553,(R Z5662 u127 127),Z1553,Z1553⟩,⟨Z2589,Z6324,Z2589,Z2589⟩,⟨Z3707,(R Z7186 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4086 u107 107),(R Z7525 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R (R (R Z5161 u84 84) u107 107) u117 117),Z811,Z811⟩,⟨(R Z1788 u39 39),(R Z5791 u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6576,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,Z4402,(R (R (R Z7764 u28 28) u44 44) u52 52),Z291⟩,⟨(R Z1072 u117 117),(R Z5344 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z5970,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,(R (R Z6829 u24 24) u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z477 76),(R Z4635 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1312 u28 28),Z5560,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,Z6160,Z2404,Z2404⟩,⟨Z3530,(R Z6994 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z679,(R Z5027 u107 107),Z679,Z679⟩,⟨(R u91 Z1591 91),Z5688,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,Z6380,Z2649,Z2649⟩,⟨Z3750,Z7262,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4147 u84 84),(R (R Z7593 u28 28) u44 44),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R (R Z5812 u107 107) u117 117),Z1846,Z1846⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6668 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4462,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5366 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R Z6865 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z579 76),(R Z4690 u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1391 91),(R Z5597 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6206,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3606,(R Z7072 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z703,(R (R Z5053 u117 117) u127 127),Z703,Z703⟩,⟨Z1653,(R Z5717 u107 107),Z1653,Z1653⟩,⟨(R u55 Z2732 55),(R Z6436 u44 44),(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3805,Z7329,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4234,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5254 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,Z5838,Z1876,Z1876⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6735,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4519 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5390 u90 90),Z1129,Z1129⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4905 u84 84) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1481,(R Z5628 u117 117),Z1481,Z1481⟩,⟨(R u57 Z2512 57),Z6268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7125 u24 24),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5746 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2935 57),(R (R Z6496 u24 24) u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3863,(R Z7401 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3971 u127 127),Z7471,(R u1 Z16 1)⟩,⟨Z788,(R Z5146 u84 84),Z788,Z788⟩,⟨Z1754,(R (R Z5773 u106 106) u127 127),Z1754,Z1754⟩,⟨(R u121 Z2956 121),(R Z6540 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4306 u90 90),(R (R Z7737 u28 28) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5297 u127 127),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1955,Z5898,Z1955,Z1955⟩,⟨(R u55 Z3229 55),(R Z6782 u24 24),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5531 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2344,Z6116,Z2344,Z2344⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z647,(R Z4987 u117 117),Z647,Z647⟩,⟨Z1562,(R (R Z5668 u106 106) u117 117),Z1562,Z1562⟩,⟨Z2608,(R Z6342 u52 52),Z2608,Z2608⟩,⟨Z3713,(R Z7213 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4099,(R Z7548 u44 44),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5168 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z5796 u107 107),Z1794,Z1794⟩,⟨Z3018,(R Z6596 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z295,Z4414,(R (R Z7813 u44 44) u52 52),Z295⟩,⟨Z1076,(R Z5352 u90 90),Z1076,Z1076⟩,⟨(R u40 Z2041 40),Z5978,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3328,(R (R Z6837 u24 24) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z515 u12 12),(R Z4648 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1373 91),(R Z5571 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2420,Z6176,Z2420,Z2420⟩,⟨Z3563,Z7009,Z3563,Z3563⟩⟩,⟨⟨Z685,(R Z5035 u127 127),Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5697 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2663,(R Z6406 u24 24),Z2663,Z2663⟩,⟨Z3757,Z7275,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u84 84),Z7605,(R u65 Z65 65)⟩,⟨Z866,(R (R Z5198 u90 90) u106 106),Z866,Z866⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨Z3105,(R (R Z6695 u44 44) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z326 71),(R Z4474 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R (R Z5375 u90 90) u106 106),Z1114,Z1114⟩,⟨(R (R Z2159 u44 44) u46 46),Z6018,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3384,(R Z6878 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z583 76),(R Z4706 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1427 91),(R Z5604 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2481,Z6224,Z2481,Z2481⟩,⟨Z3613,(R Z7093 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z5065 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,(R Z5723 u107 107),Z1657,Z1657⟩,⟨(R u126 Z2816 126),(R Z6452 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3823,(R (R Z7343 u24 24) u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4251 u127 127),(R (R (R Z7693 u24 24) u28 28) u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5273 u106 106) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u39 39),(R Z5843 u117 117),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z3195 126),Z6740,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4547,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5397 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6056,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3445,(R Z6899 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4915 u84 84),Z599,Z599⟩,⟨Z1495,Z5633,Z1495,Z1495⟩,⟨(R u57 Z2524 57),Z6294,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,Z7145,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5111 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R Z5754 u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2940 57),(R Z6503 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,Z7416,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4059 u90 90),(R Z7491 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R (R Z5151 u84 84) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1761,(R (R Z5778 u106 106) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2960 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z268,Z4371,(R Z7745 u28 28),Z268⟩,⟨Z1044,(R Z5308 u117 117),Z1044,Z1044⟩,⟨Z1968,Z5918,Z1968,Z1968⟩,⟨(R u126 Z3303 126),(R Z6789 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R (R Z4607 u107 107) u117 117),Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5541 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2377 126),Z6124,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,Z6979,Z3512,Z3512⟩⟩,⟨⟨Z652,(R Z5003 u107 107),Z652,Z652⟩,⟨(R Z1578 u27 27),(R Z5673 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2613,(R Z6359 u24 24),Z2613,Z2613⟩,⟨Z3719,(R (R Z7238 u24 24) u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4113,(R (R Z7578 u24 24) u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z830 1),(R (R Z5174 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1815 u107 107),(R (R Z5801 u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3029 57),Z6620,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4427,(R (R Z7849 u44 44) u52 52),(R u7 Z302 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5357 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5986 u24 24),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3351,(R Z6842 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4659 u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1378 91),(R Z5577 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2427 u39 39),Z6188,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3569,Z7024,Z3569,Z3569⟩⟩,⟨⟨Z692,Z5040,Z692,Z692⟩,⟨Z1638,(R (R Z5704 u117 117) u127 127),Z1638,Z1638⟩,⟨Z2700,(R Z6411 u28 28),Z2700,Z2700⟩,⟨Z3762,(R (R Z7288 u44 44) u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4176 u84 84) u117 117),(R (R Z7633 u24 24) u28 28),(R u65 Z69 65)⟩,⟨Z878,(R Z5206 u90 90),Z878,Z878⟩,⟨Z1860,(R Z5824 u117 117),Z1860,Z1860⟩,⟨Z3119,Z6718,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1119,Z1119⟩,⟨Z2202,Z6030,Z2202,Z2202⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z587 76),(R Z4715 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1458,(R Z5615 u106 106),Z1458,Z1458⟩,⟨(R Z2501 u104 104),Z6244,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3617,(R Z7107 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5072 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5727,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u55 Z2827 55) 56),Z6468,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,⟨Z3837,(R Z7355 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4266 u90 90),(R (R Z7701 u24 24) u44 44),(R Z163 u12 12)⟩,⟨Z940,(R Z5280 u107 107),Z940,Z940⟩,⟨Z1902,(R Z5852 u127 127),Z1902,Z1902⟩,⟨(R u126 Z3200 126),Z6745,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4559 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2313,(R Z6064 u28 28),Z2313,Z2313⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨Z615,Z4931,Z615,Z615⟩,⟨Z1499,(R Z5648 u117 117),Z1499,Z1499⟩,⟨(R u121 Z2542 121),(R Z6308 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z7155,Z3670,Z3670⟩⟩,⟨⟨Z758,(R (R Z5123 u84 84) u117 117),Z758,Z758⟩,⟨Z1713,(R (R Z5759 u106 106) u107 107),Z1713,Z1713⟩,⟨(R u57 Z2944 57),(R Z6508 u24 24),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3877,(R Z7435 u24 24),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7446 u28 28),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R Z5131 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1734,(R (R Z5764 u106 106) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2949 121),(R (R Z6520 u24 24) u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z194,(R (R Z4279 u90 90) u107 107),(R Z7712 u24 24),Z194⟩,⟨(R u91 Z958 91),(R Z5288 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1922 u117 117),(R Z5864 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3205 126),Z6757,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4582 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1210,(R (R Z5408 u90 90) u117 117),Z1210,Z1210⟩,⟨Z2321,(R Z6086 u44 44),Z2321,Z2321⟩,⟨Z3470,Z6929,Z3470,Z3470⟩⟩,⟨⟨Z625,(R Z4950 u90 90),Z625,Z625⟩,⟨(R u126 Z1542 126),Z5658,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6316,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3691,(R Z7178 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4079,(R Z7522 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z802 76),(R (R Z5158 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1773,(R (R Z5788 u106 106) u127 127),Z1773,Z1773⟩,⟨Z2965,(R (R Z6562 u28 28) u52 52),Z2965,Z2965⟩⟩,⟨⟨Z287,Z4391,(R (R Z7752 u28 28) u52 52),Z287⟩,⟨Z1054,(R (R Z5339 u90 90) u127 127),Z1054,Z1054⟩,⟨(R Z1974 u104 104),Z5963,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨(R Z461 u12 12),Z4623,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1296,(R Z5554 u107 107),Z1296,Z1296⟩,⟨(R u126 Z2394 126),Z6142,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R (R Z6988 u24 24) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5023 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1584 91),(R Z5683 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2643,Z6368,Z2643,Z2643⟩,⟨Z3738,(R Z7250 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4123 u84 84),(R Z7589 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R Z5182 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z5807 u107 107) u117 117),Z1822,Z1822⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6646 u52 52),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4450,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5363 u90 90) u106 106),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5994,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z6859 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z576 76),(R Z4672 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1388 91),Z5587,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6198,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3594,(R Z7051 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z700,Z5049,Z700,Z700⟩,⟨Z1649,(R (R Z5713 u106 106) u117 117),Z1649,Z1649⟩,⟨(R (R Z2717 u84 84) u120 120),Z6424,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3782,Z7300,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4206,(R (R Z7641 u24 24) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,(R Z5237 u106 106),Z887,Z887⟩,⟨(R Z1869 u104 104),(R Z5833 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6731,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1126,Z1126⟩,⟨Z2209,Z6042,Z2209,Z2209⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z592 76),(R Z4731 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1470 u30 30),(R (R Z5624 u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2506 u104 104),Z6260,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3633,(R Z7120 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5081 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5736,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u55 Z2836 55),(R Z6488 u52 52),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨Z3860,Z7367,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3931,Z7461,(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R (R Z5138 u84 84) u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1744,(R Z5769 u106 106),Z1744,Z1744⟩,⟨(R u121 Z2953 121),(R (R Z6528 u24 24) u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4294 u90 90),(R (R Z7727 u24 24) u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5293,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u40 Z1928 40),Z5886,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3209 126),(R Z6769 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5417 u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2336,Z6104,Z2336,Z2336⟩,⟨Z3489,(R Z6957 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z635,(R Z4975 u117 117),Z635,Z635⟩,⟨Z1555,(R Z5665 u106 106),Z1555,Z1555⟩,⟨Z2598,Z6328,Z2598,Z2598⟩,⟨Z3708,(R Z7191 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4087 u107 107),(R (R Z7527 u28 28) u44 44),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5163 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u39 39),(R (R Z5792 u107 107) u117 117),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6580,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z292,(R Z4405 u117 117),(R (R Z7766 u28 28) u52 52),Z292⟩,⟨(R Z1073 u117 117),(R Z5346 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),Z5972,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R Z6831 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4643,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5562 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2407,(R Z6162 u52 52),Z2407,Z2407⟩,⟨Z3531,(R Z6995 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z680,Z5029,Z680,Z680⟩,⟨(R Z1603 u127 127),(R Z5689 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2659,Z6390,Z2659,Z2659⟩,⟨Z3753,Z7265,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4150 u84 84) u106 106),(R Z7594 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z5192 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1847,Z1847⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6689 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4466 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,(R Z5371 u90 90),Z1109,Z1109⟩,⟨(R u121 Z2128 121),Z6004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z6866,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z580 76),(R Z4691 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1392 91),(R Z5598 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2454,Z6208,Z2454,Z2454⟩,⟨Z3609,Z7075,Z3609,Z3609⟩⟩,⟨⟨Z704,(R Z5056 u127 127),Z704,Z704⟩,⟨Z1654,(R Z5718 u107 107),Z1654,Z1654⟩,⟨(R u55 Z2735 55),Z6438,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3806,(R Z7333 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4238 u117 117),(R (R Z7689 u24 24) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5257 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R Z5839 u117 117),Z1879,Z1879⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6737 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4523,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1141 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2286 76),Z6050,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z596 76),(R Z4909 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1485,Z5630,Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7129 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5086 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5748 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2936 57),(R Z6498 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3864,Z7404,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4051 u84 84),(R Z7472 u52 52),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R (R Z5147 u84 84) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1757,(R Z5774 u106 106),Z1757,Z1757⟩,⟨(R u121 Z2957 121),(R Z6542 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R Z7741 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1956,Z5902,Z1956,Z1956⟩,⟨(R u55 Z3231 55),(R Z6783 u28 28),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4598 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5537,Z1235,Z1235⟩,⟨Z2345,Z6118,Z2345,Z2345⟩,⟨Z3503,Z6973,Z3503,Z3503⟩⟩,⟨⟨Z649,Z4989,Z649,Z649⟩,⟨Z1563,(R Z5670 u106 106),Z1563,Z1563⟩,⟨Z2610,Z6352,Z2610,Z2610⟩,⟨Z3715,(R Z7217 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,(R Z7555 u52 52),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R (R Z5171 u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,(R Z5797 u107 107),Z1797,Z1797⟩,⟨(R u57 Z3019 57),Z6602,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R Z4418 u127 127),(R Z7827 u44 44),Z296⟩,⟨Z1082,(R (R Z5353 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5980,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3333,(R Z6839 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4650,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1374 91),(R Z5573 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2423 u39 39),Z6178,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3564,(R Z7014 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z686,Z5036,Z686,Z686⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5698 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u119 119),(R Z6408 u24 24),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3758,(R Z7276 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u84 84),(R Z7614 u44 44),(R u65 Z66 65)⟩,⟨Z873,(R Z5200 u90 90),Z873,Z873⟩,⟨Z1854,(R Z5819 u117 117),Z1854,Z1854⟩,⟨Z3114,Z6713,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1115,(R (R Z5376 u90 90) u106 106),Z1115,Z1115⟩,⟨(R Z2161 u46 46),Z6020,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,(R (R Z6879 u44 44) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z584 76),(R Z4707 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5606,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2486,(R Z6226 u52 52),Z2486,Z2486⟩,⟨Z3614,(R Z7097 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z713 7),(R Z5066 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R (R Z5724 u107 107) u127 127),Z1658,Z1658⟩,⟨(R u126 Z2818 126),(R Z6456 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3824,(R Z7346 u24 24),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,(R Z4258 u90 90),(R (R Z7694 u24 24) u28 28),Z141⟩,⟨Z917,(R Z5275 u106 106),Z917,Z917⟩,⟨(R Z1895 u39 39),(R Z5846 u127 127),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u126 Z3197 126),Z6741,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4551 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5398 u90 90),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2295,(R Z6058 u24 24),Z2295,Z2295⟩,⟨Z3446,(R Z6906 u24 24),Z3446,Z3446⟩⟩,⟨⟨Z605,(R Z4919 u84 84),Z605,Z605⟩,⟨Z1496,(R Z5634 u117 117),Z1496,Z1496⟩,⟨(R u57 Z2525 57),Z6296,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3661,Z7149,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),(R Z5113 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R (R Z5755 u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2941 57),(R Z6504 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,Z7420,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R (R Z7512 u24 24) u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R (R Z5152 u84 84) u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1762 u106 106),(R (R Z5779 u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2961 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,Z4375,(R (R Z7746 u28 28) u52 52),Z269⟩,⟨Z1046,(R (R Z5309 u117 117) u127 127),Z1046,Z1046⟩,⟨Z1969,Z5942,Z1969,Z1969⟩,⟨(R u126 Z3306 126),(R Z6791 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R Z4614 u107 107),Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5545 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2382 126),(R Z6128 u24 24),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,(R (R Z6982 u24 24) u28 28),Z3515,Z3515⟩⟩,⟨⟨Z653,(R Z5008 u117 117),Z653,Z653⟩,⟨(R Z1579 u27 27),(R Z5674 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u55 Z2625 55),(R Z6360 u24 24),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3722,(R Z7240 u24 24),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R Z7581 u24 24),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z5176 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z5802 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3030 57),(R Z6622 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4431 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5358 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5987 u24 24),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3352,(R (R Z6844 u28 28) u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z531 91),Z4666,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1379 91),(R Z5580 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R Z6190 u24 24),Z2429,Z2429⟩,⟨Z3570,(R Z7031 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z693,(R Z5041 u127 127),Z693,Z693⟩,⟨Z1640,(R Z5707 u127 127),Z1640,Z1640⟩,⟨Z2706,(R Z6412 u28 28),Z2706,Z2706⟩,⟨Z3763,(R Z7290 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R Z7634 u24 24),(R u65 Z70 65)⟩,⟨Z879,(R (R Z5207 u90 90) u127 127),Z879,Z879⟩,⟨Z1864,Z5826,Z1864,Z1864⟩,⟨Z3120,(R Z6720 u24 24),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z331 71),Z4491,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,(R (R Z5382 u90 90) u107 107),Z1121,Z1121⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z588 76),(R Z4716 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1459,(R (R Z5616 u106 106) u127 127),Z1459,Z1459⟩,⟨(R Z2502 u104 104),Z6247,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3618,Z7111,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5075 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5728 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u55 Z2829 55) 56),Z6472,(R u56 (R u55 Z2829 55) 56),(R u56 (R u55 Z2829 55) 56)⟩,⟨Z3840,(R Z7356 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z164,(R Z4267 u90 90),(R (R Z7703 u24 24) u52 52),Z164⟩,⟨(R Z941 u27 27),(R (R Z5281 u107 107) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1908,(R Z5856 u127 127),Z1908,Z1908⟩,⟨(R u126 Z3201 126),(R Z6746 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R Z4562 u106 106),Z387,Z387⟩,⟨(R u71 Z1163 71),(R Z5403 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2316 u46 46),Z6068,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3455,(R Z6922 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R u126 Z1530 126),(R (R Z5649 u117 117) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),(R Z6310 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7156 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z768,(R Z5125 u84 84),Z768,Z768⟩,⟨Z1723,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1723,Z1723⟩,⟨(R u57 Z2945 57),(R Z6510 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,(R Z7436 u24 24),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R (R Z7449 u28 28) u44 44),(R u1 Z7 1)⟩,⟨(R Z781 u12 12),(R Z5132 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1735,(R Z5766 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2950 121),(R Z6524 u24 24),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4282 u90 90),(R (R Z7714 u24 24) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z961 91),Z5290,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1923 u117 117),(R Z5868 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3206 126),(R Z6760 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4583 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z5411 u90 90) u127 127),Z1222,Z1222⟩,⟨Z2325,Z6090,Z2325,Z2325⟩,⟨Z3471,(R Z6935 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z628,Z4967,Z628,Z628⟩,⟨(R u126 Z1546 126),(R Z5659 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2585 u54 54),Z6318,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3692,Z7179,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4082 u106 106),(R Z7523 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z803 76),(R (R Z5159 u84 84) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1779,(R Z5789 u107 107),Z1779,Z1779⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6564 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,Z4394,(R (R Z7757 u28 28) u52 52),Z288⟩,⟨Z1060,(R Z5340 u90 90),Z1060,Z1060⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨Z3320,(R Z6816 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R Z462 u12 12),Z4630,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5555 u107 107) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3527,(R (R Z6990 u24 24) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5024 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1585 91),(R Z5686 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,Z6372,Z2647,Z2647⟩,⟨Z3739,(R (R Z7253 u28 28) u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4142 u84 84),(R Z7590 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R (R Z5186 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1825 40),(R Z5809 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R Z4454 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R (R Z5364 u90 90) u107 107),Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z5996,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z6861 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z577 76),(R Z4679 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1389 91),(R Z5588 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2451 u127 127),Z6200,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3595,(R Z7058 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z701,(R Z5050 u127 127),Z701,Z701⟩,⟨Z1650,(R Z5715 u106 106),Z1650,Z1650⟩,⟨(R (R Z2718 u84 84) u120 120),Z6428,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3783,(R Z7321 u24 24),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4219 u107 107),(R Z7646 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5241,Z897,Z897⟩,⟨(R Z1870 u104 104),(R (R Z5834 u117 117) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6733,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4510 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R (R Z5388 u90 90) u107 107),Z1127,Z1127⟩,⟨(R Z2210 u44 44),Z6044,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z593 76),(R Z4732 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1471 u30 30),Z5625,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2507,Z6264,Z2507,Z2507⟩,⟨Z3635,(R Z7121 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5082 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5737 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u55 Z2840 55),(R (R Z6494 u24 24) u28 28),(R u55 Z2840 55),(R u55 Z2840 55)⟩,⟨Z3861,Z7370,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3939 u107 107),(R Z7466 u52 52),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R Z5141 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1750,(R (R Z5770 u106 106) u117 117),Z1750,Z1750⟩,⟨(R u121 Z2954 121),(R Z6536 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4297 u90 90) u117 117),(R (R (R Z7728 u24 24) u44 44) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z993 u24 24) u52 52),(R Z5294 u117 117),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u40 Z1937 40),Z5890,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3210 126),Z6772,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4591 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R Z5517 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨Z3498,(R Z6961 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z644,Z4977,Z644,Z644⟩,⟨Z1556,(R Z5666 u106 106),Z1556,Z1556⟩,⟨Z2602,(R Z6334 u44 44),Z2602,Z2602⟩,⟨Z3710,Z7193,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4091,(R Z7528 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u39 39),(R Z5794 u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6586 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R Z4407 u117 117),(R (R Z7792 u44 44) u52 52),Z293⟩,⟨(R Z1074 u117 117),(R (R Z5348 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),Z5974,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3324,(R Z6832 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z493,(R Z4646 u127 127),Z493,Z493⟩,⟨(R u91 Z1369 91),(R Z5565 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2411,(R Z6164 u52 52),Z2411,Z2411⟩,⟨Z3533,(R (R Z6999 u28 28) u52 52),Z3533,Z3533⟩⟩,⟨⟨Z683,(R Z5032 u117 117),Z683,Z683⟩,⟨Z1606,(R Z5692 u127 127),Z1606,Z1606⟩,⟨(R Z2660 u119 119),Z6392,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3754,(R Z7270 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4162 u84 84),(R (R Z7595 u28 28) u52 52),(R u65 Z63 65)⟩,⟨Z859,(R Z5195 u90 90),Z859,Z859⟩,⟨Z1848,(R (R Z5816 u107 107) u127 127),Z1848,Z1848⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6690 u44 44),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4467 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,(R (R Z5372 u90 90) u127 127),Z1112,Z1112⟩,⟨(R (R Z2131 u106 106) u107 107),Z6008,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3380,(R Z6867 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z581 76),(R Z4695 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1393 91),Z5602,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u40 Z2463 40),Z6212,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3610,(R Z7085 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z705,(R Z5060 u84 84),Z705,Z705⟩,⟨Z1655,(R Z5720 u107 107),Z1655,Z1655⟩,⟨(R Z2744 u54 54),Z6440,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3808,(R Z7339 u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4239 u117 117),(R (R Z7690 u24 24) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),Z5261,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,Z5841,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4531,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1143 7),(R Z5395 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2287 76),Z6052,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3441,(R Z6897 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4911 u84 84) u106 106),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1487,(R Z5631 u127 127),Z1487,Z1487⟩,⟨(R u57 Z2521 57),(R Z6280 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,(R Z7130 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2938 57),(R Z6500 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,(R Z7409 u52 52),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4055,(R Z7483 u44 44),(R u1 Z18 1)⟩,⟨Z794,(R (R Z5149 u84 84) u106 106),Z794,Z794⟩,⟨(R Z1759 u106 106),(R (R Z5775 u106 106) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2958 121),(R Z6544 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R (R Z4310 u90 90) u127 127),(R Z7742 u28 28),Z247⟩,⟨Z1027,(R Z5302 u127 127),Z1027,Z1027⟩,⟨Z1957,Z5906,Z1957,Z1957⟩,⟨(R Z3234 u64 64),Z6785,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4602 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5538 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z6120,Z2346,Z2346⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z650,Z5000,Z650,Z650⟩,⟨(R Z1574 u27 27),(R (R Z5671 u106 106) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2611,Z6356,Z2611,Z2611⟩,⟨Z3716,Z7224,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4106 u117 117),(R Z7561 u44 44),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R Z5172 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u107 107),(R (R Z5798 u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3020 57),Z6604,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R Z4419 u127 127),(R (R Z7828 u44 44) u52 52),Z297⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5355 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5982,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3337,(R Z6840 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z519 u27 27),Z4654,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1375 91),Z5575,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2425 u39 39),Z6180,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3566,(R Z7018 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z687,Z5037,Z687,Z687⟩,⟨Z1634,(R Z5701 u127 127),Z1634,Z1634⟩,⟨Z2694,(R Z6409 u28 28),Z2694,Z2694⟩,⟨Z3759,(R Z7281 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4174 u84 84) u117 117),(R Z7616 u52 52),(R u65 Z67 65)⟩,⟨Z875,(R Z5201 u90 90),Z875,Z875⟩,⟨Z1858,Z5821,Z1858,Z1858⟩,⟨Z3116,Z6715,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z328 71),Z4483,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1116,Z1116⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6022 u52 52),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z585 76),(R Z4713 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R Z5612 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2487,Z6236,Z2487,Z2487⟩,⟨Z3615,Z7100,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5069 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨(R (R Z2821 u117 117) u120 120),Z6460,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3830,(R (R Z7349 u24 24) u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z160,(R Z4259 u90 90),(R (R (R Z7695 u24 24) u28 28) u52 52),Z160⟩,⟨Z924,(R (R Z5276 u106 106) u127 127),Z924,Z924⟩,⟨(R Z1897 u39 39),(R Z5848 u117 117),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 Z3198 126),Z6742,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4554 u106 106) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5399 u90 90) u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2308,(R Z6060 u24 24),Z2308,Z2308⟩,⟨Z3447,Z6910,Z3447,Z3447⟩⟩,⟨⟨Z606,(R (R Z4920 u84 84) u127 127),Z606,Z606⟩,⟨Z1497,(R Z5637 u127 127),Z1497,Z1497⟩,⟨(R u121 Z2535 121),Z6300,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7152,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R Z5121 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R (R Z5756 u106 106) u107 107),Z1706,Z1706⟩,⟨(R u57 Z2942 57),(R Z6506 u24 24),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3875,(R Z7423 u24 24),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R Z7515 u24 24),(R u65 Z22 65)⟩,⟨Z798,(R (R (R Z5153 u84 84) u106 106) u117 117),Z798,Z798⟩,⟨(R Z1763 u106 106),(R (R Z5782 u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2962 121),(R (R Z6556 u28 28) u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,(R Z4383 u106 106),(R Z7748 u28 28),Z270⟩,⟨Z1047,(R Z5312 u127 127),Z1047,Z1047⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6796 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R Z4615 u107 107),Z450,Z450⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5547 u106 106) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2384 126),(R Z6132 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R Z6983 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨(R u91 Z1580 91),(R (R Z5676 u107 107) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u55 Z2630 55),(R Z6362 u28 28),(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3733,(R Z7241 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4115,(R (R Z7584 u24 24) u44 44),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z5177 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5803 u107 107) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3032 57),(R Z6624 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4434 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5359 u90 90) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z5988 u24 24),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z573 76),Z4667,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1381 91),(R Z5582 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z6192 u24 24),Z2431,Z2431⟩,⟨Z3589,(R (R Z7032 u44 44) u52 52),Z3589,Z3589⟩⟩,⟨⟨Z695,Z5045,Z695,Z695⟩,⟨Z1641,(R Z5710 u106 106),Z1641,Z1641⟩,⟨(R (R Z2714 u84 84) u120 120),Z6416,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,Z7295,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4186 u84 84) u127 127),(R Z7636 u24 24),(R u65 Z71 65)⟩,⟨Z882,Z5223,Z882,Z882⟩,⟨(R Z1866 u104 104),(R Z5827 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3121,(R Z6721 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z332 71),Z4494,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,(R (R Z5383 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2206,Z6036,Z2206,Z2206⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4718 u117 117) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1461,(R Z5618 u107 107),Z1461,Z1461⟩,⟨Z2503,Z6248,Z2503,Z2503⟩,⟨Z3619,Z7115,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5076 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z5730,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 (R u55 Z2830 55) 56),(R Z6480 u44 44),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,⟨Z3854,(R Z7359 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4274 u90 90) u106 106),(R Z7705 u24 24),(R u76 Z182 76)⟩,⟨(R Z942 u27 27),(R Z5283 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1919,(R Z5858 u117 117),Z1919,Z1919⟩,⟨(R u126 Z3202 126),(R Z6753 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4566 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2318 u46 46),Z6074,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3456,Z6923,Z3456,Z3456⟩⟩,⟨⟨Z620,(R Z4944 u90 90),Z620,Z620⟩,⟨(R u126 Z1535 126),(R Z5652 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),(R Z6311 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7167 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z774,(R (R Z5126 u84 84) u127 127),Z774,Z774⟩,⟨Z1724,(R Z5761 u106 106),Z1724,Z1724⟩,⟨(R u57 Z2946 57),(R Z6512 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,(R Z7437 u24 24),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34303 ok34303)
