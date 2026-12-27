import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 127555698212902) (lf 57349)) (node (lf 11208532131) (lf 112157300195352) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 8265042165009354391606) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3506547) (lf 1044949476047454278) (lf 112710479093893)) (node (lf 24741897609229) (lf 102265050841116) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 7527172407557188288576) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 7969660049559096819724) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10182728842672787832836) (lf 94565113888779) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864788446912544912) (lf 1026920777309929512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 136353133035596) (lf 1728659) (lf 1728659)) (node (lf 1007725) (lf 1044957168736649228) (lf 1007725) (lf 1007725))) (node (node (lf 88521223348365) (lf 774704900767711256) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107373) (lf 7527109346167288709164) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1130491477332590612) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 1044949473094664218) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3408215) (lf 909828291610361904) (lf 1597579)) (node (lf 6778363941) (lf 1035951066443415576) (lf 6778363941) (lf 6778363941)) (node (lf 113263121064130) (lf 8486484158687564480566) (lf 113263121064130) (lf 113263121064130)) (node (lf 127008828350631) (lf 1130514568956166192) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 1071984269562069086) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 918820091662532636) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 12215107735) (lf 981886979388424203) (lf 12215107735) (lf 12215107735)) (node (lf 20669939732) (lf 1026926274868150312) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 136347495776342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1044957169273520148) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 123151745089560) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 7527172396562072010796) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 1130512368188047382) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 1071957877122252832) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 1071961177267748926) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 981870486713860124) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 136351656640566) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093896) (lf 1130517868430622782) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288604689) (lf 125351036649479) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 119857237147676) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 109958277021768) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1044925282898968588) (lf 1728691) (lf 1728691))) (node (node (lf 87421711769747) (lf 981896874993221643) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505339063) (lf 125351037157416) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 125359358771296) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 7969786155846221561878) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793625) (lf 100061329932312) (lf 53328528793625) (lf 53328528793625)) (node (lf 175926223028256) (lf 8265123224305089069100) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441441) (lf 1130525562596212762) (lf 141302345441441) (lf 141302345441441)) (node (lf 3506485) (lf 7969786163542802956324) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1269899) (lf 3441003) (lf 999913478834339920) (lf 1269899)) (node (lf 58827831894059) (lf 94568469331996) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 981886979388653626) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 1130534362313244752) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812127763) (lf 105557411561483) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 864785690750451752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 112157300277324) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924184) (lf 127555697999884) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 15301640232) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1130485979237498892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 1044949472826228758) (lf 3277079) (lf 3277079))) (node (node (lf 123705863938193) (lf 105558888153112) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545776) (lf 7527109351664846848054) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 138001058660388) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 1044949473765752868) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 1044957170481479718) (lf 286731)) (node (lf 11476983971) (lf 125351037157400) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 8265060179407863906358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427854647335) (lf 1130507971483648042) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 8191291228506517274698) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 8043645193033766928412) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 8265060184905422045248) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902830) (lf 5682272791614206427148) (lf 16040902830) (lf 16040902830))) (node (node (lf 1237015) (lf 837769595577647158) (lf 1237015) (lf 1237015)) (node (lf 450611) (lf 12214255656) (lf 450611) (lf 450611)) (node (lf 1769682) (lf 1117012562409111638) (lf 1769682) (lf 1769682)) (node (lf 2105595) (lf 1044917586854330388) (lf 2105595) (lf 2105595))) (node (node (lf 846764701413228692) (lf 900805692213133336) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12684992669) (lf 9150422824656682041388) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393488019486) (lf 1130507970007253012) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277089) (lf 828753601639006240) (lf 3277089) (lf 3277089)))) (node (node (node (lf 873787397950750852) (lf 3342681) (lf 127555698294832) (lf 873787397950750852)) (node (lf 125905692565637) (lf 125351439925272) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457663250626) (lf 8486511180285328752694) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266394278) (lf 138001461477438) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 85763786211335) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 918820093004709916) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 125357211287616) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7969687071156861091852) (lf 811059) (lf 811059))) (node (node (lf 48930482233367) (lf 102263910383674) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307680295) (lf 12885426216) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348809) (lf 1008926170412744794) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 828750302432985110) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 327704) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 900814490588217388) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 1130525562327777302) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 8191264183819008819232) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3539297) (lf 122058139484228) (lf 581639)) (node (lf 100067236438178) (lf 1116978477548240924) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638077641) (lf 864793390150582330) (lf 15638077641) (lf 15638077641)) (node (lf 59930564976683) (lf 138004682096708) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10805715085) (lf 774704900767711243) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 119860189937736) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 828755799320117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 1008926169741606952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 15033253984) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 100062672109592) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 8412724198492798189612) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909216) (lf 1130496975696117792) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359035) (lf 936849888569327652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3211631) (lf 1071975470918910040) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 8264961085922410414108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 1116994970223034426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 892973) (lf 5682263784414951669772) (lf 892973) (lf 892973))) (node (node (lf 14161191059) (lf 125351036780555) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 119860458373196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904835801273) (lf 7674737324360576057356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129505521677) (lf 15033524320) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751532957909018) (lf 868392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126021967331868826) (lf 1130493675819008012) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3424537) (lf 828750302701420570) (lf 3424537) (lf 3424537))) (node (node (lf 1008894837821505680) (lf 12885426200) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602263833815416992) (lf 8412553067204515938358) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 1130517866685792292) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 8781623046772594769956) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3391821) (lf 972878685991010346) (lf 548899)) (node (lf 15235113123) (lf 704536) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 112162400469046) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643239) (lf 1130517867088445482) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 139275) (lf 3506553) (lf 1071984268219891786) (lf 139275)) (node (lf 11068532857727317475340) (lf 105563585773596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129756332400842) (lf 112163071557696) (lf 129756332400842) (lf 129756332400842)) (node (lf 131407076245678) (lf 7969669056758351577100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84022336846697872777953286) (lf 981884783653765174) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 1035930175722176552) (lf 12550856883) (lf 12550856883)) (node (lf 1769620) (lf 123152416637014) (lf 1769620) (lf 1769620)) (node (lf 2105533) (lf 1044923084412551188) (lf 2105533) (lf 2105533))) (node (node (lf 1302559) (lf 1035913683047514136) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 864785692227010604) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373646) (lf 1130488178931875862) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 828759099197227040) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 1044949474571059248) (lf 4630618117)) (node (lf 125355399856260) (lf 868376) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 1026920777712959542) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 118759604838488) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 94560952975371) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 1026906483659030556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 8043699260418551283784) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 6272613637970259607564) (lf 2023651) (lf 2023651))) (node (node (lf 1261056276323049492) (lf 918839882200645643) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 65425170161687) (lf 1008918473160097832) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106505241) (lf 125358956118106) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 8781388851895389683734) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 94563771711512) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 8412634126500250615852) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12986944727638820388896) (lf 1130494776270176282) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 1044957170078826528) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1638532) (lf 3457381) (lf 972886383511928902) (lf 1638532)) (node (lf 1035927981531652258) (lf 7084324429206577840156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081294923) (lf 8265042167208377647162) (lf 50033081294923) (lf 50033081294923)) (node (lf 58830516477995) (lf 138004280164422) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1450129) (lf 85767678558219) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 125354795368476) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 123158724870216) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 8191120057635816423436) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 119852807929867) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 14630469672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1117018059967381604) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 972859988790247446) (lf 3293455) (lf 3293455))) (node (node (lf 87045020344130017658339344) (lf 981886979388424216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744817) (lf 1026915280154820652) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 1130512368859136032) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 1071957877390688292) (lf 3506491) (lf 3506491)))) (node (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 999907975236206660) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 100066027552796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 981886980462428218) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6272559594774731063308) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 327691) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 1116987273641295912) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 8781541968785162420236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164982626875817996) (lf 15436177510) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105015911211163) (lf 7527091331768779194412) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321755) (lf 1130507969470382092) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453062800) (lf 109958276907032) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5570617411) (lf 102266795671606) (lf 5570617411) (lf 5570617411)) (node (lf 1603340847750594596) (lf 1130496976098770982) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 8191291210914331230250) (lf 1335429)) (node (lf 6778298403) (lf 119853881704472) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768159698950) (lf 100062672371766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 101166881923120) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253963) (lf 3375485) (lf 8781650092559614853200) (lf 253963)) (node (lf 130304007577771) (lf 8265042150715703230492) (lf 130304007577771) (lf 130304007577771)) (node (lf 129756332400780) (lf 8412697187890150195264) (lf 129756332400780) (lf 129756332400780)) (node (lf 202317522141232) (lf 6051225687487578062860) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 84023517546408279781031942) (lf 900822184887795723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 900825483422728232) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 1117018059967332438) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 936849887495585812) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375612447) (lf 102258474024984) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148511) (lf 8486367059599694495788) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160269275294) (lf 1130496975025029142) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 936849888300892192) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155205) (lf 3211615) (lf 936853188446388286) (lf 1155205)) (node (lf 56628540153895) (lf 837755296490520604) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013063) (lf 9150620988537844842550) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835899593) (lf 138004682702958) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 112155286503435) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8412697168098940895260) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 918844282260521032) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 828752500785184780) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 981894675969933323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091763) (lf 1117004865827602472) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769369) (lf 14630600794) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 7969759134248457289750) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 1116987273641295896) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 1008900880974135340) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025113761) (lf 1130507970409906202) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 828755800930730020) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3424615) (lf 999910180299456586) (lf 221195)) (node (lf 162730942472228) (lf 8264916049926136627228) (lf 162730942472228) (lf 162730942472228)) (node (lf 99739700883462732043010058) (lf 8265060181606887161914) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 1130525565817438282) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14027202705) (lf 10469212171) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 10469851164) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 13422641224) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 7969786150348663422988) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1138774) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136352328261814) (lf 15033172008) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 136354877866086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 7674755344256643710998) (lf 3227925) (lf 3227925))) (node (node (lf 106113677910173) (lf 102261695397912) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 1116987273641803820) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 1130534359092019232) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 1044943976207532068) (lf 3277119) (lf 3277119)))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 7674755370644922777670) (lf 95118293082253)) (node (lf 837765199679471754) (lf 8043618171436002656284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688581) (lf 1035930175990972474) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 666609715228344332) (lf 1957999) (lf 1957999))) (node (node (lf 1677893651) (lf 864785690750451723) (lf 1677893651) (lf 1677893651)) (node (lf 106114751766673) (lf 900819985864507432) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 125358016593996) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 1044946173620207628) (lf 1007707) (lf 1007707))) (node (node (lf 88521223397517) (lf 16643981319) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150619963546) (lf 819749697295401004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321693) (lf 1130525561656688652) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 936849887898239002) (lf 3375389) (lf 3375389))) (node (node (lf 3422855203) (lf 981896874993221656) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 105565330604086) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 1130507971215212582) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227975) (lf 909828290939273254) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 1071957877524906022) (lf 155653)) (node (lf 11476967587) (lf 13690830872) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 109963377180726) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 138004279902246) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552835717) (lf 3539315) (lf 8781623065464292442182) (lf 112711552835717)) (node (lf 26941055082509) (lf 7379562406379015110684) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 900825485704495168) (lf 51132727140365) (lf 51132727140365)) (node (lf 61030076833839) (lf 8191020978444014092300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537312403) (lf 1116987274916986924) (lf 10537312403) (lf 10537312403)) (node (lf 105564995960976) (lf 1035927976698888232) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 1008926169741606998) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 8781650055176219508748) (lf 1007709) (lf 1007709))) (node (node (lf 103914654638221) (lf 819740897712504856) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 8043618180232095678508) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001951) (lf 1130493676355878932) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 8781650062872800903194) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3424599) (lf 936849889374634032) (lf 1335443)) (node (lf 6778298373) (lf 123152416636952) (lf 6778298373) (lf 6778298373)) (node (lf 1035941177416278210) (lf 981884781439172662) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805726941383) (lf 1130517867491098672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3506557) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 8043699236229295472668) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 1008911876761583680) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 693631312992616460) (lf 1007715) (lf 1007715))) (node (node (lf 100066162565266) (lf 981886982677020730) (lf 100066162565266) (lf 100066162565266)) (node (lf 169328146415636) (lf 1035933474257109032) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 868438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 6125012669280108625942) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 125351036780568) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 900814489246040108) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 127554086797344) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 108863999754308) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1008892084880736284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 7527136375461634375738) (lf 15638012103) (lf 15638012103)) (node (lf 136355080077512) (lf 1130525565012131902) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5436088337) (lf 125351036649483) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1117002666804428872) (lf 16040845519) (lf 16040845519)) (node (lf 1126035161941164210) (lf 8781388846397831544844) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 102815008792731) (lf 981896878281670732) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107859607) (lf 7114244136) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 9150621011627589025888) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 8191147084731138834454) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732825) (lf 981884780365135896) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047604256) (lf 981879283881033772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345375905) (lf 1130534358689366042) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 1044931881579446308) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1400971) (lf 3457387) (lf 127557308973136) (lf 1400971)) (node (lf 58827831861283) (lf 7084369465202851627036) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 1008908577555529786) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 109955994943499) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 918828887084204072) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 13690912844) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185305) (lf 7453340366678639755276) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 14630871130) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 126450951569448) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130488178260787212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1044957169407737878) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454621) (lf 1026926274868150296) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 837769592020877366) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 1130507971080994852) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 8781587017975575740452) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3260747) (lf 828759099868315690) (lf 548875)) (node (lf 12013854883) (lf 126450683002904) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8486421108292781178934) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 138000118349866) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 1044949476315889738) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 8412580074508629049372) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 8412634137495366893632) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 6272568601973985820684) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47830433718291) (lf 918834384642424843) (lf 47830433718291) (lf 47830433718291)) (node (lf 483379) (lf 864793387331960872) (lf 483379) (lf 483379)) (node (lf 14497235092) (lf 14630469718) (lf 14497235092) (lf 14497235092)) (node (lf 2056429) (lf 828747003763834900) (lf 2056429) (lf 2056429))) (node (node (lf 846764701413228684) (lf 918820090991050776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864795044787617948) (lf 102266124582956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913148743045081579550) (lf 1130514567077117972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195173) (lf 1044926383752790048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1071957878195994672) (lf 1089541)) (node (lf 94569074278532) (lf 15301640216) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 1008906379203444790) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 138002266783818) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 85763786211339) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 112160655638556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 126456722931776) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 8191048000041778364428) (lf 679987) (lf 679987))) (node (node (lf 48930482233365) (lf 1116994971498381370) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307680279) (lf 13422362664) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 9150593986731289870426) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 6493992586751244533782) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 864785690750451736) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 109962706092076) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517712) (lf 138004279771158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1044946174962384928) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1179780) (lf 3375461) (lf 15570763844) (lf 1179780)) (node (lf 126455515504802) (lf 10469310492) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638143177) (lf 105565599039546) (lf 15638143177) (lf 15638143177)) (node (lf 61030076801099) (lf 1130514570432561222) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879456909) (lf 819740897712504843) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 123155772080156) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 8486511190180933402696) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 7305676342096147333132) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073885339) (lf 13690830855) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 1026940568519524392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189259) (lf 136354475212896) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 127555698081814) (lf 3211535) (lf 3211535))) (node (node (lf 35736342700049) (lf 12214255640) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389089) (lf 1008900881645305900) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 1130500274231050272) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391803) (lf 972878685588357156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42333143932933) (lf 3285391) (lf 127558248497246) (lf 42333143932933)) (node (lf 102816082665643) (lf 8412535038512355262492) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300426) (lf 12482953274) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 7113867275) (lf 10403111059) (lf 10403111059)) (node (lf 3288703017) (lf 1026915279751708712) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322190992) (lf 8412724216084984234060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186392) (lf 7969885229540465754124) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129237020685) (lf 125351439925259) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104749883086422042) (lf 16643981352) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126021967331803290) (lf 1130494775330652172) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490073) (lf 1044923084815204378) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453079196) (lf 918844280247222296) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 8486340043499488362550) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1130525563267301412) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8781650068370359042084) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 127555698245674) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1008926169741606936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 981884780365398070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726957799) (lf 1130522265135022122) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 3539321) (lf 8191327260602071187536) (lf 253969)) (node (lf 11068532859376786243596) (lf 7527172387765978988572) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114362968260748) (lf 1026926274868330560) (lf 114362968260748) (lf 114362968260748)) (node (lf 7449747505) (lf 8191029985643268849676) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517438318590189256710) (lf 100062672109579) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 102261695397928) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 1117015860944044118) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 7969732111551181389844) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 85769020735512) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 8043645201829859950636) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 1130491477466808342) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 1044931881311010848) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 8191327243009885143088) (lf 2483200005)) (node (lf 1026915284114751620) (lf 16643981336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 9150611981338590085174) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 138003206307928) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 102258473893899) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 1116978477548617756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 8265060189303468556360) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 828750301761896460) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 12885426183) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 1026932871938015272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 1035947768177016922) (lf 66526426882073) (lf 66526426882073)) (node (lf 3449251) (lf 828753600967917590) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1008900880973791256) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 918828889097732140) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025179345) (lf 1130496975293464602) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 1071984265401319456) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1638544) (lf 3539301) (lf 127556637884486) (lf 1638544)) (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 8486403096093294919738) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 1130534361642156102) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1712273) (lf 981870486713761803) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 1035913683316555804) (lf 16040468655) (lf 16040468655)) (node (lf 6510223377) (lf 125357748158536) (lf 6510223377) (lf 6510223377)) (node (lf 16712130743) (lf 1044928581433901068) (lf 16712130743) (lf 16712130743))) (node (node (lf 6862900449933387776138) (lf 123151745466379) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 1026943867054456872) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 15301689444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 999881586957123606) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 1008908577555300376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744801) (lf 9150611975841031946284) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181475939) (lf 1130514567882424352) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 127554355232804) (lf 3522875) (lf 3522875)))) (node (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 127557308121156) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 7379535384781250838556) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 119859250413626) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 6493920523659648335884) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 819749693805658123) (lf 14161240211) (lf 14161240211)) (node (lf 4362477585) (lf 11543085096) (lf 4362477585) (lf 4362477585)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 1153058409375531192) (lf 7674755338759085572108) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164980977407000588) (lf 868359) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102816351084699) (lf 8043600165833586163756) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 1130512367516958732) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 1044926383350136858) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1117002666804314136) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7527136373262611120182) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750348836) (lf 1130500274633703462) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342661) (lf 855785095410728998) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 855785096081817648) (lf 1597573)) (node (lf 3020234789) (lf 1117012562409111576) (lf 3020234789) (lf 3020234789)) (node (lf 127007083520195) (lf 1116992771199778870) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 138001058758704) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 3391869) (lf 1071984268622544976) (lf 385035)) (node (lf 95119232770189) (lf 8486403079600620503068) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 981890278997311552) (lf 1695823) (lf 1695823)) (node (lf 202317387923504) (lf 6125012663782550487052) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 100066162565266) (lf 918836587893719098) (lf 100066162565266) (lf 100066162565266)) (node (lf 837769598262853778) (lf 918839882200645672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907527) (lf 15301640278) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248821441) (lf 127555698065428) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 105557411561496) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 864785693569187884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177917086) (lf 1130500273559961622) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424553) (lf 972878685319921696) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1220741) (lf 3277151) (lf 972881985465417790) (lf 1220741)) (node (lf 56628540137507) (lf 864776894657396764) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107132035271) (lf 126456051843126) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 138001460527166) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 5771558923) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8486484144393913319452) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 9150503904843137646664) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 7453223273088327909388) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 109960491778120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957927) (lf 13690830888) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 136354072559706) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 8781415873493153955862) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 11543085080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 94565114232876) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 1130512368456482842) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 7969759141945038684196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352267) (lf 3457383) (lf 127556906319946) (lf 352267)) (node (lf 1400875) (lf 8412490002516081475612) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 918836585679126586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1130534361910591562) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 94560953106443) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 136349911810076) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 136352864600136) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 1044931879968833548) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043618172539877081226) (lf 1008926172627337306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16644513974) (lf 1035953265466703912) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357895706) (lf 16643981418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 1044946174291296278) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954589) (lf 1116994970222805016) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695665) (lf 11543593004) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 1130494776941264932) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 8781541981979301953572) (lf 3309887) (lf 3309887)))) (node (node (node (lf 112710479126669) (lf 3359091) (lf 8191264204709729747014) (lf 112710479126669)) (node (lf 1417261) (lf 8264979100320919928860) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 126456320278586) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 7305577262904345001996) (lf 7449960551) (lf 7449960551))) (node (node (lf 1946329107) (lf 918828887084204043) (lf 1946329107) (lf 1946329107)) (node (lf 864788446912544912) (lf 918834384642424872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586579) (lf 126457528238156) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 8781559983183671934988) (lf 1007675) (lf 1007675))) (node (node (lf 103914654638235) (lf 16643981323) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224218816401005428890) (lf 9150404810258172526636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 1130534357749841932) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 972878684917268506) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 1008918473160097816) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 7527172402059630149686) (lf 15235375299) (lf 15235375299)) (node (lf 127558718603428) (lf 1130512369261789222) (lf 127558718603428) (lf 127558718603428)) (node (lf 3260743) (lf 936849888703545382) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 1044946175365038118) (lf 548869)) (node (lf 12013838499) (lf 119852807929880) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 918834385313693750) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65428391780423) (lf 1130534359494672422) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552966797) (lf 3252619) (lf 1044957172628963398) (lf 112711552966797)) (node (lf 59926672416805) (lf 7527136358968959959068) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132458639373) (lf 109964048269376) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503516619794991923246) (lf 1044916486805815308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10537312389) (lf 11543085067) (lf 10537312389) (lf 10537312389)) (node (lf 105564995944592) (lf 100062672109608) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 1026940568519524438) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 1071984264059142156) (lf 893021) (lf 893021))) (node (node (lf 103914386137229) (lf 837755296490422296) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 8264979109117012951084) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 1130494775867523092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 828752502127362080) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3490135) (lf 972878686393663536) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1117015860944044056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457260597442) (lf 119858981978166) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143297191) (lf 1130525564072607792) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 8265060165114212745244) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 123158187999296) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 7305604284502109274124) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768341) (lf 1008908577555300359) (lf 18143619768341) (lf 18143619768341)) (node (lf 20669825044) (lf 105560230330408) (lf 20669825044) (lf 20669825044)) (node (lf 103367511405016791359471638) (lf 16643981398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 1044919786011836438) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 7113867288) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 8043681230626878980140) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 1130517865746268182) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 1044943975939096608) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3490145) (lf 114361557975108) (lf 188423)) (node (lf 127005875298467) (lf 1026906483658653724) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668971721) (lf 8043645209526441345082) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030211084363) (lf 138004280098878) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5436219409) (lf 196619) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8486511165991677591580) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 13422477384) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 1008918476045942860) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 136347495612456) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 126458870415456) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 1008906378532012056) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926222913568) (lf 9150566939844758159404) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 1130493677161185312) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 8781442902787499622436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1663115) (lf 3506539) (lf 999917876880851032) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 7527091322972686172188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 1026922976333447226) (lf 120410416439491) (lf 120410416439491)) (node (lf 893029) (lf 138004683096174) (lf 893029) (lf 893029))) (node (node (lf 10403094675) (lf 112155286634507) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 94563771711528) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322191048) (lf 8265123241897275113548) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 1071933684510654476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 123152416636939) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 15435874344) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 1130491476795719692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 8781650060673777647638) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454609) (lf 1035933474257109016) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 8043618185729653817398) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1130512369127571492) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 8191327236412815376420) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 7969786166841337839658) (lf 286739)) (node (lf 15235080355) (lf 7114244120) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 918834386655871030) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 1130512369530224682) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 8191327257303536304202) (lf 7527046286980976582794)) (node (lf 11068532859376786292772) (lf 8486367050803601473564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886871693) (lf 918839884214009920) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040706222) (lf 7453160222693544607756) (lf 16040706222) (lf 16040706222))) (node (node (lf 47830836387863) (lf 918834388870463542) (lf 47830836387863) (lf 47830836387863)) (node (lf 417811) (lf 102260353220648) (lf 417811) (lf 417811)) (node (lf 14497235092) (lf 1026943867054456918) (lf 14497235092) (lf 14497235092)) (node (lf 2056381) (lf 1044919785877618708) (lf 2056381) (lf 2056381))) (node (node (lf 846763051944411276) (lf 85767678558232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1130525562193559572) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 828755800662294560) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 8191246178216592326704) (lf 1409392645)) (node (lf 125355869642914) (lf 15435874328) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 114361558327376) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 2684551175) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 981870486714236956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 12885770304) (lf 7449731143) (lf 7449731143)) (node (lf 13651140118577370775602) (lf 1044919785340747788) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10330573015638421454868) (lf 12482723851) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638307581975) (lf 112155958018088) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 123159932829786) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 900814488306286616) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 8043699245025388494892) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517664) (lf 1130534358420930582) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 1044949473497317408) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13422952580) (lf 3391845) (lf 130854232637508) (lf 13422952580)) (node (lf 126456052375714) (lf 6715389547731715719196) (lf 126456052375714) (lf 126456052375714)) (node (lf 1044953874766045382) (lf 7527172404258653405242) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076801067) (lf 1130517868967493702) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14026940557) (lf 837755296490422283) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1026906484061798428) (lf 11879702699) (lf 11879702699)) (node (lf 5436448841) (lf 1008916274808094792) (lf 5436448841) (lf 5436448841)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008776339) (lf 13690830859) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 1035947767908483112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 1035953265735155812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 1071957876451164182) (lf 3244303) (lf 3244303))) (node (node (lf 53328528744465) (lf 918836583665713176) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197744825) (lf 9150593961442522431532) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214162190496) (lf 138001058627616) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440955) (lf 999900283352629284) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42334217805837) (lf 3342703) (lf 1071978769453793374) (lf 42334217805837)) (node (lf 102815948431523) (lf 8486322014807327686684) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 8265123232001670463546) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 136348770959400) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 1035922479140667432) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322158224) (lf 8486511192379956658252) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315186360) (lf 8191246158425383026700) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10477894764999764770828) (lf 15301640203) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911276715) (lf 7084369473998944649260) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020317460381850) (lf 1130496974353940492) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162395) (lf 828752501724708890) (lf 3162395) (lf 3162395))) (node (node (lf 8265006124671624773776) (lf 981894675969933336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 837769593363054646) (lf 5033730115) (lf 5033730115)) (node (lf 55531981545509) (lf 127554355683364) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 1071984265669754916) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 909820588183814186) (lf 1138821)) (node (lf 1351717) (lf 1026940568519524376) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1008906378532274230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 1130525563669954602) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385041) (lf 3187075) (lf 1044953874765119568) (lf 385041)) (node (lf 97318390292645) (lf 900805693153017884) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 12885606464) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 202317522370640) (lf 1044917586317459468) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 84023517546404981246148614) (lf 100064887128118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 1116994970222805032) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 15033172054) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754267504828) (lf 828753600833699860) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 2214846487) (lf 10469212184) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 8265006130714777223212) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373598) (lf 1130493676490096662) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326247) (lf 855785095008075808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 1044957171152568368) (lf 4630683653)) (node (lf 125355869642884) (lf 774704900767809564) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101460473106039095364) (lf 125356540198966) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108608659657) (lf 122058139721822) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 105557411430411) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 10469687324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 8412634141893413404744) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 7453205258689818394636) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 12885426187) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578646) (lf 1035940071326973992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 126458467762266) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 7969741119849947774998) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 1026915279751708696) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 9150503889449974857772) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490649) (lf 1130500273828397082) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138699) (lf 3359079) (lf 1071965575314260038) (lf 1138699)) (node (lf 1333091880732508196) (lf 7527046286976412385308) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979639883) (lf 109963645616186) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 1130517869235929162) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 11879587985) (lf 1026906483658555403) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 126454307012636) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1035937872572366920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 828759097855049740) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 704519) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12886417590) (lf 123152416636968) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 136354743648356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 127553415708694) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919820304) (lf 1026922976333217816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557171377) (lf 125355869110316) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806339) (lf 1130517866417356832) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 1071946878650187812) (lf 3211583) (lf 3211583)))) (node (node (node (lf 81000834017453136398098442) (lf 3457393) (lf 999917870841004100) (lf 81000834017453136398098442)) (node (lf 837765199746654346) (lf 7527109337371195686940) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132727140427) (lf 123157785346106) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906480301) (lf 828743704692031500) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 837764092583575559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 837769590141796392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151171) (lf 1026932872340865100) (lf 5839151171) (lf 5839151171)) (node (lf 2056315) (lf 7969903243938975268876) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875768844) (lf 868363) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9224227824150620029098) (lf 8264961094718503436332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 1130514566540247052) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 7453250302382673575962) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 13422362648) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8412580088802280210486) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 101166210834470) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 101166210383910) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 101166881472560) (lf 1204363)) (node (lf 55528357437477) (lf 14630469656) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 12214517814) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 1130507971886301232) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647179) (lf 3416479) (lf 1044957173836922968) (lf 647179)) (node (lf 130303739125925) (lf 900805694495195164) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 119859653066816) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 6272586616372495335436) (lf 1007735) (lf 1007735))) (node (node (lf 10604437650) (lf 102260353220615) (lf 10604437650) (lf 10604437650)) (node (lf 3422855189) (lf 105558888153128) (lf 3422855189) (lf 3422855189)) (node (lf 52232641372183) (lf 1117019159478976598) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303889002688) (lf 7969885233938512265236) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112411) (lf 109955994943512) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935505438) (lf 9150449846254446313516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 138001058545686) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 999900283084193824) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1351813) (lf 3318163) (lf 999903583229689918) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 918820090991149084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1116992771199942710) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093924) (lf 1130512370872401982) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 119852807421959) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 981870487788011548) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 112163608428616) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7674584201973245181964) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 13422911560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015777091751) (lf 119852807929896) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438467608) (lf 1026943867457142880) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178765) (lf 828759098526138390) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 900819985864507416) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1116987273641639980) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441489) (lf 1130514567479771162) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 1044928583044513828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614411) (lf 3359083) (lf 1071967774337515594) (lf 614411)) (node (lf 58826892337187) (lf 774704904928591900) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 9150503897146556252218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 893035) (lf 972891876976427088) (lf 893035) (lf 893035))) (node (node (lf 1543675923) (lf 102258474024967) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 819749693805658152) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 981896874993303628) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924214) (lf 8781442889593360089100) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286173) (lf 1026940568519524363) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 125351439925288) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 666609718919331852) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211543) (lf 7969930271034297679894) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454623) (lf 12482723864) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 136350985551916) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459523) (lf 1130496975964553252) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 7969930278730879074340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552868493) (lf 3391859) (lf 1044946177512521798) (lf 112711552868493)) (node (lf 26941055131685) (lf 837755299711893532) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 12483117114) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449960527) (lf 7453151215494289850380) (lf 7449960527) (lf 7449960527))) (node (node (lf 1946361877) (lf 981879282806915083) (lf 1946361877) (lf 1946361877)) (node (lf 105564995961004) (lf 981884780365135912) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 1117004865827848268) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 8191291194421656813580) (lf 2056411) (lf 2056411))) (node (node (lf 86322065875085) (lf 16644137080) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 100067101294636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7969885237237047148570) (lf 3440925) (lf 3440925))) (node (node (lf 3422871587) (lf 1026932871938015256) (lf 3422871587) (lf 3422871587)) (node (lf 1017928978064261315) (lf 900819986804178998) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 129757741858980) (lf 1130514568285077542) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293511) (lf 972878685722574886) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155659) (lf 3195211) (lf 1044949473899970598) (lf 155659)) (node (lf 15235063971) (lf 123151745466392) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 8043699250522946633782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1130500274902138922) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 1071984267951456326) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 864776896133988380) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 8043699256020504772672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040902862) (lf 8781316788803793485836) (lf 16040902862) (lf 16040902862))) (node (node (lf 85771907383428) (lf 837769590141796363) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466419) (lf 1116992771199516712) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 119853881704534) (lf 14564352149) (lf 14564352149)) (node (lf 208915397443676) (lf 7969669061156398088212) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 720662262378037388) (lf 864776894657298456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559197) (lf 837764095804915756) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393756454942) (lf 1130496974890811412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 1044925284241145888) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3178841) (lf 999900284157935664) (lf 1597603)) (node (lf 125905692565667) (lf 15033171992) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457663258823) (lf 8412724203990356328502) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076870068535266394310) (lf 1130534360165761072) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 8486421093999130017820) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 1026922976333217799) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 1116998268757737512) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8412724223781565628506) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 6125039690877872898070) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 136347495235608) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 8265042159511796252716) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332555735073) (lf 972859991139221526) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309867) (lf 7969903254934091546656) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3514795) (lf 118759604551748) (lf 319495)) (node (lf 127005875364007) (lf 85769020833820) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335817) (lf 8412580091001303466042) (lf 14564335817) (lf 14564335817)) (node (lf 61030211084331) (lf 1130534361105285182) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187981) (lf 85764591550475) (lf 1187981) (lf 1187981)) (node (lf 4228243495) (lf 1008892085552283676) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 8486484168583169130568) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 7453232280287582666764) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 112157300195339) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 704552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007624) (lf 1117015860944126048) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 972878684648833046) (lf 3326221) (lf 3326221))) (node (node (lf 53328528777233) (lf 1035927976698888216) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421873) (lf 119858310889516) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976446263456) (lf 1130494776672829472) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522871) (lf 909828290805055524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155085) (lf 3539307) (lf 127557845844056) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 819740899860201500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 102261695627322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893005) (lf 5534689831825006821388) (lf 893005) (lf 893005))) (node (node (lf 12013707411) (lf 119852807553035) (lf 12013707411) (lf 12013707411)) (node (lf 3288719401) (lf 981879282806915112) (lf 3288719401) (lf 3288719401)) (node (lf 8265082710607389065360) (lf 981896876067078220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956054201) (lf 7453376395475658784780) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129505521685) (lf 15033171979) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751532957909034) (lf 136347495776296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1126021967331868874) (lf 738667312957390860) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 6125039693076896153626) (lf 3408153) (lf 3408153))) (node (node (lf 864779649745649808) (lf 105560230330392) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933327044768) (lf 8264979114614571089974) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1130514568150859812) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 1044953871812329508) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 1044931881982099498) (lf 548883)) (node (lf 12013887651) (lf 136347495612440) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 9150503894947532996662) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 1130514568553513002) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 8781650089261079969866) (lf 7527046286980775231620)) (node (lf 11068532859376786292748) (lf 864776897476165660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323533) (lf 9150503900445091135552) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 7674521151578461880332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47832447000599) (lf 981884780365135883) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 1026922976333217832) (lf 3959873587) (lf 3959873587)) (node (lf 1720468) (lf 1035951066443415638) (lf 1720468) (lf 1720468)) (node (lf 2105581) (lf 828750302298767380) (lf 2105581) (lf 2105581))) (node (node (lf 846764701413179532) (lf 1026906483658555416) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356244535) (lf 7527136367765052981292) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 1130534358286712852) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7453250305681208459296) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 1044943977012838448) (lf 2483134469)) (node (lf 1026915284114751620) (lf 136347495776280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 123157516910646) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 138002669437008) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 2684551179) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 1008892084881113116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 136352327729216) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 8781343810401557757964) (lf 2056439) (lf 2056439))) (node (node (lf 1261056276323049494) (lf 918839882200645639) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 65425170161703) (lf 981896874993221672) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882121) (lf 1026940568922259546) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 7969732112650693017622) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 918828887084204056) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 8265060173910305767468) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738600452128) (lf 1130491477735243802) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 1044953871543894048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13422952580) (lf 3424613) (lf 936857586492899398) (lf 13422952580)) (node (lf 126456052433063) (lf 6862963500321660567580) (lf 126456052433063) (lf 126456052433063)) (node (lf 1663051) (lf 8043681238323460374586) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1319057) (lf 918820090991050763) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 9150593976835685220424) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 7969759128750899150860) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073901723) (lf 119852807929863) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651826838) (lf 119853881704488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 126459138850916) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 7969849206241004863510) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 102260353220632) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 123156845821996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 1130507970812559392) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 127555698196516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 130857454469230) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 9150404801462079504412) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982089117834) (lf 8486484160886587736122) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 6124985642184786214924) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 327687) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 94565113888808) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229187940496) (lf 1008918473831350348) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315055288) (lf 1044943974596919308) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164982626875818004) (lf 15435874315) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911276699) (lf 7379517379178834346028) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1130500272888872972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 7969732114849716273178) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079184) (lf 1008916274136809496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 9150422830154240180278) (lf 5033746499) (lf 5033746499)) (node (lf 1603340847750594628) (lf 1130534359360454692) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 7969903260431649685546) (lf 1204357)) (node (lf 3020202019) (lf 1035947767908483096) (lf 3020202019) (lf 3020202019)) (node (lf 98531217821735768226848774) (lf 1026920777310191670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 1130534359763107882) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 3219847) (lf 1044957173300052048) (lf 647185)) (node (lf 97318390292621) (lf 8043681221830785957916) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049612) (lf 8265123235300205346880) (lf 129756131049612) (lf 129756131049612)) (node (lf 202317522370608) (lf 8781325796003048243212) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 84023517546408279848181766) (lf 864793387331960843) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 12482723880) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 125351439925334) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 7453250299084138692628) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228128799) (lf 94560953106456) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 8412580083304722071596) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 1130494776001740822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375401) (lf 909828290536620064) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 1071984266475061296) (lf 4630814725)) (node (lf 1368103) (lf 819740897712603164) (lf 1368103) (lf 1368103)) (node (lf 1477229061658452038) (lf 1035927976967716918) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 136904835915977) (lf 138003608961118) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354318986) (lf 112155286503431) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1433647) (lf 8265123215508996046876) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 8486421118188385828936) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1044923083875680268) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 918844280247222283) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512780695877238806) (lf 112157300195368) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287234073) (lf 1117012562409242714) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 7674611229068567592982) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 94565113888792) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 112161729380396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025179297) (lf 138001058578458) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260721) (lf 7969741127546529169444) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106507) (lf 3408231) (lf 972888582535184458) (lf 106507)) (node (lf 162730472685604) (lf 8043555121041219354652) (lf 162730472685604) (lf 162730472685604)) (node (lf 58829979607107) (lf 8043699252721969889338) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261412394) (lf 1130522267282505802) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14027071633) (lf 85769020735499) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 1116978477548781596) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 126457259802696) (lf 114912858317001) (lf 114912858317001)) (node (lf 136356019617974) (lf 7453277316283856453644) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 8043618172539944263818) (lf 704523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136352328261814) (lf 1117015860944044072) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 15435907174) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 7969885235038023893014) (lf 3195157) (lf 3195157))) (node (node (lf 87046201075363972919787536) (lf 1035930175722176536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557105825) (lf 126455380754476) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806307) (lf 1130525562998865952) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 7674737337554715590692) (lf 3244351) (lf 3244351)))) (node (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 130857453862980) (lf 81000834017453136196747268)) (node (lf 837764100167843978) (lf 837755298369716252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 125356808634426) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307430383788) (lf 7010429357724455305228) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1220629) (lf 837764092583575563) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 864791188308672552) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 9150611993433217990732) (lf 5839151123) (lf 5839151123)) (node (lf 1007723) (lf 8191264172823892541452) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397525) (lf 1138794) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150620029082) (lf 8412535047308448284716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 1130517865075179532) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 7674611231267590848538) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 112155958018072) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 8486367065097252634678) (lf 15235342531) (lf 15235342531)) (node (lf 129757943210210) (lf 138001058676774) (lf 129757943210210) (lf 129757943210210)) (node (lf 3211591) (lf 891813892429758502) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 891813893100847152) (lf 1335435)) (node (lf 6778331173) (lf 1026943867054456856) (lf 6778331173) (lf 6778331173)) (node (lf 127007486173379) (lf 8265123229802647207990) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 1130512369932877872) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385031) (lf 3441021) (lf 1071984269159415896) (lf 385031)) (node (lf 130303739125901) (lf 109961632350236) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 6493947545257412608012) (lf 974947) (lf 974947))) (node (node (lf 12215050386) (lf 102260353220619) (lf 12215050386) (lf 12215050386)) (node (lf 20669939748) (lf 1008911876090232872) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 15435874390) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 1044946174157078548) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 5771690008) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 105564659515436) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690051153) (lf 1130507970141470742) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522857) (lf 127555698163744) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 127556101013566) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 85767678656540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 12214681654) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 1130514569895690302) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 119852807421963) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 9150566931048665137180) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1008916274136924232) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 7969732107153134878732) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 112155958018059) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091735) (lf 123151745466408) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 9150612004428334268512) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749209) (lf 918834384642424856) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028272) (lf 11543429164) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 1130517866014703642) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 828759099465662500) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3391851) (lf 972891881070067792) (lf 1155211)) (node (lf 58827831877675) (lf 9150359765465805717532) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 112162668904506) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742821) (lf 1130525566220091472) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 102258474024971) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 837764092583575592) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1008918473160179788) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161176) (lf 972878683977744396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888236565) (lf 119853881704459) (lf 18143888236565) (lf 18143888236565)) (node (lf 16644571321) (lf 1117018059967332392) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 1130484879725854732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 8191291199919214952470) (lf 3227927) (lf 3227927))) (node (node (lf 106113677893777) (lf 918839882200645656) (lf 106113677893777) (lf 106113677893777)) (node (lf 7121298999747529801888) (lf 7084387493895012302902) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 1130500274499485732) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 8191291207615796346916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293049477) (lf 3424627) (lf 8781560015069509140550) (lf 95118293049477)) (node (lf 26941055131661) (lf 9150422815860589019164) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 136351925076026) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960495) (lf 7674512144379207122956) (lf 7449960495) (lf 7449960495))) (node (node (lf 1677893637) (lf 1026915279751708683) (lf 1677893637) (lf 1677893637)) (node (lf 97318457409680) (lf 1008906378532012072) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 13691076684) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 8191327223218675843084) (lf 2056379) (lf 2056379))) (node (node (lf 103914386186381) (lf 85764591550488) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 7084387488397454164012) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 1130488178797658132) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 8781559990880253329434) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 1035940071326973976) (lf 6644097059) (lf 6644097059)) (node (lf 55530236715075) (lf 8043681236124437119030) (lf 55530236715075) (lf 55530236715075)) (node (lf 129757943210148) (lf 1130517866820010022) (lf 129757943210148) (lf 129757943210148)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79a8e7c3ef0a3a10628e6c6fd0b35472e37e84a9095a388488c8e1ea30b01848c251c9a232393a8e3c03d21dd471600b81df00951ed603782f50e7e225c3da51c38076012a8e0c065237f12c405b51bda37202828d9d1b3014146ee442875ea3731d7c8dbc8850e9946ce3a79109022146be02c805b1b6546a602f818122f9469644a875aa337193c2a98b4ea32f02948c4c01900951dce43587728e671bfc10482788e53112c28447218e4246cc8c8472582f24682390c7210156465a390cd7b0e6646bc8d28dd901760b4402b870d0e161c8470b82b32336465c0dc81b50362398c6d68dc303160584392812523511c96070804522f6462439480a105823814124832702221d74392876f0272098456c51978e6646bc16886ff232d46a66c78043223d466e39991af05a21bfc8cd9197a32e0ed28cdcd7b0e6646bc8d28dd90046466c6e181610e42385c386870b0566080470282c1008e009c05d918900ae1bf405981b9036a11bc7318dad1cb645ec0708553235146d644b876e8e4335ec39991af234a376405d918905a2015c13d86ff0dfa0a5413c8def0046009c017919b1b860584037873d0e421db48da83b5016606e40da846f1cc636b472d80e10aa604ea8dac733232e46be386870b0dfe0ac415a806305ae46ba8d9c7330e1a1c2c37f80a3014a029c1da82f9018e0ac48d8c2b5235f080c13c51ad8976166a8d5c8950fe946a609d80a10ede469e44b874aa34b06ac37f82d1079e0ed2399c7331c71468e3c181d28e5303840228728a30703040e880a123061e0a8d0c6ff0dfa46560308156a2ff45fc0b0805f1af51e461dc82d107d11cce37f87910e66389c1e483b5014a0bea399d1951c2e1ccc13e8def04fe467c6bd47298e921d2c3a687210e4a1ca43c1876f0ebe074c09d857f0225467e020919d818e012a8cdc1b122d14666071811a8f23029c8ca8e170e660b44713827d1bde09fc6bd804100951d863b0886b0f211d5e44b8756a32f0f2471c51958dfe08d60318234a327122c23550ff80ca43fa396c72d0f25464601c804a90bf227442f518f867e046a8c6c0cb05fd462e3c980a10e5a1d428c2c6ff0dfa461211ac2d704e908b61168019046946260c886ff0dfa064c0ca8dc31b5a461e030918581d6056a3d9c2f501421ecc8c1c8950e91460637e80c505ea1ecc39087490142127424f9178a2ff05740af81611b1e35ec8bec03f010d45ee37e84ab094e45e672991191cb545de10082488e673994399916d0dd238e28bac2db22e7080412547339cca1ccc5ee48758d2e1cd639a88748e671ccc3638bbe9c931c2c35b803d0bf91cce8b685270db6222c399887308962eac5ed865d0d2a13345db84c50dfa45cc88c8e53085a39228b9c70b092145c600d8027045545be063804e91332264383516d8d7214228b5c4c5092145a637f86fd22cf01840ad47c7897e166a1d9c4bf0b890ec61d980b107611ce639c87c68e770da43e4873b110e1b728a0d1410f910836105820d0d8545962a191638c6e1baa8b0c579038a16b28afc07b0931457636286daa2b704d40b7513da27a1f228acc8890f7722743dd515789fa14228aac88b0e66454e3f183bea28713f428545af8e0e16bc8a1889aa2a31b4c38c83530ddd453e1038028a29b149c28547df8e761f7a8a5c1cf078145263ef87c5914e1f128a3c57105e2435a8a2c0b50b31450e44e8840a283229c3dc510386421ef638391030f7921fe0878334905721fc356476b9056229c3bc47378e6e1daa89fc8a7105544f64538886a277078c2e6481f914e207a89cc6ff06ee0de418b8272a26f1df489ac88d0f7917a601180250bd144ce03d81e10315148e367852d021e148a898c6b721a544be16b8270a25b0bcc0e583c4a2570b5413951298ce21242893c5410e2e1baa892c40500261fb444a871e89df1b6c2d5888b111a210a272c4e5015213ba891c20504064452890c377222a018c10182d704e5447e068804aa23b112c028511b81ce041a88cc06509720fcc23751178e2e1bca1bdc6ff07020dea88ac6ff06f5444e05280a90b2544461c28714a21f02a405981e8a21b033c026510b8ff644264358760a20f02bc01451058e0e213c881c88d113d081e10282070d85440625c8420a1ff12ec23750fd81ae43ee223804ca1f3033c0d481e6a1ef130c05b50f5835a164a879c6d10de143c606781a903d120de067804a83e3225441b41eb83e202940f550ef8892013a876c5b921d712d427650e98dfe31f2873c0d1009d439606a90e387b20c0a870c2d30d1d170e2e187148b2b1c6c38a45918b2a02cc2c850d98966436286fc1ad0b7212d42cb50dd896610f421150db896610f421050d9887a13b286bc707077e226c44e87e0a1ab0e2438a50d3870e1c52868c5730df2114c33090cf8aae4336383882b2197229c44c50c985b209d2863c20904e1431637c866108a6195a861c6dd0be24306444884d913a213285fc6f90ae619bc14690bd8e0e1ebc43b88a0a17719d438a50b98df215cc229855ca16f136c27180b68dbf1b1c29986dea16b03cc0aa50b38d7a1acc316862705ba0922858c6c90dbd42be27f8501005142b633482ef0d3542ae37d830f071e0d9a854c5710df215fc2798556a14f429c5fe85351829429e295852f1801429617786690519428e26684d119e1) (ReplayFast.packedGroup 6 0xcbc19490caa317462c11f47f58fea22543f68404a52b36b437e86b70d5e1bfc1348c790f4218c444b91190e96368c25480a0a52706b40dc8dce90fb227443e86aca5031bf437f9281071e31ca948c6fd19394a3e1ec8df6a51b0d8c1cd528b81664a26058868ca45f02c405586ff03e607ec9175287871e2772942ce1724b237ba4a9c70900b6015c02e8dc91ada383c90a91930a3a172c70885a512a54a0e16182b91c3946de3128690a2f712bc8bd4241a36e0902940c6fd184949fe25380a09b3738741968d9aa4fb46ec3b8527ba45631228d3c0130142469c39147518ea209943d3c83d0f4d49e60719276a4eb49d46e152598406496293bc1b7023949d61b18e16a4e7038c93647f1910a1fc2938c203056149be1b1839ea4db06a408e47ff8fba1ffa935c3c9060549a602f86ff052e09d2933c2d30d1949963ed883d0ee9479e8f380a0a4c7010414d9261840608aa92fc74b0141497670383631c3921a60318868a4b7360c1e252598dfe018c14a8276a4af0cf41f2525586c60992929c57109e615fc2ac52518afe35026bfc0b11afd493e02d8264a49b4904050523f85d20f12903c70d0e161bfc15a82b3059a09e2434c6ff10d1364615682b3019636423e5c89d0f951d6e3ad88950eaa04026dad1bb0f0d35fe05283028e7748fc6da873b1afe00ec02580a701a6481c6df86931b85492e01d8836a47f1cec6bf92378076447a70dc0d50605207640e87dd0e8d1d163d3883d0e89364616783029b07222c3f14d7d8896014a434c20905aa09e239dc0f708a31ae428741578e1a48fc22881bd02ae35fc0c48ad90e6703f451843978b3a16420abcb690e7643a491f8451187e461403087090e1a48ac916838d037a0f9437e839712ea360c0ab80b1016606cc6d48d7d1b2e093c3999237049218046cc8d95004e07cc10d846f04ce368c3d084a70d1a225c4348dac9afb46146c18157014a02c403087090e1a48ac916838d037a0f9437e86ff0472355c6be8159031e386c01c8d909c371c24386922b245a0e340de83e505420bfa6bec0a5230a35f403080170282364456c81651ac20a840434157a30a360c03087090e1a48ac916838d037a0f9437e86ff02ae45a40c78023002e032c9248d970472355c70d8d919b2a087c6a98dab0c6a013a6c1c7090e1a48ac916838d037a0f941968d8322d2008c6c89249859e0922923c6dd1b0b1c1c444889d1135360e1968061037a1c3437e86ff0162360c0c78ad902b2008c1248d8502ca35aa6c1c1b301660294058832d230a0184384870d245648b41c681bd07ca1bf435b870b0dfe360c0ac8023002e092404382a11bb6087c2fe8d529b070cb46c18d919b0a04945184d838e121c34915922d071a06f41f2824f246e36445ed821b1b0628c26c8d237065a0c3c17180851b22354c10f831f04aa47163df879d90ee1e726c8ccff0d6e1c2c2fc86350c36336427484cd1a46397c28e8e4c88a348fc39d90e9245648b41c68b690e1a1bf438486ff187e0e5c69c897712ea36441f28daf230a364c1968dc7059e093c3999237049218046e48dc50046009c0f9821b02b2056c5ed8267031e02cc04287a108de1a3467f88971ba63764228886990d21a126c8c73b12ee48ac91686fd0dfe36440d39169238a055a6c8ca311a46491c08781a91b21491e51881211a46043c6c85245802e00e40c78158a487039491e9168a48321ac3a7523f8e7648ac916838d0e1a1c2401d804b01a2033c1f2523d814a470a91dc0e3023d48e61699220a46f0b3c8bb473ba1d21cec61f4e1b80c21bf437f815b02ae1c34011801701ca08ac150818e905b22744164db78c6617e23e4c43b09d11cee18786f50f92356c364873a8f930c3c5b486f50dfe0da43e488a70f7248dc7148db703620ee416d82d11bee386c129831ea46f1adc38586b9063e0c8410a821f01ee354c2fc86e90a1548d617883be9117223444552338ea20282918c30b064148be13c8e08a4570eec91590e8a45b1bfc624922b987e0e3c65647df8fbe1f228e9d1d30c021a1a914c30b063d489e71f84a91c8d488e03086ff244548960d883b8a44709dc13a8023016245a2392c1a70e4946160d79184a35303248d45221896e1a3290fc4c30d19487625b80b6a40f00ec903521b818e47928bec2df0d19360605280ab22f9358e6c0921b1abe057c6b1521b82ca05846bf4d819b0236bc0b18d649b07360c0928d94a40f012c054868ca31f06d48c74ddd8616481a6b4cddd1ad235b290cc6931ca9447601e911ca42f06e42cd52158dfa383c88c8e0ca42707ec3038242a42322143c74ddd850609fc6ee520f8d263752906c6931bfd482e02280a123720462904c0c50141481e18f914106d1481645387c8a407181c728520181ae16fc0f751ff863e47f68ac86dca3f7166c70a51f989ba07ba6b4c27d1ad147de01d910ca3eb37f43038e4a8e7f225c39f50cb8d5a1c1c865887aa3e739348f58e5ea3e3225c3d051b7a36e1e3a8f7c1e307d147b602391d2a3d712fc8e651e983260584050807123cf1d2444a873ca3cb017c01c8086a3c701348f0c70d007200ec0c651938962464a8efc4a9095a392a398c7ff01421cc43a951dd8e9a02828edc6931c21476644287f8a3af1e4c41e87fca3ab011c0248dfaa3a707ec11f519380be1bf48c951d18302)) (q (ReplayFast.packedGroup 6 0x376406180a10e96225c3b787a1258604f28bfd26923e5363e1b191d5257e126c0548e051bb207ec06180a10e96225c3b787a104ca09a413d845322fe04e400180df23d2363c6bd803f23394b5e96b840b09664c4471f8e5906c64ac2988c7090b964c4472192bf1cc54c4637e8553263e4b146e7864d0b4a193c69452d7a5ae38fc1b192d2a5af4c447218e6306c6193c96b53118aa64b14699864f0c9936fe224863f1c92013a08dd0e3023536be6df8daea5ef478441b52d1823a438e00b88369b7f035416986bb0d5e048487183489b5f48e46e092f71b7e36bc06192d124cd4bde933923909ce370426192d121e24acc8fd8dd701864c6a959ce550186374a8fdc3630aa64c4a878ce410186373a273cdc1235e1bf47078db31be20344023932d1c2e12a427392b30b16028498880d11b661c2470a832f106e014c8f0843d08821714878458b8dfa1d3c435883b23f6383c70b84a91b661bf42a9832f0b0e162c50e859d0a5a43c4709844123c54ace7078e17095237c40238dc10dfa4acc05092f72623437c99c8e10a5ef034470787091c2a154c197840b09664c7c05f8d6d0072013422085c525ed0cbe35b86af1c1a18c4992832ea567385c2548df1008e03443a6874f110a21ac3fc883b25664c441f79325082a10ac02692fd802e0472959c4a90aa6161c2ce92f689cf383c9968e17095237c402380d11b6637048d78dc92566139c05080bb232235b2960c03921cd139e37e859b0e9e21ac41d874b112e1dbc70b84a901a237c470a8553258204ec97e800f09cd4ace6e48e0f1c2e12a46f880471b821adc35792b30142030c708931d096a12cc9928e150c620cba959ce17095237c4023874d110a1fe49598e15262212d41f793251c2210542168e0aa5671d2c44b876f25663822996c0d105a64cb405b801d02394cb670792391c2212746f880471b8246bc26184c1265a028499cc0bf1ada4cd601c919ca65b383c70683ef1b6638542a9849d235e1d2c44b880708b211cc7054dc19b820b0c1608df89b83370470452d189824754261849b235e02843a6874f110a21ac3c787d9265a4b4499a53379c56154c71b533581524cce1698302a663099400681fb027e37f42a98e00a5a302a4968832702364cbe00b804aa5a30eec26091d5265e4a349688db0a65f13048ea8df925a30b4c0fd92d104854cb63a588970ede38247078db31c2a4ace2a992b2a657126c25291b71c794c9e9938daca5373884703864f1c4d4a0e941929b1c0d4ca602d920aa64f193c6cc52a3a546368a992ce170c0e37c2951c32d1875146e28d8519219537061638df09b530cb495141a5834206946d491851b8134ce6fc864d0dfa1adc35786311c7a181c699532390f21fac3f483c4a52346d43fb5281a5024a428e4c6fd2391472e8e58e26a64311c427445518aa2385a98fd31d258a39042598e3ca63b38442598e0ca637130c25b8e5ea63311dc4a153179b6a075a98ac3ef25554c4e37e86ff18e54c4670a84bf1c194c3e0ce819f1c854c362d28d2c84830904050530b8af6432a984c64d1bf24bf637e86b70d5e102c97e530781b24c0a982c897100d4c0e03182cd016d11ae032846aa60303540f452ff9be21c846b552fd8c62181c69a52fb8fee1fe444b8885100e1d3422c80a108ee0b0497ccd710e42382297bc0a90d761abc09081ef07b20d22959c11d033a02d405780590dfe008c06d80e304f204fc09d8363256546e605091b902254bd637e8e4121be373a979c6fd08df019423752f18c9e2fb2977c2cf016d49a672a8e610c9e49a2976ce170e4235ea934c40b0d6e1abc37f92691bfd46de16e91b68c8f191c2cd52d9833a016496c4647897e130c72943f18f421dbc02c800f00220fc409c82690aea191c86752eb815202d417f52e985ba1a32973c4c324cd4b9625a84c31cc115462a88e10a5c702d42cd52e1896a166a96fc2bd058e37ca96ec6fd25b7130c2cd52d981c20cb490552d79c02398c35b86af0dfe393c934c6311c8f181c63c4721859a49a2326c7211c8d15463498e068653154c6fe86ff06c631f432686470a9a15440cf86f50e9e21ac3ec8329073d4b560548302a5a7396c35b86af0dfe18c48fa8c7aa563395438486ff0b964ac46e952d18c021a22967c27f16fd4b3606d811ca59712f434652c98dfe018c16c8279004e1bf425e846ea58f12dc16c868ca42b36847068e3d01c20d8c09f44e78e9e21ac41d874b112e201c70692151b92385422c84710b0e16742d285a31c22384c21c84e6a58b1bf437f836318e54b0e6ec8e4722fe0d8c13d813f001a0992960c6fd1b9238542c381c514391d4e3a980a0a57f0d8c95ec6ff254d4aee6d485531b4545e6731855322f14ae64428726a2f31bf48bc52b78dfa38f472191190aa638fa95ad2150aa63852959cdc902be361a958c5a518e94abe05280b105fd4ab66d48d8d1af203840b18138a557193c22e52a98dfa154c5605293a526390c0d58dd6a54f193c63e445785860d8c0078011027e115c13452a586c6312a198c27d17150cae198832b21954a8e28e920aa5430bac1778b28a3bf477c72984a51cb54a7e72181b71b3d4a763a480a096ff0ef41b18b7ea5374a0c15e8e08a5334a6416482cb1bf14a6670282c71c8d47268e48e58a52f154c64e432f8dfa383c2a98d348653) (q (ReplayFast.packedGroup 6 0x38f430386b70c621c3437f8d3318f2154c09a8e4315a606b491e8188821337e405992670c9a38f430386af0d6e18c438686fd021206a494f8dcf0aa634cc3278e0925f21c840b0818b15750ca635781370166499c35b86310d760ca46fe8e5b23ea191c05992671cb647d435786b70c621c3437e81a925a634d41b181351c1e2b54390818a86530ca409b80b324ce1abc35b863123aa016405280b101561c3435d86ff12120d4420581ad0f8e139c12d92590e4209d413c818b04f607cc48d8a6d1bf6365c6e392ff1bb60fbc0708161005e02ec00983f100dd29b61968dbf1b55246e48d8dbf1c05246e48d8dbf2405246e37e86ff17d6308409a8a6c89cf1abc35b863109ce36fc48d8e028f8f1abc35b86311b7e3992205c1370166499c05280b101561bfc63787c7065d0ca635781370166499c35b86310d760ca46fe8e5b23ea102c323c3512545102e72a8709035206dc6e985cb1cb216946a24329826e02cc93392990d5e1adc31886bb12120d4419481ad0816019c390864709ce246c95f92fe92370cb448d83631b31139e37f84e70ebf0d8c97846478dfa1c2c37f8e051b5a49d41968bed0ebe2f92205c6af0d6e18c48ef91d50e1a1c2c24a818b0816191c6ff8d6b1b8e11dc0b08aaa8c8f1c2c24a8d611ae6302a205c6ff1c0a36b47308d7b1b4a0cb423b836317c10ca635d86af12120d4409b80b324ce1adc31891d500b202c4055870b0dfe31bc0dd832f24b21c8413a8279092a0ca413d81f301c2102c3238c370aa635849479280921304dc0599267016202ac37f81b718de2424197c32f1c29369602c8e6125da4a146ec8477017e00bc8f44da18cf630fa6cec0d9096602da6b0c70b092a0cb46d28d611b4211dc3038cfa986f1c8412d8c0b1ae64bfc61b8dfe98171bf46058c209ae7181c7268d73186f11dc6084c0b986e114c605440b80b236b473092ed250a394c070840a9b1f036455ec4b5016d04de37f813700c60b34484c27901a246223e3d18904f1191e72f8e4f1bd635e4205c3ef005e11dc05f807300260fc695c874086531c2c24a86fd257636946b0847719d106968f38072826f1adc35786ff0652069439d819d261e38fc6fc8e090c9a47ac32786311c7a34cc303813718f106961f88db925ce06921f8d2e7261d0ca637e832907e21cec3e389090c8e38fc32680d10c9e38a46c78d9d0b36102c37e92b71a5210f4027803b007247846b18abc9b3b12fc96b4d8f81a20f64491d17f03cd191e35d86af06a21bfc1b186471bfa368c1968bf08c8f0d8c20586bb0d5e0d4437e86ff0c8e248c6c78c71264e193c1968e049b1f102c32386fd0b362432491c4bf258a24362a992bb065a3802323c3630dfa1bfc5f28bed0aa6193c3238e6292131f1c1f8873b0d5e1adc37f8631121238fc6fc8e3d0c9a0344303864f23e634ca484c6af07e21adc31887c70e761aec19483510dfe0d8c4848dfd1b46396c8fa832d17d524263e383f10e761aec357832906a237048d78c6f239a12d41b186fd0dfe2434491890917c9248e35786b70c621bfc48d8e050c9e48ac6fb83d91891246e37f832d1b4236b49938e46921b0d8c37e86ff123631c45f2864f121a381248dc3631212243448ad2bf1c0924368ea81fb065a36846c98da51b5a4c9c30380c32529242638586ff12191f1e1f8873b0d761abc19483510dfa38246f88d99065a139c20587c71211244601c804e92131bf495a8c2489cf1adc3578e0d0c624c9461d43f18e760ca41f884e7081613048f5923905a61aec35783510dfa1c2c06880b700be12544848e3f256e390498c8d7092131bf437f83631212248c494891b2576114c1968dfc89cf48e416986bb0d5e0d446e091af0dfa475493392e70936139c71f8df91c7a390c6cf8e4107de14742a98c131c522cf411c841925f6439487844e7a5ce499c91c86ff06c6139c48a92bb122237f47258e59065a14745f149158dfa1bfc9408be518c20f644e8810f1b39244638586ff2576154c700832d121b2fb43afc45309222f82273c49b23aa1c242e593132576139c0708dfd1c9639649598da889cf126c37f8553257638046eb931b01c20cb40618be701421d2c3a68897110a1dbc3af8139038a04421f8d23905a61aec35783510dfa1c2c7048e0f1be23664068832d07e2130405b805f122a244424a845312190fc66cc86fd25ce383470a851d0aa6304a194d2d109ce36bc39d83f11b1e47ac20580d11b821bf41948e3f1b9e4adc326864f1a5210f48f192c1157a05846b84d299c86373c37e87090b9639042d28d28865347ac205873b235e0d8c8bc92bf1bfa374c8e4804722f64b149588329087a028496080bb1ae945e68f5840b22f24b12953d2f721f1363e35786b70c62034437f8d8f1c7e37e471e864d2612181c32791f398f204d4569917fa3c2012a6c7c36325a61bf42cd8c6f86c61bfc95391fb1cc50fc696884e71b5e126c0548dc1235e1bf435b86af0dea1bfc96b857d23d612d48ea86311b1e38fc6fe8e4b2566396c1b18607014231bc3a5874d112e22141f887f9082a10ac0294d8f8d5e36bc35b91af09ce4b5c8f5863123aa12d42be849b0152370437f8d8f1bf238f4878864d07de181c050864f0e9a34cc63c8885026a1fe456984150856478a6c7d1d5093602a437e86ff06c645fc6c78c710c9e) (ReplayFast.packedGroup 6 0x2c22195c27b0d761abc1a892810a9e155496f819d00b21bd448a83bd018248b422a89330c9619146058d9706562fe2605c0470f66094c5fc832d1b2924ce7028def008e094c3d949158d761abc1a892810aaa1bfc6f98d9b17f248ac8688bf1250204d4538808518211d7e35d86af06a21c2438683e525be1bfc48a89331b8e37246ec8d93065a1d7a499d281033a01641de80c1245a1154993804501421d3c43587d91266193c6f88ad3865a2fe2499c19d1c0a385c196928c922b1bfc94d925d24f5072e384870d02120f9409e8c0b126637cc6e591cb1c4a011c0e545bf8dfa1bfc6228c490aa6193c73142658e121c3408483e5027a4b7c0ce80590dfa09946fe8e211cb6374c02383bd018216fc3238e59122a166c24d8c6e922b374c3868d750316246a323cdd3033a016438686fd0dfe45ec0508c9d18961d2409a889515221e0c8f0818b03aa031c2d285a31caa43ec72b4265821204f437e82650c8e24cc48a8ad31bb2166c25a920e95a74b7c37e8ad30b36381425a920c95a703041de819d00b21bf456984a90b3631be02380630dfe02d425a827504f60a6c34987b304a637a2569c3bd033a016437e8a6d0b3501362ce80c7007207540ae808909ba0132536c04700c61bfc05a92e504ea09ec14d918104a637ba499c109027a4cd4384870d07ca062c48680a715a60ef44998a6c95a71c340c58dd72552470c6b14a6d877a29b425481cb123635e2536c6fd1cc635ec2a981611511191e384870d07ca4b7c0ce80590dfa37cc6e591cb1c4e011c0e58e25122a00e4063859b008e12d425f8e231c3e191c1f786070e9a22143fc804f0856105248ac6fd25c62436031870d0e161bfc8d8827483974b7c0ce80590dfa154c64e8a1d039e072c2c380a1248220ea132c109027a4b7c0ce805905c21f1c605890d00be031c05b84b5097e4754536836318de2b4c3a588970f4209940fd891484cb031c01c805f0e16099413d8491011529b68ed8e16921b042409e87090e1a0f943e3870b0dfe0ac40c58a6d121a302c37e92e1021204f4384870d07ca1f1c0c58a6d18161bf42cd81fb008e0d8c96f819d00b212fc5b988970e96191c637d2691c992dce1b180590f424afc132827f1af529b66e48d6d077a246e0b08a908f8f1bfc94d925d18f904f6385870d021204f403182d90dfe09d413c8203056a00648ce413da51604f2273c10909ce1d4463c87c689cf1c3438582b10d761abc1a886fd1c0e37c470a8d990aa60cb42738b72921b371c9678d6a827b042409e8e0f06c616fc53689099c1e3884386870b0dfe0ac46ba827f171516fe70783631c421c3438483e51ba60ef437f8c4a827b042437e813d18de437c2df8c7914da1d42176c03918f20d8c06b86fd21be4b7c0ce80590e1a1c2c37f85531c02011c48488970e961f5448d80a1121a34cc1768329055a2e2a699c36301ae1bfc6248453188647e4026490d8dfa437c96f819d07764a3419381211219246e37e90df0d721294727843d23ee143a484c0590ede1e8448493308ea30d8c08492df033a016438686fd0e161bfc158891b04fe02f45c188f5170e154c22a8e01014207ec3a84c7986c61bf486f870d0e161bfc35c8e250aa60ca41568ddf17060a046b7803921fa14222dfc6fd21be4b7c0ce8e071be2385402384a70aa629b437e90df1c2a035c02c8d6d017a02843a7886b10764bdc0f4859d0b7e161470985150a263664706811d004a436a637c13d096e1bf42cd8c0a986f067402c86fd1c0e35b46e48161017a0ef40ea8a8f15121e2422a924c98431d3c0504c0b8e121c3408483e5266a2fae386870b0dfe0ac40c58beb06c6302c61085531bae4b3c6bc4c218dfa1bfc6228b83077a09fc6b24c0b8dfa1bfc6e58d6f1c4a05842a98a7897d71bf47038d6d1b9238540b083bd0aa62a2209ec109027a37c41b18beb14da37cc6f88dff0e1a1c2c37f82b1092a35ac23b827f17012fae09e8df106c604246f9870d0dfa1c2437f83e51b8e0ef4622855325b6380209ec109027a4b7455d4ad3893a482255dc7c714db00e441b490984f647948d4815d1b1a037c09c47c78e1a1bf438586ff056212543e38363123624247118e5f04fe154c5c1491b8e1a1c2c15886fd0dfe35bc6bc855309ce2e0a484c6fd0dfe11dc5c08c5704fe154c71247c78e1a1c2c15886fd1c0e35b470a8e110aa611dc5d684e79ad20ca601e8836827b042496f870d0dfa1c241f2832925b6031c023819d00b20fc41b181fb0e421d2c44b876f0f42099413d91e509ce057409e813901c24aea390c6471c46375472f80c124fd191e24e80a1018a030c6e544e7818e1c348f281890817038c08e43f18e12172c37e8e071b92385470883bd0aa6169464b43298e121c3408483e50dfa1c2c24a818b25b61c3438582b10dfa1c2437f85cb07e20d8c194855314f2315c6368c45170601b40e48d6487e31c242e58e071ada372470a8e1108ee0ef42d28c888213042439d41378c9e49ea084c13707e2042405980a50d6e1abc02580530036110c314842887e34a2c09b43298dfe35e46eb8e5f02c211dc53a410980b204dc0c880b323aa499c8ef9299065238fc6fc864d1c7a48bc1f786070212367c07083f10c9e382497c92591bc600bc0098723112e1d2c3fb80a1239e02ec94943f18d5e37e405992670c9a)))) (q (q (ReplayFast.packedGroup 6 0xd2c940921f266d0cc606786af0e12014c02591e103d6079c1af8545035a1bac22485c4865f013406783f106c6042443483312506067438687090e161bfc1dd83e10652014c02582ad003200ec01c91e1065e1154193928d0faa225c22b8e211b1635d46b48163149d115e95f8e271bde07dc5b944558d6e1abc384835b049a18dc37584410c4d0cbe084804d019e1c24198870d07c2012c724803900760064029842b0e1621a419482ad07760fc41b19283033a46bc16e832f049609242738601064e0d0c90f928d0fae1f6c3ec8885107a21ac3fc87750f4a4ab4484819d08ae129c2a9841524290fc6026810910d20cc40678e0f1c0e1c34385832900960ab401d803923c2361c6b68d691c160e5e24b816308f62952198c04d0142042209bc1371c55099e16782fe8143099c01c80a084cf035416788690e1a1c2c194845484cb06a405b40a181aa012a026c10910d246bc386870b04ce013471f8e1d1c120284326864f04ca034c198804f007600f401c91e1055a35a46b18a5c866311247224265809a38fc0848869235e099c13280a185ba48849958dcf03263874060886925060cbc71e804901421d3c435883b0e96225c40383ef1c121c2437e86f50dfe390497484c30b96390c2a985a51a52116463685850c92194423a83650a350136384870d04ce0f9408488690dfe01347108dd31c1e0ef4952404d8212099c384870d07ca0cc41f8804d06c6162c1cb805f06c6162c06988690e1a1bf435b870b009e11242fb85510b7e0ab404584dd0b2116fe10082308aa30d8c2df90e92536193c1de8dd8872f1c34434870b05620d8c06986b7009e11242fb8397257a1c3438582b10dfe389c6ec8d6916fd0e5e100822e809b034c384870d07ca21a49418e071c2e37241de804d087a24446e4870d0316246c6b6404d90d2381c6e483bd0aa2385406084a9033a46bc37e8e0d009202843a488950f060e5c02f804d0b210e5e7038dc900920ef42a88e150e1a1bf40c58397186d154637e929687e3042413387090e1a0f9443483310aa20d8c2c583f100961bf4348c0a50c9702a42cd43f187e247ec1b18e251bae0ef42df433182120b7491083308b171bf438586ff007600e48f08d63092e29e453e845314e90cc6084832f05ba099c384870d07ca06744349283235e4ba405484c317d60fc419880390e421d2c3a68897110a1dbc3d087f908ae1a24434832f0662180430b858b0c8f10ac027458b8b161054728458b894a127472644e78dfe012446e892711ea08746f2426784ce042222ac2b305fd0cc638485cb0dfe01247068e4f1c9a37441b185a512490cbe26091b684cf1c340e580d1059e21a438582ff23220aca0e5c03d223d04f603190c882131cec084813d1c7e38740e581bd065e1934133869325e90cbe13381ad25b9099e6fc8e430aa638741948de304a60cbc70e8de30e1a1bf43858e09055a09f457341cb827a042471f80591b9e064c0e592271c8a38746e780c11bf2011c15d80a10e96225c3d0864d04ca034c2248267009e382400a833084cf0aec0fd864f04ce09f413f8de3233e35c2198c0d30e1a1c2c37f8449238e013c00c8039056a09da132c64d1c3a1a4c72041cb9bf209940e5432b85b21a42170c03d009d099626192892399072e6e781930e121c341f280591c86129c2a981cb258e12dc70e80c1008e0aec050874d110a1e3c70482650576011c17891d284cb3824069870d0dfa1c2c37f8c451936097c5c982ad238e39120e5cdcf1c86154c38486fd1c82172c986413d82121bf409e81cb04ca437c1708e212432396a170c109027a072c13282e1065504de37f8363026d0cae0d680cf12450b8619782e085db15542a790ca85c301640ce92df05c21bf486f87c7241a1bf486f832909520eec0ce8059266a011c3498d771bd2094c27342e187761bf486f81ad1c4e381473080cf065212740628def08aa24cc6bd827b04fa479470b81e314da165a132c1cb021209941978329066109960e5832f021204f40e582650656162c37e86bb0d5e1bfc1708e1515760d8c32787510b7e31c4915864705d90b860e5832b0d761abc2a992c5250237c4170864783520d42132c32f04c9162e96f819d00b21aec3578e271c0a398c023855325020ca419383511bde06a487c81f504a6057411e8793107a1dd4966813a8657072c09e810925be067402c83bb065637f47108e590652011c8bd8de704a6139c99a8d748663379c710870d0e161bfc70782ad06c60cc2195c1cb065e0caa273c283017a1eca22acdef017a0a0c499432f80c61bfc06783290096006401c920704ed0cae08481cb04ca0cac1708df115761d4417692c48657042438681cb0e1602940d481d909ce0ca415691e485c3042409e81cb04ca0cac25484550192017c09e810905c21bf437f80b7065e0d8c3278abb05da31c2197c32f09662aea22ac0470212072c132813d25be067402c84e70ea235b419780bd019e2aec259858b01410cae38686fd0e161bfc70b92751cc60ca42a982ad1bde09f45c142659c0e31e455d41cb827a042496f870d0d761abc38483e504ca072c6fe8e211ba6011c1de80c10c8e39640db835115a6368a0e5c265016202ac384870d02120f9409e86bb0d5e1bfc0e5857d036e0d443af8275121a0a6c1958dc71b96364c6e2832d04a6) (ReplayFast.packedGroup 6 0x37e61c087149be71ec41484df18a7e14226f7c863110537ae383869d0db537a61bf87149bcf204c4184de586160daa6f1c20304e5376602e80571bb1377e02e805b1ba9377644588609bb7361436d4dd9899e121a6ebc05900ae07240b84dd58ba619626e9c2d706e248926e8c0470ffa476439691dd001208fa6e7c01704551e160e8878500dd35ae06b8d6a9b9706b406b8abc9b93011428e8885221604621f8c02d008a02ec6e483f1234a1cf26e4c16500dd371e15e83bd0735371615e83bd2466115c1cd4dc1807202226dfc4b70d1536e60d780eb02a536d633a84969b5f02a4053868c9b5b03940d3817702a50a9606a82a523a136ae22380529b53029417f4da5836a04726d1c0d905fd367e2a485929b3712d42cc46238c46128425590788c47422424f907a8c3b187431186c29b2f15242cd43d789fa15b2152d1a9054a0f5a1fbc3f707ea1b0a1eec2d10792363a1ebc3dd07ae1c526cac83703524bf26c9d2110479363e06c83029b1b12844024d8b8046041a6c4c3270241361e997918e9af706d416883c9067e0eba6bcc3b5076e0e0c6b24d778ae222026b9c0d909d135c61688e1a9adf152409f4d6b8b7207b26b4c363033a04e26b2c3112229358e1d280b69ac30b440dc8d8e98df06e46374d338b521352694c3eb08251e3e0da878e98f3074c03887858e7e1e12638c4bf085131be16f90f6989712fc2134c49890201c2622c0d321dd30de259842098170c7c3dd87e1077d2fae2b6859a8553029c05283b4854f0aa4153871497271fbc23884069707168c28a81d31b6a044a5bfc51d02312dce40291a295a7448c1154abb85be1a3a53ec11324fa04ea536c361075d293e39787b892a700f402542af87d61052155c2af0e260aaa499c665108d249e011823290f719c489885f6904b209443d4925836a0482491c3cd0761246e3a087590201245638387e90781244644f88450b55243615d825311e92426071923d023923d605e802f05061ed22cac6e90c810d3e01f81810b290d1e1a386b5069d229e8eb84148f6b015c3da41a580ae0692452c047231509060238240914702ec8f448a180b6495244ec57d12a5226e02e92aa912f017498a4895858e4b62446c0492425221625391ce90ef1bfc89043f1832a0fc2436c6fb1bb921ae021822a8caf1bdc32b46598dee196232ac6f70ca9194e37b86528ab71be42ad45578df2155a09cc059027108f6023823c80e7015c039407780ae01da09dc059027504fe02c813e882b012420a406f80ae01ba22dc05d08b5104e02484128833012420c44178092105a121c047048508fe023823e8233011408c4113808a044a08ac0450229045e022811682230114088445980ba1162038c05700e101d602b807484d3016c134445d80ba11721b3c6fb06cd157637c855c8ab31be42ac436b8df60daa1b4c6fb06d120ae446882a90b3223442c4823911a208a3cdc88d0f351da64468768909f22344274847913a226a408c89d10211eae44e87aa8ef722743bd4727910a1c9a3acc8850eb1201644a929c8e3f225438f47eb912a20123f4c7eb0fd11f4e3f587d28f871fac3e147b18fd61ec23cfc7eb0f3d1e063f58780908b211c4224833908e20ca412c8471049200e42388028eff211c3bf486390ee218a42dc87710b5204e43b8812900321dc400485190ee2142397c8a70e5d2176453885c90ab229c42a47dd8fba21b2414c7dd10511fce3ee87f2907721ac41d478990d61e22391c8970e451fbe44b87ee8f17225c3c54707914a1c1a44fc8a30e0d226e44d8706910722843834881913e1c1a356c8830d5921ee44086ac8e5f21ec35640138e5e004a395c72b00251c9e39380128e471c8c009471f8e3e004a46ec363033a0b0c1cd483d8df2494a406c6d122c9201e031912a8ff3018c89747db8086446a3ecc0d321b11f5e06b90ec88cf0194233408f80be023a045c05f011511a6032846888db0194236427980c609e2138c06304e109ce031827284eb018c13a47d580c6431a13bc06304ed0dde37f83768ad31bf42b4456b8dfa15aa2b6c6fd0ad9159e37e85668113017c044408780be021a046c05f01190df637f837c86f31bfc1bc43758dfe0dd23e3c06121690556030815482a701840a9415980c205622b7c6fd0add1ebe1f991008f4300f4873479381a6471a3c7c2df24391dbe33887148edb17841fe475f835246623a8c2910e9f1efc3a6c8770f5d1656064805f0112021c0f385950cea0e1415645958192017c044808703d2079c33a82a70b291d2e33a82ac85eb0af406083bd05e9046e0d4811a8e931c6c39dc38521751c86053868e8ca319d4248464d835a16dc0f445bf8b6e07aa2c5d1bb0fad15462db851b835a1662273d10f0b31115e41e87da87cf1e3c44287d687bf0f9c38883de88ab1f74406415b8e7a04de44a876c8213015c05e8283005e01ba026c04d00c21bf437f8109034e438c0ad4109809a490c09b870d00964674052810887e303740928110872f008c8cb916886630294025432f81ca00a209bc03b00c21c3437e86ff248904260c791a08143087c861404d8e7604dc084804d0142387406788691c1238fc386870b0652012c6f182ad007600e48f0827d1b1235c41cb8e3a826f0fc402681090d761abc1978331254e0d2c22a81371c71115616e86bb0d5e)) (q (ReplayFast.packedGroup 6 0x10cc2408031017e14b43f7c4050fde13529a9c05901c2066c8d3473180b20124289819f0e624af29a8c0d11af94d3e029805101524d3600d8420a573181c95c534b82f202229a4c56908dd31e60168c78a29307d48a45347a2aa1b82876d0ed0b614d162d98d9ea687158c0aa53418b7a1c528bdd24f0f4e45ea3c2c02d02ca02ec3c2533f908a1f9a99ec0f70a214cee35986c106a14ce60d193378a3a044a998c2ef0789060e0c18714a65b0aec610532b82ca02ec03853278eb21dc20adc03502b531e60b28c78923700b405d891aa64b17dc1a7c6bd0a1d0a9615291a9053e0d3a98fc28300e54c762ef85f6a637223c370480383ea08f221ac80308694c663e18324a62b1b1c36d53138dba4564190531183f622922f9d20f0be547b616091eca293094c8a4530f8a1213f42cd530da3fa4822984c14b06220dda290c5210c154bfe90f9230a5fb1a8419052fb91121eec90441ff83fe07f439752f98db64bde3978886a5eb1fec8ec910923ba001c08952f18ba6197c2f852ed8bbe17e2401c80311214ba6321864125cf177c2fe48a380b2228a317c7bb064918ae31786b10c553d9e0ca8f669237059448d52e58cea021424c52e387de11621c8c39106cd4b7e44492dd8f760c7a912d2250dc1246e48d8070a59f0e0c96752418cda490292ec6d306a64972605c30918154b6e17883c4a5b3293c18f52d7a41e0c7a969c3eb08094b4612187610231421680490850c0e42826fcc6ff1bf1395e1c48e56a59f052c0c452cd8f760c82963c523103e20fa6e3c1971b8d452615d88a4878345241e052c58d7a1b0410952c384f209cc960c311257f0e041bb52b1835e04720adc0bf033e058c2a98c4902b64ac295ec3eb085e104a95dcab10a562b0a95cc2c9047d4ade01c916ea56b130421152b3816602a40f7472181521c82958c0df02c604ea2b0c56122cd4ab61068248a5570e0c38a52a98aa604fa3a2c2b90e894a9e0cd80e102314a961fd86c2a5470b04121529f82fa393253ec19b01c2057c0928a7ca53b010c2fe529b83ca13842e552998316063c0729166a52f12f41fd8468a52b220c43186529063218c418529390ba1ee272cc11d06a11dae1bf8e5882e31dac0b84de98dfe37a2942c66b2509444638d9110a51f00ec028528d8a861422944c5d30bdd4a1620185eea5074a0c42885f10d3e1aa436e915906454a0e3df888f06461a8436e528190e21a6a93fc7130316062401f808aa48b177c922527d8e1e12642de8508a4f719ec2ec8652a4eb0e2433a8085056149a61718696a4cf3fbc7fc864f2005497638c86eca4b3220492ad135063d494e8098ee104fe40a27a4c57f1e9149362a086eea48b18d42fb50cb8d9a1764865524385063b22920c21d0be53d260878f48a47343b42d6522f91121b72916c4dd0b9948ae1109228a44f114c8544f0f85c60a3a785cf0f1e16058473a522591121eec91852218642487e3e188930db548663398714a42b197492352138be2483e42887bea41b0c2407e8320a4130c2419051e9870e017c03091e8a40f44d491452038f7a48a28fdc0af0156019403085990ad547e644491f58f7648a28f9c6c9248d47ae05680ab00ca0ee402651e983c6062a8f3c0a3002a012a8f2c4530ca5478e2e985f0a3bf114c2ab487f8d9e21fa8edc06500c20f5a8ebc4530cb1475602f80610315474e00a801f0455474630786c2a39f220c39a869490eb21d444151cd910621442f751cb90c619528e4c2b1015a028c18151c7802a007c11851bd9bde19528ddc6fb108d46de36491b6a373199c44f51b7866a1b6c39c8892a36313b424a51af8616440a8d1c0ad01460bfa8d0c7351105467e36d8889233b213442386a30be1464616a82090495462e16791728a431a7c353852085131eec42382890649083e10782110d8546063618211222945fe41688410b5945ee02d82b9246545e62cc908d814a13aa7d4c607082d3e9e7d4908d0b4a3e9a7d4c5a10b523ea28b2c1ad016d44be25984e8a25719947285121a1821b7288dc47708e639e286bc2ef21ad442e6ee8654a2031a5c87dc735111d43e638b90f786aa1bba878c0d7019239fa3a2c27f00de1d1492750ef8336038409c50ed908a227a874c0350201439e03182d7016d438e06e80e11cd1437e02291b8a1b7179486cc6d50d85432617c83850cea01f415850c78bfa19c4339808ea16b02d4054824b0032013a83dc1af01d6048a71ec4b91c7941e60ca91bd022d398e0d8837105ae0eba730c38d04b60dd272fc3b506de35e2182c0cb01150bf618280a705f9396e89a87e29cb30e8418883749caf02140c74e5585a20ee2729c3e91ac21732728c5d10be1212e42a884a9c9f1c6438a4e4d81ca054a725c77b1081392635e85f69c8f0b5c1db4e458b1a11a2721c54122853906261868e9c7f03342754e3d87e6108a71dc8830e6a1a6a71cc0cd011538ae18487c3063d38a62b885ac9c4f197c6ef4e25810a052c0c64e2389fa143a32bc6631132217432b4e218e36171270fc85d0f5138763e691352461385e0f183e29c271dfc44f4e11908216aa706c14b0ad11fbe3f788169c17133c33384869c1304142874e078bc617840144dd78af2375a702c4fd0acd380e0a58e0189fa15a26ffc05d00b6197432b4d839b060f026fec1e103b602da6fdc2ef051d) (q (ReplayFast.packedGroup 6 0x15c4520547f8d8a1b1c68f4def8f7637baa3ec2450c6151ee1c68378a5fb220489a85090a1e149c07b92fd1bb551e6440913527160c8aa3bd0c10db551d607b9208a8e72f3c10d8b58a8e315dc56253a39bb6220435093a2a8df1b1467d546d84362d4a52dc65f0cc6296aa35d213064951a618883ab06e9519e2bd8a42a8cb5194679857b159551962bb85791555518e6a0857719f1518627e945f8086143aa2ec6ff06221b4c361545ba26a50ca9d4d3a904e545568aa86dca243197c8909288a86f0b8ca1b5459843e302a570c221043e2b82a09d4130db544168829288a8af1ad41248630a753178c9d454558f86514a97cc30925f1514e350831ea8a3096c15953e3816a009c13947bd9a72354c5ed93e30df21ef2a27cb7d177e043c4dd544da29239baa25c3110ed60e843698353100e0d22a24c21f15e5511e42a8886a88b174436290c2a8870c24366872ea883483c192543f8fd248faa1ec7e30ed31da4098543b84424b7e96f90b0a5571bfc95547bd8cda1ef2a1cc807270950de0de83c4a86b0884a19c309063d4a961fc92a4a6334c64383543186fe393a5d8c65f176138ae7158706a7c72f6c9f18c3ea85f1f0c19153e384424f8aa16c37f06220e841bb4cf599ea19b43358bb299eb2f443378cf49763198c3308bb0a8571b1c55a5429819a0222a13c6b10bed509628281510ad1508e10f8e50a84312c4234541f80ce0ad2a0ec6ff0622436aa0dc3f3097211a2a0cc6f70ba6197ca0bd1050be14b7e18492dea52b1bdc2e9865f25295056258850909fe13f42375413911220b48545411896213b2a07c0a908dd2fa6918832106122fa2a06c1c90386287aa05c6e3088a151aa04c1030051501e8ac86e0a80b1b1ca01c6c91839500623784b109314e769ce8a8aa7ff07244c953fd870a393a9fdc5270a114fe628780e5020d360e1c78d82a7ef4ba42ff53f5820e143a9f9c6c726b14fc61668278a7df008c0128279016a11ba9e9c0b101664f4a9f6c2d727d706c41da533fa67e0f12708c82d1c214fa60998de4a7cf19946c253e581ee0c829f1c30906454f8626f80b6a7bf1c5c38a525ba4b61b6a9eec6c71a35375632f8dd4a7b71aac18f53d98286062a9ebc3fb08dd46be37d91aea7ab20c42ae42118422080c2fc53d384f2009c23753738d8a4dcc6d853d186964f3e0d780eb02a94f3606b84eca79721142d853c9a5be1b829e3c8471102222489a92fd0db94ef631985df27794f160e48174a63b18cc98e53c390be21c434a53bf8c6649749df53c18ba64c7a9dfc2490c554ef63688626a77721849dcd13506494ede3dc831ea76b18bc44453b39cb60f1241fd13f107d4ec600d8230a75f0be415a53ad816207ba8a0cde5228248a29d5c40d0c154ea610185fca74f134466c52fba5f642c26c1cd8321614e9611485fca74744d419053a18d520daa9cfc215064941e60229078a73b07144f1538f839205ba725c1c90b62392c0b7538384120b5413c535d8cca35426c2cd850dc14d662958ddaa6af07248764b8383322e0a3dac0bd0f691cc6255873098f302ec63c532b819e014a152c70b05491d1605e8744a50719949415179896a45e26e4c1a31b9149be161926ea63f19949c152c9805e4c7a954c19f25513ea62568fa8989302fc6244dd98cce3762712c3831c49228616188a0913712a444d4897894a225a446c2c5111922160248884a4f712749ae50e583664d626e1c1b3268536f6016932a9b770b4c8724db381d64ac26d8c65d24f5099e06882669ad706b46b54d8781a2361a434c0590dfa01746de91191b76016c6d988691b624b246e186b70d5e4e3a0acc6fd0dfe05640129195016611bc0d8804c8ac306cc2b051eb8c224d5a3eac2d50fa937ce37f91ea928315c42bb894091ab123414f93929193015c02d88d7119237cc46a5393a726022c00c801b04e602d4234539b829615aa9cbd3970116023c0548e0308d54e6602c805b1bc94e5e00d803f1c4611b29cac70f1bbd4e4e05380a904e6009c234539189860b6405b538f8c0e18c44b7538d899e16aa9c5c0f70a1d0a3e1478974a70f08841484def81ee0c926efc53f0b89195e0f185ca851f196c9c3828f0cae377c482867312d9195e32d86f71bdd0a3e37b805d00b6195c02e805700b642f414786931106204c2435387a70e19c44a65389a17a0a3a9c3d38712d937ce6ef82211be6219a9c3c65b27124e1c33a89471bbe174c430884f270623929c4c65b00b6015c11082910f5a44d43d8831f0d4a1c1a9c3c65b1202377c2e98861109e4e0c46d538586220d229c1c21f0be14e060de82e307d14dfe387937d8a121acc377537b8a7e455a9bcc85f10e21a5a9bbc2cf049d4dd6100824ca6e7377436d50fb8d3643ec37053718d820d329b7c0cd01190cae25e832aa54707ec9515013a0b641bc3279012a6db1974333866519e94dae66b867b19b14da636a85df0c4d4d9e06883028ac303cc2b0516f807211248b75365888e4ada6e0c0c71b814d8e0d98e4ca6c302fc25181a4a2b715d48ad535f8bce00a29aec3ed08e6116295ac6152569201e1048806a6b7033c6be53598976158c2cb518f81d6463a344c6890436087c52d4689946a088452246878d0e02d434453578d621adc35e820d26ab0b3c12547f588661204018849f07d64d543fa92bca6ab) (ReplayFast.packedGroup 6 0x44a424b84c50b5651ce29385090a221af4360817d10ee17f25d9c65d1765281629c8a04a89f149c28853a989e21aaca52454f9a922f3c33186f71a5a0f0c1c193a91a963454279854f290633cc44187071132114c43187c3227e15746d881331a8a177c31985fb042a21dca0ec307063d153e6a48bcf0cc61bdc33884892252125c98e86e3098a1a1c6a2817d0cf6153a9d4c3c32752520c5e78d490dee198c440888b1a2a4efe36386dca7531b644b486710912125c38e80811efe4e7c61785fd06121b24a434e5987420c4472c539f8d7a178c2f094090a1d3e0e10d831e8a9f153c8e74f7f80be50b43b5817d2752143c13790ae8a9f153c847854d1efd153e2a5854f1f051b8e288850f0dc639229acc4f10a114bf6439888b0db9466607b939e9ebf18b431484c108410f0e1c18065078612ec87285971dfb02c40dc91388f5319c492244898ce24aaa1e1ce03078612243d48efd08d611b405984b107f20fec287945d23322f1c5df944f176e15fc2678f5e8f5312241e18e0307061bfc5ee8bc70ae24bf43d48b7d0d922f1c22786dd111220b48548bbea5fb2f7438e87150ce2528423644898786380c88c84890dee113c33192fd1dfa11ac25e93bd29064efa77ec3830dfe19c4a3987150bee1b8ca0a85090a2212640be8efca5fb12241e192fd0cc6380c1c186f7089e507438388990f8644fca3d90a91a7630943649358a8f7380ca3d846d07f2143c07b9209183951ee1c1867128e617f410a9433183950762b894831a76523c612537984b651ea97ec6631c06446437b844f0f524bf49dc83ab25964ef49bc93bf91062264431913f1b6234d48548d1ea6f344649de8663089e15c464e8d3505de19ec9bc8db0a5fb1ea433183830dee1bfc227871d0e2a19c423683f9283a52ac441886325fa36c46ac43c3979e380c24483c30f5244641c186f70dfe113c33194991106218ca608e4f0ce211ac23680b5097a009c9df94aea9831bdc440888b1a9630bca5fc6c90db952969f2850ea933122470183c307061bfca5294991c9d307e60f857318115296701848907861ea41c18d4b290630bca47c6c90ce251cc18485fd290f08548ff53e3840e08aa3d4c76b0f5211ac9f1846ca8e71af4a5247a98ce250b43b593a9014e02d423783f907f61424a4385f7088a13b21e1cbcf194a51cc70187a90dee198c38387c3070650cca478c2f0dee198c441874d214a096c44c913f0e0e1f0c1c1844f06220f0c88a832302661aac2ae8d2ca91f1bdc37f871d0e2a19c423683f925fa352a3d4ce0307061bfca558ca528e61ea29dcc6d306223f5e1c18fd68f53380c3d4948f01ee4ee4701844f10c236c4a418d450ce24c72a47c663291e44d4a198c2ea91f1f8c92ac6c10a1d1ea61c1831107861ea41ba825b214a454e9dc87ac8f530e349dc82ef22a50f0e18886630706113c07b87e307860dd412d90a50f52217432c86a924a90f0e17791190706113c1c683ab25964ef4a4783c30fc2217ca57cdb11a89523e07b82ef0cc606f40c78067291e0a4a3f1c2ef07061eb43f190a50526096c0338375031e0e340de83c2a9571c7438a94998ce2520aa4ac6f91a71523e3a687e5077d50e6a198c22a863086ca1954258d92376a9fcc847274f1f841e24175839252540ba4fdf8cd22f627ebc37706ea050c0a3948e9dfb1af436083f910ee11b4725c6710bf91cce38c8de88913352472594972956380c27e856902665264a5584fd1a92392ca4b94af1c0615a40a78133284a1bfc7eb8d5b0e664a349fc837f28c21ebc08e8e4f09122f6c6a993a71a46088477e8fdea72f1dac1d094389faf52ac7018ad89e5b03f41924efd9e5a14747eb4e4ba956380c27e8569295e35240a794250a12392ca0d93971ab633fc5ed8ad90a86133c036811d1a46139477e8e8f0a3a3ba2725d4ab09fa1424293850f01ee380c2b494af1a9204cc37f86711ab62b6494693a71c9650c465654bd85060c92a4cd4bb19fe526456c54afa956380ca5754bb8af215dc55454af9a9252bca5cc66917b552be27e8ad90af252baa5bc57f1a4552c641788230a452ece3338669176552ae6a48d3929562f6c33486f9089e52c2a5ac823105d52ce3648c3ea963227c41990a91a4552be287850901ee149c9d154ad8a56348aa55c5711a7152a63638ddaa94f326c5e18d2f18460bbc1108c0aa94b143c33886bf0bc60feca42846f01ca02cc258948702a952861fc83fb0a1e142407b85272942196c9d1d3a30d3a1a9491054a18bfa0854a4d52dda186222435492dc9a7b2f2c69e82210cd24a0c07b94a0a9471a8496b54a18a22149c68893c90d8e1aa4861549f807e021aa4ec0f70a4e526e9da86e082df07140b7549797b619b46a947338af232b45ed8d5304421ccca4b938ea9332f6c6a9806d04424e2c0b994978efa1e0489a87070d4a0c8aa4ac77d0f0244d438386a506414e3e2bc938e959b2b343368a5c9c9715e4725549389e6155aa3cc22128f15246110821f15d1523e4038e58a91b1b542f386c29a57088410f8af0957f2afc695857515912afe2b88579157d522e4038374a8fb1af4359947ca913020424c5487893205f42875485a22a0ddc16b8272a907520c2b8857719d1520e67985731a59325ea418c890ae6325aa41c5710aee321a573c22115cd52063638d0a9483))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc38388990f621f0c89f914727f2348c110883d217e50cc099825b1aca30fa9fcc2ef0ae2226489f845321524fe4508514799c6088441e90a5286604cc12d8d6518213d2619a950f0f7a44e45d8949529063d2289ccc91192a32746118cac9e93342c50e8ce9039e14b46f5c4cf21d91ef619a94970f792ffe2e9931f135127b642387e126611ef65ff83352a1e52543de81331a3627b46984bff8f7a04cca8794951e922ffc6f585711a7228742e981cf05de0f143f0884d219b4c7c5a84deba92a37aa7a4cbbf178e2e7c4dd852d0ae220f42bf81cf22fd37ae42388990fc244fc99881cf143a20f45084bff993a32544f6c57121991d4611087508f7b0cd4a4b83350f7a543ca4a8f488f7b0cd4a8583830f7a50045ff80f706220c1c360950f251a27b25ffc38303122ffc6f549eda92a440c2b88c9d13da2f1a5ffc0b1035644e23dec7bd0706521400c80508f7b51eca878383290a03dc1bb838d222a096ca4a83352a221ef426b84910926196c0338bff1e9332a45158bd51a6250fc5b04bffa92a454c5798bc7228e2e7a3ded47b2a1e0e0ca42802701ee0ddc1c6911504b60cd45ff83ad035606d40c580670f7a32a45158c35061253ea3ded50b1e92529c2b887bc9e9316447a451538442454c1484f4986aa3d22907c21f241d3d26a898b7d177e2f1c7a489baaa270884148950923c55446013801908de02a402551818dfe4604a42550f89fa54360a583831c1a15b477e9498a92f1974a4b550b8cbe525a882c6f7220954263d88852aa0f118c9c6538985de4e22246c48d03154fe60e793f8a8734ea443e520fa8662e9690791e293db088417789ed09a242b4438884d0f76478ca1c49ed93da2e940e793b297871be437b8bc2aa0b0c24a81c2212a034b5c8f15323a6461a6aa7fc6f90dee34baa1fc571287d4f2e0e793caa9fb033c0c751cb9106174c8e554fba296396c19047678f761d9a3f1c84f0fc54336866883ca9f31764366867b04721832a7bc46f0925164e25d8592a7c312f4952846e99eb135c9f04bff88de439c03d84df09250f5e0a583d6974b2ffca1a8ba4984713cc6114bb1976233d2a58c4f30afe52c441e52ad85ba4ab2a7ac2f121f553ce077811ea58f4b1c2d554b5a96a42a28b5c44f22d550fe0e7943f0e0d53c625d846aa9df0bac34b54ed896211aaa75c2eb21f51d5e3ab87f690eb0bbc43a4559a27e1562a74c1cf2471339e37c86f719cd539e279857f0a45539610d8b50a9c7201ca70c33d06e9537ea4c856c9c8f44547238376a9bb0bbc34b486f90aa21baa6dc67b1a89536617782eb163d535e37b8d5aa9ab12ec23454d38612440a3d1c1f70e4e1e8c92754d184061b8aa67c5df0bf553360e783c4a9971bdca1254c983120634064808aa1b3177c86c54958dee52524acc9590f860c7c35286a11bb5531ea6386610cc62ebaa63ccef0cde2f2a885d10b0db91d463a8831ea5ef1b142ec92f722b95316338801b01021ce2199c3090d920ccaa61c2e9077d3bf60558efca363017c03280a3015e46c2a60c06128053ebe84a8faf0b4a4272a5cd38d06e952de030801f290938462b88e10a95f1b243628c3a9c2320f42bf8e10a957176433d8654907f15c42d5883f0ab552862a38508a93312ec2cc548f8a121c3c724547b870637ac1bb9473835606228c6c37507ca0b348c6540386ee0de4031938c9a1326e42968bbc9437286c2968d08a803028c05581ef23a94efe0a39484997f4efc299853b197d4efe4f7852f140d4e3618b83190051432e2bb938ca11725041474e4f8aee15c44fc4deb8312063406481ee984715fc8684c078df21bdc6114959912637aa411c5770ae2301a39cd401092d1b8e16682728b071b1c3648c148b0315cc4fd454f913244fc85c433587060cd427e91db1c06052c2b684bb1dfa1662243c4cf0aee244219ac591066a0f0e32e94b8866b153c24383c30dc6520c4118ce91a76342c2678a1d0a5a34e437b8bc7113e211438387390f86342c44c896121da16ac2c08583039e073464e944b184a0c24367810f066a0cdc9d4831f058e07fc865821b1149208e1c188230a4e14440828e4f0a4e142435e84f10df2226489f908b19c634944ac8a11217242bc29b81332246331431c85faa11715fc29690d11405393e691852d1461208e37c8883113e218c4228e4f277e208c67184531a4a1c642678db11a3e18cc40684e52115208e37c8899227e2204411857f215213cc41e8453026650b4608852314054efe37c93bf19c632545df82ef099e38ea9dfc6f9113244fc2bf90a92472114c64881cf1405393e67f84cf291d1b8e24383c3070619c424b86e328e615c437c8671225213141c186ff113e43b4422947b0afe4efc7278d24a77f32540e78a108dc7020402f84890ce20e0c3718d3a9eff14ac29a8cc4890f52647bf948329561bdc24394811bb5121ea5586f707064efc67184531106204c26790ed090e06f403394a1031d4efe37b94a89eff19c41e184970db2122438e94af29321bdc440888b277e1b64244871d010219c4a558f7f2806376aa57c08100be19c4a558571273e3dfc2fe8c25042a4b7aa55c52b294b14e450854a181ee4e8aa4ccd390ae25254440888b14621b7c691548fa96e16aa7efc65d1fbd1b8e9cf86e30bfa05f456954878c661bc2a3dc3830ce2) (ReplayFast.packedGroup 6 0xe0c0a58e0323c6391a686cd0d1faf1b042844d0d87060c8c0ed87e31c8d2e961b683230e2e2e9435a831121ed2e9619183830dfe4f7c33b871706da34345d24e4586460e0c37f93df0cee1c5c686d3b9075a0eac6868c3d1cc2172261ed24b0a212e96191871707061bfc9ef836d0cee30f47e8814b0286166c26c85cd0fc705dc28847519a76153c68045c19c0639142b6436d86460e0c37f836d174a1f8c33b87150b821d441888fd720231acc287475186460e0c0c780670a8254445ee925506ea096c3a847e3974a49541c1832306da15049df837706ea050c403811d0fc60e0c5d2836d06ea0ddc0a1814b2022006400d808104e6063c05a920129ed4046191854107060db41ba825b174a5444808818f235b019c5ee87518ea20c246205011864614fc8864f6d889e19623f1c35f068d0db63f186c10a1e1f8c188854d06de0c8c1c186ff020a0db433b808b0e2a17040c5454d814e02941db436d8fc60c5c082823301ee0c8c2a0831106b20dbc18394d72a223bf41b68d3b22062f741108f6d0a9a3f321b6c36d23c6166c05a8e5e9dfb1b048ed95070ad91f8e19185412a221f8c5d2c3230a8203dc6ad83230a8254446958ba5064934860bb817d0b9646b42494c3d86460e0c37f8e471dfa076c9cd47e39ab62f7411087e2945f0d647a3906920ae40443278c3d1a42043c5174fd18a2205dc2e44fc79f723f443278fc6a7f7174c32947e397ba1f8c65753db821e3d1a9e4d3c90d524c6a9d5c6d50c514e6e0c58715091e172a246c383029612342b652418cf64eaa916c7c327b5478e1c181431df915662ac88988fc71f8c8f14d2f8da234ba730c59b09b21732697c7170a8a458a68bc7170a8a48b21d2c38302960ddc1d183a51a1b0e0ca5b8323029644cc05b84610b1a4e6a3dec40324810cd627084d9016d0c8e19183350f7a3502527ca1f0a6634323dec3230f7a0cd45278d511a2e39842b8950f1a5d345e2958d169cc30cd41918a4f1a2e0cd43de8323149e3544363950f29fe525c6ed4a4f8646543c19a8a4f0ae234c269bc52b1a6d293e1918335149e198c5ea4a4f949e1bdc19183351a7b4fcc68d4d378a722822527c33506461ef46aa48219cc20efa191c7bd149e0c1c18883231042351c5e58c2b04420c7c3e18893297d208652786c127f620842e986f70646293c1888d3d1a6e2dd45e092f909e62ee269bc22125be30ba5e2c221263520863de8d4b0647293c36093fb149e0c8c4108311060e1b0428780f729664882410c323149e1b043de951117b2535c69e8d370ae2546a191c323149e0c4418386c12a1a20845e395230ba61bdc418cbbf09e6545a410c5d30cbe1bdca3c85712a324b64a53852b1825148e32988310ab50c8e2e986f7149e0c4418386c10f7a54341918b7b177a2f14367857f09e621f4410852313710c8e52783070d82088432f850f01ee2e941914d3daa2a293e527948b0f7a351c19a8d3c8a9f1bdc2b9854ea947528c2f855218d7a13fc7af548baa42293c32f85d329162ee436380a115d1522ea9085d30cbe293c110948b1a294d7e2f2935eaa43293c3de8d4aa95314cc5134a4faa42293ca5694a8aa4714e429589b0aa43293ca5485390a5654842b886f91362197c2938221110244d4a7dd33d064952a6a919521149e0cd42b886f929f62eeca4b94a8a9f719b4a7d5523aa42293c32f85710df2548c32f94faaa4752a45df5139a27220f298dd31b0be15486527950f066a525ca8fcd391a16174c36380a116a14b6611092d909e208843648309063e1f0c44993fb0db5547617790ad0b4e0f12a8dc221110244d49c58324949f546c3de95112a3a293ca1681330ae21be4a8f4a4faa361ef437c8d251ab62f7462084f30ba608841848a4eaa3b1ef4a8d85710df25444a8e81330f7a15c437c95112a3f226489f883d1a4954761c18377195e0e3438387e9229628caa8dc7bd2a1e34ea860c65f2181546636386c9182528162958a04aa2f4be45be55158d825432a89c7ab0fc15446336865f17b1542e40e84d4a9f708844ac531b90a24c6a8bdc2b922f54be636492f8a94f0884860548b8d8e430aa2dc74d04b60a32860c6db2182478aa1fc301019603540c547bda87e1ef419a8d40a8970bac12c543f8f7a50fc6a454498622522c9c252d986124b62a1fd50f2892512c2e986f70f7a34b4a1f8bcea8931ef4a87944927720e346528bcf05de516a9dfc38300464efaa2dc5d3077e1f84426931f16b151265e78d2d0ba61bdca1fcc2f1a2a088418484f3149f1b3c5279432a7f32cc42b98b48a2ff02040c75147909e44aa866c22128911ef63de944b066a4334a8794951a3634c46a98bd5186a13cc2bf85710cc6211c410852314552b9e10f8ae6a19b1ef4a2587192a1e37a432d91470ae234e45e38c250ba6088418490cca28f52544239147104234e46918c3f29ce28c2866c31f0f7e214486651478ba61c64423888311022084420885127f245fc279857f287e451c4e5543f8a5a148c2d58b7d09a20884601912b101a30ea8bfcbbf22fe30729fccbc7184a45fe110945aa28f0c24367882aa27304cc0c44d65a0f6047c0118c23863252123ded50f066a1ef46b28d3119f2354c6118d1a9e9315c4296917f2151359619a87bd1762543ca4a91391e9235945db8bdb18462efa6b2c5710706)) (q (ReplayFast.packedGroup 6 0x34c55ec1b9157955ae06785ccaad3018c16a80b6aacf12941f78412aacb037c0c9813a96ff068c5bf5563899e16ba437c86f0c1540ee7fe832d2075558636392feaabf03dc711555d8ce64912aadc6d906b555663968242aaaf052c1c18376aaab12b40fa94bcaaa751d4286555186160da2aa7c5392441553637d830b0e5d552e3dd86fb06164ea439755498ce6551e1a785fca76704949d95545810a36d29fdc65f27f5195e38d8656aa8719d49d252898cbe4a22964c0bd259137662bb8dd8aa2f19cca8b51b3808a46ca6e2c1971b894bd602292f4a97b181c45392b8a76706549e453a7850e52f2144d3b324610a1e380828705124e9aa5ec84711021f8489a94bd0789550617c82f7016d54fe2b98880aa7b00ec027553b8a7e1722a9cd15b226f44dc91855378616488607e9220aa6b07242bc85acaa6719743338cfcaa630ad415982f704f14ebe03c93aeaa5f017c0328496a983348c6a4857f1a7135e61c1806100c602ac0568d79298154b6063808aaa5717842fb5529870e078c0c7552783720ed2a92c6d50c59463636a90af2319546e2bb93f2aa3313f42809166aa2f178c11385f8aa2b03a40c64211842209e29d6c0a72759543e0d39166aa1b0c548b352d9a5b232baa83c029028e500a9b0c03126c1541612f828c9a1334245e65293a5261952a7fc40d1a4953de13e83bea96f1bec37b8c7ca94f1be437d8c72a91713fc2874c6da8f231b42b98c58a8f315c42bb8c56a48701840319114a01b1c440c74fb9a016490c7dc4ed983720dda75fcebf201a3b641408fc09d7f3afc13e82831d9d3afe75f827f1f7550fe6cd856a9c8b0524722543b859a09d21b3c25f06cd31260188c48a7cb06c48b34dcf8046373a9e4c0dd02254efe16b8278a7730fe42334da5869a36941a4539b8d7a17f2996c4fd294149be16d824aa4cb037c6b4926524dd05060a08189035203d296ccc7f071e310294dc46309214a162828149220e4956a6a856ca20f159c2b484690292441a8d6c6d5231b3f5c36151538cde0a4a7bfc21b228132fe7bf8cbea1ff086c12a50f9843648a2877c34d20af03bc3614fd786263f5a7eecbcf178e15fc5df4fd7862a00a2265c1cf0aee132c2d84fd1a15e00a4081850a892b021424a4fb78d820d227bdc57f14212c2e9148b0a81cf039c07486c29edf0c541a44f6d83560ed26a1cb570472350a77ec079031539863638ce29c8f1b1c5a34e458a0a15a26c9c6671c75358e3338dda978b51fc36e4a2f8746358a2e1c2330a4e28bc119852706460e945e289ad0b852f16119852706460e94a4b85c31062174c5e24d21990a33062978c948b870c8c1198527074a170c6608cdb1a4a14c45194cc1862208cc2938e44978b08845d1d0c30d4254024f8c2ef215a0f1426281bd0b9917ce110946a8b8708cc29383230b860e9441882330b86525c2f949ad99b214bc69145f38646149c1d285f2906320c45d1853b136120c62978533135917ce2f98831198214ec5064831906214eca8289c09063174c37b8bfd0d924b622f9c52f0a6627c4a8289bc8b87525c2e18d931ab5170e11985270ea20c8c29390f8874b455c2e1423386460e0c37f82330e361c541d28676891b17cc18f43a58dfe0c8c1c182330e361c540f1848d074a1daca1683a102860f9416682ff0152166c94d43a5864608cc0f186ff07061c6c38a848d074a525ca4a883117b650ec61f48318ba634845e288309a433094a1d8bc6891b13f424643a58dfe0c8c1c182330e361c54a4b8677064647a438d81e30706391c188876b285a0e841d2814307ca0b348c683351a42063a723c323145e15047238d5a9b27364c5ee4e478a822f742a08d93aa0a3102517c6ff06460e0c38d871503c617342e4848f23c614240c584fd145d2e9618393e524a91f8e3608e0902963bf2325c5d32509170e26e85090a2213fc2e1870f093212440c090ff0b8d170e2e685c5030243fc2494233a92e08cc2e185c12791170e2e990cd263517061108bda86db096c7b64359829615b2119cba51ab60db42888ba5292e0d6411983110a9634ac33b836d064604142e085c30266192a3a8c6b30a11192e188854b0ea214222e1c31107060ddc0c583ad1c72022c32585c68b831bfc19183830e2a0c449df815d06c2170c2dd818102ee49b443b8377222a3dbc7978fe51fba3afc1d5880700b2066c8778045094202fca1f8fb70ee64cb47e0454b86460e0c27e814b290a009c2e0435986da14442a58323292e2e94119831106b20db407b87e3028605f45178d658a12343627f8738945f1c3c7308fd08fc70e0c88a818b04b6019c8a98bdc8a972e94119836d06be0c449df832303b604740f08f470fc60c44193838302ba0d8443b8377290a44547bd8fcb075607cc40390ef043e0c047fe8771204a0aec6c9435986460e0c0a58e0306ee445489991e30b1a439a119c36d1fae0e0c1b69497174a3434a6b8e471a7634ac1ac8d651f9621dc0a182330b3602d426184bb1bc628ba119d0650a223f2c07b8105064a08cc3e180270e0e11b42a590568ea313c43a84d0d86463f5c72383571a1a478c2cd80b501521364261830121ef409482f869320d134361918fd706ae34342e384d909ba43dc83d91ad0842480627f8508a35b3d1c83290510a3a349287bc383222a062c12d91ac9c8f) (q (ReplayFast.packedGroup 6 0x11240fa82531cfe127c062956f26a61fdc3fe8e6923e21cb411e8327065a39dc8e883cb1cc639c2453c6791d0e0b7430b824b003220da33cc679114e399c6b8963b1ce535c673c84ad21ea4d6c74092bd0ffa1cb40e58e6d1ae20b3c70d4d719cde0b2430381f5048639d419683d91ae239dab1dc0cf00a61124b1c48a7819e229cb1bce7f0892014a453ce87019e06a4b1b8e73106e005445380b51c37386c1ec8e74914f4bbc9818e6f114e39c2b1bc6931d0d43d6b1b85170a3a43d47408e8326a212d473996398d2639fab1ad63521ea58de6ca8e66a1eb145c28e8e811d0616dc71190f4ac6b02cc2618e830a2614747408e6708960474886c017221958ce1a18e74abb712ecaed5631867a39d2b17c3ed1cf14c4602d9310ac5b094caddce851cda1a4c3c98e7eaadb129424f8e7d1cfe0194ab64ee98706063a6c3c1910241229e742961f085639e422184491cf63ba430383eb114e39e4068805b0592011c303888d095a0fac193811b1cd639d46c38e7700a610ac22484152b7639fa927c60707d612b420c51d183ee09f492787b79c3a554217ac2f5077a065c3db4f0b8c26474272dd4c31cb63e0a037c06f1e1558ae61a8ca9071e31da943c9cb250e27a2b14d0b118692c7e1c08b1e822f065428b8116ac4f437c97a9625801e104a58fc37b03620dd251dd625163e073c0e28a3a963f2c7c0e18a42ac4b26844cd81c912fd165e2cb91fb016d588e0788152aa7b034ca9e562198d630741c78c94a67f2b8459045ad839e4cfc2d6561f81a2014a2a7c6610a9d456e0e4915a9bd715dc6f549298df61bdc494561d899e16c289ed0b1227a42aa4adc0fd2745251629f85109287256c4a285711285256e2b9857712b5586e36c835eac3314fc285561780be018c38787110565585633a90d4ac271ad435f8626a1af19a486b56118ce64442b07c6712a5d490e1889242ac1b018c030831106f54d5e2bc9356ac17476420a55bb8ffe56eab04c0af01561662948c06300c20e041bc4885910a4a44954560786060aaab02c5430a210d3e1a78e4aac071bdc330857b108d483e32f920eab3f15b4acf8566a8ef51dc94456018e0a5742affcac10af234b2686cd0d251957f61c095fd04da52e2afec02902a2500aafdc4631b6929ee2bb857b14f54e9633993a4abf30acc0658088abef178c1138e4aa81719cc6fc808525ca5514a0a85bd2bee1ce4a05952aabef4b94aa284b1010a0e04701814b0aa2062aafac6f70cba376aaf9c579108d57c614b921aabdf072c1f454918ac643d208ac0dd022907f60fa81fd063d51b636491fd28652f26a48946d179157b6354831eabd746ac41355e9829650b2af3c66525b9569624580cd2b49576633695d8abcb078c2e455e3857608faaf0d1ab0fd94f260d093c8a20b197c88253d583721722862c6d506a1148e2918453218a1a9c9ea45238cc2114c2b98522a217176433d910aa1ff471487f55df86121b3411c8f830c1a21543dc557d8cf655f46d8550984be4bc4a8490a4abbb087497855db87f2157c237540781ee501a877c349069a06d4877811ca80f48c42939406a6c715b49b18566abb3088496e55d784da0deaaeac03f011d574e01f80290206023a915d1352455574610f92dcab9f177cae6c6710bed572e06781e8ab93133434d4ed983663b62ae3c5a503a95716389818aab83009c00f8019070652e2ad6c6fd0e2954b6363857f09dd477e01c952c9d43010471c47db89e6477a3c5c0430fb6041c0a88376844b130c8be406fab8256b47504005850602f400880050f1a1cfc3c5806f259208942bd86650baa10048e655c38ce217faae0c1651d4156fe0b2815f1d3556f623183fc9f6f1acc7db55bb832e030c3a955b985b209e2adbc4b3084d56d67e7902904a64002ad9c5c501ae172283ed00520fa181c84855b1986e52f600d804e9d6712b41f5842f29793a86759815f1d4156be25694bcab5b058c7b44f119e223a140b08f0c9ed705940b18f6aa5fb4bf434d4b77843e086c5bb47b783aa1e243db55ab81c2044aad4c387031509c610782708413082430b824aab4f15240aa55a5896213a2ad1d1fd2461568605280b309d10da61878368ab3f06cc0a9559d836e048259acb3500da2bb298bc05b00b23a72774c4a3095a3ba2088c195262e04423f9c1251ce91d1e3f987469b57034c6d5559b807a08c411595998ce617da546cac51322073c5465597819e06a40f7559581a6112427692b709ca12c424b55938e2e17326dbc5df1b6d564610482d50491563e8bb803d2b1b029c025558b849e02c40905589819e07baac3c121023e0294ac2c017009d560e25c83f30851278600580111149120e2418292931b27840e781c9131927864f081c5150d2a46ac18ca513d207145485583ab062b2c0e18a26ab07073c0e48994a1c30b4c96a90e0a3d747ac8c585fc9a6710c46995581895e128c2d54685895e1a12a51c045008e0cda96ed2dd0d3e528a96ed2dd0db938a62bf8e28a33f467c34f869d282d55fe35e85690ada0feca6a4f3b8b0a04ec8da88389d2f3cec1408e96aafb11cc34a557ba15e142221ac4350db54f0e9e186529c7f122c71f55798c0e414aabbc65d0cce2cdaabac26b064546fe0d3806101ae46fa395c3ed006e1caaab9c20d049955c625592bcaadf127c28b92bcaadb) (ReplayFast.packedGroup 6 0x39c204bd63f1cfe12d474184b11cfa154c04b8773107604ec2c3815d0b3a071c8878e6a84d33a1c13480eb1cd20164160819d0e6239bc023837d0ea61154919872d004a193c74187a50c0e39ec7429583243a39f473f8553254d1e961c687311cde03b40758023001a4c1c7388d892545193e1be802518e239ecace87311cde181c02380eb1cd20164160819d24661cb41c68023064e4a8c9618e7086fb12b4254964284d3003413486d5024109a63008e8701d639a40ce838d0e6239bc02380ef01da0b0400b80231abe1b0c2ef93071ce20df40fd83630f4a2284134827b0c9e39f48f89311045e39b410e8c76a3e3009400e800d0936128c25684691cfe39ec67a8c368f4b016416080db0f4a47c43b9925f027e12b425485491cf6446473e530784f24afc1394731ac661cc297ac36104f14af6011824a8e63008c12442c185820adc011824905821cc474382cb25791cc616082b700461cc2935c59b1d051dde95f880706f90b0615b8e6f05923a1c3468e6f058239c415b802304f20b2474384bd1cfa130c741926b1cfe0b0473882c71cee036c1b083711cd2154c954877708aa4a9e93d8e78a4d70b24743800d096e4c1a90ec43b186d46ce189947d2919465e164851d0c0e4a9a871c4a3095a12a473f8e7b1cfa01946ce50dd801a047283cc4ad0c0e10522c4c5a5033239ec24f8e85089616247404fa99cf239ec1f5849f00920194215963f001a12ec7d48e870cf239ac068956f25de4c0c1688e6f1ce239dc30381972c1651327d4c4bb001a0b4cab746158c2a560a2cac6011d0a112c2ca4d7185be0344935482988920364029434385a648720ebd2f50825045e069805282231cb4951400d801a10ac08b8e7b0166029483c400da66e39fc006849d1cfa045c73d81111d02064622087ae822335c473793371cfe00342508e83037239dc0db8e67065a06b473581b321c658fc2d48129232e0442006d3371cfe06447d486791cd6003473b81b5036206e473390e31d0616940eb96371d021454414811283af594499b8e7f2c7e045c73d8d711cde064405281291d021104170961f1cda4524739400da66e39fcb1f8fa92ca219e473581171cf635c47378047032202cc05282c718421e240068e67036e3a0c2d2919703ae43741a15197814a02c41dd83bd060639ca1a1c1b706863a0a006cd711cde011c99b8e7f2c7e59440c882c723ba484408b8e7b065a090c0069197236604a47405651a66e39fcb1f81171cf635c473780b300ba016404d8e7d1cd20fcc0d781b10366399c73b8e832c8e145421084411d0158fe061934c9f53180408b8e7b23a2045c73d80b3084d045e08b964c882f10b46944117a66e39fc24f81171cce06bc7348059032235c47378047035239ac06181b51cee0b1c8ee91d9036e3a0c05980b10856593c7408513082e3ea4300963eac9f112c7424117822e3a04b1bc0a51afa3a1208bd34d0a2e4cdc73f84310b5204a408b88298eca20a429e5337ac9e3a1208bc1291ae239bc08b93372c6d593e224964d814a014ab20c20f04f158de1968e769adf11bc1b08d6eac6b03049a6c6791cd54cde0c881b5036206e473390e3266e3a0a95ed6311ced465e05980a521bb110483cd34d009d35c66b88e67014a02c402580192c6609226b8cd710162465c1244d71a0f2180433c8e6b014a3a1430b861b1d0e39ec6b8812900a6112c7404d71814a39e419386791cd658dc25683eb018610b46b884151cee1fec0d881b92212438c5bf8e82a0f30294058918904951cc6b20824a86873a0405280b10cf239ac02581290032399c73a87311cde0d0c12447319d0219e473581291cce06bc73480a5058e1cc474245898a2655c42c4883b0ff51cc673c80530886112473d8e7f01861cc26ddc3f50a1d35c60c882cb095a35c428e8e83036639a48718059236535c697a907900b6002c73884190c024642453c3270491048e0da812284cb035413247d7887a52f486e46799d0a593c73d86791d0e36ec9ad8e81114e12ac24f8e831cfe11243eb48a79cf2229c73786791d0e0824b1a92bd1ae21ff4733872d02360c9c194964d1cd9593e221932aac9b07d411e82531b7739d46dd8e72ac97180416a8e71008a51348ec8e850c3639ecb24c41907d639e2b23c1a1008a0cb496891dd241648440068242a5a3001c00492d0ac8b0adc16782d11cde39dc0fd832d254f090c3b092a6a0af03b482b56439cfa560c73d56418c2e3a12b1dd0b72c7155be06880b6a89b016c16191dca60f0aec1608e73260e39c288dd63d22365134739511bac763a0c88d8e7901a2030c24e935100963a0400b8d3310324764ab792771ccd58ee88d80c3093a169426a881923b2559c28993511d01513624e80c300920174104944d1d0606642d28805102a58eab1fc68f1d0d5136a2681950326399c6d98e68a89b0824024805d093a030c92f9305100a2054a2680c3093a3a0488d8d32a89b127402e844b223a39b4a268e7b2c7e16740298e79014a02a46cf927aa89b312c300861b289958fe24e88151cf2446c21684d484130adc15c82bb057e39c473782091d0d58f62168e78ac77127c88d84d4aadb1a4c7395353879239d28e8c4431d0943d621080a9009d386e255956d1d0535c64538e6f0576033c024935b1d0239e41f58e75065220dc0298e6d0056)))) (q (q (ReplayFast.packedGroup 6 0x3beb1a80111d0e08f473780971cce066c1b28e7b0582036c00680b505be0b6473b8e71065a0d8c0e384b9027e12ac2a4926a802308f473780971cce066c02c83651cf612b407780f5016a0d9473d823d1cde181c04b8e670336036c00682cd05a239c473b81fb2c8a0d8c19691970a2e22340088e831d021e34b1f91b51cfe4d1409f40f586ca39ec11e8e6f0c0e025c73380db003a003407a81ff017258fcb1a8251016e39fc739832d096a12c473b8e751d0639f41e48a6d110907fe1b28e7b095a08f473780971cce066c02c81ff01df03bc73941ff812e399c11e8e6f002239d41968e7701ea00341db401186ca39ec25680971cce066c1608059008a1d4c3ff92330e5a08f473786070482090cb16801103ea39cc20a8e6d08561e8207ac3651cf612b411e8e6f0c0e025c0998e670336016402282c101b63574193831501ea13c4128923324160904396851f2c5a090c0fa81ff0f2e0962128c3651cf6025c73380db003a003405c963f016e39fc25a84b11d06372473e423d80460e6c11e963526aa39ca11ec13307360944011845d05aa0b6c1678e711cee39cc11e84b888bb0e6c95e425186ca39ec04b801d0046003424d84ad09563a1c74182dd04a202dc18a80f50a0a1a421cdc02307360b6cb18824887373a141cd963f2c6a39fc4148e7287373a143088025002e00740118d5f073639cc8c69248873739dc74286171d0e11741b28e7b095a12e4738813906c24e0a09cc3651cf6025c73380590336036c160920b0a2e3a0428e8e83008a48cc22b925f236a37141cd81391cd60eec0ae85be89730d9473d80971cce01640cd80db0582482c28b8e810a3a3a0c022923308ae497c8da8d6906c623740ae8dc5077616fc735445d86ca39ec74384ad012e399c0cd8059008a0b0406d80250046003419382651ce658d4124959124be02d473891b506c604fc2a4846f1cfa4aa493543b787920eda1b2d1d1004a005c87a433f812e399c00e800d1ac2036473b92ef065a39ba17dc761254509961678023114d08f6193824c838f1dd422b87a70ee248440fd832d114208f417488dc812f025c00b958c81df58d430391492b75025e00e800d038e02dc04b8e6b21e20bec74382652ad9025e1b28e7b05f63a1c00e800d004a025c25784a321c63a0c73f8e73186e58ec67a9178812f03ac734819306ca39ec0778e7d012e1804ac140978e6239bc02380eb1cd20164160801d001a071c05b80b918421dcc0778e7d067e025c73b80db004a09041938d6f07710f762a4846e86cb0bec743833f003a00340e380b70172025c73b87311cde03ac73482c10c0e12b41ee40ef88ba39ec17d8e870952113c19f801d001a071c05b80b9012e39dc3988e6f01d639a407782c101b60094214860106ca2fac741445d85f63a1c3988e6f0c0e0cfc00e800d038e02dc05c80971cee1cc473780eb1cd20b0425283dd87ba064c9a643dd80b20904193892486cb011c02c819f04823084193877307720d84954433f803a00340e380b7012e39dc3988e6f05f63a1cb168e731cea0cfc1e4854c85f7071c74280ef01da357c785868e838f025c73b87311cde011c0758e6900b203b416080db002e00746ae80a909360f740e38e710ade12e473d82fb1d0e1e3c26184bd1cfe3a0c73e819f0aa658f41f78c2123ba1d4c3b991d908aa4aa409d85872ace117422c83650c06182428c42fbac5a39cc73a8d7b07920dec17d44b98e6239bc1ee81c71ce2126c02380eb1cd2016416084bf097213047418e7d1d0e067c2a9875308aa58bc44d456f87ba071c73880eb1cd203bc30e8e7b097e12e42608e830ade39f48cd8e868c3b187473f87311cde0f740e38e7103f6126c02380eb1cd2016416080db1aba191c74384c3097a3a0c73e819f0aa658f41f78c2123ba1d4c452877323b211543018609255204ecab3845d08b20d9428cc5190c924c2a323c1fb093603ac73482c1002e4ae4303879526221ffc0cf85871d060fbc25d8e7c8c3b0f740e38e71093602a404b8e770e6239bc0758e6905820074259878f096a39ec7438e830c0e067c98843dd812e39dc3988e6f01d603bcb1f82691cfe3a1c25a84b10ade0f74734963f1cfe12c473e84b51d06154c2598e870cf239ac0608e730c3a20a4315461d9cde58fc73f84b31cf6181c5a643ddac5a39cc1ee8e74838f025c73b81c71cea0cfc6c341c7893602a404b8e770e6239bc02380eb1cd201641608017184248cc8ee87730e5a47640e38e870c3a12e473d86070b0e004495c962d1ce64d4c1814587893602a42c3461d81d639a402c82c109361cc4737804718421dcc0e38e8723ba476405480db002e008c73e827906c24aa474184bf1cf6181c1f785878c8e10520e3c0db0046130c25e8e831cfa4bd4954409781d639a407680db00460e3404b85870ee6187426184bd1d0639f49548363038d187604b80ef01da357c30e8f0b1d09187634780968b0f025c13480eb1cd206743988e6f008e016407780ed0582357c6108587093e127473d8e7d0c3a560a2c3c09701d639a40ce805905821cc4737804704d2308400e800d09360df605b80d31cfd09a600e800d017258fc05b84b71cfd025e0758e69033a0e3407680db003a008c0068e8704d202e4b1f80b71cfe12cc25a84b11cf63a0c73e8553012e202c44b81c7a60e) (q (ReplayFast.packedGroup 6 0x552327ceb708f63e8a324c03f2851191e07281a702a91876064861b807e0222308c0fd025a1d9c904460987ee10922dfc21f28d5165635787488ac30dc42b0458b807a01422c4ce070bf5161e26786948adf197c8e5454da85a1dac1d080eb23220d4228fc1c301fa0a2228cc2f1268d130e1c4818889831994ae844b9804a006c08344ad979a133c5da449b80ca12ec8b244958afe3d22104c2091db63b0413e8ed288bb1c3c38983e0882b137424c43cf8d2640d21dcc3112a190ede35986c106950ebe38d83871c2d0e6e1c3837f02a50df636983659b660d2a1acc67509d10d0e1849220867f0a2c196c74f063d0bee32e94aa85bf19ec34a42d986220aba16ac6730bf90b0607b92fe855f0e0c70683591db25262134c1b90b31099633a83228103020424b42518cea1252120c6bf0d620d22106c38707c90826104900f05023f0a104c28304fe3ef20ffc0c31b1907ee2db81fe838f16cc875413f8cf62da208cc20d049500360068e8481df034c3eb400d827e3a1c0068e7b012f110c008d2b500360142006c13f1d0e04647398209022239fcb1f86791cd6025c7338195008a127c07a8e81089600343f9911d1cf239b4216801123ba47642ca80f28023016c4718e7104a639bc30b9190801b044473f86791cd6446c73e80971cce004400681c70a3a3a0c07780591cd2370c2b18ee922cd03be33c8e6b012e399c0888e7f2c7e0464739820901ea3a04225849f032a01148ee91d903f62674077911d1cde094c73641fb822258f473f41c78cf239ac04b8e67022239fcb1f81191ce6082424f8195038e58f4b1341c7823239cc10480971cce044473f849f0cf239ac0ca963f001658f40eb40f5893e065409484310a2e03d40059626827f046473981112c7103d6094843101e904e6221861b216a109a08cd61f1cf2044473f86791cd6110c73d858922363a0c7d48e7c8223112408b40f5832a145c0eb40f3893e10b415740ef893e014c02880a71cf2006421683eb0496180420a409780224372049c0d90685004601283651cf600447348093093612ac252849f1d0639f473f856308ce439426e811681274d3404980ef1d0e03d409c8e83027e071c04b8e670582036c00b819503f503be00b80ef223e39ca077c3651cf603cc737860702723a0c049813f038e025c73382c12c5a09040774093838e03cc73783651cf6025c73382c10126094474386072c8e39dc16882d71ce639c4b1691ed0f2a1ffc9278e78812702d40e380f31cde04e474183651cf6025c73380db012658fcb1a8e7f1ce60cfc16982cd02323a1c73887630c0e0442128c1c701e639bc04b8e670582036c16f82d91cee39c40d0832d265109060ca934c838f0d9473d80971cce145c7408017038d08f62b1859a81e704e474180f305aa39c416e8e8700b60b041678e732c6a025c733804505b639dc0d0875308aa08f405a800d0b3508f60088e6906ca39ec2a48563112e39f2079c0111cd203cc0128017003a008c6af8249049646b43088e8483ff12eca48413f803a003405c963f016e12d473f4139804604e4737813f05b6229c09c8e6f027e0b6c04b8e6703460d9473d851d002239a416080db03fe482c02d8e7106e24e0a0ffc023047904fe09c8e6f004639dc09f81ff2c6a39cc167823d84a2180412541ff9cee0d9473d80db012e399c09f81a30a3a0b044ab920a827f04e473782651ce658d419380971cce068c1b28e7b0a3a008c126964b049104e604b8e6702720cb411e8e76827304e473983651cf604fc743860703fe025c73381a30a3a0b0406d825125a2482a11ec1391ce60d9473d813f1d0e181c0ff800d064e0edc73a41ff86ca39ec04b8e6701b60b341688e711cee0cb417d8b7e827f04e473980971cce068c1b28e7b0a3a004473482c101b60034169826901ea482c09f8327065a39ac73b83cf01aa0ebc0a381e681eb004473480250046016c02e8e7101ea39f209fc1391ce60b4c13480971cce068c1b28e7b0a3a0b0406d90df24161fcc1968d711ced04e604b8e6703460d9473d851d0582036c00b96350cf239ac09f8e87027207ee86f81291d02071eb2780508273008c02d8e71027256e209fd635012e399c0d183651cf6147416086072c5a03ba09cc0111cd20d9473d80971cce036c1b083711cee0cb45bf858b1b8d03d625e827902a211ba077cdd113c21062008c3651cf6025c7338045058201640cd80111ce604e4b1a860101de3a0c28e84ab0ea61ffcb2440ef81ea39dc0088e7301de0d9473d8e1b01ea39dc00e80111ce603bc006963503f602dc04b8e670336016402282c101b6497c8da81ff064e0ee41b081c7027d07fe02c823d1cde025c733819b002239ccb1a81390c02452473683651cf60b0406d920b0a2e3a0488e8e8481eb0044739823d1cde025c733832d01e900460088e87003a003416982692ade07ee0088e87012e399c0cd805906ca39ec02282c1093612f426184b70ea639f47418e7f0ffe07fa09cc0111d0e025c733819b00b20d9473d8045058239ccb1a81fb0ea61ffc09c84bd098612dc73e8e831cfe07fe1f7851d2c7a104a09cc00d00223a1c73980ef003a04e20fdce7301de0044743801d001a126c09cc721016d03d60779635004603d425c813925ea39c20e3c5490d2103d61b28e7b003a003424d849f06f9) (ReplayFast.packedGroup 6 0x170a97ac0851cae4b94aa291bf03194bce33a93fca5df087c2e8830928864eda976c675010a0aca971c6f719b14b46047803f0a1d40ee81d91428bf319042fc4cc38632041a4f9c9f319854b3e2a085c89cd709b40428e6b07f236d2735c3831cd600a41b89514a59b543c0c750cf8df2433a961c05f2af546561b89194a57b09149d55057a0ae0472920c5d924814ae61f59554a56b0c24956c0f726254aa68288ffd0c0e41a2953c66b246547be38d838723dd4a8e32e8d84a3cb19848f24fcd9f0a3f342d28fc8a50b19ec2a6526587064c22070c0e124c949ae2a48466a4cb152409d525b8ce64352855c38f29ee42aa924c6c52491493e42687bb2bda4c7a924c65d0cf62672919c6f92a7d3ef61848fbca4430e2404286750569486e1c4867327bd482e37b92f6a07716dc9674efda0763d1a16fc65d05bd077e0ef8efc9b7313f43e343739b7203ac83d81af1cb109c6361837304e147e636286c9160518b635f86b50d761b0431692ad2c2547c67df86e91f8147b63389324a3a318e42a1948f0dd5131e33e84c70d2911fe33d847f0d29461e359928c9ec7194490d4f019dc205947cf43f19ec63ec478083f11e41425e7d885a9212d3ae613e8eb8a05b187c2c54fab890200c421683eb01e6578420341d78a2e589c00581d69d4f015c02e8ea68abf157c25d93b8903b0ef4814464f87020dd224ec64f1f5501ce24e847709aa20740394ecd80b6015c02e8ecc9ec30bc41778a349eb742bc2874f5585de2b92792c5170a2a40b2784c6fd0d863a5628285030051188683486932049056e7aa8f611d2a3c947848f6302b63d6a30fc03d0096029c8b982010c42185c30f959a8c43461c09c8620a30f563c01e804b014e45cc10091870461188601e804b014e45cc10086212b35472e33a8414a0ff407c28b8f3c8947127c251849d20fd2c9e57882ef164d471601e8230a36f363c05a9100a33717340d685c48d5b087ca1786aca2171b148855197808208c28c6c57728cd3d9e29992249e4f1bec63f4beb81522faa791cf230326066c7934f239ece3c8a8c3c63526d1459625e8468a2b7018c9c8436f83620dbcb11447f88fe11cc329514fa3f21b6a6eed15d1bba0bea8a4d1491f5a16847d751498b463eba89bd06f2af2400281cc3b12071446e17e9022a203036427649f3997e333c29689f29d97016c02b8ecaa1eb471412c4e13a71e15e47094cc3997e283c66185371a2543c60d984bb22d2009497950eb810a19d439c4d51aa222f4c3318d50a1c7085491450ddaabe48c285ec3f70c6142d62808106a13f142435e8e4aa06b03f481a508d8cca46ea81ad13722b5403e17894589f7b1b249894fa9899e1a6a7b5c3c524b61f8435092cc9d6f3dac75b815f1d593d2631a92ec9e173f2c81282531ff93ba62ef82d487671c4425983b29da7197cae84ec18cca1d1a246c21f091937261db82db1b9129f653e91b698b331642bc8a749d0f2dac1788cae86d30e3c1b44e858616087c7334e838cca2cca740cdab093139fe32f8cfe9947197456c4a298cca197451449fd8cca27f2541c6c918210b0e16382c31fdd279e4f38ca3158e070c511498993122a0c0e78a98824703b40914e7d8d9e31022a6c66929b90c5618a854c81eb030c07a4e7b8cc654123edc5730fb539460118e509cf30e1c9d745c38bd6170a119c5eb04650e9629f83a49cef1294971410981b2042273ac71b2bc9105e24f84169c7f12c471f4e738a2655c26bcc15f2ac900860108d788c3b060430e4e71888e54f2323c1770c8d39be02b93169cdb06bc8c34e6b8706541a734c3852a61399e32f95009ca706b408e4e51802e4a120cec19d24c9386e3319502943719b49c34a05940a286a6bcc0151af1382e2bb8e0a9c2f0c4ca4640c981924d2a706c043229d37460cd95aa970704a45c14dc98d664dc26e3c5410e2e1712304c6b10d7e1adc3044dc5820a040c9af4a8f85b6093a4f3c9e7038a073c54749e7a7fe279a6e1d38b274536362d5916b0aad358e3628d629b1315dcb0e4d8785c635ee262869a9ae31b9c372909e9adf0e3c5364d698646358633a92aa9abf0b8c1064d5d8a86455a610d0eb096a2fae052859889cf06b427345878cce161a0e0c1c103492dfe122821294a713145294a6d861e21fa529c5412b2527862a0850a875f1c6c1c38e53075d267688086dc91c7177c72548dd8ae6491a086c6751bf1042e086810b234d229e29993da914b18cc92e48a19ab219ec6ad44b788c6125a084c4b709d9001612981f5008e00bc02b878d000a1cfc391810925920c342bd866701f6440a0f7c06d0af642f414940d581aa07ba44dc10f0c21225ea208e50911b51048954885843e510498f48558af2294a1a6c34b069a0b6c08c483b8a82445a414c2f12051202e2bb84cf1b251d1e10f87d6880b00c4202874700e11f5e441870710a21f0c3eb47f38cda088442687bb0faf57b42f847a7843e2b923d2c52b2629061e0c78187070654623cbc44509c91e5609590e88d5b174436586ac891b0c2c24645218d96207c42a852080cf019c13f8fb887ef0fdc2104775819202323b9c71b1bd11dc625585a30a26104caf5853c8b0b129c2d185848ecf02cc8464761831600fc0c44731808601040c6472d91021a8c2f747218bee178439c468f8cd619846a9467981ca))) (q (ReplayFast.packedGroup 6 0x322a11dd3c1193d028636486db111221343dd823f111e1cd442f888713362384590865d0ba64bc4944823b04462c6c23f80a0a4d328ec9b8517b820a040c703513d933244f44cb50c1869e392c08281032c1e381a858c5791b0940fe3dd83092871361e58d864b163108fe11f8b2128622e5a11fcae125e102862e987c50d921bdc18492f90142528c11f8b1c97ef361c91047e38fc6555a492cbf722ba197433d8ddd111e096c39a92690559207656c920d14611ece2ba85731555104626882de860319ec2c342f39b6211d416f423b8cbe08ea0e6c1cd0f6508ee86085d3037f08541b6412f824241ec492923b035202c4052903f1f3e130c180881c808f043c85888870f8a35bc4488737111e1cd442d86c90bb21044942910b0cf6492430682f3008e08ec8bd81bf025d229eac388a6a78751d44a246818cc657ca208c5d90d021044305539da15e09b49625345a68a4b7a0a0c8890f76221ca19887f241103b608f812101da05024efd2df25f60d0c10a80f7069e277a9a2c87f25f54af63308a5495475454551498f931e50349ce8c9e9a1b10941fa8508829b3574686401d803a05320efc38503bd39f63638e7ca48314ac9a2510b8cba442a699c0c31a6547860619240a2771c6c89d51958bce4af2728c1b1232900960128e509d4f1784ae6434580b23a9a091c345024546f68f0801702b21c3437f86fd00723cee01d92cc9b1b15c46c6410b808a042a52dc6f723790df61a9837c919319749e1419f833e3cea390ca5b1191161633887208adf1bdc2b743438d920d0a033c2e300cd0bd60cc858483ff06640ff40c181820bd2291c5730a454a4602f95d29a67127c69952418332571a395c05d0e55480e37d920298634a44afe4bbb8d9649022f7c6e1110e1f14aec85ef17352e1e332865d186121fe01987c50612528c37b887e86db4bb41b695448bdf26dc1198b79177635bc5c343ff87fe17542f75325a64a06f42db8d8318fa33fc70195a18ae634e2545c38f170d263e545898f039e2b0aacdc4cd2159563e37088890f761bdc536c5d314d951ae8259053085a418aa17c01b285d39369b1846901663934a35558d92863612abccad10aea34c2ab8ca810aea31caab7d5ff0ae215d45655505a96e361255cc575248d13de2b88579157108fe27b823ea977361492385838d8e1b242c18539138133bea5d95050af633baab6c3292bdd55960f1952901ca56a2aafc53f06b60eba5f6c53f2a62229a527c6fb0dee2fb243fc0f9047d1e3669b8a4e8bbb33e427ac57b15a108fe3e2810f10fe0cdc0fa82c7047e1e3439185dd09ea1cbaaaac5e50836140cade553f8e1e1c441564305a5f64b7c07b82150a1e1af42fd42a185420c12a98c11f24761404285552d8cea1264248808300fa118451795fc9c9319c472455158ae22a9295dc57b0aea2cba535ca6b2a2a14448ab80f725f654b495d551594d6149ca8a92fb143e03f45614a6b984e15e4535552d8af215d469355158ae215e455c8a6b2a23388c07b92fa982f1b1c3648c16aa1b010c28854b9820e3d6a0a6c381004a005ca5c940304d6053405b55078df61bdc589518d9a8a14e45164c2382a2308a631cbb70aee2f3a566cc750aee317a532ca650af215ec6044a3da31a2cc42bc8a3c94b7296c56649d398c614cc4e94a6594ca15dc5345505a9762b1aa38c6f7187d332e2bd9470996f332c2bb8cb696472d8c5818aed162244f45915503953e15ec65e55018d22172a5d4c65d0cd22ea289ec25f227953de0f18322a9bb1bec37b8b868b13040c0828588a9571c6c869548f8bf61af4284434dab9a47b4071c6b10d7e1adc35e834d01c6047405881b5291d52a637b8b68a94b1b145eb5499859e368aa48c0a7016a13aa30fc61f0bf51a36123868ca91f178c1258240a91b2a340e181c9144151f62c585fe9c93392428454738afe3512073c5e901cd08be013801b045d256e2bd895a82330edc08c546b9c0212ec9b1c4fd26c5519e5688bd500da33e2a2cc807285a053c72c544d8dfa13f436154418d1e33e21d6c3ab075a02daa1bc46d285f020c39c477786221ddaa14c599036615b23bbc3650eed465e156919705614ffe29d8cc4a7a34f44a528d14a7a314aca545315a16e4c5405b462b86220e849e8942c85a70b4c31541ef8cde07ba9fec4ff18e14f6e3339232a77336cc1a853b7848a54926f5c6fb27e655842b880f71c463262658c6671bd52a5e37b8d52952732c45498a96a75f33342bb8cb8a07740ec70153ab87123146042818a989b31442bb8c4ca7231c6c0f1820c875f078c8f483af1ce94e3e62a838f1805083e1078276a70f4f3c1a8455d8af2491a0b8c1710ab94dc62a38f9a91370714296889aa6ab03f49e34cb18aea15ec6584a938ae62a4a539ca730af23142659d3550af615e46595355953215dc5495353ab42172a307c6170c1e43ba0f3c0a90166079a65ac6670cca32d270dc30b1c354b36966818ca69b459cad4534b9c7217322d7c57f0b5d361e6c392e4a68f50cc904821501ee4cda536d3a925f10f061c781cf078229b29a2c5712a594cde72b94372441331e6658571198d4bb61c492eca17b1af436090bca65354640c45325a56e063a98bc1b128e54c560f285cc8197032c0464e138266384a988c85f10ad4c2e0e492daa613070c1e252f7821a) (q (ReplayFast.packedGroup 6 0x19748584317862e09b488a8b1f0cf10e563388393a5d2570a11dc4fd24aa3802023c047072608ec4e4853318310e4e11d83930dee011c29389c10d8e455c4e1865d072a2ae44c143958476011c1c989c10a5e26f429589c50a4e19748ab89c30d8e1bdc1d288dd137d0e4e1c98047047614e429d85330dee149c5338bfd182a251407b9157182615d432e93c68727011c293823b0a6614ec29c8c150dee2ff41d28511180a455c07b8661182615cc9e3438fa67a4f1a199c6630cc226ba187c65d23e508ee02381418d921b7444487bb0a4e4cf49044047808e30fc0238a310282011c36486db11121eec40e41418476050436486db11261fa444387c511121f2c3dd8047061e50cc1c7833328622a2a1c7caef21562c4a187c6c90db622243dd8141008e50cc10a830f241203dc1a7823b11261fa444586d906ba0c8c81d8bb3071e0da659b9233169d0c3e11d86c90db622243dd80470bde2d74a188bd084771b2436d88890f7650cc10a83690d921b6c44487bb008e08ec0978d528477050436486db11121eec44987e9268e1b641ae804726da482407b838911162cdc9198b4f09fa450c6e1857716862d545f6932482831b2436d88890f76011c592814128622e6a0a0c0470d921b6c44487bb08ea2c9436486db11121eec653812f843e50ca023c047139604bc023814116122df4370888f0f3a0ba410d825882832bdc5b6821b0dc2223c3ce944a825f04bc0a080470dc2224439b8a71038603f4098412f8282011c57b8a6301fa04bc5fa86730dc2526c9128889042a2f7cb01838117e6238c49241418cba08ec0a086e1111e1cd444487bb008e0e4c18794f5098a4b946084393847605040238b0905e253d492484cd18765574601430f95f6502c57a90e317ed08ee0238b87047604bc61a423b8dc2223c39a8889109a1bdc58085d3263608549f38bf715f6192c2bb857315f22bfc9bd8afc8283011c5fc412f8ba6197c10f931a808f04bc11d80470d921b6c44481410cba1b2436d88930fd2221c3e2888f0e6a22243dd888b0dee0c3c44089a905e20f140b39208861f197436486f7115625fc45492db0666376c17894f50b4e030c1ca8393061e1a5a0a0c9872c06277a097c23b025e20a436486db11261fa444487bb02820bc4984943114c1050636486db11121eec90686c90db63d844639249028228fa414c047047604bc41486d913c619cc43f85df274a014243fc64128f920a636c835d0cba1b2436d88930fd2223c42d88890f7620a443f82f129ea4c2496d81cf131250cc90484cd042a03dc1a78aa490ff07ac36c92689053557441482f129f24c2454692da905307ac51d8f9b08963e7a1dfc1c5172908ee02386c90db622243dd823b105221fc1df943113750efe0ae86c90db6224c3f4888f0e6a22bc89e88ad132e0c8c99882ef0a9a42b42ce83bf018619fc33e839516e521fe32e86c90db6224c3f4888f10b622243dd89a929f253d4516955d13ea13349a38a02905308ec4f443338d9250cc8aa8253066508fe1758b908477011c36486db11261fa444487bb0db20d74097823b047e0e3e178943324124b6c10a80f7024a2514aa482fd2b0e3cf211fc6c90db6011c09795f5111e1cd444487bb110e50cc904821501ee0d3c1c7823f10fe15cc711882890ff239443f8b2c90532cf44738140871f22243dd847486d30da4904423b825e011c36486db11261fa444487bb04760bc41df83c5071e073c23a832328622e1223ad433241208541b4c0f72a910c16a05832284771b2436d80470db20d7409788890f7650cc904821501ee552419182fd04761b642a388a71eaa409211fd28526e60b7c23a8ae284771b2436d88890dee0c1481f86350bb22c8a097c047025e1b2436d888711121eec447885b047619743e28735061250c4904943301ee08544a2834f2a922e345c88b8f021e133419b82530d3508ee36488e1241203dc4a28b19163a2eec9a2412f808e1b2436d88890f7657d4904943301ee08541a78e23192d011eac7812f008e28ac47486c90db6224c3f488890f7608ec178930915a108ee9068a44825f563c11f815d008e167436486db11261fa44478735025e28a411d88c111860bc4a7a92db0d2e0efc0cb80c30cfe0c3e33e8b72825f011c11f958f0d921b6c44987e9110e1f1444487cb0f76222c36c835d061e0e94321812f1e96043c5a08829268e0bf2187cb1b061e0bc4b1583be861f2c3c599830f071e0da46c192311ade4f6c53e4b1b87062d8490492db01ee06f4535d335031d278e36486db11121eec9e1423f808e08fc474c9e30db20d746498bed021e190cac38f4a847f011c36486db1112213497882150ba6197c42f87bb047e0db410f86c90db6222442685d30dee361c97c84f11be1028615993f10569011e02386c90dee0284535921481431b641ae8ed303d628ec7cf8f9b0896190a023c0a1008e23a2536c053256e4a3ca7e48e98d921b6c44987e90dee28a411d91f32ba2287ca7a847f8b4e4b6a11dc6c90db622243dd86f714da268a023c04701421b2436d88930fd2197417883c5039e57446a040478142563c36486db11d22d04023814081431b2436d8889109a028411d93c113c508ee05086c90db62224426823b0f7608fc443881f0dee563c649865d241237aca73951b01ee311c64c8e252782) (ReplayFast.packedGroup 6 0x14d49718cb3134e2fec57b8d92934f14d465992e3174247ca065d13d09ca269c3818e2d01962dbc5ba8c0914d2300410d84cd00da3af25b7c5270d921b7444487bb2862531c5b74703a27a2ecc72e89a709ca1c0c6934e5d934e44f43348e5ca0631b2490f943098531b143648c289cbb1b848ac91549c5b269c89e8e2d1766349c72e8b6fa06214d49718cb323e62dba818ca5916ea2ebc2bd86c9261a47cc07b86f922862f0272ec6d905d6086c1ad8fbe9a4f139437088890f7645548b5903109a239746938d84a2d729645ba8ba7175e15eca1284cd1cb938b689e84e5134e149c37088890f762ecc8aa8703a2d6149c37088890f76455481884d11c5a1c0c693ca650d92349a716c5270db236141ad8e2ca2d744f45e75155843650c4532895896471334a754af99c462d3a4d3d13d193e28f436c835b1646269c97191f315f12c8e64f84e5147a36148188b231c5907960f28052a27b44f44a28df10a02454e01d8106a27b587c89e514784363db289ec6d906b6011c85bc71b2157014c94780cf11820fa2726c4b91c99428e32e8667207d22a6445923311121bdcb0188a9108d339e53b852f15252e6e6738b9b108d332e1798ccaa07f2aa4606920d1401305642386f719fd2e863338669182a2e82818d2e3196636127b6cb3b24662d427b0cbdf0c36029c13c46579cea111432b4bb7976e324467d928519fd26de8c894e086670ccc4db4f558c8217ea72ac71b2b59316637183c906e929ee53d8c5897eb292c2ba8b50970319a43338b80973b3954966804117e92c9e5ce8b269e1333d424c421384261b0a688c06300be028c056960689c7138c9474213842642ba684cd111a113a0638993351d010ac699a81cb05613a0ea488d8e94471dd49b785cc94430a649c849c59446288468e89c4973b0bc45ce428d851a544ca61428baa260a2a4cec66913391f1ea428c050f8d2c7e58f81549cab1cc4a644e25ab223cd26f5d377041920963678824854301041504ddd8cce33aa672cce527f1370e33d8453099e23225cec2eb173936a63338e8293a710043d149cf939e274a6c3c6690cca2baa6c1c0f714ad28d651a857915d1351e2e985d916b53476a5f944729f130e685b85cc904b2094a7349cf8a7214ac4e746cd8d9a306c3658c388d9b1b343678d1c94af388c52b4d27a162376c2bb8a549a23548c4d98533177126864d08cf78a7214ac4cf49a1967e14cc4d041e9a6ee093c16d81e899cb15c42bb8b2e89c7492c271804a999f0bbc56f499d85d626720f4c1e907c932ee0598152994f19a43338bb4915734442998a2289ef13dc4554c9f8cd2199c5714ad795ae15e46a34c998ba61cba43ac66910e9325e32e935c9927297c2bc8bcc991753fc66d4c87959e15e469f4c61a28e220262bd53d28d5311e171941e810f00640434c19a7d63db40c54afda4ee4d4a1dacf6d2a4e4d4c1da4aa589a2133455246498c3a19242e649eb95fa27aa58ccb1906ed28ee0e78c1893a30b7c8b59372930b28ec29989d10aea261260fc4cf26ad30660e18a58982b14d45d74c13a22a06c433c4c05816209cc0d8c37503624452271c4e30b990ece1d9842697fb41ecace8e0097ef504424b4bf5a59a022c052916697e72e1433d94c097db006c01380651e1211aa5c2cb851a892f96a6d8d4897bf57e415649efa14627ba5ebc6670cca33da5e8c7170ddd27f633389fc973715d45cac57919c92796a4689e4972322848364b8fa4a234c25c6c67b1a9d2e1ea6f8568970b34d42bf8d1e88bf22845b690a087fb117c1fe4b6d9a9634ec2bf8d24969314cc29c8cde968715fc6714b41ac820aaa59ed031200e094c7f04b2d8d0e2cb257bcaf717f52cb69b5906e964b01b48a94b2389a2133459849a79646269c29a89a0964714ec29b8b569637177c07149ef9976133c66749eb93d6133c4f74b199b660d1a57ec4d1099a27ea57bc4cf1801283e2ef90d90e1617da4f9ca0f13e52ae6284960f215d283e65f8a0e956f418c82584811dc1186600d842487ef18641fb41e9814e02c40f44295852a5342512c4b50b91283e51285370a52283a512ca250a62344a550cd4b038a2b6a275c10f1859035e06b84ea95170fa41f18e5505a236a2544c6fd24312a1666b8bd72b3633ea53ec1051c4529e6b07939e94eb29d46748575155529de66e85751541295e52b834e8b8f1a442e34a758ae615ec5604a678aee15cc2bd8ab694af583c338948b0e7201047ad95f7010e02a4066846f2251291668d85331455290e29d852f141128ee53b857518c128a6514857b0ae6295a514ca550aea2eb24f1c9e30af615cc53c49e398ae15d453a49df8d8e52042ba85731541237646e8c870aea2a124e0c5750ae62a924deca430aea2d224ddd0db26be46b21c8c261072126263338c0c930f48a45f249838dee4a8a411c823183d1cb636e888911162134396497f80c6017c8e44943829655fa492c4cf0cce161c6c490cb0d36560415f8199230523a6031805f056506fe2e981bf25e123963318d8491bb15ec2b98a88918f114c3d148c38aee491a3d1ce2727f6375416287a291831c4caa348ada3b6250a455cd270aea2b0a454c577156d229e36c864090ff13cca2148298ce61c7486a481d84b6377218bc381062d1a0637b85d326b21cba325c6f70d0117be32e884688eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c30d954883bb52dca3281dc8c8f29a4188837f285a26dc6d983510d661ac42fe870f07ca143c88781a70c8e12e44d74985a2ae4f3c3a883508c9319cc12082d48a6b1daca1691910a6909de188876b23222c620eecbb3108d00560f280250e3609dc29381dd074e0ea44a2916d1be229a435986bd0d82140400a41dd84ee149c38d81e5004a45b46f891570d661af436082d503ba4bac95791a3262a166c167953b07b243ba0eec1e51be21af416a8bb30d6609dc293894501ee455c534802503ba52dca3f92472b462612199c65d0cce280213bc71b03ca009429f894522da37c453486b30d7a1b042808277074e0ea400ac107003200549378c39079643ba13bc1e51be21af416a853f22ae1c6c012827725d64abc8d193150b360b3ca9d83d91f6d09de0f28df10d7a0b5428086b30e3614fc4a2864922ae29a401281dd020e006413b8332949b369400b8bde862b0b542f193be83bb1c6c1bf942d062a0f940ee815483cb079429389cba51e14424e4c0171e751176362845d28dd271e188837f07421dac4038b1883cb587c0f249c5976654124d7c59908d2381229ad3cf068d11767d48d44886b0f8c38985fd0bfe09068f5824083cb07941c384350ce614d221ac1e5004a117421a83230db2177c1b993f70e16083c2c489298a8e208e28881052af50dce5d98372886b1b542ef91ef27220ce41d083a9289a477c21a41e588ba177c16a81e48e071c6ca804373a3b624a4ac641e5804a11741b994b703ca2ecc4e241e5a16e1c6c012845d0bbe0dcca5b8bb30daa4b9c38981e507ca0ce4a268d8513c628a44ef914f04362fd22c4c31316fd083e36a880704ea04f410780b521790dce36a831107421daca16880706e6431222ec45d070e162433982ad00c6270a2c4c45d0db21c0c19194b717661b843208889108e22b42c44703a3d219042c4cf550d7a1624287445d8db2208c36c80250e0611744d789c6937f133467d49af8e3642ac381c0250db21c0c4d789c706fe26fa4e3cbb3296e2716a328d84937f0c441d0942d136e4cb49c349af8d623d52381c6d90c821c0c389947c8e072ecc38189af0e0639347114703804a1c6c1d081e507c90ccea3f8ebf296e28a49238703170254dc19949afa8fe52dc53a92468bf33dbc93b834688bb0dfc1d0944908ba1ac42fc4983a94a376a411c67327ed10d60f1956526990ebe0db8e0085832b5454f8ab51556133420684348197078c38d8387151500960658047058200944c194710a7226bc4118847248e2224a57955d075d26be06580470582260c8fd89c2828319cc37f8140858300940658539135e0c8c52782c110460e3e6c28527071d0b0601280cb135e0c8c5278539138a29a4a5d91571c4652bc4df85270581271627e86d9294126fe5f0857717cd26be01286d90196011c4df955f28e214e46088bf1135e0c2c2b98c251c4603dca029312937f032c012940518221b7444593db184a152c81d8307255926be6c28c030a76272a4d2c5771c750ebe85386e08283271486a402582820ebc01286c90dba22246729577108e22a637c86f7169d009645480cb004a011c1c48a892c2e26bc4d282d4931319744c449af829655fc16a48a9875e050406588a90d922ecc19194a719ca491a4d3c9a70aee15c45d648a98d9222a436e43af819626bc29380472ab60eba4d7c0cb135e260c02349af8d920504a888bb30db6222c7b648c3ab4233fa454c8890f7651d471141418282032c4d789bf118622a492d89c5ac2e270e16a917b2a91230e36486db111640c45d9832329ba269c4618bad0ae2491a4dfc6c9137e149c95a9142937f476c0658a7d004a381c4d782d5176640c419194dd0d92318c92349af8196011c36c955f06b6587c8f749a7978248cc5d749a58ce6178c703807f1cd126263338c5a930719cca5588a98d6e0b52381d2bd14b914e632e898883d319743338aa88197032c534913d03d2149c8ab88a90e0614e44c182d50b9e270c4e389bf1b8627224c1c1e9227a032c4548a690a4e455c6038a65176652bc92348a98d92260c0f4852722ae1b7444487bb11521b2436e88890f7650c45d98a291786491a4c1c1e90a4e032c534913d23f21b7444489af0f76269c454c2d50d7a554a0f4c0cb14d244f436c81e90ce60b542ff86bd0d6e1ac4ab989a515ee0b8c3708889111e1eec39a89c514ca22a44c18c0d21463ea2454c8a918112716370888f0e6a22243dd89c5149a197468e8fa913fe0d0c5534a4da07e28f63338fa8938b27141a18ac51a3a2b1a4d2c6e1111226944d7cafb146e580c58249a5a27a1b8444487bb147a428ca658a47068626920f4d13d0196293436486db1112269c3dd8a550e261c3c5d98a69008e1b648aa8af9135e07a257cd15714522f0c6c241e986b607a422595b494d318d4a674a4d97661b8444487bb14d245545bc8a4d2c062dc2534cadd15fe28dc3258b0494ab032c7a485fd0d7a1adc35895730bfe44f436c86c90db622244d38af7135f0b8c36486db111e1cd444487bb176629a48aa869b099e29541a189ae95ef112c1ad8f0a94d31eec8aa8bcb14b2580c5d749a78f761b245d98a3d2412491c07b86f90dee2be2381cc09185230ac38186dc915329a4b018c2a8e07198445440cb819619cc36c93f68a6b4adc15a40cba27a1c0c71682e30196) (ReplayFast.packedGroup 6 0x6640e64013843e004c2e98ba28027087ca2296011a9225cc4ba84cf25060dcc51886e1263643ec07c80ff111e1a7c2ea85d705ce1cd427780130b0e1f7434243db99f22a5c6a0946307b513062e9865f263511761e3801508ba519459d94a916b21a3c286445d802a1174ae8868f1cfd1176a328cf9152e35041edc68f1a790f1e046845d078e0f6c2608b1716d226a42e98b470d8e1b7c2a5c8892a96221a1e3c3c708b9146672392468983130422e43c78cca574459d94a9149615ec9e38d8501ee25141e3445d811a005428c83db18ee28ac68d86df11121eec22e4519802a33e43478a970bba4f74923450da7e62d1a22ed23101ee4cd4a9443db8db20eacaaf961f272247bc1d0835a876b374cae243ab8e364aac1d08a210ed50dcea5688aa86d33b642cc408d802a02345d895d92ba22bca046c01517622d845ea821b011a3504a3183aa811b00545d88bd516c202341b4853f2276131417592fd0d361a841b9887086d328ac67c8bd517620da4669408d802a2f545b0821b176217740468d41075734dc4ac408d802a1774a338ad117aa2d8410d8bb1011a359c9aa8a2a86e71eec7c1408da6de1dd4aea808d1c461c0a1b4c53b16450aa63b5942d02a25162123c22115d906a61c395ac802b038c7748014804b0e24544401581c629a41e380e3004a1b6400a835f1766177c370888911161eec1b9949505520eac2fe870b0e1e2e9436a85df21b243bc2808247076a0d2c08e81a915f90aa601280e30daa1b6400a835f0bbe1bfc18890ef0eee0e3486c84ff08da201c37088930fd2222c5d994cf0c1e0f6c15491471f8d0aa65d982a9246a0da21edc6e111162ecc7b68519173d0dce27e8241a51e143a0f2c2f1199d038e071801503ca09041c49401138509060f280150db2090468482fd06be2684175821b1f7d09060f280e3064600541b982770bf61b641af82fd0dc2223c39a88890f76222c5d98323296e09041d59157176e1e5c2bb8c6329b2408c23e901c876f381ca2643ab9b0a31b44d390f919c90aa66469233193507960718015004a1b640f2853f128a37c48b6810502060d7c35986bd0d8243bc16a85fd100e1c3c38983ab07b60edc6e482a9011630621edd27324ee17221d5c021289206c488a83ab02ee30e20f2c0e3002a079468889c283cb00940718015176651fc36e8889111e222c42f873507b61434a5b924708ba51fc5d994b7248e1b7444787351112217c71180f7176e152c17981e48a97489463e450da8fe1b7444787351112217c4458bb30622152ca4a924708bb230c5db82f327b634d221bc31127720dda1edc3db106234849b5854c80e702fc03943db8a76330429783da886b28942e642c1807e3d82071c2c10a4e10dca3f86dd1112038c8ab9495248e299c21a40e38a4e005401286d90cb617f435e850d06be038a21bc2c10a4e0054a3f86dd111e224c39a87e90c8e11746f891570d7a525416a85fd248e28a4387843688bb0b04323947f0a4e192422e86f7248e455c6734649a8fe1b74447885b111226b437b9603248e540c55a8bbb15a9191e32d8647273637c2323c6670cba1176670852f19710b0637088890582117432394651829191e00a86d9004a196c5d985fd06be2c6caa4445d85821b84444885f111e1cd4a3f866708ba1bdc6658d8488bb33bc9d18ddb01ee0ea671194948583005437088930fd2223c39a82c10a7e37c48ab86bd28fe525416a85fd17661c3c6ed83a9086f27c446e42c18dc2223c42d82c119fe338c67d8bbb19790b06a3f86e11112217c44787350cce10dcb0182c12afa2b5221bc6e1111e20046918d5719b210342668436886b2e6c55143db9362566c4fb43c7878e14cc29789f4878f4ffc50843a994522f0c4c143a78df61bdc633424589e655320f2ca85195500560f28a69002905061228350802b00541d386730282270c00f805f1cd10e9e0f28015004a0f1c1c683a707420ea4a3f83db27a2090436d9483111213f45c387cb0266554456643db8e36078c8f483d58a7e30e21e3c1e5002a0f548d192eb255e09dc2fd83db27a2079401283d525d6005495791a304ee17ec1ed83230bfa1c3c120845d078e10d222ec323255e0e1c1ec845d01ee186e994850e88bb489456643db8a7e4c3c32b43d5802a4e449e8801527220c8c1c38241115a09dc2fe870f07ca07641e3d483062b13f47118dad170d09de35e917b0a1d09065d983232a0900560f28a69004a09041d083a704ee0f241e380150ce60b542ff91eb0d7a1adc35f86b12c82293200ac27705c6009412083a1002a117213bc02504820e8400a827728fe07760ee922e84ef19cc1c283150559090600a81e5004a29a41ed8527291e09dc1ea864904824abc387871326020f8a1eac27705c607941ed852714d2005401283d50c8e117433982d505f21af42f1850d0c3639a222ecbb303ba21c4444845d0db9191e188942d136e261213bc1e507b629a400a827711121b74362918c848309042fe43db83ca29a400a86e11112009413b946507b6191c33986490bfd191e4e389c487b71b84444827707aa0f6c32382d50d6e4862323c0150dc2222413b83d528ca009495792eb138a0c44a168c590046009c4d7815484ef07945348015004a293c1bf864704ed293e00a81dd0ce60e1415a82ad05aa1af435b86b12c82)) (q (ReplayFast.packedGroup 6 0x67a3c8cb790f212e8608290ae973734ac5af821b17a52e5e0dc90e6972b1b44a434b9184da0c8a5c7c26b066a4b925c3c70728aa491a540c6d115012dfe2ef86330da23d7c8bb80b505ba10849de4b7986fe2cfa5bac0fd038a54e25b8c2eb047243fca1846638cc6097c9499230967f0c444db84368e9f0bac10d8e7b0e9e43e2590c2f1167d29d653a8b2082831b04359814096432c841758b9696df48a462a4b238452089c0144b1d86aa1b4c1af48038576094c4014ae18e1e1262002c1f5000a094caf14a8d95c24cfc10d8b96841b1c64106450d951a14340e28ca096371c4438782fd1afe4c0c1594ae3abb2574457148ef8dfe490c4774275864609d258ccdc50a1d2bf65c78d1a95f314aca094af78cca3182576d48904612ba610d931895ab08745834acd8e361dba563c215158b392c00a4331842a238c00a4121a34a46ac28e84ab2c4a4ce208fc11f0242005c1984aaf955e40ca561c2eb05e226aa557cf251e86144c79f4aab931a281a554c2a305f908fe11f8ae505de2c7211fc2f1047d0a36174828c954f02d496a4a29831e28a40c64aa595fe043c59f4aa380a6034cab54a99980a0554a424a95884e109405494bc95271b4c5e84a898e2240340c681a72b11038eae180e292b31acc4ac4a858d0e16445b68b9095073fdc2558ffe950318cc3764a7585e20bbc575499b9f5a3ecc3498f92932f265c177899a80db10340368eea94cf178c5268df094bf09b42c44a5d84ee17da52ac54322a1293ea8b80290452570a20fcaa515310ff620f83fc8bc719cc2f182270bf9293635e93a5215d290637e92f29453069c06a45af8df216ba512cc4b2b0610941fa85669443560cadb8490943f1b4c4d649f18df215fc24349df8db6223c39a89d0939f4c4432a49c78bb2296a4e0c4fd1381271636386c51a1d270637e946127c526f633491a129dd26ee30485f69373070c557436586220d941bb462b830e143a29ac3a10a6a1b5431549af93e63f9a4d6c71724990d2e6d2917522e60d2c058811c868f2fdc27241198da604641a349a78442087c4cb49a1897236ea4c2ca5f01fa26e22f4d0570bd204721bec31107420df4a1649838972522a4b9c54713e64272273c70f0e260fa21e3c4e7078d256635e86c121dd0ebe6d983af124d25566458d588c1f299c307492789fa2e1a492cd4b0aee3402324cae90a562b92307c6490c1e2e52477c31113752376af092d2918f4adc170887d81a61262400c26d2b8108f60d9823c8fb31f64249479187424e123bac509216a14422c1c0cb008d152e0a3911487c7137c8af431d8f220f8a065c0f9070e20040658675063a078c30d83a511b90c7607c831d03b220040658583111219d4aa292e52a5e12c4aa09221042a152a18ec0f91002032c9728e572a8a39c4a0a40cb81f220042e180f90196078c2c18889118e143c71184f1294e501442687750fba174c978831d10f90dce25893cc81971b641b9871b01f2200497b835b01952376455804e86e703e440085c306e5186e082917e86e70dcc07c83870db2231c30d835b255e0f7a463c0f70ee90dce07c88010b860dca3bacfbd0ee90dce07c8387118e03dca0283730db622243f992fb16f9231e98b861a86e71b644e783731c3634222c1c6e10b061b72461c7771c1922ae069915e9003004c10a88011156199454190c2915719aca0290c290031a7c35491fe8eef009c9d84685888a14222a5c84d0f764bc4a198c3e875308b400940f981f2011a0abc4dd1bbe14fc6f889450b9a576c8d4849281f3055c37b865f01f20ea43648c2f14e215e41c743a981f2055c2e9865f0dee1b7444487bb071e4ea4ab7887d22ae0c242938c2f216229c207cc0f902ae1c6c3bb8675070a043472a865f0dee0e3cab8854b0d9252042ba8a7082af03e43bb867515b252cc61f81570ee63524332930d0af203dc1d44157a96631f40ab8d490dba15e43424157870a444472a8157026a34e23eed5d917b51dde3ba90cd28d91dd6aec8b7c8df726f42bc8a408a330854af344f5924e041a160c2c1002a03e467c4401aa9e2822160c0f9002a13d400a80f90cce2b4432b80fd145503ee16080a081f303e407d857b0eea15cc2bd840328ca540c29f9157158103ee28c866b06c2576496e86570df6088c07b84011c46525492388990d8e217455a89551a46342c07d88c68a971b742e9854a8e5b03f47b345198a3215ec540872d0eeb2b64a1591208e5b15ec201946506161cb454989df255a2512396c4fd22ae388c6f8852701ee558454a45198cd6574432b80f71c46529c28c46fb8e5a1a7c34e91cc8dbf287c561920d184d1a3eaec8bce8d0b4234444467fa19a467a1a1c533068519f60368e90875350141d492468caf4f1c34e86a5262519265338aa28c8f0e2497a45898bce1622307c571138117768c391d08baf1c2437e85910b9a1374a76804d09b6485a243c667090d175600d943682e315d40b8454d807e4b0a138d22304e10a1e38282868a1b0eeca4644c780c639aa246c65d098d1176332848c87b715f48a443c7834e38020e6c18f01ca4f9207fc30906162bd2046c2eb03dd004e046827b002a0f1c22e83db002603e659d8ed319fd004e347815d0776004c47888ef16b22da467b84cf0aee1b8487d888f11221cd442289250b0e432c6c4867f0cfa) (q (ReplayFast.packedGroup 6 0x3cca044c0731f1200bc0758ffb0186022425d8fff02c606642d281d302ba3702044c08900e6000c6e091df0986158ca78408980e63e240758ffb018600bc0008fff033216940b181d302ba022400d84670006388a0b1c27103221e0c0b1802f1fea1e1c8ec8fff00e63e241388003082e0694090807580ea3cca0b1cff5085610b43d78ff681d70754138407380e609c40018f1501d63dc40b181379b560402075c05704e2000c78a802f01d63ccc06e81fb1ffe068c1b791bf056e04dc7fb8a830a3a437c05e8ff1077b4d44800436f84e203ac79981fb1ffe000c78a80dd1fea00bc7fd836f032306447fb436f885a127c172d3390a3a1d943ff8d2881d703ac93642718006144209bc3f3026d04067fd80031e2a00b40178ff518921d043ac810100063c5406e80df183107fe0018f1501ba0594016802f0eb64eca0eac4b10002111c27441d19ce61d5c87441a58a3a30520b0c44100a5044e25987c8801f46ac8d28413001e044a0a9c4170062120446e413b9ec6124a09bd21d200103c65b6858315f900be0788ffb1b5600bc7c4933d24963c52074c10701d21422078d33501e23fd2091d1c7118503c676290010002014c22584431ffa1fd47fb402f800200bc799812523863c52070c481080900be6d9800100063c54095802f1ff901d6000802fa65e3fd47b88f1502be49dc7ff802f0856111c2208ffb1506030c2d2809700e74cd4762402f8002014a001d1c30003316c0398fff019e3e240698ffb0b4a128461380b900ae03c426a8817102a206c39f8789000647840388001005e07fc7da81cb1fe20b9403a400381c23c540678f89000602940ae8161027503c60698c3f1ff503860698ffb00e63ffc0678f890b4a128461380b902ca048a001c0731c02316c001813702ba03c40528153019e3e240b280e11e2904de62880c71d8a034c7fd80731ffe128461380b90b4a048e7fa80978902542c624407380e6033c7c48003014a031c762809702c205947b88f152c46038601d8cc2812f3fd40698ffb018e3b140398003019e3e2404b8c490e7a04dc0d2812306de1a4479980e11ee106960698ffb018e3b147fa8c490e861e240688ff100e6000c0678f89012e1afc35a80b9014a37dc7f983df077a2a1c0e890570bf23ccc0878a6280e73fd400180cf1f12025c61380d31ff602e40ae80731ee203440638ff11d8a571401884811892457c3a187890d26400c1128ff307be0ef415e892f03aa320445185a9093e3ff42208ff680e705747fa8003019e3e2404b86bf0d6a034c7fd80b9014a37dc06880c71fe23b140188481189201cc3a187890d26400c1128ff3077a0af40ea84c920ae30e40d24097832e06547f981231e6501ce00186bf0d6a1b04053827b04fe09c47f7400381a63fec0018ff701a23fc43499003012e4002001c0031ffa01cc7fa413b8cf23dc2039c0cf1f12031c7628c2701a63fec24080311a6620643f892d2800701cc1fb8ff7018e3b147fa80d31ff612040678f8901a63fec24f8c27017202945f586910b3a152426a8817236a4c1439f84771cee36f40018ff91e2a158c60f92791ee23c8c09d4477817202946de80711cee30aa1fbc073015237dc800843f07ee312a039c0731ffe034c7fd85a518a101ce7ff80731fee031c7628c5100ae01240698ffb0942309c05c847703fe311a23bcc2901a63fec25080d11fe20af415c8ff31fde11dc40b873f01a63fec05c80a7187e4b247da82031bc656e413d837118da01d223bcc2701a63fec05c80a909aa11c423b90011ff24a5c8b2832b0c262fb2039cfff00e6319c7fc8615191931b60b08f7098cf034c7fd84a118ce205c982873f18da32360688ff098db034c7fd82bd05723fcc7f780c71d8a3fd493d8c490a92154c0ae8e511ee1319e61380d31ff602e426a8c6188e63fd2039c07318b7031c762461581a63fec34990030c2a4002039c07318a3033c7c4407380ae034c7fd8fff0942309c0538c5103fe00040688ff118b23fe4039827b050609fc7da8de31fdd31663d784432001314661380d31ff602e4623c81509aa30fe2408ff4987301147994c2b9e2a307c7fc4c27a002309c21580111853400c0698ffb01a21a4c7f84c2781a63fec7fb842d1fe9307e0ae81611ee203949a14c199ee230566d98f32851b0e0c188814b24ca44541c6825b0519303673d92070f5921ee38c863910f5094624d8dcb04a130260c6825b27d10dae91887b9240a0c2c1c492ed2442096c171836b051204cc0de8c50980f08b417e8fc2980b1e7c12c4bf784360ba4439879b04b12f0e3f088712a39279636886ea8a1b14344f247938cba296a35dc6b70ce617dc3398bf70d760a6c3c946bb8d761adc35786b917852fde35b95430e1a293c3398bf7218e0aca600c07d00952fde5fb86b90e524ada5fbc6730f271e4c24c4a4f97ee293c3c992e497f71bfc9e9916897ef2fdc4e14a4f97ee293c4e14bf780ca5512527cea70712293c1948e5701ca31425fac1c90fd21e041e28c4727892f9e3338c1e97bf1c74b0a4bd384da170a4acc35f12b12f4667a92e4979715fc2b8889f247220cc0de91388f230e848c88790978717f438586c297834b642c1962a976f19743338cb89407280c2678a26975f10ac54a4bad9c1250225d2c0191b152e8e70395cc96f315242c8419f8aa6) (ReplayFast.packedGroup 6 0x4cea04fc389010a30249764089881e176c3054073a0f2181caac87fc80e3368461d40638356572a01ac03500e2199496e8a8d00c60bbc17880890a4e01cc5724089951a018c177803500e20bc48ab8ae515ce022429989a680e701c40448ae700e62f2427e80938a7e0902044c0350d8e1b84445888700e62f24546806305de0bc403886650df213cc91993e715c615d434483a50c860d7c82585ed2a9a08cc56f4073951a018c17882ef00e200d42ce8ae50c921e9444488870d8e167417782f100e651dc2e040738bda01cc51a954b06462b7a039c6650cfd018e0318071006a57643d3406380e200d417e807300c60bf41af844b2051018e17e864300c501ce1af89a70a664092038c2fd14ea01c431e86430c0208b41af842b0222110c0394077936a086c4d140739f7e4074811901f006e3eac07983eb1daa1fdc5c991de80e329d417e806386be40a201ac2fd045a2c9c5cd835f1f7d00ce02f806323460824481402f87b6425c7d7402da00e426c3039080801f4b647ca4003a0ee3c1423d9090800309c4001800102c1000e01a8f891b2a3fdc01a8f8900023ccc001851d0a2e3ffc7fe864d02ba4cd409b8ec48007003c0018f151e6603740398ff91fee0fbc2528049006a3e2402e80892ace00bc3ae93050e7e39dc22d854900663ffc2a98f71012605740bc8ec5005a01c405e80770e463fc413d81f304ba1b8c7f74093806a3e240d3842b221a0552019cff700e63fe41f784a51e66003c04484190066180434340339fee01cc7fc83ef094a3ccc0078089083200bc3ae930508b6176473b876308ae559c21580031e2a0374024805d000237d480192670d06181432282e11f6a00cc39181f901260bb47b84093809201cc7fc805d00063c5406e83ef00661c8c0f980351f1206b49828e770a9210ac00080751fe60684049809f03da35ac2db8ffb08623ff204fc0031e2a00cc39f80351f1205740bc8ec5042e01da049c3bb073a0d84ac2950e80eb0dc49df402f80e63fe47fb8f33001e0224ab3842b07de12940018f1501ba012402e802f0002045499c8dd127920c9c7ff8f711fe60b847da803300ea116c404872703ee374c7f7407580020184637807300e902260018f1501ba01cc7fc83ef094a00bc00087f70ff64c14884845b022a4ce46e893c9064e3ffc7b88ff300c231bc03acdd324cd003e79980731ff23fdc23880751ff63fd423d8ec500063c5406e80731ff2129401a8f89005e00e46e080c921fa05747b88ffd033610bc28b90e9001e1d5203ac07318c23fe201ac03500ea03aa01ac08900ea3fec2d280c300e63fe425380031e2a10ac7fa803507da11cc3f740758126111c03a4095891e0d6471c4075805e000c78a80731ff202240cc8ff500ea167404a8ec526ca024a04ac47b18f101d6049807500e63fe40018f150112129c0cc805d00021394276847109663fdc02480bb24be1cfc6de93651d89024e7fe8ff500e63fe40018f150112024c7b8809f020202542a493cf1cda40041c181bd22de063a04fc0731ff23fd404483ed005e10ac21e87711fed02560448ffd0b4600bc04f882701be10ac04a853c81bf3ff404f882700063c540398ff901123fd40498f71094e168c1f6802f0002040406f82f50a7a20e421793051fee1164259932081bf06bc2be80731bee144c83d8ff7096630dc21383f521b6159c1dc409f80e63fe47fa8089094e0fb400091ab0fd607c4739845905ea3fdc2388095225d024e06f815f0aa61e549938d7880eb02240008093012a01d4ad88ff680eb02240018513034a147403a8ffc812b10f42238ff70a263ff2049c0731ff23fd41f68089005e024c215843d088e3fdc3b88ffc8127048479980031e2a024c06d80df25623dc2049c1211e6604f47f887a11f6a027c04a8ff5011206640398ff900063c54017800101263fbc16182c503ee3fcc801872b0f1e04243c4806100be1674adf81d281270484799813d1fe20adc7fa808900063c5401780630126400c1658ff3036a36747fb816303a20ef47fe416380063c540ae81652be23b12049c0731ff2022425380031e2a024c08481af0b3a3dc40af819e827b000415e82b9057e3fcc7f7900300c61e3a090cff5011207fc76292b700063c5406e80731ff2129c017842b087a0b947fb410180063c540398ff9005e3ccc06e92b71d8a11ec48d408984e2022409080eb820203aa090cfff011200040e3410180063c540b28100817702ec075d2b71d8902262259000810f50a42c84073810e3b140398f8900063c540b281011b5609c2043c08718b23fda043c0731f1202242458ffb08e2000c78a8ff5005e37d40b18f7100b2037c0c9815f032204f409080eb00ca000415b80b703723fcc16182bd1fe20a5c0438272827b000c78a80731f12058c7b8815f0326037c02c812101d602242458ffb08e23fd4032802f000237d497281890706064415b80b703723fcc16582c3027a400a0c8c42d093e0fac02480c3006a20148ee91a716e61fb48ec85a7080e03cc10c8af682c703ac11e81218112122c7fd8ff5085a127c0398f89018611c40018f15005e3ffc0b181990b4a074c26a815f10323dc48ec81a5082d03ae044848b1ff63fd4216849f00e63e24061847100063c5401784bb08c23ffc0b181990b4a074c26a815d02be20547b88121279e)))) (q (q (ReplayFast.packedGroup 6 0x19745c341bf948a03e4021865f0a4e144407b865681f328c42998d228087129402181bf01f215cc2938705081e14cc671440f9402174c28880f70b7e26a2021c1bf0a4e123c02183a5240243ac23c41bf8a4e123c02181bf074a12bc36c960f07fa531420c85092af60804384871b12b2011a0dfc0f90ae6149c0df83fd0a22085407b83250f86224c73086dc837f03e42b98cf881f3123c021840f074a03e4a4086dd1112217c4268705089a06fc23cd5d91061103e07c9481089a448436e8889109a4bc401b8527110e1a042e9885f081e14cc66e894f2bb211e2207c84d25e200dc2e9885f081e22f44fc8479aa960c3423c89d2889b341c2998a1881f303e46828533142903e6a4086dd11121eec29383fd042a53ea021c04301f217ac252848f0a4e1b6425a85330d8e14bc36e8889110e213426089930d024bc4183821505822a7c28486b90d66144426e81fb0ca2472c88c93e10a9a11348d9863c898315d42998a1c896b129425a85751a1512d60219601147d010e2528527096a13045568ab10ae6010c53b44c18af615d466e80431a0912d625285270d8e12d416082150a2203dc9da86dc896b010cabc44af9486334a253c70525b9123e247956f094b149c8ab448f8a4e455c65f848f0a4e12942998d030ae62d24900851121d603dc1918bb918ea5764185878d26261ea44e244a59426281c2b986c70dba27ec44492010a221eec87580f7064612869188c74891f149c36c857122ae2812240d56f292a3f7447294c088ef15fc560434da89e2442164d4b1033e15541a64073859201ca1dfc3bf08ed11ee7c38f8b04a63e4a23bc981135607244d943bf94760efc5284471838607146444467a45231d222dc675010a359222ccec11655115e29692c688ab1b448b1404394ae010c84f4419a40219c428485110e721ae40c2876e882f037cabd440fabba26a2203c2f1147904be2e8812f043e484a202d52b1fa1098e1318db687fb427c00a43f78aee1d1a1f7cb3b07b615cc5a843db8e2e150417f8e4287af19b43eb43bd8da6449a1dcc6391a2e0ca4ae143ad8c66449a1d5c21501ee0d3c00a43a380ee48a2044c6cb0111054e2168152873b1bf45fd43998bca0ff21cac53709950dbe2f393b682c31b140b04359a95e1b321a6c6f910490d2e2158c568677573c1a643338d821f1a17fc03b09c50bd6a978f0885db0cec4db42e58cd237ea162c577237109be0f195e907421dac1d593910dc609bc6d1870305fd0b0e088913a850b15e4141828502e90ae61c08bf482df03f42bc816e856f0e54149c21503f109c632f81be84c718cc5bf91710ce654aa130ca4f0029090626789a4847b1aec39d40958a8239d489d84b503c60e1c3b980950296050c97042339a8630b210bc5d923c905ce5d0818c82d719848eb4169885651f209ad295239e11cc8e6406b8cca3772034c4530cc204d4a9c87b72462065c3df87b90f82218c89f92050efe42e42ad8de502e61a9c27c84fb04c2098c03580690ca612bc8d34165842e19b411082ef052605a4192816502d627b20b4c7c30f761c1c3f081692661085e110866d0f5a1ec43a691350fca0c9418f93310d4a059c38341ffa9c610da0fdc4dd1be214fc0ab8ae109fa527c8d485c683f3455ca4e8e2283ef2b0c4cb41f1954e35fc06c8d8f260651a20f6caa71ae5075695b887d00a50746175821b21ea3e0a0e3c8850d463b020dac2f12b9106be10f82f104b2493c3cc41a7817e025a0d2cc6913b6043c5f741a390da2e220d0c4eb1a25045608a8b7a833f52d4a73419b81fa2b2206fc0df0a8628ca06fc53f144e149c0cf8a0d0336282c06f89f70f522824260821f133d037e506865d0dee037a0cdc19f141a149c362915d0cf64dcc444888f089e213439a82df0b0e13144fb819b0ca228244d8822125e1067e29386c70db6222444788870f761f2c42f885b0e6a067c0d281a3035e1c142b885790d2a1a5c26284c909a6167c0da8dff034222dc4ff898b1c9e0bec6d885d90a4213f415c844f1cee18341eb856d101211544e6813324221d4c18595510732200c18f41a18a4e067c0d286c70db6223c39a81a3035e15c42bc87050d2a13140da88890f7614fc0d381c703420c8c4ca41a18db6223c39a888913ae274433881a0838f0c2c9d49561241603dc7118a16836b14fc2938a011432264c71192e5064603dcab089d8835f1b1c51885272be9069e293867525ca277c4c841a3833e068a0d2c6c70db6223c39a8587034728c433d8a2c833f149c363819f0cce15dc51886f71bb5067e29386c70db622240cf8a31145621345ff41a1909a27549e08998833f1eec29f87a92aba29a45008333042a1bdcaf9898b064648a44e6419b8a4e27dc50686710f52277c50541998c6627920c9c665110103a64a2853f0087010c0744191945e0eb402341898d661b04280834a82c7176433089cf0c1505863658d2482bf17842fe41558046308a09ec8512bb904de5bb8add04422c02090d0cd16c2086c5ea4077934e01da08acad5186504266578d4b03922b6a080c381056a54fc041826d005103b691d94f301d90336ae6960f04ed02560c58761019a0252079c38d1abd03ae1bf826b07460de206fc5771b090376270915e81931b1c9208af9098a113c89440c3807e03940be8106817b08e400040bb823a) (ReplayFast.packedGroup 6 0xe720acc15910d10ebe1d7896712f601641f68571051e115445d883d106a1f4c9cc8733116511562b8828f00ba1154854895688ab016441a87810fa605bc9cc806d0946150c22a8cc489471c642158455123e4aac46844558e3201740cf8455120e4aac465445586fa12bc46643ed87da2542228ce1d27310fb645f871900b2016c1f68921273245043e687cf0fa2085489a88630efe48c40b780f711a611441a7895f1c4e2572228c941051e114486943ed917e1c6437f837d121e226c46990d31ad2422a1d7c97b12ce128c1bf8719075e56b41be806d051e15e42bb854307da29041328454894724b44b3805900b64e648a087cd0f9e085489a881310c648c46ec80f70946389c4a6834f12d9128e10a894714820d3c2e0896a891f017402b8ef888ef15e42bb88ce88ab19c439043ed80ba015c02d890b117224fc49b84e509a2043c7ac8e8f11aa3cda120d38104810f66aa0834a87ab02141a392e4877347dc02780c703150afe8378f4b1dc240a47cf904b156e418c0228195057e4d821b0c675285d0d2e93882b4801f0ec400742a780524e34aeb4205840a00a2088c63b06960442151d45f046107ce3bb80a0822318ec59640ff8e0e440c3e1830b064a2c5410d8b8881db325ca998a4f1fbd038692b83e8817f39f469240978e360f52036cc3d0e3213a403684d50a121444082838723aa55ec8a8871909924b140888b9100da13542848511020a0e1c8ea957b22a21c6426492c50d72434c2698299053e0ed41f2406d8a1201b426a87190d661ae437585f521a501b626a915109820e1c076815d022203fc38c822d0eee471c8ab85090a2211b427886b30d7204145d086eb21a60a9c0f982030546162c1948953012a31141dc842b08aa0f94054911306c22aeca4a806d155e025c25186230952426204bc0bf08ee0f6401880970e8a406205fd0931dfe41d404bc0bf012e03841f68fa688ef3d4c28b907080db044403684c122a22e1457e92ef184a15fc61743d99d26145c7764205840a080c58f91228773110c9a742f988ee2b2a03bcbc900ee071434442c9945e0dda088c1110a210b0e1dc82478ce20752088c71905fd03fe38c80ff048e29042ca92f30dd6044424787191c4217348cd859b079612ec02642478e3203fc0ab8246857b02a40294247822e03fc38c932b0b990836ac89377055903fe38c85110a1213541c38d69012b4cd4925923d2a32062a036d15109821c644d4806d0a622cac40680ff0bba025415e830922ae292c07e92090f7208345ad8b4d16c61be42798c98841b13044d4806d0a622cac2ee8719101a08345a58b5d1a8e04da106c4c1135201b42988b2b0e3220348a880ff0612174409b8681169d04de37c887e80db14444e585dd0e32091c0368385026e455c95d915101ee36a445494d3161104de85d86b9251a4a3a036c511048e0254260871922a204dc9478ba510d648ec4d4810f1e5e12e4036880d041a48ec4d4810f174a21ac6d384b900da03dc1618aeb241217443dc935928850b0e5d2886b1352043c797889b0c222f2411081bd1a2e2ccc511867c826f454407b80950e3213044d4824724762e9425c886b00da04dc19287bf10a22c049788b0480db03dc0cc85dd213e2cac212929105862bec56e806d16050b0e08784a5166a3a42123ca4b012b144426089a9012a1c6429682ff16b102561c380950bba29b207fc6cb0d9e2c0a04ac2bd012a03fc5998b370ba60c244d484c10e32455c2848b2f0d660b2437582c3166108361238b5a81ff4544a9884eb02ba123c8a883bb01fe0f2410683d91e5e4cd417c43d98776454424784eb0792254c13d8f4102ba029c03c8e9105f23cbc8bb8f3505761ed40188f5085f33a447a08215121a3894155420d89d608b40908f2e81ff13ac07f8387041a0be41ec80d9266a470c0c743d9845a3cbc89d8f5d099e2f2217cc0ff041a0be41ec44eb898226a408782bc87b3470c28842bda2a22c2207fc48f012a26a42609151077606f41e583d90236078c07f810f154a2bec58286f7196103fe7a78f4101fe0ca479740ff857a057407f4095870e123c4d484c10e3245441dd80ed09d613e4b0a809507960f64a7b84fb021e2c045828af51c362b7227dc22d02ba3cbc7a78f41057a03fe47a93351d21025638c84eb09f25854116838722a2130407689a90a4213ec04a84d30a661b3c0878f2f1e7214f45758aef01fe482434087b88a7b09f491b8f408a6708b45828af515ba04dc12f8fba89a708d4a1d820c812b1c646b484d30129148607b8a6a89f708b47838f13021e04da27cc70b237a22ac02544eb870e21ec53644c189822d1a274c6d10dd618dc4e544e38cea0752270c21f112d130626084d58a2200ec3ba44d383c6345a260c4af0982134c31b8d1e89a7130438c86eb0da2347a260c4c1095d13265478dea898313048a88bbf16e230721dac2b5076a0aaa260c4c10c72454426444cb8472174410f931f10a61e7c12b44c1a2a2130433984c9983a346c69185d1263e212ca7c44c18e321bac35790d2896b4cd44a982b4895f0e1c53644a5821e10342988baf1eae48ec78e448f8e324df223cc30903a1115e234959e889b0bac592442189e6115a20cc385151e4ddc1f0440f934210820dfcb1d224d03e638485d70b91010e29381bf07fa085407c86f70086)) (q (ReplayFast.packedGroup 6 0x1eec3d58113286623ca089c05700b60a4204dc007019622243dd87ab00ae016c489896b120219a490483ab0521015649a888900aa0266332885f1c4e001cae888ea809b01340ac4055911225b44ba885f0f961eec003805500ba016c32e910b0cb225bc35488f127323e0c49689050dfe0c443b5826d0123293486c4075800e002602186e0800f01d4004809b000e016402b88b1038603f40b6877f0fce4b6c46d40098136015c02d82ef05ca1d343f283c5038622bc10d82ef00ae016c172874d0fca0f143d69135067e0c9435281670011001e00388d9075e24d4048896100b2017402b895709e605c40e188c48123026c4bd83af126a024438b89671bae07243bf87e725b623c2048c091125a0e0400381130132259a089c091125a0e0404d897b000e05649ef810d051e15ec4a6409b800e236204cc1592b5a42ec23b828e8123001c46c897b0122259c72180f708a1024603a8dd70ef248149cc4075875e24d2006c53f2af5001e003897a8013015c02d800c800f0ebc0048006801b19a49c4400b8da62cfa003c00706460034003807500b2016c005890480eb001c63a88f700ae016c4ee88df039e0ba410d828b247d003600388f9122e016402d914104362382005cf7f11e1001e04c800b000e003402e805701223bda003c00700ae002c02d800d1da202640484007800e026403a800d0132002c02c80571d5602464ab89670afe2582006c0990b21001e04c800b013655140068593000d003613280a5029a0f52003c00b0132026c1c4954504ca016402b805b000e3a7475593ab031a4464a178ea5098e02443af800d1d110246a2e92b327ad001e04d8d6900160574048800700ae016c089837124ea3b4476480d5231e1b9c7588e8b17063b3a089c8010132026caa28a4f04ca044caba92ed0baa08c2089c09b25ca551413288ab2381026e04d8099801602640a580c18712027204cc00b0712015404c86752bf613f404e8e09029200a41a58a2901ee1144496409980160e2404c809d831638040d68926813302644b3400b810a002c04dc09b12cd002e005808512ce027404280c1099e2532060c38900b2016c7bb829f2b5a3de43728f80813b38fc3b3943e801702744b3814b010a002c4a6409d92ce021404dc94d00b2017402b896112ae382c6f3883c813325340a5800b92ea017402b8e0b101e2174902866700b2016c32c93a1125900260ae83af0122001c04c805900ba016c2ce817b071201349ef8009053e002c7ba817d02f23c5c7c78541202e04ac0e987870eb21e5480a400b809a1c5cb0a800b29e253b42e28545256d002e38b804d2c2a002c2af8df1256d002e026838927be002c0ed82a51c85002e38b85c90b961514ad240098e2e0134b0a805700b600247378ecd28363b2c00585631da236cc745800d8a3a255a005c1e51d9900262a0818300ba015c02687172c2a3bd40048ef70b8a56cc0058ee70a26255a005c05d00ae044c77c400980ae01740c18345071201349ef829d1d760a6476b827b0e2e16740ae81b300163b8c0048ee7001a030475a81e10b72456c77986931df5003602e805704a63b1c09c8ef880130d140d9805700ba3bd40048ec72706051c00684350b9a034cab4400d868a024404e80990136017402b81770b72394c0068ef31d1a10c409381d6801316740ae805d00ae094c00480c11d69002e2b082d71cc60dc43698b4080130d140d9800b0012017402b81e10b72456c7798efb086256ba0c1c389009a4f7c14e82990e2e5854004805900ae506c0c18e9f03163a6475281db03c20b349c18e9b04a60cac2db915b1d523abc7598ea286571c5c02696151b8e53b4a1085030ad10b360f081db04d6126c8e08dc68307013438b96150306052c0f2d4f129da371a0c1c71700ea15942b189e11b5a4b3a03ad3d327de459a026c05d00ae016c37f86fd10d201346b6839d1ae9013643483970dfa1bfc0428725030601d413c804d016a11aa0c1c869230a017402d8d991c1e22748788e1482f71c5c02e805700b605ec43492231ada383c392919321e2172a0bdc3af02f505fe30e934a82f707941d9817b0bba19da0bdc3b303ca34bc2a2871727be128c26d817b0b92060c0bf81b30892166c2b1848e83070e0c69791df12de016402b805b1d3a0d143ea832b1d363abc3038ea508763ab20bdc4db00aa4f7c38b805900ae016c0c1817b1bfa3a741668e9f120a0bbc49a44a3a7be0e0c4b7871700b2015c02d95930b8a466c0f0818302f63a741a2915b0faa3abc74d86072b063a921d9c1e50e2e055a0f2c54103ca4f7c14783b30e2e015c02d84a3094a1dbc0cc915712de12a4498894705ca387c17d44a980b615cc49c895112be1034365867b02c512964b6871725ee455c4a6805700b6286c3d6884f0ae624e43de88e68947129447f92f7094512963b784a391f6455c2b988fc876715040f2890527be196c251891707661ec43a688790fca1c5c177933108ab06f46bd85cc8767015c02d82e483cb0e0c22a89050946079448f8531123107961c187170946245c1d986d103321bac0f282fd11be08b410d91f087670e0c48c891f00b2015c4b783b3081a3bac0bf8f7c8947016402b805b273245043e7821b0e9a0b94470445580ae016c45a88b111664e643e7874d05c90ebe1d7897b07db1504036439da7de) (q (ReplayFast.packedGroup 6 0x33ca161d229162106fe0df883a857346446c8428f8fe62f0c1474241848232c2154c573170d0a9613b8ac485330c24364946d042a0054956834e85231be46bb428f84420f5a145c6690436480a130cc0d18e9097e27f876c84af453c5c08d8484ab0e8c4ee42438daa0aa20ffc1ff272d08ae1138a5e83671aecb0841418282177c2c58ac48283177c36a800911121eec3d48ac52aba491432d81b30486050436083131c1208aa0a0d2450e261c2c2ef86350f521b54a268a0f0a022e74082814084872b1410a9229063e0c1ca2689e300d106ce36a81b32aba586c0ffc31107420dfc0ff4141a2e2474c31a85df0daa08ac8d6836f232a1074945917d20ae050211bc671118d083652694a083fb162c2fe41398012222442386f902710796aec8baa83c31a3c6a041d7962a2c3caec8ade83a719c424c4069970e1a7435291fe800f001c03441d1800e4492085c0070215071e003871e838333f45da825f18b906ce53485df0c6a06cc81695248367110431a90f3036607043d4941b20b610f483186250836107436a94cf209611cc01e89491fae45f41a441c1836618d43d485df0daa18a49b4941b038210e487994cf2b325264750880724a6404c5ec41c18c6a418c2ef86290f52506c31a905b0f52177cacc85f72096201c387847320262a0467e41b38366177c31a861f2a4906ce31a80430882419a0d6d2a1173e0bc457941a7843e2caa0c1c6d52a4a1a343134179a6ea0832071c30905de302c9bc80e282e30b6c16783de82db4d8c71141678c72573435886f082bb086c2264147a866261a04fc09f0fbe4cda071c32d214902f65a880e31a7602f466485dd1a6204e46128309043e399c69c413981c634ec05e8cc90272295464e413981c634ec05e8cc9027234d40a38d310ba22d4444280f72c09051e0718d3b017a1774664413981c634ec05e8cc9027217746984139817a33240718d3b1a5e34b431b8a1d039e0eec2f58b5105e24b6c332821f0fc2301c991919d098a55bc972948281c704e456080e301fa2872071c147064a1f0c44980e2828f051ca728bc6827302f466481391a620574a4086dd11121eec0ac9199128905760a381391a6205649e882152902453c1918c72828f04e469880bd1992258caae8a671a6a34b468587a5111e1cd40a38ce9060234e20a3c0bd1992342c4b18a671a5a1e94444877b0bc629342959481149e142456080df2a6e0d0c0b7815d18e63094099942d1939038ea4086dc817b051c5a880bd1a761b84444884d01c634c410f92f11a71038e05e8d3b028e1b8444487bb01c6059c10a943282cf038c5a880bd1a76051c37088890f760054a188bc7149e2b049068a1c81c702f469d842b02da059c32080e282cf05b469a8c25017a34ec0a386e111121eec10a922918e6059c3b5881d1a71059e5a880bd1a76051c370888f0f3a08540b3825882db30945a886d5017a34ec0a386e1111e1e7444487bb02da085412c922904ae31cc11b82f1193a0e841bf843682db177c05e8ac51a7505a612a922903fa0b1c1cf83e7048502f60b48b51017a05b44528c25061205c433981d1178d05c6215816d02d202f4452826282db327405e81690c662d4450e86d12b9e449c6748d2d072a073c42487e9247e2f1c339931c82d32d44698816d1a622d4450e842b00da15042578ac12ade03f40e340bd817a34c45a88d35085618fc0b48d3124ba05b60d78c9c82d3132c61240bd96a234d405e86710ce633a469c8bc7099a19ec175869910e621645dd8d0a817b05a45a8842b02da01b438c86e9017a0df4639830b03a22f1c065d32b019502f669a8b51184a2dc405e8419178d05b664e8b5105e228740a3816d1a5a05c426682c319d105c60a38a1d193a2d44178816d1a5a05c438293230d36070c4398ac10f36096410a821b178e0b5435b921a82e3051c50e8c9d16a20bc40b68d2d02f2070c56081711c761bd4a53817b87064f7a0bccc9d16a20bc499181718cba34e20b6c4d1039e533499187e70e0a4f2a0b4c42b02d2309492e947d16a232741788d350ce634e434382fd0cf640da0b4cd3516a205a43398b71178d059e1788c9c82bb34b40e78ac12ade03f49d18f6b0cb61b84912949b112631cc10a828505722f1a0acc015298a29e45624147943a14c468541398cca547a033cfb900ce0a047df40b987e60fec318402ba69e014c0678f9f01a240a4069906301724adc77090530092127c028858b251e00ac7e78f1b20962adca3582831e0227d459581a705ce0702089c34b2389032e99a83852c3e162c27382b48137392c31e4099a2e2373c22b4075983602f45a2405d81ee027a02dd27d0b6a030c700405986fe521202bc0e90b1501369dd8652800f01d4444809912ea001c026886111160022026c6f7000e013402e805700b619744b686590d3e1aa447886dd1112224c3d587bb0fd20b94482832125b6211c18f8167042a098446c40558dee17ba026c007009a1b7400386c712ad013649a80551112026c0898007019625ac04d888902260134b08888910221dec02c805d00ae2594705813911ae05bc4624139949e251a089c385000e032c42f881100ba015c02d86f70cba196434f896d02261c6c4b38e0b129a293c2ae88d88227013490c409b800e032c444809b12da217c02d805d0cba19642e78007158e) (ReplayFast.packedGroup 6 0x1c2c00d91bd00721ce416043458b160cc2166c0bd059a15d45c343439662114c5aa433f8dc222243dd92df28a651c45328539248d0cc6174801511c6229cae14305a56e54a2174c6d90c861b641ad802a855f1b4c37642ad8a8a2a4a147c1ef05e24a02106c21f04190a3629b808c801b3824006426f84de0c8a0ecc38303b24f6204fc09f06d5098e266808c8483199409c423b8af608ea110c221111908ae1fe9407069d0246115809083f7080c6e78a9883df087c92741e58ce644446f98a670b15069e0fd894482f71904ae64169886602320a4c67b1aa503565c68d4c818319d404284b6811b030466b8149011a05a4131816902922cac06a8717011a4b8c6698c030a8201b4642900f271e05ec6fc8a9f02ca2eaa0a4c14901aa287c0b441498182335c0b483531656035438b814919a6321410f81a70dd21994178924f0fc221c422a92da834f05a41de80d4829305a406a86d3075903560608cd701aa05a40d381e5029201b492e8353223a37820f2c1e50293052464241e599a205a459581e519a6035404692e30e320df48698ec10af229cc7428a9c83cb05a4046863328f905260f28cd30cca079466980d5018207bc1208c53062233449718149126657cc6638a9b09fa0aba0a4c7e119a227d40e7814883cb09046688b2b05e20a3414787e103c90a3e06081ef18a6334497195f3108e2a6c1828cb6851b030432e8cd4848302340b4931d034e2cac66892e319a6083633282f1249e3b043f0887108fe1a6a0d3c08d02d208546db81a683df2cac0f78215018202340b4821f19a636dc66b41ef965648a43dd87e119a20bc40f2d4cd13e9027e07b809e835303dc32340d581aa27d466284af19a2300c44d8a9e81ab3214601830919a24b8c0d48a9f03ca07bc06a943324b21eec2b887e1017a27d48a5838d0fc64e3a06accd103522a7c0f280d5034f069c66941ef99a206a454f81e501aa334c9718cbd0aee116206acc030612334406a808d02d24b8c6db86330bbe085492c85772b9a32f20f2c6650cce2ea46698a4f197906a60d4865d19b106a697195f30fc24c2c5954149a5b62caa06accd70183336432e80d518060304971888310b653e459540d599b2176406a80c10c0202340b492e316564dac32e80550f261c1c438825b0f861a5c17182f1190a0e141be82ad042a2dba06acb2b018218045d592e326d626f2060c0c102d21c64036808d01aa02f40d48a9f0af2079206ac1690ae20792060c08d02d207bc49e80c1017a15cc2ba8571197a2a7c6688541010a0e240bd8511104627249ef8397077103060b483db0dfa24f46428601011a05a466884fd0aee15e465e8a9f010a43541c48e092bf6030466289f5028a052429681cf0d0e4dac0148d71069603547d041ef990a2cac5d58cd917ee4a120bdc6ff02f5038e3829423043e4b5a046c241190a1c4c385828f19a61c3c90c8bab067e0234389870b051e334c387921917560bbc3388cbd19b24b8c60681ef2866315454f913501c64f6c0cec14b01790236389870b051e334c387921917560bbc3388cbd19b2196c9718c031656086c106808d06222a7c174828d0d5602f42b990bf0a9e4c640ce90d6851f0cc45d58241190a05a4971828f0fe633443f08871266242b40de8a5285d30ba4389865b1cb60c7c1c687bf28b60dd2198d2e30cea0cc41a193af08b10d0e1a18b2a826b174c09a4343866219d412093c1109a21c46428cbd080e3342198c1690cea4b8c65e854116563b042b982b7a2ae02f2120ccd9056e1c4c387870b24322cac1208c0308f22eaa15bcb2b0482334c9078c0284832cac15b867319a61c4c0b4867506a601b4293870f0cb64b8c198834319720904666434382d20df47428c5486630fb40b442b7965605a41be820d99b231543a78baa83cb1504668416999b64b8c0b4838f19b607940b4820d073a0d246698bb70366002444987e91906293c54e8b2b05e24c244fa420da5c6065e0048933111105a666d8169068a334a0b4c20d19b607943828cd9056e011c642832700122224447889316561eec3ce87350fd20bc496d92350d2e49240cb816906624daa15bc2991806002459588890f760adc10a821b002a293c5d542b784de2dba106ccdb2a062a7c2ba82b7017907960f28cd306860e5466d839f149e0054456822704190e7e0f28cd3072a0d0c659836fac1e0dba1a1c1e519a60e5466d80091112222c3dd839f19660d0c52b80f7067e0c921cfc70506460e8cb07839f04ee0a4472590e318e90e8e00a90e318990e7eb0782771c96085491481f9189d0e5666d8395073b4b8c5d4838e872b07946698cdb25c60d2449d80091112211c5db836fabee08321a4c05504e3222400441e599b64b8c004888912660d2466d81e50012222442f884d19a233642bc8271153d0d2666d8009111217ac9718cb5108e528427e9482868b5804595434390aa2e9a19fc21b16550cde32080cc865b50d489a8290865726fc66b431385fa3efa167c8470e0201a20a3c8890f76222c16793db028d0c069148988826f207c3e28309026e043c19b86030a490be6333956285cf1be42ac40679f72019c75c8ed4839b0e1c0e695a885cb2f2423342d7982e47f45f4423b8cce01a204cc4fd22e2373c04c8cbb04750b3ea19922917c10b3617c8ab4858f02f46a48d45042e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec04b835d008e038202cc05f0076040c0428ba1104606140c0802f063603dc1d88059013b0d6c5454059807600bc00785910a4e1c2449186c30dae1ea4225809516da41aa01dc00f0076016404e82652916030204ec03b00b2027401d805904ca54bc00780df104604146b48499088a161419180e517a2076438e40e5aaea08c497640df84ca009c060c739013b02141914059874a00ee007803b0a7e25140d391cb062e153201dc00f017a1be4017803b0cb619c402c8583008613dc6c240598076196c00780bd157e2db451980870a4e016428840878df2211c42080e51a95016601d800f0cea1c4c2848ba5066500ee017803b001e2db42c8835b20d6112c26a403b805e00ec6f48046807700bca028583001e02f438e80430db622243dd882d00b213dc57e803a80b3003c52b952f174a260c39c803f01864e34600805880831eec416803b8f1a1b7c27784c50922113c2ab94930d561004558401d986634fc68c889b159d003e043803b0f52455c29f8527005e003c00e8041296e2f746aa94970182352a00ece2300761ea4043800f003a518427a401d80761ea40079497010e455c29f80df005e2ff400e809d29ae35545ee80c1185a2d5c689810f043a0bac79540c1818215e456d40c19102213c5b5821d25e2356a04ec03b0f52003c8ab853f010e149c01780418b062a5ca4b81e121622b4200ec00f010e388c17e837f02aa454a007c087007655548ab853f1c46476c37e802f0cea003c1c290bb013a54b45d284df09ae10e42228041145e00743c5810105660bdcaa0862d029e4c1a04ec02f00761ea4711809d0b0603dc16b409da2ae14fc04380c101be2a8404e40c1878e0c5204ec02f06b6388c043936308c2455c29f802f17fa3ca40d28257174a030c70089271ed209a40588f9504f20d8c7c6400f808e0d7438e810903d637e40074087a2ae14fc37e808725ca02745ef409786b60c72043d1570a7e0c8c711803b0f5203dc293802f010e02562c186e111121eec5f44087864601ce63f8d5517ba386c6ad403b8076112c8ab403ba66a00ea020c4fd1c46122c061856c807700ec33880968077455c06f802f06b614fc5fe8e230856412c7a584fd0dfa1b5c043868701ce55cc829906f226e048c00083eb1a3e3f3c0fa810f00e500be0178041007604f401a854309a900be01d802f0bba0d7c0a2402f827a00bc01d84df006a5814082804a807704f401784dd14aa010406085090a22455c01d8323070e025201dc0f7045a068c09085910076010c7f241a3842202f437c8d5117364c620c1c0bd0ae21be45b68910808300bc0c4818328c20104a8684450b09062684f84452b85060e01784df009505163d4802f067611142848189213d04f60178dab22ae116c1b08774818336ac017409d810a0e1433a952f09ba135c71180c114fa0274081814507b200a2017c02f0cea4cd424c40e5a2c22b6a05dcab316ea31a201dc0bd0df22db457e8665059900be0c186fd23b6455c71184fd1aba02ec293802f0f52555470b803504862eb4a5b94971c4600ec0048d8511121eec17285790d1207e201dcb9b292e03dc01d832501fe1efc6498ad7027a321a01dc1d716be2d9c70d8af0805f084c0c180bb09fa388c8ed802f0ce2057c0e991291c96030c2308277269236042cc402f830602ec711802f01ca48f4493402f8306357431e8035042602ec27e8e2322ae4cd4740803b249648f488f804b09322b849fa892707d2029c1f2826504ea04cc017838d04122e6c0d1408789fa560c70284bf010d084e116933503a5060e12a823501764cd424c81d30926196c389844f042611bc013801b045e012c0538273266a124c237801b0096444ca458909249613fc394911f27ae44640c18209057e00bc22f4213a66a02f405a80a90096006401d82730a1e00d43b584f1139208441094255ac0a4a3427f803b266a012ca078492846b08d401d8daf009508d628786b30d721b049f093350925084e09c8b6d219d084637d8abf2c0213da070cb6d1c6d02ee1d281a68167102c08e85010a1d00be017961a812f12641088496805f010c00488910e6e22243dd933523ce00bc00980b3106e012c05380a50152025c17a85991b5e1c4c99a804b014e029417a870b01a62b840e9883723ce025c15880bb085603841f2833906820e8411a821305ca095435e85090a1e1ca422080f70262099c2d283cf2141099e840900720e6426c59e92b91fc102ce99a802f00260ac405d8043064e006400b801b00760d2428889451c46143c1a784470882112c2c886b30d7a1b0424993e108de189c05a80b30bd2092c13983511cb208241e581cd09020fc205dd11f079248dc13392af002e02ec28742b1a66a095e33a8db5093208462239414805f479c01e902d005e0e843b5837f24c2080c14e8231149a10dc3949426805f0ca44a980a523ce029c04b80a9007a0854021800911121eec9148c75005e112c2cc8211045a45c46e78141174651fca5b84691c0a51e412b421192a6029c0e5803d266a0e141a9867304220ac21a9c385001222243dd8215245202a43bb823104060d2c864865b296e11a47029479170d00be1948953014a479c053809701a602a401e9335008616640179157017a529c2b88353070a4a643ba4353842a08b40a085f528fe126412b43498dfa) (ReplayFast.packedGroup 6 0x1464160850f06be040c08280e5071201f42f580bb11de03c46f8863b011a100c82540f1808a146416080bb0012222c03e82d901834a9c05e40bb8a1e03dcaf3800911121eec426888b00fa19ac10f92312a0e2c4c586951b251202ec25040a1808a1464009407d80fa0024444884d008a004c10a92f119fd01f6022807d19fd022607b961880fb174c03e804518be00244448887008a3984aa540839c4602f203ec045008e0024444884d00fa4bc410a82c101ca0c442f586d90142022427e92651c06388c04182d91be2312c1a0811081130394022800900fa222442692f1042a4a24050888f10b6221c05e80370ba61bdc0228ce3129651bc67d84f304321cbc5dd867b061a02240e840a18582011cb0683110dfe1b5406080a11921030658c86c28143297c160960d0012224c3f48381174242bc03f818f037a4b6c59d40839286513203ec045001222240f78b3680b70304910404581ca01141c086ff001e19d42c1805b01b2021403e405b808a002444480e500b6488493a821504d606a4317405b81ca01141c085832c1a0024444867500b6085431780f72916388c28787390a02020c102405b81ca19d402286ff07021c542c180a12c1a003c36c82b50e96020c13690af020214242a3805b048102862c18045001e1c1496e8215014203c4072867507020ad4041874b04da0404b0690af0a1248846fc86d90a8e016c05e857515b103c62c1870525ba085407280452c1a003c060807d8cea37e418883812c1a1bfc36c80d9010601f414b837b036204246dc84910a1e03c460940d9892e1264258941526824402060c67507021bfc976826d10464b949a080d907a902862c180091112217c38285d301ca4b7410a836d0cea01146fc83110702583400786d90142030424b8083021209b485785090b7a151a084c3110ed651a40d883350e39030633a844f091651446ea40a181ca0e0433a84910932113c041807d1baa03c412d8c1306f606c46dc850e808b003c0468009110e207c444885f0f762134072827b0142030438283ff25ba085411181090ba60db40878e2302da4ea402180f7089e0c84350830d0f46011402485251239043e004888901421eec86e4109801222243dd8c7d246203dc71180a08183030402183a727cd0306a5b800f011a14bc9f340a18142529c0cb40a1801222243dd80a12452087c3e580e5003e02f444385750212030400488890f961eec072801f1569042605e85750ba6291a050c109043e039400488890142529c0878b130cbe0e3a087c0bd0aea28e2084c043294e129c9f340a18cea0214050948b0e71028604283890cea03dc31782150142009c39c4101aa5e3d6a078c675253630c4230819081cf016c8ab40e58012222442687dd219a4bc2070c00f0751037e2b380bc8193380405e40c18d8e091205dc4032466023404bd37b017902565ea874f16c102465f282c6810f51b461a407b8e1601ec73c83870dfe4cd48c480a080f7072c37e87090dfe0e1c19483e5266a073202ec71b095e4cd4a94853f05fd012e02593a702e9016e27e805a8047008c7ad404b8e0a0a1c9e2877d0efe44d43f38325050a0f12020c0bd15fa1f6a01dd60d06221bfc048402f8a8257dc55c402982820cda00fd2292462085402e401d866e003e007854300da00bc1aa800f0a860074b02810526fe012a00ec00f0a8601b4017801d06aa4dfa00ec00f2c0a150c5d2854d0299003e017800f017a00ec00f8029003a01043d4808706b2149c36d88890f76295c07b84a101924bec97f8be2808300bc014801d0b06305c00f800f09ee1e3405e86f901e21b6c6ed88890cb6010200ec01d00f6021e338801f0a1214443ba86bd253901ee00e87a91ab200bc1ac800f017a007c0148a330a4e01ec5648c2d1a26483427981370f7101ee293801d001e02f401d801f005228cc55f802f017615fc03d844f2252131422281890b5647b410a8def108101ee0cf8495038a29ba00ec00f017a007c0148a3313062afc0178c97003a19d439c8b6d010e020c2938774803b325c519801d00f6066c4c280fd065a29ba03dcc970df24c64a69811480b30c2c63f402980521c3c33a81568053251420a803f0a7e1dd400fc3a5003e1444014844b019900a6007803b003e143c280802f0b2203c402c8387259a021427885110a4e02f401485832c522224448888b105a21146a082910cb63632014c0bd1aa235546a586f917960a44634922b1779007e01d800f005e164400f80f100f6016200fc029003e19c413b8e4b07c6254a03dc02f070e00ec1ad807b0e1e19d49258a8a80f70414025c3e3009501661d880c08053003c02c80952a5e208c24c84450b0a04142938103005203dc01d802f00f60e240f94095a3ce00ec33a867101ee00bc411852700f5016607b802f0076017c04288230a4e0164338807b812a01ca02cc03b020a040c02f8029082e208c2938ba1005e0c6c07b800f00f601641d882770bca44c41e68095150901ee0078085030a00ec2c88527030205f402f80f7005e047c04b870900f61b0c95282770bca1244a4b8687012a13145b688a1030606847b2407b8a4e06040be807b00be03dc017811f0076003c2c886d703761ea420d8399016e02543d4800f0b2200bc01d8b6d01820d6c1ef844b02e20b4a060c35d178240f204bc7150b22)) (q (ReplayFast.packedGroup 6 0x245e64115801232ba089c0091a0104460048c7e821f002469241098012352a080c00918b903c60048bee81db002449540e5801229fa070c009162903560048ada8183002459c40bb80122ef2050c00915e102760048b068133133c1a64095801254ca048c0091ab5021e00485c30912355203dc00901d901a60048c40808f00245ee404586e24fb2021ce45017901060a480d4805313f405e402585e22fe200ed2b70f42044a00ac00f02f5004e17582f11731002600980150282011c009800905260282004c0bd0026011c05082150082009436c801d001222243dd846711160c0414840258026011c0508215004a00540208029064657a4527804300122244422888f0e6a222442f80450122161c5f990ca808f0054012801300d2011c3b5942d02a203048ed9461040652e2023c00911121eec0208013296e02740608087008651fc10a8467229e57cc53d804680d301a4a4a80412ade002444487bb002603040218d85042a01ea034d495002a002444888451112217c0128041002600a43b580690ce6010c060821524c6025402280910cce0b34865409593061ce203dc0871b060c92034c015004a004c188876b06fe50b41d0853529c64f3c1a886b103f62b1200ac0250082004c36c8345001e005410a809500d2010c36b8bc511121eec19f807b283a479c2f18277149a1b0a034c013068a003c00a8095042a010436c80690646010c36b86e11382051a034c345001e0254a57804103ba02540098345001e005401286d906fe01a40aa91db1c46518436b8cc3076d01a60098345001e005410a80410c1e2ecc034409580260d140078015248a1c4c38786d9004a0d6cab6404783d2211a012c6d90082004c38e8047012a009404e8673002a0854004888923ea0b3c6fc8a7a804b19cc36c871d001222243dd888b004a293c05e8015042a4aac1488466812b025432e8cac812b010432e8d490012224c3f4802925b6004c02380950392328a04ac6670cba293c67f4087802a085418040478082004c01481ad013a0f0c0048889002a08541678015042a0f0c0238c6301760382020c041013a004a020c013012a050400980870dfa0104b0880950012223c39a8015042a00a40228667013202340da84cd195a0b7c65540998012223c39a888910be010c04c897714cd026604c897114cd026637b82f31ac501065d980950026005410a802901c2026402081ad0177002444487ab111e1cd403484830d3502660148013010e0254070800911121eec00a821517b6580c9148a6101762e2a020c095001222243dd80870026005410a802924523e0c3508141013202ec63e804118f5026604a808700260054a30809924c21daa070c015042a050402240958026005410a809528da304204ac08700261bf40239611002a085401480950086501436d88890f561eeca198a7102ba2df204ac08700261bf40239611002a085405d8043280a453ca368bf0810f004c00a8215017a5254043804700ba1ecc04a8667170d0256608830f19fd021e0098015042a00a40a08045017a199ca4a82a8808b0024444885f0f7633fc67d922924920bec62f82f104b61dac64840418cf62672009c04500262b44020800911121eec0228a2b02423cb2020c045002601045688a2b010e003c0218cf92882256a043c04515a203f4046853b0012346c44488910e5a1eec39b8c77064a04c437f821503860b043a48ca88083010c0228ad11aa6350454b8474802703840228d5300ba3504009808705d230d4a5f8889105a003c022804119f1021e022805d1a8202f42b88d530cba04e2009c0451aa61974070859d00260024af4888918ee1eec3e580952376007ca31401385d2003c02280e10026085404340418082346a070c6d9006a0384023800911261fa444487cb0f7601140148ca925b6007c0de8c771cae0e2407b8325042a48840f892e481c30024447873511160114014936d19f232a40da8407011a35049ed809681831b6406082c0814305648ed82a480530384014859d01420c8c5b48af31496192c13840e196d203841a28009111e1cd4050810100760234014841116c903865b48029001e010c3708889167615dc02a40bb829602ea050c101001222243dd80a1162d0306338800f072500a60808029013b003c33886d900fb231c9fb402980fa00a41608215001222243dd832501fa26a203eca4b005301145b08b5900ba00a45278009111601f405e93db167501f6014838916b219cc4bf809d0282299c5278015044e08a474a80250ce61b64320807d220e16d4202407d8db21904a954029813a05040148c9f002a030400a8215001222243dd82c300fa2c2a060c009111602ec0a58f6c81770e0c3988ad28053027436c800f0051028691482150456005204ec0470142030405d8b59070e1b6438d81e3013902ee060804701c202ec00780f0817702ec19840c1808e039408081b303ca004a050c0c1008e011405086ff0e92004c0f28101808a2d82060c0470182039408080e181c20ba2080c37f0dfe2b34078c013042a03c414c823b146d03c614c8afa81cb011405040c1808e011406080a181422d4a060c6d90182557c17440c18e36122400980bb842a51b458440a185322bfa03ec009111e1cd4579928516d1011603e80091116011427e80c0808b160c36c80a1008a) (q (ReplayFast.packedGroup 6 0x8c1c180850d7a1afc3589180810b01fc04286ff07061c5405b808103ea16ec360818b06ee44540638b96816f01fc04286ff29560e0c38a8023016e02f48f185bb03161d8405c911500f24e3405381e9011502e61c19393226607a48739402816f01fc042802307061b040eb911510ee52142348bd30bfa0022042c1e5034901fe011832280f7008c01a404582ae473a011c0910046067408784f300fe01ec02e804502661bfc1c1854f022619d40429275001e036203fc023033a02e403d8023033a04cc0218009070602dc1ba86c1060e0c4405f80eb01221be42e9882b105e01fa075c08524fa043205bc07b00ba008c0ce814302660084021800904b602442e98b8f016e2194419807fa172044a011c07b00fe017401083831c12008c1538027001a0ee403d807f00ba00841c18e0900460a9c013800d256e0632011c103004502de0b5811280ff1b0403d805d00420e0c1bd826d02e601fc857407b830a01ec38e86ff07061c54096802903ea02f425d82690a360de414f818a80f7061409680b700f600a40758383285a07d405e941b2596535425d80270bca515c1b44185816e062408480910226114c02180090df2044c3358899227e42a4087412d833a04cc05b81130122114c0fc81a1021208bc087852d107d02de084814b1ad21c7405b812d0266003c109810f13e63842096c08503b219d407581df25ca33d41a340b7810a07640ce93ab01d6077c12880b703e6020203dc043030a04b40ce8043012201ec2278234825b0244021812d030b044c0ac86870cea066c0078a21030a0772096c04308a601ee004819b0ba207e403ac1591191010e04886f70086293c03d81130ae6227c4198075026642e405cc4f3021d01d603d8043149e024403a81130ae61bdc38387e9022a04c496d81bd246a0e3491991352582130ca3a806880f30e0c88a83790372397a021c07500420e0c37f819d0086486438e81e103ca16ec3b0818b00f202dc1359469025a44541bc82a70d821ad411282d105b607d405c815906ae0574815407587061bfc02e8075033a010ca1692192c12067c25d81f50d82075c0e8837716460a9c1e983d100fe0ed20cfc04300ba067407581df2c120e0c05b81b1145e076435f837905360b5203ac05d16f201740488a4f042e09c403a955d09ca060c117811308a6422410181fb033e02d401382490171067e25e820280eb085c138805d0ce60e0c0cd81590d0e05e41ad800120da01d42bf819e84e31dac01d8790842f01740488a4f04e2066c0ac8113042e217c43881f905bd09c6359955d294107e62678108808706740408043017a019435e83f904cd02060ce81f880b7003c33a91b100b60e24527827104622bb430d8373010109c66b08719001e19d4042838906962a9c88092e484af08843398257070a09c44748a6684e3095c02e80e884af190412b426796460b52132cf1f1e42154c7864257844219cc0ac86871cca4442110c2570c7a08843a481590d0e399212bc00902f604c40cd824509c108860cd8009048a0882049c71b0126095617f8510812700a40494247a9f204c2110c221008d090612081a0848b03dc12183ed03420c14120424381ee2512120c0fd01a908ee7a281251f3108de10f8008846b00a40fa423381ee00a428541bf87da06fa117c1090afe043a115c5710ae604f2113c02901bd088e2158408843b10ac209408d885a023210cc4310119084e268808c842310bc04642098a620232103c40d01190816294808c8407152423541fb8a9211b205ec569017907e62b580bc83eb15b405e41f388c202f20f8c465017907a623180bc83cb163405e41e18b1e02f20a8c1510179075e28180bc83a3141405e41c58dfa02f202dc00f00b506c61bf82c882730fb4aaf412d870606c2085cb3f06c9039e2b885ae81cb072417c40a18aee04da039c1e10142024403980e503ae0024742813880e7003c0e88073001208dc4714073838a15d405e86fd03420284007808d0e0a043c29881110bd6024402c80fd2462399c03987bf0f721f043dd822304321d244288735240a1cdc3f0811507fe12340e18391225a042c09640a1801e028412380088143071406a8575017a039c06a81a101fa02442e9888503ca0282073c10d01ce388a0f2c7050be507460e881e181aa15ec08941d183a2003c512819102b21a1c0eb81dd8c76421a02bc67100ae17fa0ebc00f048d074605e857501a9073646388e283973a1404841c5821215e406a40cfa66a014c94780cf0383029431541bb88060232091c56f001103b60768091024600220dad009200a154c7b941b3840e0a8a078c30b061203c20d8c3190a95048e74281228353003c06041a78f761f2c00f41a59c0602f2025c1c9009500260048d5480e700240394059801201620d1c009038101d600480748343002451940bf801202fa07fc00901fd067e004823280670024019419b801235620cbc0091735064600489548313002449241858012322a0c1c00913dd06060048ca682f700245eb4175801235420b8c0091e4d05b60048b2682bb00247434159801222820abc0090959055600494d6829f00247ef414d8012325a0a5c00912f905260048978828f0024607414580122ed20a0c009191d04f60048cf082730024524413780122d5a098c00916d5048e00488ec823f) (ReplayFast.packedGroup 6 0x1240c0938b007d0126014938b0066003c001955d02f6008c00a803f81e205c40c49102806f02c424d403380525282011c07f002a008c0d0401580061b54019801503fd00ce01b80330ce619c4048810b017a00fc2bb8c750e9e047a019c0370e16000c024800f0cea03b4116820f00661624494807280930624098800902e23b0201fc0a1018100de01f8037046e04c201bc03f006e05ec02480c1026e15dc0704049807e002402481cb18e9012601f803702f601240c49202809300fc01b817b001205c41fb8100808b2de4830403f800649142ef81fc806f000c00781cd001e190c01b8197045a151c4d74037801e138a019c0910012065ca0c4023821e042406a889b00d1000e01f8023000602b412b8037001e52446df917902b201140199421044d011601f8023015a000c12b8037001e19cc12f815f0962080c022403f815a000c12b80370ce600fca95843f240100fe00180ad04ae00dc0ac86872b06003c02440238d0e02b40018257006e178c0078673070a056401f81c50106486402296170046270c07d4045815a000c12b80370052020c007809502b202442f182150452011402a8061065d011607b819b0bb202b412f844f009900fe1178b79213207e408940378ce619044dd80570199000e0ac8687000500c60c093188007000c05d80ad006200dc022800f0e3614fc4a2803f02fd01160078045006600a4041805502fa4b42022c00f003613fc12f808b011e02940548beb00fe143c101929f019100de02f80bb001e10ec21f8045012e009c00d957a8063000c05d800f006e00c421d843f008a480404bd41b009331c40198226808b37c49fe8e20806f02ec05685f5008e00dc07c94ab01d100de0cd80910bb205546e791d322e2085405d800f030200cc0e280290106517c70680f724c21b5c3b580bd2632198c2bb8c74806702440fd822f16f2423c22981128063011c0cd80ad0122176400180bb001e06040b080310caa218442f885910e2183401986970122066c05d800f03020a0c0918fd5090a271a019c091001e060432a88670f623b0c7878edd04a604c2018c5eb04b609740188ec31dca3bc401b827d00920fac1118edd0fda4abc97591ab038e036c0228f030956087428e811d1d2d00c62f5828104fe3f547ed8fc5006201241f592af25d6088c3f691ab038e036c0198fe91ce63fac022c5991b2e025a019c00f0a7e1e5c2cc811d1fc63fac798851d02a5000e05d800f030202b40cd809102aa1a1c0ac85d9000600cca4785fb1fda14fc35e82770a1e01ccaea8a5b008a0a047824003812217640079171021a40dc97582a1052a11a400181a9028a02f4aef876b028d043683b800f021a11a48488123000611cc750909a8247003c0d482eb028904360548952817702b4320810d0d0e05647f680bb0c1217ea05dc19b0c8204c48438207043602ea086d171084a02b43208057026204341228215008e0bac87a8324821b1904066c4e5030606448404057819a392402b8546815b18f4110819b001217440868131263e08dc33288530f8648a408880150159043600485d1032e08b40ba8ded0be2505c42980730f8601fc02c831e81c3480c07040f98a7e1ae407c924b0a1502c605891448217011c098828b022103ce0798366810f4f5404340eb81b200d2065c74f012102de43782de815704cc2be80c88137133c6c480e70219021610290ec80cf01b437483ed0e32045c99a80cb26564a3c02993510b16014427383df014a02a41f48019002e434c1bf839b0a1e1fe4037802900ce29643448d9f1f9902068cb82012a7d00eea398d1e802b0df4011837d002a00ec0a6827b010a1dac136942d026601cc37f8215053a44441518029045e020200ac0150036005c1be83a10ed6056413d80850122096c03983812486042c3588267024500561be83a10ed60564048825b285a04cc1c080ab002a095c0858b79045e1ac42918113001e026c4b940158ed60a74055837d07420564048826d04b650b409983810dfe4444085822f04621ac42918015022502ae1be876b04f60214136942d0702490c0a894b880ab02dc0fa402380460364039809102aa1974441885100aa1dac12d813101564f0436a827100110156011807300d201540758ee900110436014914c81d7008c03981551d8204c202ac09100aa215c123819a81b3036401180dd82aa002406e884f0122174c98f813081b3024432e81550046035408a80731106036443183110076066c17d825b0c9e0e3448a81c303410366011807302aa090406c40dd80e6064a06cd4d300d10276a69809c818f0514080813d0282073c1778288817f084c87640998aee440c07b80988157066c0558090817b0514060874f020102dea6a80bc815705644e340218042021410d81308043021433486ff004252ac03f40818df21c1c91682e68043020401080ab015f15cc0894021a55601ec01180210e3a003c13b80dd05c217f2055c0810df202141c181151c561c1c034831105de1fa43d880aa80cb01940fa407b80f601fa056c069025e04c2051c0a503b6050c93f40878146172203dc07b010e008c33b40ab9042429203dc6ff295601ea051c4351b2d021e3878023010d021601180468103067404040218dfe0084a55832281031bfc0428065014602ac05680af00420204a558596810b)))) (q (q (ReplayFast.packedGroup 6 0x20cc01f8a4b00aa489c064857d090e14b44d44055826620f40ce403f858a2114267857703920394073809b0afa00fc064404d805a000c5a3803516b22ca4007805b040a084c9ab8a4a809300b41168121035a0bf47e04035808e00d437c82b6806b000c02b8d2f16ca01345b08035167619ac5b480550091015e0268b61006a015c4d4404d80061774001803516761c5c023819916ca098c5a386cb040e013202ac003006a0fba026cb69027e176405b40478a82000a01ac0030a82000c38b803503322d94007804d13521a1c09f8b65168e28841048046806b2d8401a89a8809b00b459486750ce22bcc0908b6929522d840b2950914962c5c97b848916c1012609f8134806b003c0018049000600b45a38b290042073c01a866500aa2c241e08b1700b6084c0264035805a2ca401a8a4a80ab00843328213005a2ca40e78b4701ce0714014805480af00b45948b3b0cd62d1c10480570042073c2bb84cf295243b202bc003167606ec1f7910516d1015600186d300aa1504284405580420a3402b8a4b0bd606cc016866526460b8c91081ac809b06b49914021805a32940108d41035e2d62010c05512d20084016800300aa013402e896904ee2f3c02f8b5905fa086c4e5911d23e1017e5e785fb1a920c8c10a826080bb00b465282f116b101560168acb194a00d60168a91009a015407e805d006a2d6202ec04d0426015a02cc77f108a05bca9a8e290155015e2bc80fd0b621da44214055944e15e410985b110921fa496d89a8809b01345088205144d0136104828d1a29012638b85411545011e1039082808726b4001403f81ee384a01ad43d25b500ce75b8f10805b000c0368543005a00cc3868067000600cc016806d223a150c94788c08067000c036802d26a21ba401983ed0e320fa403183e0805b000c92e803300da150c1f685270e320eec95b928f00a236ac02995872c3e4cac9a7858b0106006400b80a7014a02a46cf95a70492143c35c86bd216617ec01a827b070a42ec101868b005a11ec01f81b502b609941298195024a1e1476d402d96ca266c842907d005a16941a140358df2010c6c3803f00ee00d45e4404388f601dc01fcfd31fc202347ec40358ae202fa019c00300da150c257403187020e0c1df401588520fd4ac180de801b3dec513400999f608e460840038342003400180d90222002406a811502ba147a004c01502960424004800d14ce00862c589c2802b003400480030b3a00540218a4f022620a4087817100b2199c0e2857f0131005600680090006005400781130bc6036408a814b01aa29340b885090a4e2f9a00ac59d0012003400a836f02250056001800d01b2045408780d502e208145f3400d809200cc0c0800d00e6011c06a8155002900360068031001200a401a827700421c4c2fe4021807e00340108177010500860068033000600840488171030201340c780f700aa05b417e80bd01fe40742428ed480ab000c1af404d8066477a01fc00d006600c40048029019207d402a81f102be1424389855123be062a010c0290006008403f81a5033a028c70482b703ca16dc0fa927f2b8a02e40538078806345c40068083001a00a4a2f8215006600d40c081c5000603dc08180311c1a2aa458e816d24c2055402a901d201606740be81a31daa121498c403580c20192018c033004205c410a80030342040c08280f7001a00a40e280091c1a2c740b682fd00a237c452e901d018e1a14811847d006100ce00680290006002428780f70066430410a83250f7e1e74098816d04b100ce00680290a12003c2a3800d0066002433880910052143c2848983006a074c24b84c509b216cc227934902a2041ca2f929d11c6173c03a4035801e4ada019c1c5001200a4287850900060e2c3b7803324fa16d406180c88067000c38e400d829e003200ac033034100360068047015e005437c815910e900560068047021e1be44418735001200542be822f022642b42628263272a491200ac6f9113244fc04887db02250036004800f0ce201f2004c0dd001200340d0400980f600d400a803f021201640b88009022619ac2b982432205003603d8035002a00fc08480590a7e012408881710012044c335810f029607140148233001a440c91887b90f8a35bc0348e170336038c098403f80f605c400a8113021e00fc0d0852d196100fe02481cf034100d600180eb002a00240898111037600fa00ac0dd002a00d40018009034e21c497284c50cca057434d40498006045201fc45d026100d603d81108067070c4f640238426021200ac0030069001e94780828007000c04980148007008c00a800300ba01cc048871b048a052406a813102223a140038009047a044a011c0150006024412286ff2c2200242e988850261000e0238033000609bc01f40038066000c0118091009208544718196809300540f1871b048a0c943dc920502220c2c0798c0c8047008c08080cb018100ce001801500661b540ff80730df209140a780fe8067053c03986f9002a0914019403f802a0e1c09c8a6c80470054122866f0ae6008c37c803395d20272011c5730cde1be400a80030daa07fc12280fe802b043c0118033045e005408480690ae2084c21081a08047003c0198023012a0244115822f02e22264089913f08a6524c0874033804600540148033001e) (q (ReplayFast.packedGroup 6 0x7c00082390022032c60e8025040e343480f4009808a139422480c709ca00aca48801f006e00d400e80011b7e01a4359809101a603bc00480df002644dc2298d56806f01d404c80690e1e509a01ac22d024200d2009c03b002645e4a48876700724162009c005002200ac009803b007a0114062849f009201c400082bb00fe2fac080905d006e12ec020859901ea06dc7a6407f8d0e41b2038c07101620b7483640718056092c013868720ba53548364049808a0014008802b002600ec349803c808300146e68f9d1f2e02c425d90e504d216647b48f95036e0324794824f0a2e2254000403da042409c25d8beb22f200dc08082690b3201147c8902b203606dc16580f51e7900ee00980050a2600ec810803d008a12c406b8f910b46345201ec5a11a2900ee008802b002600142898d1f009a03c401d80450b422c8201dc02b292236fc00e8449226d00768c8824f22e60244a9f806680270044009801d008900e606991c0805701e404d401d8892414a009d01f00221a4c829905500f21a1a008c00500261394022802b043205a4821901d00221a4c0814013a56e001401c801304320074610804480731ebc3ec401da56e0864108804520924074069851309da03c42588db4802700148218169022e0112002c013011e026c033870f000a0074310959500890076009809b00f20056047806701c203443d092b701c5001600280d101790016009809b0c2e000404780670e221c3c03c80db0c02409471892b7003a3b7c0028fca802738cc009906517d602c4080807f20d243dc5f580b12c12366c55e81b70192093c77e80708027004c01c80e10082347c00f803b0afa38c405f801520a214746a280611e8e08340578d4f1f3603cc2d29491008900e607080cd084e0114828808d208d004e0208687007a464400f9025002640b4155953f0072012404c403d803e3c2c01e90670093311487b40418d0e041c82892a920d2419c00f804b0092196c38780670082024409780708093007c834804900ce02449ba8041043e3f2a025c075040e03fa024c71123220124025918b0101041e833810701c212cc87b41078886109a081d06902d24132080c0b11c8103fe33d8d2281bf52443b391792382037a07ec213083d00c62bf8020805f4804214402d805a00c2012c02d0049000e0178002802700b400940fb837e000a07cc02d0a19002e005800281e7059c00140f1805a08fa076c02d035903ae01681ec81d300b41df40e5805a11c2071c02d163503860168aa681bb00b46bf40db972a000a06cc02d151103560168aaa819b00b48db40cb9526000a064c1190005031e0168e82818700b4b1040c1805a279a05fc02d26cd02f60169332817700b487040b9a24e000a05bc02d152102be0169596815b00b4ac440ab805a2632051d59300050286016947a813f2034001409da22e000a04dd0f3000502663798002812f1bac00140958dca000a049c717000502463698002811f1b44001408b8a86000a042c02d1921020e0168c4280ff00b4181407d805a07aa03dc02d13d101e631b800280ef00b417e40758c72000a039c6e9000501b6376800280d31bc400140678dde000a032c02d17f1018e0168ca880c300b4655405f805a329202ec6e70005016e86a8bb080af00b41aa40558bba000a026c02d19290116001804d00ae01147e490630c7226a410f805a808b000c02b80450c6e150c8794045808a36cc001805720c618e43bb804d1e8a015402e905f0a2a284202ec0030a86015a02ac00300ae01348308c71209e284428b8054809700b415c40458006015c02689a9008a012c1c090630c72016c10f8fc92246471202dc04d1455011602b805b00be011402e805680bf0ab4001405d8006150c15b405b805a01349439038803b0074116405780ae417c02e8a950006016c02b86d10dde1c44536405b800600b402b804d00be3e6402d86d1172a1bbc4d48717131e087c2c58fc880b7015c02d8d0d209d016e02b805b20bd017e016800300ae417c0f581e70e2e1bbc368842700bb413c02dc2112089012e026804a80b300b455582071321015e0018541251e020c022c04d001a011202ac54320bd01360268f9900aa417c094812b1e8a242478c40558006150c026928f00a2014c78c8017014a047411d404d800638bc02a932b00ae15140264057805a000c995924b266a07ac9d695892b2e2a240d582af0c6e046202ad24b02364cac78c8f45024e417c2259062809b000c82f8a93009a3c6491d8f450252492c7cc404d8256049c7cc811b1e89012e01681f72235010e3a88042807f00a428480030a86001a01ac02d035a0c4a011c003005a15040f58a91024208b47c286e91f0d007e0168b29006a2d6400f8023149600fc19180f7162e26a40e781ad051100fe04189a9005a2d1c01a8b590afe15c400f8b290a5a06b42d64023805a007c5798b47165200d45ac89a9039215e407e852d0096016435287c10641007e01694a916d22d1c594803516b2197400f8a4b0af2072401f8023001e2cea00fc02d0006013458b94a9168e2ca401a8b59003e071401489a9039e14b41e08cb116122cec369809f149e06ca00fc04d162e2da432e94a9168e00d45ac85710afe0a44279870721a244d43e9801f167501360168b690cba52a45a38b29006a2d640268b3b058a) (ReplayFast.packedGroup 5 0x1c00b8020800f167499589cb002a001c5bc80cf001a007c7d8400d8b3a00c4006804d18d640d455a401f8b3a02da00ec751012d005e00980470b99002e5bc8fb1093a002a009c70f0026003c0ea4013804e009400e80170126004c00f805f010a14b4267909522f200fc2bf909c803f06bc00f4027803a199404989a914060a3c03d4025803a01343328093003e345467184cf051d0076012801d1a35009600b870f00aa51f200eca2b012633e46a0806326da133c0e780e7007d002e5a18cf28003002c000401b85da000200cc33d0001005e04a8000802b01cc000401380ba0002008cc651d822c32004c5710ae633ca002c0570001000e02680d5015626e2000c00900024cd4002800326b607046be400380064cd4002800901b2404403640098002022c94740058006000403e808b256e4a3c02980511b56001c05280a9002e006c02295a700de03f41ee84928007011c000c0050006004401580bb01c20004034809d01224ddc004802f226d00266a28d1f0a5a28b2000c0050022000c07080dd0056007c03a80010b3200240308d4f1a8a1994106828f0b4238d2004c01105c6007c0098001000601d46a0800f0012133c67c4013843e44ac60288528003000c03a80110056007c04980cb00ce4ddc3598001002608e461a821f01122232009cd4f1876483c6ab40038006001602180048007004400a80130126027403386b10032011407580770c7e550c0014019802a00440b4821901a2013c30c9042802700840098010802b00540084013819a084c02240118026023c04d807900ce024c0084013803e004c030801905e2409400e901f1c7a4adc07784930656011200ec2112039006600c801300c2007c03a8d4f05e219940f78e19051e1f8410684c5078a35140de80a28033004c030801f013a351400882f11c32083402a8d4e8027004c04c80690e1e1ac42fb801300d2024404c87110e1e007c01a8179000208e401b4013802601d401a801f0032000411c801d014e00dc04880670e1e1c4425a40138026006600e82db05ba02d4012824d004e006481580390c7e108c025901e8073406c812824d0416009c8c88075006a193c214958b20fe030a00cc01d05b602d4012824d004e082c00c82dd232203b432784292b163114022869320aa41047a690690a2e030a012d1910122032c03380110e221c3c03a808100690076012801d049e45cc04880cb00d203b47df812100ea0042012c01f000208e401c8069012200948144039803e000411c801300ea00dc0658449008a00e41788e19003e0bc40d78d411016003c67c403980be133c0078084806f30d40d780648027))) (q (ReplayFast.packedGroup 4 0x2c0078427001200047d68fa5011a3e8a008c003040e0004840400f80160af2006c0010026033c045801c80170004045801300390026002932b01161422002c001000e004c35986c10172025c283800500fa02840a180ac800b001400980010d66025c045964c800b004c00086b3012e022c08b801300021acc04b808b256e141c0c38db90d7a162c2fd86c1000e0024a90800500324afc011400980260004359809701164adc28381870012002c27f802907ba04ea005c01300021acc04b8507030e36e4045840f006602cc01480b916f213fc93580fd001609940ad9081024a0162004c01300021acc04b808b0579000600a851101ee0044006800f0026027c02a8015000e1424014801725560e0c082936d000a4754000801b010e007c10a800d001e1be40049318803f00340078055000e4e7433b4017802a1352008c0151879003600a89ca800f001c009800d01160952006c013000a0244003808b012e1ca400f800d002e03dc003800f0026027c02a84f10d7200a40128011004231d2008c571235e1be4008857f0a5a53a44f88082804b004c32d805a804348c489a830b0df201ac9198b3119be33b43568cea803f005c07b80070116003c02a89dd13fa46bc28480290ae2160200bc00701161442006c00701161352003c1172656) (q (ReplayFast.packedGroup 1 0x2c2c592b7001e109c0068001000e1bfc0098009000603e43658011040e3f64777902f050603a401690bb055603044f580fd04b619ec0b180e48013) (ReplayFast.packedGroup 0 0x50a1e004c000809f251d0006001800101f5000e00581172c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35386 : (runProg 6 (evenMask 217) (s35386,get4 s35386 0) p35386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h56 h63 h64 h68 h76 h84 h90 h98 h106 h107 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R (R Z7595 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R Z4855 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,Z5447,Z1718,Z1718⟩,⟨Z2613,Z6440,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3840,(R Z7825 u52 52),Z291⟩,⟨Z1082,(R (R Z4978 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1937,Z5587,Z1937,Z1937⟩,⟨Z2837,Z6897,Z2837,Z2837⟩⟩,⟨⟨(R Z462 u42 42),(R Z4239 u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1232 u120 120),(R Z5096 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5752 u63 63) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 Z3181 62),(R Z7034 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z689,(R Z4734 u76 76),Z689,Z689⟩,⟨(R u126 Z1535 126),Z5224,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2406,Z6112,Z2406,Z2406⟩,⟨Z3458,(R Z7390 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R Z7691 u28 28),(R u65 Z30 65)⟩,⟨(R u26 Z882 26),(R Z4884 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5483,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2655,Z6512,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3877,(R Z7852 u52 52),(R u7 Z317 7)⟩,⟨Z1114,(R Z5003 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4391,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5121 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R Z5812 u107 107) u117 117),Z2210,Z2210⟩,⟨Z3318,(R Z7170 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4761 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,Z5247,Z1580,Z1580⟩,⟨Z2459,Z6208,Z2459,Z2459⟩,⟨Z3519,(R Z7452 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7740 u28 28),(R u65 Z67 65)⟩,⟨Z942,(R Z4913 u84 84),Z942,Z942⟩,⟨(R u68 Z1853 68),(R (R Z5508 u63 63) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6584,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4025 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R Z5035 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z5676 u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6957 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z626,Z4523,Z626,Z626⟩,⟨Z1374,(R (R Z5159 u84 84) u107 107),Z1374,Z1374⟩,⟨(R u106 Z2280 106),(R (R Z5842 u63 63) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨Z765,(R (R Z4804 u76 76) u107 107),Z765,Z765⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5285,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z6284,Z2499,Z2499⟩,⟨Z3569,Z7518,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R Z7760 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R (R Z4936 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1899,(R Z5551 u107 107),Z1899,Z1899⟩,⟨(R u62 Z2780 62),Z6688,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4139 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5060 u84 84),Z1177,Z1177⟩,⟨Z2071,(R (R Z5721 u107 107) u117 117),Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4647 u63 63) u127 127),Z654,Z654⟩,⟨Z1447,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1447,Z1447⟩,⟨Z2334,Z6036,Z2334,Z2334⟩,⟨Z3427,(R Z7285 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z799,(R (R Z4829 u76 76) u107 107),Z799,Z799⟩,⟨Z1654,Z5420,Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z6364 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7559 u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R Z7630 u52 52),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4870 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),Z5457,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2633,Z6460,Z2633,Z2633⟩⟩,⟨⟨Z295,Z3859,Z7834,Z295⟩,⟨Z1095,Z4983,Z1095,Z1095⟩,⟨Z1953,Z5601,Z1953,Z1953⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6901,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z493,Z4316,Z493,Z493⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z5794 u107 107),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3195 126),(R Z7051 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4739 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1546 126),Z5233,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u63 63),Z6136,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3472,(R Z7413 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3732,(R (R Z7695 u28 28) u52 52),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R (R Z4890 u76 76) u117 117),Z909,Z909⟩,⟨(R (R Z1817 u67 67) u107 107),Z5489,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2661,(R Z6536 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),(R Z3973 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R Z5008 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6928,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z553,(R Z4408 u117 117),Z553,Z553⟩,⟨Z1352,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1352,Z1352⟩,⟨Z2247,(R Z5819 u117 117),Z2247,Z2247⟩,⟨Z3322,(R Z7192 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5254 u117 117),Z1585,Z1585⟩,⟨Z2472,Z6224,Z2472,Z2472⟩,⟨Z3527,Z7476,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R (R Z7745 u28 28) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4919 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u68 Z1863 68),(R Z5517 u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2729,(R Z6628 u98 98),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2038 56),(R (R Z5686 u63 63) u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3022 57),(R Z6972 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,Z4548,Z632,Z632⟩,⟨Z1389,(R Z5165 u84 84),Z1389,Z1389⟩,⟨Z2295,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2295,Z2295⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z774,(R (R Z4809 u76 76) u117 117),Z774,Z774⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R Z2503 u110 110),Z6304,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3589,(R Z7526 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3820,(R Z7765 u28 28),Z262⟩,⟨Z1049,Z4959,Z1049,Z1049⟩,⟨(R Z1920 u117 117),(R Z5557 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6885,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4167 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨(R Z2079 u120 120),(R (R Z5731 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3117,Z7017,Z3117,Z3117⟩⟩,⟨⟨Z667,(R (R Z4672 u63 63) u127 127),Z667,Z667⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2344 u110 110),Z6048,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3434,(R Z7297 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1658,Z5425,Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z6384,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,Z7563,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R (R Z5463 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2643,Z6476,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z302 7),Z3863,(R Z7842 u52 52),(R u7 Z302 7)⟩,⟨(R Z1101 u30 30),(R (R Z4990 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5607 u63 63) u127 127),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6913,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z514,Z4340,Z514,Z514⟩,⟨(R u121 Z1274 121),(R Z5110 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R Z5798 u107 107) u117 117),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3203 126),(R Z7080 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z705,(R Z4746 u76 76),Z705,Z705⟩,⟨Z1555,(R Z5238 u107 107),Z1555,Z1555⟩,⟨(R (R Z2448 u107 107) u127 127),Z6172,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3503,(R Z7434 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R Z7725 u52 52),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,(R Z5495 u117 117),Z1823,Z1823⟩,⟨Z2665,(R Z6555 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),(R Z3983 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,(R Z5023 u107 107),Z1126,Z1126⟩,⟨(R u71 Z2007 71),Z5655,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6934,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4427,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1360,(R Z5141 u84 84),Z1360,Z1360⟩,⟨Z2251,(R (R Z5827 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3328,Z7214,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4775 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),Z5262,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2480 u64 64),Z6244,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z7486 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3780,(R Z7750 u28 28),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z969 u67 67),Z4924,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1873,Z5525,Z1873,Z1873⟩,⟨Z2738,(R Z6648 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4087 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2047 56),(R (R Z5692 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3046 121),Z6979,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z644,(R Z4591 u107 107),Z644,Z644⟩,⟨Z1393,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1393,Z1393⟩,⟨Z2308,(R Z5858 u117 117),Z2308,Z2308⟩,⟨Z3388,(R Z7268 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z779,(R Z4818 u76 76),Z779,Z779⟩,⟨Z1641,(R Z5299 u117 117),Z1641,Z1641⟩,⟨(R u57 Z2509 57),Z6324,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7530 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z269,Z3827,(R Z7800 u98 98),Z269⟩,⟨Z1070,(R (R Z4965 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1924,(R Z5562 u117 117),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6889,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1200 56),(R Z5071 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R Z3121 u122 122),Z7021,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4708 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1487,Z5211,Z1487,Z1487⟩,⟨(R u62 Z2351 62),Z6068,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4845 u76 76) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1674 1),(R (R Z5430 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6404,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7679,(R u65 Z22 65)⟩,⟨(R u26 Z873 26),(R (R Z4879 u76 76) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1791,(R (R Z5477 u107 107) u117 117),Z1791,Z1791⟩,⟨Z2647,(R Z6495 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z308 7),Z3873,Z7847,(R u7 Z308 7)⟩,⟨Z1106,Z4995,Z1106,Z1106⟩,⟨(R (R Z1976 u98 98) u110 110),Z5626,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6918,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z519,Z4375,Z519,Z519⟩,⟨(R u121 Z1280 121),(R Z5115 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,(R Z5805 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3303 126),(R Z7132 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4754 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1565,Z5242,Z1565,Z1565⟩,⟨(R (R Z2452 u107 107) u127 127),Z6188,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3509,(R Z7448 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3752,(R Z7736 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z926,(R Z4907 u84 84),Z926,Z926⟩,⟨Z1849,Z5501,Z1849,Z1849⟩,⟨Z2706,(R Z6568 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z334,(R Z4007 u76 76),Z334,Z334⟩,⟨(R u7 Z1132 7),Z5030,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5659 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),(R Z6949 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z620,Z4483,Z620,Z620⟩,⟨Z1368,(R Z5146 u84 84),Z1368,Z1368⟩,⟨Z2261,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2261,Z2261⟩,⟨Z3339,Z7234,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),(R Z4782 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R Z5278 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2489,Z6260,Z2489,Z2489⟩,⟨Z3563,(R Z7502 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R Z7756 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z4930,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1893,Z5535,Z1893,Z1893⟩,⟨Z2744,Z6664,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4119 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2058,Z2058⟩,⟨Z3071,Z6988,Z3071,Z3071⟩⟩,⟨⟨Z650,(R (R (R Z4620 u63 63) u107 107) u127 127),Z650,Z650⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2318,(R (R Z5868 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3415,Z7278,Z3415,Z3415⟩⟩,⟨⟨Z787,(R (R Z4822 u76 76) u117 117),Z787,Z787⟩,⟨Z1649,(R Z5308 u117 117),Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z6348,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7550 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z287,Z3832,Z7818,Z287⟩,⟨(R Z1075 u117 117),Z4971,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1929,(R Z5577 u117 117),Z1929,Z1929⟩,⟨Z2825,(R Z6893 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u26 Z443 26),Z4203,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1222,(R Z5090 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2100 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7025 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4729 u63 63) u127 127),Z680,Z680⟩,⟨Z1497,(R Z5218 u117 117),Z1497,Z1497⟩,⟨(R u62 Z2364 62),Z6092,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,(R Z7357 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z819 1),(R Z4851 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),Z6416,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3645,(R Z7591 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R (R Z5453 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2629,(R Z6444 u52 52),Z2629,Z2629⟩⟩,⟨⟨Z292,Z3841,Z7829,Z292⟩,⟨Z1088,Z4979,Z1088,Z1088⟩,⟨Z1939,(R Z5594 u117 117),Z1939,Z1939⟩,⟨Z2838,Z6898,Z2838,Z2838⟩⟩,⟨⟨(R u106 Z473 106),Z4248,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5789 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),Z7035,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z692,(R Z4736 u76 76),Z692,Z692⟩,⟨(R u126 Z1536 126),Z5227,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2408,Z6116,Z2408,Z2408⟩,⟨Z3469,Z7396,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7692 u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z884 26),(R (R Z4885 u76 76) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1814 u67 67),(R Z5484 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2656,Z6516,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3878,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,Z5004,Z1115,Z1115⟩,⟨(R u7 Z1987 7),(R Z5634 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R Z6924 u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4392,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5122 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2212,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2212,Z2212⟩,⟨Z3319,Z7175,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4762 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R Z5249 u107 107),Z1581,Z1581⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3521,(R (R Z7466 u52 52) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R (R Z7741 u28 28) u98 98),(R u65 Z69 65)⟩,⟨Z943,(R Z4914 u84 84),Z943,Z943⟩,⟨(R u68 Z1854 68),Z5510,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6592,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4027 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5678 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6958,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z628,Z4524,Z628,Z628⟩,⟨Z1375,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1375,Z1375⟩,⟨(R u106 Z2282 106),Z5845,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3376,Z7245,Z3376,Z3376⟩⟩,⟨⟨Z770,(R Z4805 u76 76),Z770,Z770⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5288 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2500,Z6292,Z2500,Z2500⟩,⟨Z3570,(R Z7520 u52 52),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,Z4953,Z1041,Z1041⟩,⟨Z1902,(R Z5552 u107 107),Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4143 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5062 u84 84),Z1182,Z1182⟩,⟨Z2074,(R (R (R Z5724 u63 63) u107 107) u127 127),Z2074,Z2074⟩,⟨Z3114,Z7003,Z3114,Z3114⟩⟩,⟨⟨Z657,(R (R Z4648 u63 63) u127 127),Z657,Z657⟩,⟨Z1461,(R (R Z5183 u84 84) u117 117),Z1461,Z1461⟩,⟨Z2336,Z6040,Z2336,Z2336⟩,⟨Z3428,(R Z7290 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z800,(R Z4832 u76 76),Z800,Z800⟩,⟨Z1655,(R Z5422 u107 107),Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z6368,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7560,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,(R Z7633 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4871 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R Z6464 u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z296,Z3860,(R Z7835 u52 52),Z296⟩,⟨(R Z1097 u30 30),Z4985,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,Z5602,Z1954,Z1954⟩,⟨(R (R Z2874 u117 117) u120 120),Z6905,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z497,Z4327,Z497,Z497⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5102 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3197 126),(R Z7058 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4740 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1547 u90 90),(R (R Z5234 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2427 u63 63),Z6148,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3489,(R Z7421 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7696 u28 28),Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4893 u63 63) u76 76) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R Z5490 u117 117),Z1818,Z1818⟩,⟨Z2662,(R Z6548 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),(R Z3975 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,(R (R Z5011 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6929,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z559,Z4416,Z559,Z559⟩,⟨Z1353,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1353,Z1353⟩,⟨Z2248,Z5821,Z2248,Z2248⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),(R Z4771 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R (R Z5257 u63 63) u127 127),Z1590,Z1590⟩,⟨(R Z2475 u64 64),(R Z6228 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R Z7477 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3775,(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1864 68),(R (R Z5520 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2731,Z6632,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z363 71),Z4063,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5688,Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z6975,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z635,(R (R Z4549 u63 63) u127 127),Z635,Z635⟩,⟨Z1390,(R Z5166 u84 84),Z1390,Z1390⟩,⟨Z2297,(R (R Z5852 u63 63) u127 127),Z2297,Z2297⟩,⟨Z3384,(R (R Z7255 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z775,(R (R (R Z4812 u63 63) u76 76) u127 127),Z775,Z775⟩,⟨Z1638,(R Z5294 u117 117),Z1638,Z1638⟩,⟨(R Z2504 u110 110),Z6308,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3591,(R Z7527 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z265,Z3823,(R (R Z7766 u28 28) u52 52),Z265⟩,⟨Z1051,Z4960,Z1051,Z1051⟩,⟨(R Z1921 u117 117),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),Z6886,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4175 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1195 56),(R Z5067 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2080 u120 120),Z5732,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3118 u122 122),Z7018,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z670,(R Z4679 u117 117),Z670,Z670⟩,⟨(R Z1472 u30 30),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2345 u110 110),Z6052,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3437,(R Z7305 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R Z807 u76 76),(R Z4838 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),Z5426,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6392,Z2560,Z2560⟩,⟨Z3620,Z7565,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R Z7650 u28 28) u52 52),(R u1 Z18 1)⟩,⟨Z859,(R Z4876 u76 76),Z859,Z859⟩,⟨Z1787,(R Z5473 u107 107),Z1787,Z1787⟩,⟨Z2644,Z6480,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),Z3864,Z7843,(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),Z4991,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5619 u107 107),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u56 Z2888 56),Z6914,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z515,(R Z4355 u117 117),Z515,Z515⟩,⟨(R u121 Z1276 121),(R (R Z5111 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z5800 u107 107),Z2194,Z2194⟩,⟨(R u126 Z3208 126),Z7091,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4747 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5239,Z1558,Z1558⟩,⟨(R Z2449 u107 107),Z6176,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7442 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7727,(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,Z5497,Z1829,Z1829⟩,⟨Z2694,(R Z6556 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R Z3995 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R Z5027 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2010 71),Z5656,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z6936 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R (R Z4465 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1363 u28 28),(R Z5142 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,(R Z5828 u117 117),Z2252,Z2252⟩,⟨Z3333,(R Z7217 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R Z4777 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),(R Z5264 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2485,Z6248,Z2485,Z2485⟩,⟨Z3545,(R Z7488 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3783,(R (R Z7752 u28 28) u52 52),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨Z1879,Z5527,Z1879,Z1879⟩,⟨Z2740,Z6652,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4091,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1165 71),(R Z5047 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2050 56),(R (R Z5697 u63 63) u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z3048 121),(R Z6980 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z646,(R Z4595 u107 107),Z646,Z646⟩,⟨Z1427,(R Z5172 u84 84),Z1427,Z1427⟩,⟨Z2310,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3390,(R Z7269 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z780,(R Z4819 u76 76),Z780,Z780⟩,⟨Z1642,Z5301,Z1642,Z1642⟩,⟨(R u57 Z2512 57),Z6328,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R (R Z7544 u52 52) u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z270,Z3828,(R (R Z7810 u52 52) u98 98),Z270⟩,⟨(R Z1072 u117 117),Z4967,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,(R (R Z5565 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u126 Z2816 126),Z6890,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4195,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1202 56),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u122 122),Z7022,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1490,Z5214,Z1490,Z1490⟩,⟨(R u62 Z2356 62),Z6076,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7330 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4847 u76 76),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5432,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6408,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3641,(R Z7588 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7688 u28 28),(R u65 Z23 65)⟩,⟨(R u26 Z875 26),(R Z4881 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1794,(R Z5479 u107 107),Z1794,Z1794⟩,⟨Z2649,(R Z6496 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),Z3874,(R Z7848 u52 52),(R u7 Z309 7)⟩,⟨Z1108,Z4997,Z1108,Z1108⟩,⟨Z1977,(R Z5628 u117 117),Z1977,Z1977⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6919,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4380,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1282 u90 90),(R Z5116 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2206,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2206,Z2206⟩,⟨(R u126 Z3306 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4755 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z5243 u117 117),Z1574,Z1574⟩,⟨(R (R Z2453 u107 107) u127 127),Z6192,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3510,(R Z7449 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3754,(R Z7737 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨Z932,(R Z4908 u84 84),Z932,Z932⟩,⟨Z1850,(R (R Z5502 u63 63) u127 127),Z1850,Z1850⟩,⟨(R Z2713 u120 120),(R Z6572 u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4015 u76 76) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5031,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5661,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6953,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z621,(R Z4500 u117 117),Z621,Z621⟩,⟨Z1369,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1369,Z1369⟩,⟨Z2262,(R (R Z5837 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3341,Z7237,Z3341,Z3341⟩⟩,⟨⟨Z754,(R (R (R Z4783 u63 63) u76 76) u127 127),Z754,Z754⟩,⟨Z1606,(R (R Z5281 u107 107) u117 117),Z1606,Z1606⟩,⟨Z2490,Z6268,Z2490,Z2490⟩,⟨Z3564,Z7508,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4931,Z1023,Z1023⟩,⟨Z1894,(R Z5538 u117 117),Z1894,Z1894⟩,⟨Z2772,Z6672,Z2772,Z2772⟩⟩,⟨⟨Z387,(R Z4123 u84 84),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5056 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R (R Z5707 u63 63) u127 127),Z2061,Z2061⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6990 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z651,Z4624,Z651,Z651⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5178 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2319,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2319,Z2319⟩,⟨Z3422,(R Z7281 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z788,(R Z4824 u76 76),Z788,Z788⟩,⟨Z1650,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z6352,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,Z7551,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z288,Z3833,Z7820,Z288⟩,⟨Z1076,Z4972,Z1076,Z1076⟩,⟨Z1931,(R (R Z5580 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u56 Z2826 56),Z6894,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u26 Z446 26),Z4211,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1229 u84 84),(R Z5091 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2102 57),(R (R Z5746 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7026,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z681,(R (R Z4731 u63 63) u127 127),Z681,Z681⟩,⟨Z1498,Z5220,Z1498,Z1498⟩,⟨(R u62 Z2368 62),Z6100,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z7358 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),(R Z4852 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5443,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6424,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3647,(R Z7592 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z7621 u52 52),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4868 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),(R Z5455 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2630,Z6448,Z2630,Z2630⟩⟩,⟨⟨Z293,Z3854,(R Z7830 u52 52),Z293⟩,⟨Z1089,Z4980,Z1089,Z1089⟩,⟨Z1942,(R (R Z5597 u63 63) u127 127),Z1942,Z1942⟩,⟨(R Z2851 u63 63),(R Z6899 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4251 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5098 u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5790 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),(R Z7036 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z695,(R Z4737 u76 76),Z695,Z695⟩,⟨(R u126 Z1541 126),Z5228,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z6120,Z2423,Z2423⟩,⟨Z3470,(R Z7401 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨Z887,(R Z4887 u76 76),Z887,Z887⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5487 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2658,Z6524,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,Z5005,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z6925,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z547,Z4393,Z547,Z547⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5123 u84 84) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2213,Z2213⟩,⟨Z3320,(R Z7186 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,Z5250,Z1582,Z1582⟩,⟨Z2463,Z6216,Z2463,Z2463⟩,⟨Z3522,(R Z7472 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R (R Z7743 u28 28) u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4915 u84 84),Z958,Z958⟩,⟨Z1861,Z5513,Z1861,Z1861⟩,⟨Z2722,(R Z6596 u52 52),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5037,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R (R (R Z5679 u63 63) u107 107) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4528,Z629,Z629⟩,⟨Z1379,(R (R Z5163 u84 84) u107 107),Z1379,Z1379⟩,⟨Z2285,(R (R Z5846 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z771,(R Z4806 u76 76),Z771,Z771⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),Z6296,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3572,Z7521,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3808,(R Z7763 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z4955,Z1044,Z1044⟩,⟨Z1908,(R Z5553 u107 107),Z1908,Z1908⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6712 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4147 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R (R Z5064 u84 84) u107 107),Z1184,Z1184⟩,⟨(R Z2077 u120 120),Z5725,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R Z7015 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z663,(R Z4659 u117 117),Z663,Z663⟩,⟨Z1464,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1464,Z1464⟩,⟨Z2339,Z6044,Z2339,Z2339⟩,⟨Z3430,Z7291,Z3430,Z3430⟩⟩,⟨⟨Z804,(R Z4833 u76 76),Z804,Z804⟩,⟨Z1656,Z5423,Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6376,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,Z7561,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,Z7639,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R Z5460 u117 117),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6468,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z297,Z3861,Z7837,Z297⟩,⟨(R Z1098 u30 30),Z4986,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1960,(R Z5604 u117 117),Z1960,Z1960⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6911,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z500,Z4328,Z500,Z500⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5106 u84 84) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5796 u107 107),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u126 Z3199 126),(R Z7066 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4742 u76 76) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨Z2429,Z6160,Z2429,Z2429⟩,⟨Z3500,(R Z7424 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7715,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4897 u63 63) u76 76) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨Z2663,(R Z6551 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3977 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R Z5021 u107 107),Z1124,Z1124⟩,⟨(R u7 Z1996 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6930 u52 52),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4419 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1358,(R (R Z5139 u84 84) u107 107),Z1358,Z1358⟩,⟨Z2249,(R (R Z5822 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),(R Z4772 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,Z5260,Z1591,Z1591⟩,⟨(R Z2477 u64 64),Z6232,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,(R Z7481 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3776,(R (R Z7747 u28 28) u98 98),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R (R Z967 u67 67) u84 84),Z4922,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1865 u98 98),Z5521,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2732,Z6636,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z364 71),Z4067,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5043 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2042 56),(R Z5689 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z637,(R (R Z4551 u63 63) u127 127),Z637,Z637⟩,⟨Z1391,(R Z5167 u84 84),Z1391,Z1391⟩,⟨Z2299,(R Z5853 u117 117),Z2299,Z2299⟩,⟨Z3385,(R Z7256 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z776,(R Z4815 u76 76),Z776,Z776⟩,⟨Z1639,Z5296,Z1639,Z1639⟩,⟨(R Z2506 u110 110),(R Z6312 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3593,(R Z7528 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z267,Z3825,(R Z7767 u28 28),Z267⟩,⟨Z1054,Z4961,Z1054,Z1054⟩,⟨(R Z1922 u117 117),Z5559,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),Z6887,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4184 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,(R Z5068 u84 84),Z1196,Z1196⟩,⟨(R Z2081 u120 120),Z5733,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3119 u122 122),Z7019,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4691 u63 63) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1484,Z5209,Z1484,Z1484⟩,⟨(R Z2346 u110 110),Z6056,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3441,(R Z7310 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z808,(R Z4841 u76 76),Z808,Z808⟩,⟨(R u1 Z1666 1),(R Z5427 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2570,(R Z6395 u52 52),Z2570,Z2570⟩,⟨Z3632,(R Z7566 u52 52),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7661 u98 98),(R u65 Z20 65)⟩,⟨Z864,(R Z4877 u76 76),Z864,Z864⟩,⟨Z1788,(R Z5474 u107 107),Z1788,Z1788⟩,⟨Z2645,Z6484,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R Z7844 u52 52),(R u7 Z305 7)⟩,⟨Z1103,(R Z4993 u107 107),Z1103,Z1103⟩,⟨(R Z1974 u110 110),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6915 u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z517,(R Z4356 u117 117),Z517,Z517⟩,⟨(R u121 Z1277 121),(R Z5113 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2196,Z2196⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7097 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5240,Z1559,Z1559⟩,⟨(R (R Z2450 u107 107) u127 127),Z6180,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3506,(R Z7444 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7730 u52 52),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4904 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),(R (R Z5498 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2695,(R Z6559 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),(R Z3999 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1128,Z1128⟩,⟨(R u71 Z2012 71),Z5657,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6940,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R (R Z4467 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1364 u28 28),(R Z5143 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R (R Z5831 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3335,Z7223,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),(R Z4778 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),Z5266,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2486,Z6252,Z2486,Z2486⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z194,Z3784,(R Z7753 u28 28),Z194⟩,⟨(R (R Z992 u28 28) u52 52),Z4926,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1885,(R (R Z5531 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2741,Z6656,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z368 71),Z4099,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z5698 u117 117),Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z6982 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,(R (R (R Z4617 u63 63) u107 107) u127 127),Z647,Z647⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5174 u84 84) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R (R Z5862 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3412,(R (R Z7270 u52 52) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z782,(R Z4820 u76 76),Z782,Z782⟩,⟨Z1643,(R (R Z5302 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u57 Z2515 57),Z6332,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,(R Z7545 u98 98),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z271,Z3829,(R Z7812 u98 98),Z271⟩,⟨(R Z1073 u117 117),Z4968,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1926,(R (R Z5571 u63 63) u127 127),Z1926,Z1926⟩,⟨(R u126 Z2818 126),(R Z6891 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4197,Z436,Z436⟩,⟨Z1203,(R Z5088 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2097 57),(R Z5739 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3124,Z7023,Z3124,Z3124⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1495,Z5215,Z1495,Z1495⟩,⟨(R u62 Z2358 62),Z6080,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z7337,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5437,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,(R Z6411 u28 28),Z2599,Z2599⟩,⟨Z3642,(R (R Z7589 u28 28) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R (R Z7689 u28 28) u98 98),(R u65 Z28 65)⟩,⟨Z877,(R (R (R Z4882 u63 63) u76 76) u127 127),Z877,Z877⟩,⟨Z1797,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1797,Z1797⟩,⟨Z2651,Z6500,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z310 7),Z3875,(R Z7849 u52 52),(R u7 Z310 7)⟩,⟨Z1109,(R Z4998 u117 117),Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z6920,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4385 u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u26 Z1296 26),(R (R Z5118 u84 84) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2207,(R Z5809 u107 107),Z2207,Z2207⟩,⟨(R (R Z3315 u120 120) u127 127),Z7154,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4756 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1577 u63 63),Z5245,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,(R Z6196 u28 28),Z2454,Z2454⟩,⟨Z3512,(R Z7450 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R Z7738 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R Z4910 u84 84),Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z5504 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6576,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4017 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5032 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z5662 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6954,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,(R (R Z4512 u63 63) u127 127),Z623,Z623⟩,⟨Z1372,(R (R Z5157 u84 84) u107 107),Z1372,Z1372⟩,⟨(R Z2264 u42 42),(R Z5839 u117 117),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3372,(R Z7238 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4801 u76 76),Z758,Z758⟩,⟨Z1614,(R Z5283 u107 107),Z1614,Z1614⟩,⟨Z2497,Z6272,Z2497,Z2497⟩,⟨Z3566,(R Z7510 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R Z7758 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,(R Z4933 u117 117),Z1030,Z1030⟩,⟨Z1897,Z5540,Z1897,Z1897⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6675,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4133 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5058 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z5717 u107 107),Z2067,Z2067⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6991,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4627,Z652,Z652⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5179 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2320,Z6031,Z2320,Z2320⟩,⟨Z3424,Z7283,Z3424,Z3424⟩⟩,⟨⟨Z794,(R (R (R Z4825 u63 63) u76 76) u127 127),Z794,Z794⟩,⟨Z1652,(R (R Z5312 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u57 Z2524 57),Z6356,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,Z7557,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z289,Z3835,(R Z7821 u52 52),Z289⟩,⟨Z1077,(R Z4975 u117 117),Z1077,Z1077⟩,⟨Z1935,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1935,Z1935⟩,⟨(R u56 Z2828 56),Z6895,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u26 Z452 26),Z4223,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5094 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5748 u117 117),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7028,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z683,(R (R Z4732 u63 63) u127 127),Z683,Z683⟩,⟨Z1499,(R (R Z5221 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2401,Z6104,Z2401,Z2401⟩,⟨Z3454,Z7379,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z825 1),(R Z4853 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1706 u98 98),(R Z5445 u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2611 u98 98) u122 122),Z6428,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3649,(R Z7593 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7625 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z4869 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z5456,Z1735,Z1735⟩,⟨Z2632,Z6452,Z2632,Z2632⟩⟩,⟨⟨Z294,Z3858,(R Z7832 u52 52),Z294⟩,⟨Z1092,(R Z4982 u107 107),Z1092,Z1092⟩,⟨Z1948,Z5600,Z1948,Z1948⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6900,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4315,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1235,(R Z5100 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2166 106),(R (R Z5792 u107 107) u117 117),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7049,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4738 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1542 126),(R Z5231 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2425 u63 63),Z6124,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3471,(R Z7409 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7694 u28 28),(R u65 Z33 65)⟩,⟨Z897,(R (R (R Z4888 u63 63) u76 76) u127 127),Z897,Z897⟩,⟨(R (R Z1816 u67 67) u107 107),Z5488,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2660,Z6532,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,Z5007,Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,Z4397,Z550,Z550⟩,⟨Z1341,(R Z5125 u84 84),Z1341,Z1341⟩,⟨Z2242,Z5817,Z2242,Z2242⟩,⟨Z3321,Z7189,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4766 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,Z5251,Z1584,Z1584⟩,⟨Z2469,Z6219,Z2469,Z2469⟩,⟨Z3524,Z7475,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R (R Z7744 u28 28) u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z4917 u84 84) u117 117),Z961,Z961⟩,⟨(R u68 Z1862 68),Z5515,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2723,Z6600,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4051 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u7 Z1146 7),(R Z5038 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2036 56),Z5682,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3021 57),Z6965,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R Z4539 u117 117),Z631,Z631⟩,⟨Z1388,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1388,Z1388⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5848 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3380,(R Z7253 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z773,(R Z4808 u76 76),Z773,Z773⟩,⟨Z1634,(R (R Z5291 u63 63) u127 127),Z1634,Z1634⟩,⟨(R Z2502 u110 110),Z6300,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3579,(R Z7525 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z247,Z3809,(R (R Z7764 u28 28) u52 52),Z247⟩,⟨Z1046,(R Z4957 u107 107),Z1046,Z1046⟩,⟨Z1919,(R (R Z5555 u107 107) u117 117),Z1919,Z1919⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6884,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4159 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1189 56),(R Z5065 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2078,(R Z5728 u117 117),Z2078,Z2078⟩,⟨Z3116,Z7016,Z3116,Z3116⟩⟩,⟨⟨Z665,(R (R Z4671 u63 63) u127 127),Z665,Z665⟩,⟨(R Z1469 u30 30),(R (R Z5188 u84 84) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2342 u110 110),Z6047,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3433,Z7294,Z3433,Z3433⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4834 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1657,Z5424,Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z6380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7562 u52 52),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R Z7641 u52 52),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4874 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,Z5462,Z1779,Z1779⟩,⟨Z2640,Z6472,Z2640,Z2640⟩⟩,⟨⟨Z298,Z3862,Z7841,Z298⟩,⟨(R Z1100 u30 30),(R Z4987 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1966,Z5606,Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),Z6912,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z503,Z4339,Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z5109 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5797 u107 107),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),(R Z7072 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4745 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1554,Z5236,Z1554,Z1554⟩,⟨Z2431,Z6168,Z2431,Z2431⟩,⟨Z3501,Z7428,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7716 u52 52),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z4899 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R (R Z5493 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2664,(R Z6552 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3979 u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,(R Z5022 u107 107),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6931,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4425,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1359,(R Z5140 u84 84),Z1359,Z1359⟩,⟨Z2250,(R Z5824 u117 117),Z2250,Z2250⟩,⟨Z3327,Z7211,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z742 71),(R Z4773 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,Z5261,Z1600,Z1600⟩,⟨(R Z2478 u64 64),Z6236,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,(R Z7484 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3778,(R Z7749 u28 28),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z968 u67 67) u84 84),Z4923,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨Z2735,Z6644,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4079,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1161 71),Z5045,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2044 56),Z5691,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3034 57),Z6978,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z641,(R Z4589 u107 107),Z641,Z641⟩,⟨Z1392,(R (R Z5168 u84 84) u117 117),Z1392,Z1392⟩,⟨Z2304,(R (R Z5856 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3386,Z7261,Z3386,Z3386⟩⟩,⟨⟨Z777,(R (R Z4817 u76 76) u107 107),Z777,Z777⟩,⟨Z1640,(R (R Z5297 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2507,Z6316,Z2507,Z2507⟩,⟨Z3594,(R (R Z7529 u28 28) u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z268,Z3826,(R (R Z7768 u28 28) u52 52),Z268⟩,⟨Z1060,Z4964,Z1060,Z1060⟩,⟨(R Z1923 u117 117),Z5561,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),Z6888,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1197 56),(R (R Z5069 u84 84) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2082 u120 120),(R Z5734 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3120 u122 122),(R Z7020 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4707 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1485,Z5210,Z1485,Z1485⟩,⟨Z2347,Z6060,Z2347,Z2347⟩,⟨Z3443,Z7316,Z3443,Z3443⟩⟩,⟨⟨(R Z809 u76 76),(R Z4842 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),Z5429,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6400,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7674,(R u65 Z21 65)⟩,⟨(R u26 Z869 26),(R Z4878 u76 76),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1790,(R Z5475 u107 107),Z1790,Z1790⟩,⟨Z2646,Z6492,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R Z7846 u52 52),(R u7 Z306 7)⟩,⟨Z1105,Z4994,Z1105,Z1105⟩,⟨(R (R Z1975 u98 98) u110 110),Z5625,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6916,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z518,Z4371,Z518,Z518⟩,⟨(R u121 Z1279 121),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R (R Z5803 u107 107) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3302 126),Z7112,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4751 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,Z5241,Z1564,Z1564⟩,⟨(R Z2451 u127 127),Z6184,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3508,(R Z7447 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R Z7732 u52 52),(R u1 Z45 1)⟩,⟨Z917,(R Z4906 u84 84),Z917,Z917⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5499 u117 117),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2700,(R Z6560 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4005 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1129,Z5029,Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5658,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),(R Z6944 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,Z4471,Z615,Z615⟩,⟨(R Z1365 u28 28),(R (R Z5144 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2260,(R Z5833 u117 117),Z2260,Z2260⟩,⟨Z3337,Z7233,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4780 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),(R (R Z5267 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2487,(R Z6256 u28 28),Z2487,Z2487⟩,⟨Z3548,Z7497,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R Z7755 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z4929,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1888,Z5534,Z1888,Z1888⟩,⟨Z2743,Z6660,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z369 71),(R Z4107 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z5052 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R (R Z5701 u63 63) u127 127),Z2057,Z2057⟩,⟨(R (R Z3069 u107 107) u127 127),Z6986,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z649,(R (R (R Z4619 u63 63) u107 107) u127 127),Z649,Z649⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5176 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2316,Z2316⟩,⟨Z3413,Z7274,Z3413,Z3413⟩⟩,⟨⟨Z783,(R Z4821 u76 76),Z783,Z783⟩,⟨Z1646,(R (R Z5306 u63 63) u127 127),Z1646,Z1646⟩,⟨(R u57 Z2516 57),Z6340,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,Z7547,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z272,Z3830,(R (R Z7817 u52 52) u98 98),Z272⟩,⟨(R Z1074 u117 117),(R Z4970 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1928,(R (R Z5576 u63 63) u127 127),Z1928,Z1928⟩,⟨(R (R Z2821 u117 117) u120 120),Z6892,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z440,Z4199,Z440,Z440⟩,⟨Z1210,(R Z5089 u84 84),Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z5741,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7024,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z679,(R (R (R Z4720 u63 63) u117 117) u127 127),Z679,Z679⟩,⟨Z1496,Z5216,Z1496,Z1496⟩,⟨(R u62 Z2362 62),Z6084,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,Z7338,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4850 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5438,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6412 u28 28),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3644,(R Z7590 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7690 u28 28),(R u65 Z29 65)⟩,⟨(R u26 Z879 26),(R Z4883 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1803,Z5481,Z1803,Z1803⟩,⟨Z2652,Z6508,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z312 7),Z3876,(R Z7851 u52 52),(R u7 Z312 7)⟩,⟨Z1112,(R (R Z5001 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6921,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4387 u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5120 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2209,Z2209⟩,⟨Z3317,(R Z7161 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R (R Z5246 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2456,Z6200,Z2456,Z2456⟩,⟨Z3515,(R (R Z7451 u28 28) u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R (R Z7739 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z940,(R (R Z4912 u84 84) u107 107),Z940,Z940⟩,⟨Z1852,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1852,Z1852⟩,⟨(R (R Z2715 u84 84) u120 120),Z6580,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4019 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5034,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5673 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6955,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R Z4519 u107 107),Z625,Z625⟩,⟨Z1373,(R (R Z5158 u84 84) u107 107),Z1373,Z1373⟩,⟨(R u106 Z2279 106),Z5841,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩,⟨⟨Z764,(R Z4802 u76 76),Z764,Z764⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z6276,Z2498,Z2498⟩,⟨Z3568,(R Z7512 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R Z7759 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨Z1898,(R (R Z5541 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u62 Z2777 62),Z6680,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4135 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5059 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z5718 u107 107),Z2069,Z2069⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6997 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4635 u117 117),Z653,Z653⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5181 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,Z6032,Z2332,Z2332⟩,⟨Z3425,Z7284,Z3425,Z3425⟩⟩,⟨⟨Z798,(R Z4827 u76 76),Z798,Z798⟩,⟨Z1653,Z5418,Z1653,Z1653⟩,⟨(R u121 Z2535 121),Z6360,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7558,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z290,Z3837,Z7822,Z290⟩,⟨Z1079,Z4977,Z1079,Z1079⟩,⟨Z1936,(R (R Z5586 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u56 Z2829 56),Z6896,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u26 Z454 26),Z4231,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5095 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7031,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z686,(R (R Z4733 u76 76) u84 84),Z686,Z686⟩,⟨(R u126 Z1530 126),Z5222,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z6108,Z2402,Z2402⟩,⟨Z3456,Z7387,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),(R Z4854 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1715,Z5446,Z1715,Z1715⟩,⟨(R (R Z2612 u98 98) u122 122),Z6432,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35386 ok35386)
