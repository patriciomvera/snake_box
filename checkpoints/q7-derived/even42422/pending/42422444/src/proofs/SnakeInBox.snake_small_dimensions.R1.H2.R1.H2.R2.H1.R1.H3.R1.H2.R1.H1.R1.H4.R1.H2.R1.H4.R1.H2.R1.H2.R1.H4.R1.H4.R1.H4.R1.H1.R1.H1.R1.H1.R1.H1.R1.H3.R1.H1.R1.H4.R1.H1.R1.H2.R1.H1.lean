import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27867 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9371999926323713490988) (lf 286725) (lf 286725)) (node (lf 106114751766673) (lf 1130517867088445482) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007624) (lf 972888582535184458) (lf 136354476007624) (lf 136354476007624)) (lf 1148555360443547838)) (node (node (lf 1712273) (lf 126458467762266) (lf 1712273) (lf 1712273)) (node (lf 21475369022) (lf 765688905285599240) (lf 21475369022) (lf 21475369022)) (lf 1013431976714764496) (lf 3350935)) (node (node (lf 12684861589) (lf 138002265882632) (lf 12684861589) (lf 12684861589)) (node (lf 48933703852041) (lf 6051207673089068548108) (lf 48933703852041) (lf 48933703852041)) (lf 131407411962027) (lf 3506553)) (node (node (lf 129204361732267) (lf 1103500666028621846) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 828755800930730020) (lf 14295916739) (lf 14295916739)) (lf 2056419) (lf 139650191573046))) (node (node (node (lf 4630585349) (lf 8486529194683838267446) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091751) (lf 1130534360165761072) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 8781541999571487998020) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 237589) (lf 139654620758136) (lf 237589) (lf 237589)) (node (lf 5033730115) (lf 999889283538255880) (lf 5033730115) (lf 5033730115)) (lf 1603340847750594596) (lf 3342667)) (node (node (lf 12886179984) (lf 1103475376589717516) (lf 12886179984) (lf 12886179984)) (node (lf 1486246157188972619) (lf 7969930265536739541004) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 15906676909) (lf 94568469331996)) (node (node (lf 97318390292621) (lf 1103500666297057306) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 8191246171619522560036) (lf 117112149942421) (lf 117112149942421)) (lf 1040503) (lf 1867876))) (node (node (node (lf 1155085) (lf 8265096213702441074752) (lf 1155085) (lf 1155085)) (node (lf 12886417590) (lf 1130514569895690302) (lf 12886417590) (lf 12886417590)) (lf 69825498701915) (lf 3195163)) (node (node (lf 1237138) (lf 9371999951612480929882) (lf 1237138) (lf 1237138)) (node (lf 117111478853827) (lf 122058139484168) (lf 117111478853827) (lf 117111478853827)) (lf 15504007367) (lf 3375457)) (node (node (lf 12013887651) (lf 1130485979774369812) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 7969876226739257507860) (lf 6375989323) (lf 6375989323)) (lf 16040911055) (lf 9150485866255372320796)) (node (node (lf 8707709976289488437388) (lf 1130525563267301412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7986733079) (lf 7305793449980110340134) (lf 7986733079) (lf 7986733079)) (lf 25233924184) (lf 126458870415456))) (node (node (node (lf 1216014783430770704) (lf 9371900862525073948744) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4362592287) (lf 1130525565549002822) (lf 4362592287) (lf 4362592287)) (lf 139653010940110) (lf 3178801)) (node (node (lf 120407060603027) (lf 134701180551176) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106405347394) (lf 1071975465952673800) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2040037) (lf 3162479)) (node (node (lf 1324087980348203042) (lf 1130488178931875862) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1712209) (lf 972878684648833046) (lf 1712209) (lf 1712209)) (lf 1941681) (lf 105564659515436)) (node (node (lf 11745452199) (lf 1103496269055787046) (lf 11745452199) (lf 11745452199)) (node (lf 6510288981) (lf 7969930285327948841008) (lf 6510288981) (lf 6510288981)) (lf 1941725) (lf 109962706092076)))) (node (node (node (node (lf 1161964990027153412) (lf 9150485880549023481910) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 864788446912544912) (lf 138001058758704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 1071975470918910040) (lf 52232909840411) (lf 52232909840411)) (lf 3195139)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (node (lf 106115691421873) (lf 101165002031112) (lf 106115691421873) (lf 106115691421873)) (lf 7181492323) (lf 3547567)) (node (node (lf 103914386137229) (lf 138003205521416) (lf 103914386137229) (lf 103914386137229)) (node (lf 119311039013063) (lf 828752500785184780) (lf 119311039013063) (lf 119311039013063)) (lf 9224444023324234301610) (lf 3375485)) (node (node (lf 128654538801323) (lf 1130534358420930582) (lf 128654538801323) (lf 128654538801323)) (node (lf 981901281160872082) (lf 7969786163542802956324) (lf 981901281160872082) (lf 981901281160872082)) (lf 1859763) (lf 125357211287616))) (node (node (node (lf 4630683653) (lf 9372062982216054931510) (lf 4630683653) (lf 4630683653)) (node (lf 105015642841255) (lf 134703463465030) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 7969930297422576746566) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 117108525670533) (lf 8486511196778003169364) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 936839987327189000) (lf 14161584323) (lf 14161584323)) (lf 15369789637) (lf 3293521)) (node (node (lf 15033958544) (lf 134702523580428) (lf 15033958544) (lf 15033958544)) (node (lf 129207314768067) (lf 828752501322055700) (lf 129207314768067) (lf 129207314768067)) (lf 69826438324303) (lf 116558702215196)) (node (node (lf 130303739125925) (lf 1130494776941264932) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 7969759143044550311974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974903) (lf 2080894))) (node (node (node (lf 95118293082253) (lf 9150593972437638709312) (lf 95118293082253) (lf 95118293082253)) (node (lf 16644571321) (lf 1130534361105285182) (lf 16644571321) (lf 16644571321)) (lf 69825498701855) (lf 3195173)) (node (node (lf 1543675913) (lf 9150639026026098540640) (lf 1543675913) (lf 1543675913)) (node (lf 117111478853765) (lf 972881979022753800) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 3514795)) (node (node (lf 6778298403) (lf 1130496974890811412) (lf 6778298403) (lf 6778298403)) (node (lf 7449862223) (lf 6272631657866327261206) (lf 7449862223) (lf 7449862223)) (lf 140203773485287) (lf 125354795368476)) (node (node (lf 4228259887) (lf 1103478676869480486) (lf 4228259887) (lf 4228259887)) (node (lf 6510288981) (lf 7969930279830390702118) (lf 6510288981) (lf 6510288981)) (lf 1121531563521802424) (lf 128658162139236))) (node (node (node (lf 13825851536) (lf 9150593976835685220424) (lf 13825851536) (lf 13825851536)) (node (lf 8523341879) (lf 1130525565817438282) (lf 8523341879) (lf 8523341879)) (lf 53332690018385) (lf 3326257)) (node (node (lf 14631002258) (lf 138000118136840) (lf 14631002258) (lf 14631002258)) (node (lf 126457663258823) (lf 6124985642184786214924) (lf 126457663258823) (lf 126457663258823)) (lf 136354878750920) (lf 3309935)) (node (node (lf 127005338427555) (lf 1130496975025029142) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396644407632502259728) (lf 7969876227838769135638) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974931) (lf 119858310889516)) (node (node (lf 16040452263) (lf 1103503965637296166) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 972881985465417790) (lf 66526963769417) (lf 66526963769417)) (lf 2089087) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (node (lf 2523172) (lf 1130512369932877872) (lf 2523172) (lf 2523172)) (node (lf 122610379350171) (lf 7969876249829001691198) (lf 122610379350171) (lf 122610379350171)) (lf 3318163)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (node (lf 12953575601) (lf 101165404733448) (lf 12953575601) (lf 12953575601)) (lf 15772475619) (lf 3211591)) (node (node (lf 6375596059) (lf 138004682096648) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 828755799320117260) (lf 14027399365) (lf 14027399365)) (lf 7315742821) (lf 3473789)) (node (node (lf 26941055131685) (lf 1130500273828397082) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 972878685588357156) (lf 48933972254741) (lf 48933972254741)) (lf 2007269) (lf 1638472))) (node (node (node (lf 13221601413) (lf 9150485886046581620800) (lf 13221601413) (lf 13221601413)) (node (lf 135801968320663) (lf 138002669437008) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 8781623065464292442182) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 954848892909928580) (lf 9372062998708729348180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 101166881308680) (lf 15235342531) (lf 15235342531)) (lf 15369543845) (lf 3490133)) (node (node (lf 2886000675) (lf 1130512367516958732) (lf 2886000675) (lf 2886000675)) (node (lf 128657491845314) (lf 828759098391920660) (lf 128657491845314) (lf 128657491845314)) (lf 13503584176538449985582) (lf 136349911810076)) (node (node (lf 130304007577741) (lf 134702523777060) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 882806693175001126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114783975) (lf 136353669906516))) (node (node (node (lf 94567664820356) (lf 119860189937736) (lf 94567664820356) (lf 94567664820356)) (node (lf 21072527386) (lf 1103500669115629636) (lf 21072527386) (lf 21072527386)) (lf 105785658228184424664121374) (lf 3309863)) (node (node (lf 153937533648916) (lf 134699569741832) (lf 153937533648916) (lf 153937533648916)) (node (lf 1026930679425286276) (lf 1071964470836232200) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407143297191) (lf 3506533)) (node (node (lf 125905692565637) (lf 138001058529300) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 828753600967917590) (lf 16040730831) (lf 16040730831)) (lf 140203773452463) (lf 139648446742556)) (node (node (lf 7449468971) (lf 1103486373450989606) (lf 7449468971) (lf 7449468971)) (node (lf 6510288969) (lf 972878685991010346) (lf 6510288969) (lf 6510288969)) (lf 893021) (lf 139653412798566))) (node (node (node (lf 5435957261) (lf 119860995244116) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117039) (lf 1130525566220091472) (lf 140200686117039) (lf 140200686117039)) (lf 1585320401323098192) (lf 3473717)) (node (node (lf 10537361557) (lf 16845832200) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964805) (lf 7010429357724455305228) (lf 48933166964805) (lf 48933166964805)) (lf 59930564976683) (lf 3391859)) (node (node (lf 126456052375714) (lf 138001058545686) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399313) (lf 828753601236353050) (lf 14027399313) (lf 14027399313)) (lf 2056437) (lf 136350985551916)) (node (node (lf 11215908654132681342992) (lf 1130500274902138922) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493385) (lf 972885284000301124) (lf 123709622493385) (lf 123709622493385)) (lf 1720444884563509310) (lf 126455380754476)))) (node (node (node (node (lf 1089541) (lf 8486457137089800208438) (lf 1089541) (lf 1089541)) (node (lf 34638307581975) (lf 1130517867491098672) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 8191327250706466537534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (node (lf 12953526449) (lf 882795691481792520) (lf 12953526449) (lf 12953526449)) (lf 15772442787) (lf 3162443)) (node (node (lf 12953297041) (lf 1130488178260787212) (lf 12953297041) (lf 12953297041)) (node (lf 1663051) (lf 891813890684928012) (lf 1663051) (lf 1663051)) (lf 15906726117) (lf 3383707)) (node (node (lf 59926672416805) (lf 1130511268944838682) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544182333624451366932) (lf 7305793448880598712356) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8121147495) (lf 136352864600136))) (node (node (node (lf 882795696851353733) (lf 126456722931776) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9076626847213796245654) (lf 134706147819630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3293455)) (node (node (lf 3691241495) (lf 9371972930014716657754) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 108863999754248) (lf 1613893) (lf 1613893)) (lf 65428391780391) (lf 3391835)) (node (node (lf 15235063971) (lf 1130517865075179532) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 891813891221798932) (lf 5436465223) (lf 5436465223)) (lf 17114718443) (lf 100066027552796)) (node (node (lf 8707709976289488486564) (lf 1103490771363348516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376022087) (lf 972878685722574886) (lf 6376022087) (lf 6376022087)) (lf 2039929) (lf 126458467762266))) (node (node (node (lf 647185) (lf 139651399532616) (lf 647185) (lf 647185)) (node (lf 105565801250972) (lf 1103496271203270726) (lf 105565801250972) (lf 105565801250972)) (lf 140202699612367) (lf 3244331)) (node (node (lf 50029859659795) (lf 134700240912392) (lf 50029859659795) (lf 50029859659795)) (node (lf 1630279) (lf 1071965570347876360) (lf 1630279) (lf 1630279)) (lf 15504023753) (lf 3457383)) (node (node (lf 125355399856260) (lf 1130514567077117972) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 7969786155846221561878) (lf 14966972615) (lf 14966972615)) (lf 1958097) (lf 9150539909450900865052)) (node (node (lf 11879702699) (lf 1103490771497566246) (lf 11879702699) (lf 11879702699)) (node (lf 729161) (lf 936849889374634032) (lf 729161) (lf 729161)) (lf 2056381) (lf 9371765739143089799212))) (node (node (node (lf 1187981) (lf 128657088397396) (lf 1187981) (lf 1187981)) (node (lf 139650863194286) (lf 1130534362850115672) (lf 139650863194286) (lf 139650863194286)) (lf 15101321425) (lf 3359035)) (node (node (lf 86322065875085) (lf 138001863180296) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 7674512144379207122956) (lf 48933166964745) (lf 48933166964745)) (lf 13355938164705535475786) (lf 3408249)) (node (node (lf 7181017131) (lf 1103492969447112726) (lf 7181017131) (lf 7181017131)) (node (lf 696403) (lf 936849887898239002) (lf 696403) (lf 696403)) (lf 2056439) (lf 116560447045686)) (node (node (lf 1369129474381414416) (lf 1103489672254357546) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1117015867454554312) (lf 972886383511928902) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204310257855) (lf 9150611975841031946284))))) (node (node (node (node (node (lf 548869) (lf 9372062976718496792620) (lf 548869) (lf 548869)) (node (lf 12953460909) (lf 1130525563669954602) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554312) (lf 972891881070067792) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1148555359906676926)) (node (node (lf 14027202705) (lf 128657491050586) (lf 14027202705) (lf 14027202705)) (node (lf 175926223028272) (lf 792710503452475400) (lf 175926223028272) (lf 175926223028272)) (lf 1859683) (lf 3408193)) (node (node (lf 14832345237) (lf 134704133701640) (lf 14832345237) (lf 14832345237)) (node (lf 114912455614661) (lf 6272568601973985820684) (lf 114912455614661) (lf 114912455614661)) (lf 131407411765419) (lf 3539321)) (node (node (lf 129204227498147) (lf 1130522263792844822) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 7969759141945038684196) (lf 14295916691) (lf 14295916691)) (lf 2056403) (lf 1572928))) (node (node (node (lf 1409392645) (lf 8634103147273783115830) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091735) (lf 134702926594110) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321755) (lf 7969930296323065118788) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 696341) (lf 8265123246295321624660) (lf 696341) (lf 696341)) (node (lf 5033746499) (lf 101166210138120) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 3178833)) (node (node (lf 15033663632) (lf 1130496974353940492) (lf 15033663632) (lf 15033663632)) (node (lf 12175328519692063694914) (lf 8781623033578455236620) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1957999) (lf 100066027552796)) (node (node (lf 130304007577771) (lf 1130525562596212762) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237829) (lf 7969930278730879074340) (lf 121510599237829) (lf 121510599237829)) (lf 8523800631) (lf 1884262))) (node (node (node (lf 9887652997286160605188) (lf 9150539929242110165056) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 136352328261814) (lf 1130517868430622782) (lf 136352328261814) (lf 136352328261814)) (lf 6510338127) (lf 3277083)) (node (node (lf 12215050386) (lf 9372063002007264231514) (lf 12215050386) (lf 12215050386)) (node (lf 125907571876035) (lf 882809985133166600) (lf 125907571876035) (lf 125907571876035)) (lf 15504007335) (lf 3408225)) (node (node (lf 15235113123) (lf 1103472078591655956) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 7969885233938512265236) (lf 7449731147) (lf 7449731147)) (lf 16040911023) (lf 116558702215196)) (node (node (lf 1433647) (lf 1130534359360454692) (lf 1433647) (lf 1433647)) (node (lf 12618104422856315781190) (lf 7969876236634862157862) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 16712130777) (lf 128657893703776))) (node (node (node (lf 1433745) (lf 8265123239698251857992) (lf 1433745) (lf 1433745)) (node (lf 8523358271) (lf 1130534361642156102) (lf 8523358271) (lf 8523358271)) (lf 139652943790286) (lf 3211569)) (node (node (lf 10470252690) (lf 137999715434504) (lf 10470252690) (lf 10470252690)) (node (lf 113263121064130) (lf 5534689831825006821388) (lf 113263121064130) (lf 113263121064130)) (lf 1876169) (lf 3244399)) (node (node (lf 1324114368627269666) (lf 1103472078725873686) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12396644407632502259728) (lf 999900282413105174) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1712305) (lf 109962706092076)) (node (node (lf 12819226795) (lf 1130517866820010022) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 882809992917844030) (lf 66526426865737) (lf 66526426865737)) (lf 1941693) (lf 7822320301741961707564)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (node (lf 12282388643) (lf 1103486374122078256) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1071978769453793374) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (node (lf 12953575613) (lf 972858889278226440) (lf 12953575613) (lf 12953575613)) (lf 15772459235) (lf 3227973)) (node (node (lf 8117414155484147122316) (lf 134705073340424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027399367) (lf 7969732107153134878732) (lf 14027399367) (lf 14027399367)) (lf 9224435015574619766954) (lf 3391869)) (node (node (lf 128654404575394) (lf 1130493676758532122) (lf 128654404575394) (lf 128654404575394)) (node (lf 51132995625029) (lf 882806693040783396) (lf 51132995625029) (lf 51132995625029)) (lf 1728691) (lf 126456722931776))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (node (lf 100617327796375) (lf 138001998348358) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 8191291226307494019142) (lf 6510321693) (lf 6510321693)) (lf 3260685)) (node (node (lf 85771907383428) (lf 9150593983432754987092) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 972868784883023880) (lf 15235326147) (lf 15235326147)) (lf 15369789605) (lf 3342673)) (node (node (lf 1335331) (lf 138001058463756) (lf 1335331) (lf 1335331)) (node (lf 119860593516738) (lf 7969732111551181389844) (lf 119860593516738) (lf 119860593516738)) (lf 69826438291535) (lf 123155772080156)) (node (node (lf 130303739125901) (lf 1103475378200330276) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406036) (lf 828759099599880230) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114800375) (lf 123159530176596))) (node (node (node (lf 95118293049477) (lf 8634103152771341254720) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228210715) (lf 1103490773510832196) (lf 4228210715) (lf 4228210715)) (lf 8523604059) (lf 3162407)) (node (node (lf 5972877333) (lf 9372063005305799114848) (lf 5972877333) (lf 5972877333)) (node (lf 125908377182341) (lf 891820483057057800) (lf 125908377182341) (lf 125908377182341)) (lf 16577781959) (lf 3391845)) (node (node (lf 6778363941) (lf 1103478675661520916) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 6493992586751244533782) (lf 14027448523) (lf 14027448523)) (lf 140203773485263) (lf 126454307012636)) (node (node (lf 7449485359) (lf 1130500274633703462) (lf 7449485359) (lf 7449485359)) (node (lf 5973385289) (lf 828759099868315690) (lf 5973385289) (lf 5973385289)) (lf 2089211) (lf 136354743648356))) (node (node (node (lf 1187857) (lf 9371954905720602493000) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 1130534361910591562) (lf 8523341855) (lf 8523341855)) (lf 12986944728738600517712) (lf 3375413)) (node (node (lf 1286173) (lf 134701985955848) (lf 1286173) (lf 1286173)) (node (lf 126457663250626) (lf 6272559594774731063308) (lf 126457663250626) (lf 126457663250626)) (lf 1925227) (lf 3342703)) (node (node (lf 127005875298467) (lf 1103478675795738646) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448521) (lf 7969885235038023893014) (lf 14027448521) (lf 14027448521)) (lf 811091) (lf 123156845821996)) (node (node (lf 16040583343) (lf 1130525563401519142) (lf 16040583343) (lf 16040583343)) (node (lf 6510288969) (lf 891820490707484740) (lf 6510288969) (lf 6510288969)) (lf 69826438225983) (lf 119858310889516)))) (node (node (node (node (lf 1597587) (lf 128655075131446) (lf 1597587) (lf 1597587)) (node (lf 2523156) (lf 1103492971191943216) (lf 2523156) (lf 2523156)) (node (lf 122610245066955) (lf 7674737351848366751806) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (node (lf 106115557171377) (lf 765702099425329160) (lf 106115557171377) (lf 106115557171377)) (lf 15504007363) (lf 3227975)) (node (node (lf 4228112407) (lf 1103463281961631756) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 7969759128750899150860) (lf 14564270277) (lf 14564270277)) (lf 7315742765) (lf 3506557)) (node (node (lf 26941055131661) (lf 134702523695130) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 999900283352629284) (lf 51132995510293) (lf 51132995510293)) (lf 2007253) (lf 116561655005256))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 134704671424600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 8191327260602071187536) (lf 14832853149) (lf 14832853149)) (lf 3211535)) (node (node (lf 116558702747780) (lf 8412724223781565628506) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161633475) (lf 972874282441244680) (lf 14161633475) (lf 14161633475)) (lf 9003074083391570215076) (lf 3539285)) (node (node (lf 11208532131) (lf 1103492968776024076) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173398212802) (lf 7969786154746709934100) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13503584176538181550126) (lf 139648446742556)) (node (node (lf 103915460010125) (lf 138001058660388) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376071239) (lf 891813892429758502) (lf 6376071239) (lf 6376071239)) (lf 17114783927) (lf 139652204838996))) (node (node (node (lf 94568470151309) (lf 125357748158536) (lf 94568470151309) (lf 94568470151309)) (node (lf 12953559213) (lf 1130525565414785092) (lf 12953559213) (lf 12953559213)) (lf 123710025195727) (lf 3326247)) (node (node (lf 1269787) (lf 137998104625160) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 936857579513495560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870067985174806694) (lf 3539301)) (node (node (lf 94569074278532) (lf 1130507970007253012) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 6494019608349008805910) (lf 13893198023) (lf 13893198023)) (lf 9372022478413690945710) (lf 8043735265026314502172)) (node (node (lf 4228243495) (lf 1130507971215212582) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 7969849217236121141290) (lf 8120967257) (lf 8120967257)) (lf 25502253148) (lf 136355146301546))) (node (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (node (lf 140200551833775) (lf 1103512764549021776) (lf 140200551833775) (lf 140200551833775)) (lf 15101321437) (lf 3506485)) (node (node (lf 10537361549) (lf 134702925594632) (lf 10537361549) (lf 10537361549)) (node (lf 40136939708425) (lf 7231790286609372577804) (lf 40136939708425) (lf 40136939708425)) (lf 61030076801099) (lf 3506547)) (node (node (lf 126456052433063) (lf 1103486372377247766) (lf 126456052433063) (lf 126456052433063)) (node (lf 15101206673) (lf 7969786158045244817434) (lf 15101206673) (lf 15101206673)) (lf 2007267) (lf 139649520484396)) (node (node (lf 1369121227842879504) (lf 134702523826218) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136904298930389) (lf 999906881764573252) (lf 136904298930389) (lf 136904298930389)) (lf 1720444884026638398) (lf 128654404042796)))) (node (node (node (node (lf 872488965) (lf 9371927874227233570870) (lf 872488965) (lf 872488965)) (node (lf 1396180759832092694) (lf 1103500667773452336) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 9224371956933029675162) (lf 8781623061066245931070) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (node (lf 869299194305118384) (lf 891802890870751240) (lf 869299194305118384) (lf 869299194305118384)) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 15100780689) (lf 1103472078054785036) (lf 15100780689) (lf 15100780689)) (node (lf 58829979639883) (lf 936849886958714892) (lf 58829979639883) (lf 58829979639883)) (lf 15906726061) (lf 3408255)) (node (node (lf 11068532859376786292772) (lf 1130512368456482842) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544200349672429617172) (lf 7969876235535350530084) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 991351) (lf 1736788))) (node (node (node (lf 4899020805) (lf 128655746220096) (lf 4899020805) (lf 4899020805)) (node (lf 9076653869361651826838) (lf 138004682702958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1008927827197329564) (lf 3326223)) (node (node (lf 253975) (lf 8634112174264247173210) (lf 253975) (lf 253975)) (node (lf 55531042054213) (lf 111063023042568) (lf 55531042054213) (lf 55531042054213)) (lf 61029808136231) (lf 3440987)) (node (node (lf 11476983971) (lf 1103500665357533196) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 936849887495585812) (lf 6376005711) (lf 6376005711)) (lf 16040943823) (lf 8412535038512355262492)) (node (node (lf 8707655931444491223180) (lf 1103492970386636836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376022039) (lf 999900283486847014) (lf 6376022039) (lf 6376022039)) (lf 206716307161176) (lf 128657491050586))) (node (node (node (lf 385055) (lf 8412670170690432434248) (lf 385055) (lf 385055)) (node (lf 1564735) (lf 1130517868967493702) (lf 1564735) (lf 1564735)) (lf 123160269373646) (lf 3309867)) (node (node (lf 6107160603) (lf 137998775795720) (lf 6107160603) (lf 6107160603)) (node (lf 4899528771) (lf 972891874627551240) (lf 4899528771) (lf 4899528771)) (lf 2040039) (lf 3391851)) (node (node (lf 1026915284114751620) (lf 1130517865612050452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 855785094336987158) (lf 16040714439) (lf 16040714439)) (lf 1958065) (lf 9371900838335818137628)) (node (node (lf 11879702695) (lf 1130512369261789222) (lf 11879702695) (lf 11879702695)) (node (lf 991321) (lf 972878686393663536) (lf 991321) (lf 991321)) (lf 2007277) (lf 105564659515436))) (node (node (node (lf 11879456909) (lf 136353669906516) (lf 11879456909) (lf 11879456909)) (node (lf 139650796011694) (lf 1130534363252768862) (lf 139650796011694) (lf 139650796011694)) (lf 15101305049) (lf 3391803)) (node (node (lf 103914386186389) (lf 134703462531080) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852101) (lf 7969660049559096819724) (lf 48933703852101) (lf 48933703852101)) (lf 13355938164705535475754) (lf 3424633)) (node (node (lf 7181033515) (lf 1130514567211335702) (lf 7181033515) (lf 7181033515)) (node (lf 6107603027) (lf 972878684917268506) (lf 6107603027) (lf 6107603027)) (lf 2023651) (lf 125356540198966)) (node (node (lf 106114751783085) (lf 1130511270018580522) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159866671304) (lf 999907981276201030) (lf 123159866671304) (lf 123159866671304)) (lf 140203773386943) (lf 9150620983040286703660))))) (node (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (node (lf 11879686289) (lf 1130534359763107882) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 999913478834339920) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (node (lf 21475369008) (lf 101164465094664) (lf 21475369008) (lf 21475369008)) (lf 6913040483) (lf 3440961)) (node (node (lf 12684861581) (lf 138002668584968) (lf 12684861581) (lf 12684861581)) (node (lf 119310502125765) (lf 6493929530858903093260) (lf 119310502125765) (lf 119310502125765)) (lf 9224444023324234498250) (lf 3187075)) (node (node (lf 95669055742114) (lf 1103503964563554326) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698569923) (lf 828759099465662500) (lf 14698569923) (lf 14698569923)) (lf 2056371) (lf 116561118134336))) (node (node (node (lf 2483134469) (lf 9150620988537844842550) (lf 2483134469) (lf 2483134469)) (node (lf 101717107859607) (lf 138001461477438) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 8191327254005001420868) (lf 6241869909) (lf 6241869909)) (lf 3178765)) (node (node (lf 5704491029) (lf 9371927890719907987540) (lf 5704491029) (lf 5704491029)) (node (lf 13356277955) (lf 882796790993436680) (lf 13356277955) (lf 13356277955)) (lf 13134568224772871192612) (lf 3211601)) (node (node (lf 15033958556) (lf 1103478675124649996) (lf 15033958556) (lf 15033958556)) (node (lf 129206509461699) (lf 828744804740546580) (lf 129206509461699) (lf 129206509461699)) (lf 69826438324327) (lf 109961632350236)) (node (node (lf 103915460059301) (lf 1130534358689366042) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237781) (lf 8191327236412815376420) (lf 121510599237781) (lf 121510599237781)) (lf 974951) (lf 1917034))) (node (node (node (lf 1206980094371930116) (lf 8486484164185122619456) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 136352328261814) (lf 1103500668712976446) (lf 136352328261814) (lf 136352328261814)) (lf 8523620447) (lf 3326235)) (node (node (lf 1491095) (lf 9371972933313251541088) (lf 1491095) (lf 1491095)) (node (lf 125908377182403) (lf 891817184522125320) (lf 125908377182403) (lf 125908377182403)) (lf 16577847527) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 1103473178103300116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 8191327227616722354196) (lf 6375989319) (lf 6375989319)) (lf 17114718415) (lf 119857237147676)) (node (node (lf 3288719403) (lf 1103475378334548006) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856315781142) (lf 7674737338654227218470) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 16712130745) (lf 136354475212896))) (node (node (node (lf 1695889) (lf 9150566955237920948296) (lf 1695889) (lf 1695889)) (node (lf 69823350956087) (lf 1130517869235929162) (lf 69823350956087) (lf 69823350956087)) (lf 1843297) (lf 3244337)) (node (node (lf 14631010459) (lf 134701314785288) (lf 14631010459) (lf 14631010459)) (node (lf 1035941177416278210) (lf 5682263784414951669772) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16711983305) (lf 3260783)) (node (node (lf 1324114369164197927) (lf 1103473178237517846) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1513254010252492816) (lf 1071957876451164182) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 130857723101360) (lf 1409068)) (node (node (lf 16040452267) (lf 1103500667102363686) (lf 16040452267) (lf 16040452267)) (node (lf 5973385289) (lf 891817192172601406) (lf 5973385289) (lf 5973385289)) (lf 1810621) (lf 9150485875051465343020)))) (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 1130507971886301232) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625000986) (lf 7305793463174249873470) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227907)) (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389105) (lf 101165136265224) (lf 106115691389105) (lf 106115691389105)) (lf 15369789635) (lf 3342661)) (node (node (lf 2080595991) (lf 138003608223752) (lf 2080595991) (lf 2080595991)) (node (lf 14564270279) (lf 828753600296828940) (lf 14564270279) (lf 14564270279)) (lf 9224444022773874507946) (lf 3416479)) (node (node (lf 128654538793122) (lf 1130494776270176282) (lf 128654538793122) (lf 128654538793122)) (node (lf 51132995624981) (lf 891813892295540772) (lf 51132995624981) (lf 51132995624981)) (lf 9224480056518695862450) (lf 128655746220096))) (node (node (node (lf 10000375941) (lf 7822320312737077985344) (lf 10000375941) (lf 10000375941)) (node (lf 105015642742935) (lf 138002266783818) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 8781587036667273412678) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 116558702747794) (lf 9371954912317672259668) (lf 116558702747794) (lf 116558702747794)) (node (lf 13624729795) (lf 792726996127137800) (lf 13624729795) (lf 13624729795)) (lf 15906676933) (lf 3391829)) (node (node (lf 2617548835) (lf 1130507969470382092) (lf 2617548835) (lf 2617548835)) (node (lf 128656686538946) (lf 828753600833699860) (lf 128656686538946) (lf 128656686538946)) (lf 69826438291503) (lf 125354795368476)) (node (node (lf 103915728511141) (lf 1130496975964553252) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 7969786164642314584102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130791) (lf 125358553464916))) (node (node (node (lf 774704907479523460) (lf 9372062987713613070400) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 21072691242) (lf 1103492972534120516) (lf 21072691242) (lf 21072691242)) (lf 69825364451407) (lf 3211559)) (node (node (lf 5972877321) (lf 9150639028225121796196) (lf 5972877321) (lf 5972877321)) (node (lf 1026937276696404162) (lf 936856480001851400) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16577781927) (lf 3424613)) (node (node (lf 10773348923200854310916) (lf 1130500273425743892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448519) (lf 828752501456273430) (lf 14027448519) (lf 14027448519)) (lf 140203773485231) (lf 128653330300956)) (node (node (lf 3154468903) (lf 134702523793446) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 7969786166841337839658) (lf 8120901717) (lf 8120901717)) (lf 2056427) (lf 139653278580836))) (node (node (node (lf 1140957193) (lf 9371981927318366765128) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372719) (lf 1103500669920936016) (lf 106115691372719) (lf 106115691372719)) (lf 1585320401457348696) (lf 3391797)) (node (node (lf 15944730714125) (lf 138000520839176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 6493920523659648335884) (lf 1646665) (lf 1646665)) (lf 61030211084363) (lf 3482023)) (node (node (lf 100067236438178) (lf 1130500273559961622) (lf 100067236438178) (lf 100067236438178)) (node (lf 15101206735) (lf 7969930271034297679894) (lf 15101206735) (lf 15101206735)) (lf 203417570787410) (lf 126455380754476)) (node (node (lf 8781505959783715651750) (lf 1130534359494672422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120967257) (lf 909834889216999492) (lf 8120967257) (lf 8120967257)) (lf 1720444884563640414) (lf 123156845821996)))) (node (node (node (node (lf 1597603) (lf 139650191573046) (lf 1597603) (lf 1597603)) (node (lf 20669825044) (lf 1130514568956166192) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066907) (lf 7969885257028256448574) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 12013723795) (lf 128658162139236) (lf 12013723795) (lf 12013723795)) (node (lf 12953559225) (lf 792723697592205320) (lf 12953559225) (lf 12953559225)) (lf 15504007331) (lf 3293511)) (node (node (lf 6375596055) (lf 1130484879725854732) (lf 6375596055) (lf 6375596055)) (node (lf 14564335817) (lf 828759097855049740) (lf 14564335817) (lf 14564335817)) (lf 7315693613) (lf 3539325)) (node (node (lf 24741897609229) (lf 138001058578458) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731908) (lf 1071957877390688292) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2023543) (lf 123158724870216))) (node (node (node (lf 13221666949) (lf 119859653066816) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 134705074077790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305045) (lf 3244303)) (node (node (lf 1237015) (lf 9150593986731289870426) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 104465953177608) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3490135)) (node (node (lf 11476967587) (lf 1130514566540247052) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 855785094202769428) (lf 1695823) (lf 1695823)) (lf 110621361574202983892762670) (lf 94568469331996)) (node (node (lf 130303739076749) (lf 1130507971080994852) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376071191) (lf 909828290939273254) (lf 6376071191) (lf 6376071191)) (lf 16577781943) (lf 123159932829786))) (node (node (node (lf 94568470126724) (lf 128656283091016) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953559197) (lf 1103512763743715396) (lf 12953559197) (lf 12953559197)) (lf 140202833862875) (lf 3162411)) (node (node (lf 50029725442067) (lf 134700106678280) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276495052932) (lf 972886377069330440) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1892581) (lf 3359079)) (node (node (lf 125355869642914) (lf 1103489670777962516) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 7969759134248457289750) (lf 14966972619) (lf 14966972619)) (lf 1958125) (lf 8412670146501176623132)) (node (node (lf 7449468967) (lf 1103489671985922086) (lf 7449468967) (lf 7449468967)) (node (lf 794713) (lf 7969885246033140170794) (lf 794713) (lf 794713)) (lf 2056429) (lf 139653681234026))) (node (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (node (lf 105565935550638) (lf 1130534362313244752) (lf 105565935550638) (lf 105565935550638)) (lf 123710025179345) (lf 3522869)) (node (node (lf 12684861595) (lf 138001460477960) (lf 12684861595) (lf 12684861595)) (node (lf 48933703852103) (lf 7305577262904345001996) (lf 48933703852103) (lf 48933703852103)) (lf 61030076801067) (lf 3252619)) (node (node (lf 1035927981531652258) (lf 1130507970141470742) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1008921229322158224) (lf 882806692369694746) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007251) (lf 105565330604086)) (node (node (lf 11215908654132681342992) (lf 138001058709546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136903762026697) (lf 909835988728627270) (lf 136903762026697) (lf 136903762026697)) (lf 140204310388959) (lf 136350985551916)))) (node (node (node (node (lf 1409359877) (lf 8412724203990356328502) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091763) (lf 1103503966308384816) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 7674737355146901635140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 936838887815544840) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3244363)) (node (node (lf 15101075613) (lf 1130493675819008012) (lf 15101075613) (lf 15101075613)) (node (lf 1486237360290619458) (lf 972878683977744396) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 1941733) (lf 3441023)) (node (node (lf 97318390292645) (lf 1130514567479771162) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 7674737337554715590692) (lf 119311307530437) (lf 119311307530437)) (lf 8121147447) (lf 1785946))) (node (node (node (lf 4899086345) (lf 136352327729216) (lf 4899086345) (lf 4899086345)) (node (lf 9076653868811560468630) (lf 1130511271360757822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826911) (lf 3408153)) (node (node (lf 450583) (lf 9150621008329054142554) (lf 450583) (lf 450583)) (node (lf 11953868501719538221060) (lf 114361557975048) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13208400242012121219142) (lf 3277151)) (node (node (lf 12013854883) (lf 1130525561656688652) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 972878684514615316) (lf 7449747535) (lf 7449747535)) (lf 16040943791) (lf 105563585773596)) (node (node (lf 8707709976289488486540) (lf 1130514568150859812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7986733127) (lf 1071957877524906022) (lf 7986733127) (lf 7986733127)) (lf 25233924214) (lf 139652607492186))) (node (node (node (lf 647199) (lf 8634031099575349706824) (lf 647199) (lf 647199)) (node (lf 4362592311) (lf 1103500669249847366) (lf 4362592311) (lf 4362592311)) (lf 139653010940122) (lf 3326251)) (node (node (lf 6107127827) (lf 134700509380616) (lf 6107127827) (lf 6107127827)) (node (lf 6912811079) (lf 999913472794427400) (lf 6912811079) (lf 6912811079)) (lf 1892553) (lf 3441003)) (node (node (lf 125355869642884) (lf 1130525562193559572) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 891813891356016662) (lf 16040845519) (lf 16040845519)) (lf 16040730801) (lf 8634112140179386712092)) (node (node (lf 12819243183) (lf 1103492970520854566) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 7969849220534656024624) (lf 53332287332425) (lf 53332287332425)) (lf 2007261) (lf 8412580083304722071596))) (node (node (node (lf 14026940557) (lf 139652204838996) (lf 14026940557) (lf 14026940557)) (node (lf 1581121) (lf 666609712007053320) (lf 1581121) (lf 1581121)) (lf 15101305041) (lf 3440955)) (node (node (lf 103914386186381) (lf 138001997414408) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120437257) (lf 8191020978444014092300) (lf 44535120437257) (lf 44535120437257)) (lf 130307900137643) (lf 3449251)) (node (node (lf 7181000739) (lf 1103496267982045206) (lf 7181000739) (lf 7181000739)) (node (lf 745555) (lf 828753601907441700) (lf 745555) (lf 745555)) (lf 2023635) (lf 126456051843126)) (node (node (lf 11879702701) (lf 1130512369530224682) (lf 11879702701) (lf 11879702701)) (node (lf 136354476007636) (lf 1071965575314260038) (lf 136354476007636) (lf 136354476007636)) (lf 1148555360443678942) (lf 9371981911925203976236))))) (node (node (node (node (node (lf 548899) (lf 9150449851752004452406) (lf 548899) (lf 548899)) (node (lf 12953460881) (lf 134702523875376) (lf 12953460881) (lf 12953460881)) (node (lf 51133398212635) (lf 999917876880851032) (lf 51133398212635) (lf 51133398212635)) (lf 3187075)) (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421881) (lf 972854491231649800) (lf 106115691421881) (lf 106115691421881)) (lf 7181475939) (lf 3522881)) (node (node (lf 14832345229) (lf 134704670638088) (lf 14832345229) (lf 14832345229)) (node (lf 13490512069) (lf 7969669056758351577100) (lf 13490512069) (lf 13490512069)) (lf 9224444023324234498218) (lf 3219847)) (node (node (lf 1053937981860438178) (lf 1130525562327777302) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698569875) (lf 7674638258362913259556) (lf 14698569875) (lf 14698569875)) (lf 1859795) (lf 119859653066816))) (node (node (node (lf 4630618117) (lf 9371981917422762115126) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669479) (lf 134703329247300) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 8781623064364780814404) (lf 6241869853) (lf 6241869853)) (lf 3195149)) (node (node (lf 117108525670547) (lf 8412724220483030745172) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 891803990382395400) (lf 13624713411) (lf 13624713411)) (lf 1603340847750348836) (lf 3244369)) (node (node (lf 123158188490896) (lf 1130500272888872972) (lf 123158188490896) (lf 123158188490896)) (node (lf 129207314800843) (lf 7969669061156398088212) (lf 129207314800843) (lf 129207314800843)) (lf 61030076833871) (lf 1277980)) (node (node (lf 95119232770189) (lf 1103473179177041956) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 828755801064947750) (lf 119311307415701) (lf 119311307415701)) (lf 7986798647) (lf 2031736))) (node (node (node (lf 1206988890464952324) (lf 8412724209487914467392) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 16644513974) (lf 1130525565012131902) (lf 16644513974) (lf 16644513974)) (lf 6510338079) (lf 3440925)) (node (node (lf 12215050386) (lf 9150621011627589025888) (lf 12215050386) (lf 12215050386)) (node (lf 125908377215173) (lf 936853181466918920) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047) (lf 3490145)) (node (node (lf 1351717) (lf 1130494775867523092) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 7969687076654419230742) (lf 7449731143) (lf 7449731143)) (lf 17114718383) (lf 123155772080156)) (node (node (lf 3288719399) (lf 1130496976098770982) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 7969885243834116915238) (lf 1777753) (lf 1777753)) (lf 16711884985) (lf 126459138850916))) (node (node (node (lf 1695919) (lf 9371927884122838220872) (lf 1695919) (lf 1695919)) (node (lf 69823350956063) (lf 1103500669518282826) (lf 69823350956063) (lf 69823350956063)) (lf 53332690051153) (lf 3309873)) (node (node (lf 119857237680274) (lf 137999849668616) (lf 119857237680274) (lf 119857237680274)) (node (lf 126457260597442) (lf 6051198665889813790732) (lf 126457260597442) (lf 126457260597442)) (lf 2040009) (lf 3285391)) (node (node (lf 10847144912193109418018) (lf 1130494776001740822) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1513262256791076880) (lf 7969849206241004863510) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 974947) (lf 116559775957036)) (node (node (lf 12819226791) (lf 1130522264866586662) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 936853188446388286) (lf 8120901717) (lf 8120901717)) (lf 1126034063100707004) (lf 9371846803936382615596)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (node (lf 100067571941522) (lf 1103490772168654896) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610379350219) (lf 7674728344649111994430) (lf 122610379350219) (lf 122610379350219)) (lf 3252619)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (node (lf 12953575609) (lf 972859988789870600) (lf 12953575609) (lf 12953575609)) (lf 15369789603) (lf 3162439)) (node (node (lf 4228112411) (lf 134706147213320) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013061) (lf 7969741114352389636108) (lf 119311039013061) (lf 119311039013061)) (lf 1941613) (lf 3441021)) (node (node (lf 1417261) (lf 1130496975293464602) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 936849888569327652) (lf 46734814781461) (lf 46734814781461)) (lf 2040053) (lf 139650862661696))) (node (node (node (lf 11074117765) (lf 8265042170506912530496) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322647) (lf 134704134553680) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 8191327255104513048646) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 116558232961156) (lf 9150611997831264501844) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 972870983906312200) (lf 14161600707) (lf 14161600707)) (lf 15906676901) (lf 3424597)) (node (node (lf 2885984291) (lf 1103489670241091596) (lf 2885984291) (lf 2885984291)) (node (lf 128657491869899) (lf 7969759133148945661972) (lf 128657491869899) (lf 128657491869899)) (lf 13503516619794991923246) (lf 128653330300956)) (node (node (lf 97318390243469) (lf 1103478676735262756) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 855785095410728998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130743) (lf 128657088397396))) (node (node (node (lf 85771571798148) (lf 116561655005256) (lf 85771571798148) (lf 85771571798148)) (node (lf 21072691226) (lf 1103496271069052996) (lf 21072691226) (lf 21072691226)) (lf 69825364451359) (lf 3227943)) (node (node (lf 5972860937) (lf 9150639029324633423974) (lf 5972860937) (lf 5972860937)) (node (lf 954873085387358340) (lf 972885277557686280) (lf 954873085387358340) (lf 954873085387358340)) (lf 15503777959) (lf 3457381)) (node (node (lf 125905692565667) (lf 134702523645972) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 7969732112650693017622) (lf 14966989007) (lf 14966989007)) (lf 140203773452495) (lf 136349911810076)) (node (node (lf 4228243499) (lf 138001058676774) (lf 4228243499) (lf 4228243499)) (node (lf 729173) (lf 936849888971980842) (lf 729173) (lf 729173)) (lf 2056411) (lf 128658296356966))) (node (node (node (lf 3288473613) (lf 9372062992111659581512) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117047) (lf 1103503968455868496) (lf 140200686117047) (lf 140200686117047)) (lf 1585320401457348688) (lf 3424565)) (node (node (lf 1279072873654468628) (lf 16443179016) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535120453701) (lf 828743704692031500) (lf 44535120453701) (lf 44535120453701)) (lf 61030211084331) (lf 3359091)) (node (node (lf 126455515504802) (lf 134702523662358) (lf 126455515504802) (lf 126455515504802)) (node (lf 15101206729) (lf 8191327228716233981974) (lf 15101206729) (lf 15101206729)) (lf 2023669) (lf 128654404042796)) (node (node (lf 1450033) (lf 1103478677137915946) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 936856486981271620) (lf 8120901705) (lf 8120901705)) (lf 1720444884563640382) (lf 125355869110316)))) (node (node (node (node (lf 106663500726404) (lf 8412670160794827784246) (lf 106663500726404) (lf 106663500726404)) (node (lf 1499191) (lf 1103496269726875696) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 7969930293024530235454) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 14161207443) (lf 136354743648356) (lf 14161207443) (lf 14161207443)) (node (lf 12953559217) (lf 101166075904008) (lf 12953559217) (lf 12953559217)) (lf 15772442819) (lf 3342663)) (node (node (lf 6375858207) (lf 1130485979237498892) (lf 6375858207) (lf 6375858207)) (node (lf 972891882211819716) (lf 7969786150348663422988) (lf 972891882211819716) (lf 972891882211819716)) (lf 1941739) (lf 3359103)) (node (node (lf 26941055082509) (lf 1130507970409906202) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429731860) (lf 7969849213937586257956) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 8523817079) (lf 128656283091016))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 138003608961118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101304989) (lf 3260687)) (node (node (lf 188435) (lf 9371954915616207143002) (lf 188435) (lf 188435)) (node (lf 8338874188302428700867) (lf 107764488110088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808365607) (lf 3359067)) (node (node (lf 12013838499) (lf 1103496267310956556) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 882806691967041556) (lf 5436465227) (lf 5436465227)) (lf 16040943847) (lf 7822194192156302082076)) (node (node (lf 6936768500368374268044) (lf 1103489671851704356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973270551) (lf 936849888703545382) (lf 5973270551) (lf 5973270551)) (lf 1144050661371723958) (lf 125358956118106))) (node (node (node (lf 253969) (lf 136352864600136) (lf 253969) (lf 253969)) (node (lf 12684992669) (lf 1130514570432561222) (lf 12684992669) (lf 12684992669)) (lf 140202833862863) (lf 3195179)) (node (node (lf 6107144219) (lf 137998641561608) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276696404100) (lf 999907975236206600) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16711999717) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 1130512368053829652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 828759098526138390) (lf 16040714443) (lf 16040714443)) (lf 16040960177) (lf 8634031075386093895708)) (node (node (lf 7449600047) (lf 1130511269750145062) (lf 7449600047) (lf 7449600047)) (node (lf 8120901705) (lf 855785096081817648) (lf 8120901705) (lf 8120901705)) (lf 2056413) (lf 100067101294636))) (node (node (node (lf 5436219409) (lf 126458065109076) (lf 5436219409) (lf 5436219409)) (node (lf 139650863194294) (lf 1103503968992739416) (lf 139650863194294) (lf 139650863194294)) (lf 15101321433) (lf 3359031)) (node (node (lf 14832345243) (lf 134703328296968) (lf 14832345243) (lf 14832345243)) (node (lf 44535120453641) (lf 7453151215494289850380) (lf 44535120453641) (lf 44535120453641)) (lf 61030076604459) (lf 3375481)) (node (node (lf 1400875) (lf 1130512368188047382) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 891813891624452122) (lf 1728595) (lf 1728595)) (lf 2007219) (lf 1490998)) (node (node (lf 1369129474381430800) (lf 1130507971483648042) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 136904298930377) (lf 936857586492899398) (lf 136904298930377) (lf 136904298930377)) (lf 140204310388927) (lf 139649520484396)))) (node (node (node (node (lf 2483101701) (lf 8486511180285328752694) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957927) (lf 1130525564072607792) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 7969885260326791331908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 1220629) (lf 139653681234026) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 972867685371379720) (lf 4765294659) (lf 4765294659)) (lf 1603340847750594628) (lf 3260747)) (node (node (lf 15101075601) (lf 1130494775330652172) (lf 15101075601) (lf 15101075601)) (node (lf 1486246156383641666) (lf 7969885229540465754124) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 1941677) (lf 3506559)) (node (node (lf 103915728511147) (lf 1130517866014703642) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530389) (lf 7969885242734605287460) (lf 119311307530389) (lf 119311307530389)) (lf 8523800679) (lf 1835104))) (node (node (node (lf 1188989885118226436) (lf 139650862661696) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 136902151184567) (lf 1130512370872401982) (lf 136902151184567) (lf 136902151184567)) (lf 6510338139) (lf 3162395)) (node (node (lf 12215050386) (lf 9371981937213971415130) (lf 12215050386) (lf 12215050386)) (node (lf 11953940559313576148996) (lf 118759604551688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911075) (lf 3318163)) (node (node (lf 15235080355) (lf 1130534357749841932) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 999900282278887444) (lf 5302214727) (lf 5302214727)) (lf 17114718439) (lf 109961632350236)) (node (node (lf 8707709974640019669132) (lf 1103496268921569316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375923735) (lf 7969849215037097885734) (lf 6375923735) (lf 6375923735)) (lf 206716307161176) (lf 125359358771296))) (node (node (node (lf 647215) (lf 9150539933640156676168) (lf 647215) (lf 647215)) (node (lf 4362592303) (lf 1103503967784779846) (lf 4362592303) (lf 4362592303)) (lf 1144037465621479630) (lf 3457325)) (node (node (lf 10404368998033204142098) (lf 137999044263944) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6912794691) (lf 999917870841004040) (lf 6912794691) (lf 6912794691)) (lf 16711999689) (lf 3457387)) (node (node (lf 1368103) (lf 1130534358286712852) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 936849887629803542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941713) (lf 100067101294636)) (node (node (lf 16040468655) (lf 1130514568285077542) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 7969885249331675054128) (lf 66526963769429) (lf 66526963769429)) (lf 2007229) (lf 8633941012189639344172))) (node (node (node (lf 1450129) (lf 123159932829786) (lf 1450129) (lf 1450129)) (node (lf 175926223028272) (lf 738667307118723080) (lf 175926223028272) (lf 175926223028272)) (lf 15101272273) (lf 3522875)) (node (node (lf 10537312397) (lf 134703730999304) (lf 10537312397) (lf 10537312397)) (node (lf 48933166948361) (lf 8781316788803793485836) (lf 48933166948361) (lf 48933166948361)) (lf 131407411962059) (lf 3473785)) (node (node (lf 10994736874783114616866) (lf 1130517865746268182) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14698586323) (lf 7969741127546529169444) (lf 14698586323) (lf 14698586323)) (lf 2023603) (lf 128655075131446)) (node (node (lf 12953460911) (lf 1130514568553513002) (lf 12953460911) (lf 12953460911)) (node (lf 136354006204616) (lf 936859785516154954) (lf 136354006204616) (lf 136354006204616)) (lf 1148555360443678910) (lf 9150638997438796218412))))))
set_option maxRecDepth 524288 in
private def p27867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d64ef89011a4201cc63c4d038c621c14312468f8036184401f81630c36001c303868f05c11a5e1a58d1e8ca30d0c1a38a568c271a5c03086130c75184632586510c0e184430d86951a0534ce31a80609a63018431886350c0e183c30d86931a07340c01f4d2f853e018417086351a5b1bd43494d2799a2172c13c827b04fa085c0fb86610c0e18c4325806102ca349a695c1a7031134a632886bf0d29349e06d898c9a4b04ac0c64d2399b228da690c13102c5347e2e785cd065d34762e785cb08c5346e008818c9a3317340b08cd5025627c468bc1e30319344e2e785cd06860d1c67cca1518fe2842675cc7f14c124ae6758ced19ba33e449589f49a1b021404486d5131d26ce4cd8c7f133924ae686815d19d633e467681e70b9609e413d822d125625c40c981d113660434037819304fa074468980691a2b0cd46674d138baa02042b249b384fa265436a84d9001600440758153136601bc0128d11808607c43138d0f8e0e198a686ccf9141133ee1a5806899f3079c18d4ceb83ce33ac0998cf919f5342e37a863499f7079c03c8ceb026605742e5827904f601a413e822d19e633ec0c7816f1a1628240e58335099e25c46868073199d343619a88fd1a1a0d3c1df890c9a1b072c67f8cce8ccf18443334d0b92e204344ca4d0998a21592683cd05134604544b04d05821a04444c34d0380060b82680c4f712f533fe03b8073120933ee099802f02a533ae0f38ceb02ba172c13c827b04fa0884116807900d233cc67d89f512e228244ca81d1021a0cd4667807311e133f64c7810d12d133ee5048cfb1365332e07f8cca99f706444fa4cf9844205b2321c6e70c8533de0a587c899eb17342e5876f0ee614943b64ceb8b9a04ec0c64c418b960a3411082769477085c13e8cf09007071c2e58061199e18d413e860f04ee193c10b816082bb31040ae891119d6200c09080ff12be28ec0648223131133ce07984d899e307c463b816099df1c14325415d82ba335c676c5d90baa17340de81c103c6339a675c15d0bb217542e685cb00c609e41008079037a33a60e08ce7826a0632672c35508c5338e382868e99c31c1c3194cd78b961c6e0ee86db852209e20aec15d147513662e780e482bb057418dc5cb051e09e20aec5cb02ba335a0bec08b017d05760318cdd140a05740ee8a210322270c0c9893f005e0134111898901fe257c064891082f71844328415d8b9a1dbc66e8a0502f605f426c87ef0a22121c2e787690b961dcc0ae825b100609dc13c821703ce07744f68a2102c2193c30786350636018403989108637332418d85f309f21c6c38686da99bf194403086110c7133462e78cd099bb173466dc1e30311334e6288a7a82bb334c4d2810d1312336451d415582aa00340ae4cd98b96088c66bc28f04ed334e02b85cf01ca03c407580f312be24fc01180430c4e182c331805b00ae172c669827904fa0a440f88a2099ab04c40b04cd38b9e172c0338cd308c629ea669c5cf022a04444c489a519a3024c0744ccf83e2333603086610e0a18c2665c02d009933262e785cd068a0d04663ca6318fe29aa662c5cb1987018c13d4cbf826605b226cc4d91883172c13b8803851e28ea400c3a7015d136640084d90b8e28ea400c77104b613641e387fb0b961dca3fdc5970bde185662085ba89b313642e684e10c2a1ffa3f2c2a505cd1b5e007801502a5185626c84e314f2172c3f2880309aa1fec2cf848910021c7430a86d7097a0be448848018b96200c12d85ee8e131c242e944d9997e136236ac5cf01d1136612d84d88c330d6423144d9931229e42e685cb1886200466187e709b21ff424485990b7a1bdc30c86d5076e12f2661c3d714f1310e2cb8c4299830d642404cbf844628ea65ec5cb03d609e265dc53f0bfd32e612786790c321bdc2de4c9d993a19e209ec13d027e163230bc3970d6216fc30b8700996f10ac2364cb58b2e17c264ccc990cf132ce1098cb18df232be386866c8d8b1b14656c6150df616ea655c6fb0c2a1a1413f4ca98c0e1a8c1b243c38b4a0b741e14ca786c21592652c5af0b1e08fc2e44ca38272005a650c135005e055a2d1c5a30be119de38c8676993f145c2f3466f8cde0a0430a8684993b1c643354c698426174c634866e8d5f1bf43574c9b8b9616ac2ff46b78e321ada64cc7190ded325e03f8208992332442c646478c8e325637e866e9927081c0ff80688aab15542f34c918022004c24d4c8f84aa179a646c1e30309322e2dd8c8988d6321e37d86fd0d8932161bc83949907002c00982ce990300d416b41a5826a06940c24c5d855a317263fc353055a0cca63ec08b015531ee055801102b131e60f98c778c961c143304c7580ca116a639c5cb18e3094c2f34c6f80ca048a636c4c109961632635c5d30d9a31a637e870e827304dc09c858c98cf0d4c1714c6586ba01a2631c34f08b5318620285cb18a2316262fc58f0b56172262ec3530655316e23e85e698b32404204890c98af0a9c6274c55869a0c0c629c2a505c9314623c834f08bd313e1a5832a989b1c643844c4b83ca0622624c13b03091b2e37c865f8e1a1b2a0cdc19b0ba6197c3768710988f108c2064c458b2e134c2918c438b7a17bc620c6f7187f1c6438b4c3d8b360f6c2df4c3b8b3a16fa61cc3810706005a61bc25d049930d609d81e102e9) (q (ReplayFast.packedGroup 6 0x171c12246f18e1a1bc42b6481b84ba206a6e7cd730cc9373625a85529b9728146d389c29b93073c0e28a0c89a313442a94dc783ae28126e2c4c90aa533261a48cc89a17342c0b2481b8b9e172c131881a9b87018431887050cc207da6e0c5cb03ba09ea670c00900c23384304465b8d7e196a6d3c1351b4d1a2e37a868a9b7f04d40de4dbd811603026ddc5cd0342062263ec0ff18f936e633c8db7996208426dacd0300c136ce01781a71b6304d40a94daf8c6601826d6c9f11b57092c5064da980f608226d3c5cd033a062a6d2c5b90491368e06489509b4335cc3144d9f88460df421f840c9b3b10fc4624d9b8b9636426ccc5cd122d19ee386867a9b2f084c33a86890e0619e26cac2990469364e35586810c5d36460ee82789b1f0d3466cc2a505c532d632d86bf0c59321e18582e898c3335c4c84c478cda1a1248bc13b03c206323e1c6f90cf11d5e05080a30ead1ebe232845c8f1b076c0b6477f8b7a1bee2e986f90e1a1c2a362c1db197d1ae6643846c8cf3165c2de45d799ae1b546798011001633b40a943c58b9a0f143c685cb0faa098c1408d8b0d050f162eb83c5132e0a3c4ca43c58bae0f142e785cd0f76172c3ea80e901ca023408e87c30882108c33c846d019a032c46b467988821b0c363870d0d921ae438f8c470ad217c22ebc3c5016a17342e787bb0b961f542c2857904b609a43bf8237047e0a643e985970bae039408e87c30882108c1f686c508d919b637e86fa8baf17342e587d50b2e17642ea89910bae16fc37c870d0cda19ec1088251028e06440bb81b90edd175e1e280cd11bd15c631c806087df265c6688974878b17342e787bb0b961f541f7897104260f146688cd9132e0284131872f0f1a047433c87c2878b17341f789710426027c10881470bb2175c2b885d50b062584679891701461ebc1d583c5053225b40e081970edd0f161e385cd0b9e1eec2e587d50f1a098c1e243ef87de25c233cc45d19690fbe2e685cb0faa19ac38c8679049e098c3c68c610efe19d434487030bae15c42e78583047e1f4c2cb85bf078e0f9c1f683ef0f5e1f0c3cb83ab0752047416480e518fa25824b8c9711b1b33444ca43c58b420df422583c50be21ad4364871e8d5b1c343564d8b8e1a19ec1274d89851a26526bbc5a1088a17c2693ca410686292267ac5cd0316004436a4cb58882268a630c269049d1c5e03c8cca8a531c6438b8cb482bf07bc12d85cf0b0215e42e585d50b9a057c0ae892b03961dcc3b4876f19ea35dc29484d30ee231fc2cb85651972036c666807318c131664c784f71339113662c88de82bf33742bc85850b9607ac13d815f1b1208e46688d8304f209f42e785cd0ee61da46c5855300d212d40358119023e349c390845f089a035c4d14d8b866a0d5c1a8835d089e333c03b8a7114ca10244cf444f81b6113c4d14d8983d6172c13d815f19ba173411684c90aa605bc19a835106ba004436a8d070b9609e413e89f51462071403b8cce9b0b0d440344d83838a071c4e34d6f94060efc4fe4d55854600220afc1ef02be35546b74d798b96088c13d4d69811a1b5268ac5cb0b9a34542a9415f82be35560f5831a99fb0ccc305c34b0ac9057e2e6876f0c16015c0ae8cdd19b2057c6aa8cfc82bf071c0af85cf0b0215e42e684f719ea12d46a7c4d318fe34d2305c1ef0c1519563828654935b26b46a789228c1f173c2e689ff18fe27f2303c1cb00c218d4307864f0c62181c3308d688c1735bc305815c9007078c2e68189031a063c09588029ad3172c6b48cd48c1735d40e585cf0b9a172c18d828f00c6019c0f182770242085c0758d830c1633b4679832f1b0a35e40398cff11d2237c6308d8789ee1eea6c2c90100e635e26c1c5cf0b960cf41a183491a3e29946288a688c17172c1478277042e0c6c0f181cb0b9e17343058c7f1ab6018431a860f0c9e35fa6c0c1310976059a6bfccd502ca12ec4fe460b8b960a3c13b82170636078c0e5860b120227fc03980611a83342c66a4d0d8dea193a305c0eb0b960a3c13b82170636078c0338d75039635fc679860b09ee35e42e785cd00e633fc46f8c610f75182e4b48d0d1a82182a6bfc0eb039635ec03086350c1e193c6bf89691a1a182c0788d7c9aff072c66a4d7d92d2252406488e89af701cc03788d29af3018431a860f0c9e33544b48d0d0c1627fa6bbc4db19e926b60cb8193135935d611180c49ae71bd430f4d718b9e17344808c7f11f935be66c892b12ce17542e785cb06360a3c031806708c604a44f583b513ce35b623f85649ad713dc4ef4d69842e09dc6b3c27d03ed35962e785cb077e118c4f54d6380ee01826b0c211193a093a6afc7190cf13576040847f0251356e34b8cfe9ab308446abccb10b79182e2e785cb19fa263c03086330c16190406f840908c6280a6a0ccdd1a81355666e86d5011a252426c80eb039633cc49180230086343e68786269aa7195c687cd0f03e5354607580de9a9f064448e4d4d8b9616142bc831b047209ea6a5c9df0976295a6a4c7070c4d333666681f29a8f085c66a4d458b9e17344c6899d097631fc4cd4c4d8ada174c62686ee9a87296c69b8a709a7f34dc5018409022234fc0308d4180e623a269fc6330c6a182c307869b0c9e058c003831c9a7b05fc69dc64d1a731c1c32b4d0b9a16193a69bc3591a39) (ReplayFast.packedGroup 6 0x7646dd419981ba24d453d8a6906860664523840b140613dc22784b793d613cc495444f81ba24d453d840b1406034c2e585cd096e287c3ea844f0c0d12de2e581dd1c5209e2205c5cb0b9a36640f18cdd13d6063413d8279031e0754095821704fa058432587050cc207c470e4199926a06646cc8406833324d40cc84078496280a0ccc93513d6037453d8343021e075c0308407081624f450f81d70b9a33340c7818b025604d466f89c1097212dc0cc8c4c927b18c43828625126a17340ec8dbb031224f40c78e3081ab0354004493581ba321c6aa824b126a01d47198de4926b321c06e89351aaa092c52481d1199204442e785cd00c218c438286a3188224ac6fc831b1c8a290a620c0dd1992044464389351aaa092c52481d100c218c438286a303b638e462085cd0b9e31fc18d8e3e9ba7173c2e68dd29883290c6208a309ba7374c7154d55926a38dc49a8e3d1aaa01cc03a8de519ae38d26aacc8701ba38f452481d10b9a173c49a8c7f1992044403086350dea193c70c8e3b1aaa3904722c34b065d355666481111492074403086310e0a1a8c6aa4e3b949228fc4ed86071421386606e8cc9190e38f452485cd0b9e24d463f844b022207440308e191c75390e51f8279051a28aa70cce191c7d38ee2e589d31c7609e270cc6390d7e1ba40e88e189c8307442e589e3148604c425d827b042e059a71fccd7147d38f61258c869c730d2c712c08300d1374e14e8330990f03746e98c871b3238cc4fb4c8781ba374c5248935199204442e785cd1c72321c03381c303c607641998df913a6283415384bb00e6389451e4c879c72321c49a4e3b851a273a643c5cf0b9a321a524c15d149138e66e985cd0b9e24d463f89f71ade24d471bc5cf0b9a38da6b7cd6f12d235e44fa4dd3926a173c2e68dd31c6f019c1974e358d2e2862702c5d50ac9374e49a80dd1bee374c516cd99199204440e780610c721afc3748a050bd614cc25a85cf0b9a28b40b74df780d601cc03680751c0a01a41a58a191b7624e26e9c0dd0b9a173c49a8dd3190e37da718c01b008d37de2f580dd1992044412d8ddb00c218e435f86e91bee271c70cc4bb0a65374e2e785cd140a321e0c68a2d802a0cc249ac40901ba33240888a6b126a28b44ff8c871482079c0ee8dff1c69321e2048dd3145b03746648111126a070c20481d9142a01cc6cc8a6b03c629042f58067145a386425a8c871a95386603086390d7e1ba42994dff80e638626e9c24b13fd24d606e840914d624d44ff81d1145a33240888dd300c201cc2b18a149ba703742048a6b126a38c44ff4935881237fc039806d142a36ec49a4a2d81ba10245358cc90222299403a8a2d1ba627fc1258a4103ce077471ac9df0c0e28526e9c5d503b21592516c40914ca01d406e8a6b199204445168dd313fe07440308e318c6a1bd43278e3104962904719ccd7125538c60e885cb13be092c5208d479a8e09ea6e9c5cd1b3206344ef8015025604d40ea89bd00c2007c3188cdf0e0a12d46e98d4a945b1024532807501ba29ac66481110b960d7c16c8dff13fe074403086350dea193c1258df904f6085c66a89df044228b26ffc0dd081229ac66481110b9617346cc818d13be004409581d500c218d437a864f02c2085c05f827b1bfe08645204e2f86ae347a716c337054638ae17b82e098ef31dc66a4e29851a28da654c061195218c2713c5cd1b3206344f5813503a6384c4e0492780e601b44934e119c220182712c2f31a61386666b8a149c2f17642ea85cd0312063403481351c41355619d807506370bdc21f836881bb036c06e8e17063607ac6aa8a4686373554523831b146d385e2e785cd1c2e3862711c19102bd386670c8409148207ac18d8a2c9c3b335c50f4d558bb217542e6824b140636640f281891c3e06344f58a69025604d40e989c1003e355453883511c4535562e585cd00ea0cdc66f8061096a18cc2a9870706b618246aa8a609c33102406d85d90baa17341258e191bee36640f28189031a04ac09a8e1f14ae38741a68e2380d21574710c07d0381387e2e681e5031a00542e78357066538762e585cd14ae29944ef835b00ea0cec0e985531c3712d466f4e198496036c2ac83450812173c2e68e171c2b17344ff8a651b32079403a8e149c2f0d5c1974e15831a0bdc4ef813503a626f4709c061003e384631a8e0f9ae600fa706c4cf05d1382e2688a110aba296a704ca7b077e2622703c69714e137965238a4308123792702ca031402102434b89fe9c07375c5204e01988227d231dc63b00c137fe4c3840912f537f617682e29bf7183c1a18a049beb073c6fa4cc78b9e17346634df98b9e173451f8a4718fe10245204df78c1e10245014df593ee07445244df3849637c64b48def877e280a6f6c3bf12f537ae1e28c591349371e27b8322839f073c6e347af8f5e0da2279cc41146d13b66b986a689a3172c2e684d08783347c52b43bb8bd6022420484f309da037c228842b07820eec6264de998fe29a2328c65114c60cfc5354de78c6201826f2c6971481378e6e481c913ed37864c78ddf8262337a4d9c5cf0b9a0d041a289b29bbb131c5084ddb9bb607540eb89d29bb727b40e98a4899d733ac5344dd38c36374a6ecc5631401375e27b832099bf337c0b14dd582ca31de63b81f69ba70b94176803e9ba3))) (q (q (ReplayFast.packedGroup 6 0x18c438286a306421ebc4ed4321821e018431987070d3618c4382862506aa0d6403380d50b9a12dc17b8ce514ae0c8418e84f7000624c225bc10f00c218cc383869b0c621c1430d835d06b20d5406a84b714ae251c18e44b78496043c0308c41097634c216fc0d50b9e173416f84b71c7a38745238a3f022231fc520855b1bb6018431886330e0a1c1c30d869b063a0a746fe89469c7b173c2e6833b066e33aa70ec4b705be156c6ed8e1d1c6938ee0ec8e3780fe01a270ec5cd0b9e31fc08780611c6e38ec12586330e0e1a6c06a8e1d188138ee176829d05c538de71b824b0c661c1c34d80d51c520c743074e378c621c1430d89469c6b092c4fe8e2983b238a2719c0610c621c1430d803f0002337a714c5cd0312375e102806894d701fc09144b785be03542e785cd00ce0cd425b8a47147e044463f835b1482376c52480610c6218cc38287070c4a1a6c18e800314d6375c4fb4a6b8b9a113c0c48a6b1259380601b82d0896f0cd416f80d50b9e17340878e011bb6018431987070d36386463f8e27096e38762e785cb1c0e0c7453444b785be03547008335021e376c0308e271c3218cc38386410c6e1b9c35e85cd0b9e31fc25b8e1d05da18e435f86e90c6a1bd4327829d000e0b9c25a816704d214ca713c24b188112de08783350b9e172c2e689eb13be27b42f588c108a211941dd84b712cd387631887050d460cd41b24e1981aa173c2e58a6114c6381e2f587bc9c03043c19a80670b9a0d5c1ad8a5713b6074c03086310c661c1438386250d360c74001824b126327f42278189126229ae0c78046928f000c01f42df81aa173c2c085790b960b6419c82f70ab6376c26982df148e274c52481111c010b7e4a3855b1bb60ce42e785cd021e018403f82df0666004c03481d9018237ca16fc6350dea1a4c31987070d3615e416c858109a60ce406a82df1c5629ac18e8d4a94d70ce406a857905b2160426982df0c661c1c34d831d14d50b7e2e785cb05460b7c5348a6b0bd622fa4a3c2f706720b6406a85cf0b0215e42e58947148e274c088855b1492376c2698e018976018445f86310e0a1a8c2228368928f0bdc19c82d906c2156c6ed835f128e173c2e680c11b2b004c1984947821e019c2e68df31c12389c0c683bf0256192c4b344b780ca16142bc80c51b2a04a206ec10f0546092c25b40d581ba251c06a807300ea37e466b8d549bbb15645244dd58b9617340f5827904f6154c13e8217096a131c6ee8dd513b5035606e85cf0b9603542314df98b9e172c6288a429bef08b413d4de58b9e172c6288cd71485036e2e785cd0665035606e85d5069e0d742b285cb00ce251c06e83591c8603741ae834f0baa15942e58067128e03741a780d5148609e41468a3081ab0cd44a380dd06ba292406a81d101b6018431887050d461eba06ac0dd06ba0d3c2ea80d50ac9247e0e581d5139503564a380d51b3238044fb40d5928e037419a80670b96036c06b8dcb01aa113c4fb8279051a27d206ac94701ba0d745248355066a248c48f81d501a9372e00d80450c4e1c1c35287ae9a570d3c1ac8a5a928f03744a3806d00ea01cc6aa824b1a5536ee0ed80689aab173c2e58c51143134ae2e785cb18a2348e49c844f140113460f484d094f3172c2e68a7899cb0d641ae8a62928f092c4a34a7983d237124ebc34f06ba29d23d7c5cf0b961eba4a3c0dd128e270e2e785cb19c9251e06e84b914f2270c0eb810f01ba173c2e580610c621c1435189471b32348c4decd990b9e172c68e834f14021ebe17b87ae928f270c0eb810f01ba321c06a89bd01ba043c0eb80610b9e172c4a385cf0b9617340c4818f0c3218c4382866103ae07cc50849bd83ae043c03086350dea193c16c89bd13be352c0b28217043203144bd49bd80c2173c2e582a3123a20044a3c06708c5200631987070c1218c4382861b0b9a06340068011025604d44d4801f001200fc04382f905e6251c4f3880113ad24762e785cb0b9a12ec2318067031a04ac66f40d580c203742e681d91b4e113c0c4818d031e04ac06a8d370c621c143128e311261035603086330e0e182431887050c4a247400f864b13be247c15180d4923b18cc38386090c621c1431289bd123a0a8c00d80d581aa010a643c1d7021e018431a86f50d26173c2e589ff138e321c691c61913f9321e2e785cb097638b46288a009387037425c89c314f334dc32849c3940a366412d8ddb021e173c2e580610c621c1430d89c30c32298a4e1c5cf0b96270c17c82f714f229d41a7847508bd270e2e785cb0b9a00fc00d801f08c624fc4e180671a55310631a86f50c9e28146cc89ed04b6376c2e68dcb03b204b40c681610022085c10c80bf1311294e4e08a57066e156452d49c1867e0ce42ac8a64927b07240e989ca926b172c2e681e5098e154a279c5cd13b627f40f2818d0256058a25cc5cf0b96066225bc5591c2906661ae846281bb173c2e680dd126a066463f8a61097213cc1258a47096e348c68244b794f612dc0e883470262192e25d8cde89e701d470344b981ba24d453d85cd0b9e066463f8a61068e280c6cc89eb03aa12ec279840b148e043c25c44f3926a280c0cc80731bee076450f44b9897217342e78c7f1a62298225cc5cd0b9e31fc53082f305ee294c62b8a70833324d40cc8073143e01d42b18a70889f) (ReplayFast.packedGroup 6 0xce419e83371c7a12e466344f38b9e173467c40dd86c2031c2ea80dd0ac9134603086350dea193c06a8ccf02c2085c40d40dd81ba172c27981eb04f6134453c82211181134606384d10c3e37546c181c7126a276a30fc5cb03d609ec10b835d06b6276c53081c70222200c0308d4113f91346508835b126a13446ea866513e113ce06e84f31b3229e41ad8a3f049627f2279c0dd12ea173c2e589a913ce03744ba89a90b9617342798a3f13a624d40e389f70262386c2a98063199a063c0c98191125a26d4017805089e7092c06e89750392018431a86f50c9e26a427989fd0c3e131c17682fd05ca0a944fd44f38b9617340f289350aa612d427949a981aa1734033835d06b6251c4ed8a3f03a6018431886350e0a1bd4330864f199a07dc0c7881b0312085c66a89fc92eb031c508835b126a36b206ec361018e175406e856492470b642bc858109a6173c2e58a0d1396288450f81f98bd612ec45f40dd83f20bdc06a85cf0b96173429180dd04b607ac2a984dd09b6219c621886481bb07e453c85cf0b96279c06380dd1b92018431a86f50c9e092c4e98cd5042e02f406289748783031c6d540dd818e0f0406e893d038e274a06ec3c103f20bdc2e585cd00c2187c70f81e51b9a037230fc0610c6a1bd432786310e0a198430d89c713ee00fc000816104ba07da1e0c0c7141a27c470f8a2a83f30d8406385d50aca07e403385cb06ba0f044a38df71a090f061ab835d03f2366403380c70b960f0413c827b04fa08841168df10c3e071448f461f818e247c51b861f1bd9247e50f83bf12d90f0617b80c707820d5c0fc8d99018e03544fb89f113fe072449141f986c2031c2ea81f90ac9101e6ed891f02b907e603380c70b960d740fc805b0222251c4f58a1f04f209ec13e821705be31dc50142df80ce17340c681890256063c67841f986ba019c06385cb05be09ec10b81f913d6287c0e380611a8228b20fcc0c703f205dc2038d830ccb07344e5440783f2172c03382df04f6085c13c827d06ae031c03086350dea193c203861f19aa277a30fc0610c6a1bd434986330e0e1a6c06a82a31c5a0c8c25a81791a29101e0338a09077e35e44b641f980ce172c16f827904fa0bdc06385cd080e06340c48011026a063c5168ccb038e26a400f803f0c3e1bd433281f89997031c1df80c112d928b62e680670b9609e413e84070312063c03086350dea193c66785cb00ce09ec10b8d191395101e4f889c7038e370a16fc35700ce0bdc06385cd080e0b7c0c681351456274c50689b5038e384a515c361018e035449e8e15124701841518a2a880f0bdc06383c19b9232a216fc065018e27c44fb81c900c218c4382861b0cc200fc0f9801b003a063c4918ccb1291031e0f782df1b32076c06383350782347c705840714920d0c7128a2c880f33242038d259a6e211268fc3c1066a076c16c833f145a38e42ae8650945b347c53243c1866a0ce419e8337198e13441e040c7818e28b40878cd71bca251a516ccd7145a031c16f81db1b32342c695824b1a4934ae7128a429a4b38945004d0b9882092c643ca43069a28fa531ca7b14ea0d345314c4194020d344fe4a7b86a20d6c52d4a2d99ae031c16f81db1b3203542ad8a2c948f0d741a88a70945b37d403086330e0e1a6c51689f71486292471c83bb148128b6030824b0c661c1c34d80c705be076c6cc80d5140238e4512ca2513fd28ae31987070d360c724f3c463128d031e06382df137b076c71b40c799ae031a460c35b14550eee1518dc6818f031c1dd810f128e0d6451f43bb818e0b7c6cc855b1bea03542e785cd00c218cc383869b077627dc51f8a4918fe380a1ddc2df1b32156c6fa80610c6e1b9c35e86330e0e1904063806501aa389c1dd824b14060d644fe43bb9b32173c2e585cd0bd62304228824b08ca183c1dd89690182048c0428d50818f0b7c4de810f021a031c4ba49bd85be36642ad8df501aa01844f386330e0e1a6c4de8a4706aa2904512c2a3063926f616f8d990ab637d403089e70496366450186310e0a1a8c4de49e78ab60b7c4f38a2d018f031c5124a2d877e25d24f3c36105b210f41af824b05be076c51640c7844a1e3400880c6928f043c0888a4681bb18d437a86931c5a38ac06e8a4085bf335c16f440b8816280a348cd0b00c10c860e68cd485bf0b7c190856314850c862e785cb06420cd42318690908b173c19a85cd065e1942348c3350b9e17342ad8cc914f60d1c1a18de91c690c8619082df1a3a03542e785810af2172c2e68067069e0d641ae835513ae34ac4f18a6509a612ec45d88bf09ee098c643884504060622190c2df0642092c3484931810612da348c07f00d207646ec4321821e0b7c2e680670ab6376c03086310e0a18941908e19069a092c5008d23031a062400d800d0022063c02180a101d602ac4ad432181aa173c2c085790b960b64269832113d6278c4f683b38bd622fc1d982dd13ce0c544334321821e018431a86f50c9e019c06a85cf0b96173419084bb117e092c13485eb140634940b34321821e389c03042df85be0c8419a8d1c86430c844e982df0b9e172c23180d506b20d741aa8a3f1492290425d82a31c5a0c7434887af8e0e1a6a190c32106720cf419b855b198d0c8616f85cf0b960c8423144b783b201a2190c10f05be0d641ae8ddb00c2)) (q (ReplayFast.packedGroup 6 0xece19a8067000a0f142e689a5131a3164227818d123204ac036864a8637019c2ad80050b9e173418d83b301aa209c6cc81cf09de33440748011011a05bc4008361099e0d7a413c00506360ecc06a855b1bb6209a1d9c067000a0f146728d3706aa0ecc27b8a56904f019c2e785cd09de33440748011011a06342ae880198fe1a3e4bb80c912ad157600283c51afa18dc27b84f489df01d419a8067000a0f142e785cd1336269463f8c591b4e113c0c4898b1232063c030801f1a06011a18dc0670ab600141e285cf0b9a0c6c66880e9002202340c681cf0c7205bc25a84ef06aa1a3c2ae44ef8ab613bc18d463980ce17342e780e9002206340468cd1000a0f1427783550c721a3e089898912f6199627b89688c73073c00283c50aba0ef449184bb0c6f2624309c0c912bd157603a833500be13d64bd80c912b113be16c85cd0b9e03a4009836106620d7a268ccf3127d119e4c380c912b90ef650284bb138d0ee62e58a05138e25a42f58219104d0c6e03a8335000a0f144d281d709a236644c78c5909ea13bc1aa80d5134601842f586310c6e1c1437386a30d7a0c6c2288467077a0ee462644d1800a26940eb82f700ea0cd41e2898d0976157462c835509a11576002844f0d1e2462268c005134a263425d82d903ae01d41b0833501aa0d7c03086350dea1a4c6e944b9800a01b403a893919e6267a205ccd112d2173c074808d01922522203cce30c350ece00285cf0b9a266c4fe8d1b01d103560898117130e33444d140c785ee32a202fc6131c5900162e785cd01aa0014035807300ea017c0638a190d2e37fc06e815d0c72230450840dd83d63612063ccd700bf0354002807300ea031c2e785cb00be35545068a211c0e287a02fc00500e601b403a856300bd031e06383510aba001403980751b560eca063c00500ea01b4039805f9432290c1258d22800b03540638005066a017c20380dd02ba24ac25c84d1068e19942058dfa880f101c125800501ba173c2e68d2718fe211206ec55901b91a6e075812081bb001406e85cf0b9a1a6c52d8c7f14ca0d046a1469b800a037419f834514ca270c5384407800a101c66484d10c820d1c1a18d250caf173c2e68cea8c83173c2e58cd289a3001406e85cf0b9a29d41a1884518fe299225ccd131441101e00283c1080e183c1a084b91405101e1a289c11386280a1e0c3351c3e24d452943b3943227c40f28e16800b031c06a83c1000a13440ae892b080e0ecc205c5cf0b0215e42e585cd0f7a1eec292817909ee353c3dc43b3818e0014268892b080e05741e080dd01aa173c2c085790b9617341d9840b0cca271c3de87bb0a4a1ee426982d91a7e183a205c0dd078200141d980c709a224ac203815d069e19040308111081519062e5800500ce09ec10b827904fa03741e083b3069a0d3c06384d11256101c6b782df1002276a1d9ca0103c60eca268c00501ba172c0f5827b09a215644f1822d14f225fc53d83bf148d13461e084d1038a172c00284f383d609ec10b827904fa31da268c00503d60f0406e85590767172c13d821704f209f42e68a011b3233740c689e3031e04ac0e38cf0800b0f0406e80c701aa173c2e684f3076636646f180610c661c1c32086570d36134445f89750496290c5248a3f18fe290427b8dc7000a001c06f817f01d6063c0c9892d135301f40294975917e134406e84f30782031c1d98d991bc6018431987070d3603542e785cd12ea290c52483bb1c8a29024bac24b117f03741d98d99140227d445f8d0b13fa251e1858e0c917f22fc1d98d9901ba28044fb85cf0b96251c62880c51be5251e6cc85cf0b9608942318df0917f0ecc6cc80dd140213cc1e080c71bc6018431987070d3603541a58a2489a303741d985cb0b9a07a445f824b09a2290a45fc1e91b32172c2e68a0109a30d446e243b381ba13cc06a85cf0b9a13446ed80610c6618d438386f50d36193c1d988bf0496290c51f89d3149231fc5208d211b8e12d41508c551479248e6b589ec917f0ecc06e84f309a2376c03086310e0a186c1e08947148628fc64389d313ee22fc62a8a3d0042248a45fc5cd096a22fa4a3c0dd09e613446ed80610c621c1433083c101aa173c2e587bd04c607da491c03f05da0ba21d9c0dd09e613446ed80610c6a1bd432783b30496274c52484bb1a410ece2688ddb01ba13cc1e085cd0766274c4fb8a49097622fe66f881b8256062c30fc18f19990ece06a80c701ba134470285790b020b6426984f31bb601842e785cb0c3e27b44e388011a3a0ecc4f5480180ce0d2c40082a313bd187e06a80dd09a215e42c082d909a613cc6ed80610c6a1bd432786310e0a19841e085cd0c3e33340fb818f1036062c10b812b02c1187e16c85cf0b9628146bf84bb04d222fa279c10f1bf2251a268c4d10ab203741258a4289a315641e080dd0b9a278c5008a4303a607940c68189021e04ac0c784d08783037406380d50b9e173450c83c10c3e288431c8a1109e623061a686651b0e27c2332c1e31c2d18e649589cb1442173c2c0857905b212ec26987b8878303740638a19141a043c30f8a2103ae018431c86bf0dd20f04508834d141a28840eb8d1d143e17ac299830b096a0ba21e0c0c70c3e037406a83c11432248c1a78d1c878336641e0461f818e03742ac8a1887830f044f840dd81ba) (ReplayFast.packedGroup 6 0x13d21dcc40b07de17342e78c7f00be00144c6899b1322071c1dc815d068e12ec4018de089df13bc66b88268817102c2938d6900be172c0f3827b0442368c02f85cb03ce09ec110800512e1182e66b805e8a4f017c20585cb03ce09ec11080051329102e02f85850af2102c2778cd1104e366c6e0828d047113be039805f000a3182205c05f0816070c2778cd11a9913be02f85cb038609e4002898d038e36244c8440b80be173c2e684ef01d2004468b840b07de017c00283c50c1605741de83470686149c30781791a69182e277860780be33440f58d4c881700141e283ef00be13bc27a81e303d60ef40ae840b09ee181c4ef44f599a2353402f44ef87de017c12d8005132226744c684ef06860cdc6ee899e89df001402f85cb00c2200c31a83b3131e1bd40f5864f1a8d0fbe02f80050b0a15e42e581dd04f209ec1468d8d0471017e002805f07de265c2e784ee86370d7453c405f8636017c06dce2f0b9a173c63f80050baa036c4cd80e9002633f206dc5cd0b9e036c27a8d9501d113d600285cf0b96258427a83bf08c6268a06dc4f501b6182600980c089eb175430543b98b9a173c63f800506ae036c00982a70daa26644c8899b00420bcc039803f0c361c143188061067215644cf405f80be0ee46cc83b30b9e03a40468cd109ea017c1dc8d990766173c074808d19a200141e28d990c12184c27b8d7c87730ee402f831b000a173c2e58ddb0c72334430f811301aa18644bb461f8636017c1dc8ddb0c72173c074808d19a213d402f8ddb06360ee431c86370c3e0d041a183370c8229d230fccf50b9e03a4046882719a2187c4b680c9129918de40086368c7300144d283b3132226744cd898d068618e469b80d48c7301cc00285cd00c218c431a87050dea1984327863912c2086440d81608c7301cc2e680c10022062c268c18f03e50ee602f831b077236641d988270766173c074808d19a20b64328863909ea173c2e58463000a0f1466885cf01d2023426c80eb0c961a4c6e584f709a118e61d985cf01d202346688005078a13d43048def09ee3822304c66513110ef650a89f109ee28821dcc05f063600146ed87d90772035445f86390c950ee618d805f1bb61f642e780e9011a004466885cb077a118c02f8ddb06361f6466885cf01d2004404683bd108a017c18d8ddb0fb233442c28579047a209c16c86510772247c30f8cf487731f6466888270b9e03a4008808d077a0b643288609077218dc0988d4b19bd0ef62e6806707791f6616c85790b02134c32880050b9e172c2ea89a5076626343ec8d0901a91f6625d8005132201cc2e5891d1346031e2f587d080bf031c53c80c7117e031c2e785cb08c6017a233c76104c61dca02fc31b018e017c3ec85cf01d2004c23389db0d1f131c17544678636031c02f87d919a2209c2e780e9011a23040f28013127a1a4c34782eb09ea04c470d834108cd23062e585cd0aa6131c34747d9927a173c2e58463000a266c49a898f078a264403980d5134626cc0bc8ccc80bf031c53c80c70fb2334445f831b104e173c074808d00be079430484f4917f00142e785cb08c60352413ccf3124d1826151833f127a334403086330c6a1c1c37a86090c9e102c41388459aca259a413c5cf01d202340428cd10262002400e89410432335202fc5cf01d2004466885cb0b9a154c034818d096a01ac2ac8463127a001406a8827067e017c5008ddf13c51f660638005133a0c6c00289910b9e172c2318005067e072403980d500c218c438286a30ab2267c32bc2f706c9031e18d85cf06b6195c66880e9011a1a3c18d80670b9e195c0748011018e12e6264816e818f173c18d865701d202346688351018e25fc064895a818f0cd418d893d000a0d7406a83510972031a32bc00506ba03541a884b906b60cd44c8899f13360724063455d84fa04a218dc0050b9e0c6c4cb83ef09df03a404680c912a50c6e18d89bd063600142e785cd09de157463f83331336004c074455d89de156c18d85cf0b0a15e42e5855d19a238dc11e846303b2334400283c50b9618dc400860f0cae277c4bd85eb043205e40fe87d89003173c074808d19a200141e284f70d27252406489688c6f173c074808d19a218da2aece29076513be18d85cf0b96118c2ad8ddb063600142e785cd01aa13bc18c833300260a7415386d5133226946a282f3068e0b8434986f50c6a018434b84b889df15e42ad831b000a0f142c284ef0aba334471b823d03b20ee440084f7104f37b4534480199a238222aec005133e24c41d944ef8ab6001406a8ddb06360f142e785850af213bc66880e91c6e08f404681d90772119c31b83bf1a0113be03a82d90ca200144d2898d133a12ec02f43b3800a37aa18dc005078a173c2e6806706360ecc6cc84ef14c6310427b882714ae0d3453244ef80ce156c6cc855d19a2192c16c88011c7213bc53848018ac60d7a2aec005078a267c4d28e3918b10ece002831b0c96019c2ad85cf0b9a0ecc4008cd101d20044046818d0aba209e63f8e3914b520064cf834d1335192e0338005078a173c2e6834f13ae0d544cf8a6501d213dc008818d14010ece18d8067000a0ecc71c899f14e23344277c3bf12fd0ece00280d50ab6376c03385cf0b9a0ecc66880e9002202341dec18d0ab90ee62bc858105b2134c50183bd0771)))) (q (q (ReplayFast.packedGroup 6 0x25ee07180e5013610624bbc61b007d25d6018805092e30a4409445578aae179a31bc4990c6d25b6202845a92d30d3c230449b893616324afc07f12bd259e21c85e692c316cc2fe42b185620abc2c6495f805a06ea4aec2970bcd256e1a682e492b315142fe494d83ba01fc4a6495783ba09d24a9c07f02412536148820892930a4c2f34947842e03124a0c54b0bf9244628b8910927f145c29c8508927b019c1ba493988f2049a49ac02d009d24b603d802f125924c60ee83b2925b06bc02849278a7601a2491c4050c65247e1ac82ea923b07ac632491986b20ba2488c48b0a15243628b850a92130a94482c35905c51c4e00d806d0e25240610888fd993a093247cc34d05c523d603c812091e30d341ba48ed8abe179a0d9c1b50366179a474c4e102a9239e0ad88e3802a0b4246fc58f0bcd1ad603b86b491b71afc2984827904e09d246bc2a505d5234e017804e918304e40ad48bf86b6314a422c60d0cd5209e0f585fc90370a3c12041bb81fe013a0dbc1bb0bc606da40ac2a5060e0b4a026c02f00f206cc082804c900b17ec230480380f2014237ec1eb04e91ad60e286fc8adb1ad42b64801805e01f4027471980fa014238ac2a505a51c4e0218cb502fd1c466a480468e1b0204091470b820a041c2f342a985560aa42c64707805e06d402846778cee19aa382c1c5032204bc37ecd5302fd1bd60378025032e3442376c08106e918c63778c95042108ee01680ff0c6108ce119857f04751bae69482e08caf01dc32b46e9838e31da373c03318f5113619c8e2a800b001422646138b96184a366c6fd0d991b86386870a80131bd400446c98e0a379a302c7050c091a6638286e08d131c1434c46878d121a1a33fc6890cfd19d634486748d8f1b2436346b58d921ad2358c6c90d611b7e37686de8db31bb436c46cf8dda1b3a306c7190c191a0634086ea8d571a04355468d8d021a3235fc6bf0dd11af637386bc8c931c1c32445d38e2a174a387c7130ba51c2e38585d28de71c442e946ef8e1e174a2b6c6f30ad91836377856c8013183400446058c0a00223ecc34d128d1ef62e58cba8a0f173428346038b96180a2ffc5cb0bfd17f62e585fc8c03172c30043ab8b260eaa20dc5cf0835142e2e6850a883b173c20e441f8b9e107a20cc5cf083112ce2c884b28763164c1d843ad8b260eb21d4c59307510ebe2c983ae8a131734284450d8b9a1432282c5cd0a0917262c785c88dab0ce471e40d5821e0352350c0051ae11a4e1568c668ccb00144844651800a2412327c00511f9192e00288f88c830014473463f800a238a31cc00511a518de24b80168c6b094c0dc463388f2318a318c079009d0d9e35183668c4f11dc091461f88ee118230ccc6f08c1184e29c86028c1f179414d43c58d021a8216fccd700c10576382863e81b701bc0cb8025008501860ae80db000a240447a84d901e203ac6798cd1000a173c2e588ed11b635ec46988d70392044c01182df0086189c3838633078a0184482834118a2243216fc005031e064c67a88e882bb0b7c0ed8d9901b6334400285cf0b0a15e4679807f03f213640748e3701e2004419a878d02de08dc14c82090992158c0c78df511b6241446988d7022601c4011815c8c17004c16a42df81b633442c28579047a001447a8cd105be13be00288f085bf0a6400288e711b60864277880481b70b7c06d81f8817f089405f40db8496036a303c13303d212e206dc0db1b32017a2ebc01505a9149e099815889eb019423140db85be036c0fc43bd83ca154a06dc3bd01b617542e785cb1a120ef42798005089a24342f585cf0b961ef2279c005122113be2e582631029113e2ec85d50b9a33a40c443c1869e15921dec5d50bb2036c2e683bd03ca06240c68135038201e449e810f078201a41a883ef03ca17340c4818f19fe3332205c00512010fbe00288ec878b0cdc6b143bd800a092c47440db81b60b7e00288de81b7036c0fcc00511e9036e2ad80db0b9a07640c4818f089e369c08781f9077a001416f8900877b020c1dcc34d00d10b7e002891106860b7a0fcc0db0b9a07646d3844f0312063c2ad810f0ca20b7c0fc83b381060c6e1a7806883f315e42c084d3000a173c2e588e7122223f422681f912190b7e00288e7120a238c46981d3004a01c40aecdb5008d036e02f855b1bd6001412588f480bf23a4002c05f19ae036c02f80051b3205743058cf319da0b7c0af85d713590b7e002805f0c1624ac0ae81e709b2172c13c827b023201a41ae822d077225b408a8a1e82bb017c00285cb03ce09ec1168d990772341c18d83b2800b017c2e785cd077a001466880e900260ccc0338d4c800b0ef41f783b900ae016c02f80050b9e172c2e6898d132205744c781e304f209ec0c6827d042e005416f833282bb0fbc0028991131a17342e783bd18fe266c18c83b900ba015c02d805f078a05746a28d210c221a5c17b899e878b0ee402b805b00be172c27943bd80be173c2e6840b01d2004468b85cf081603a4005801107de017c00283c50c0e0ef46798ced02be054c4d6440b87de0ee402b805b00be00142e585cd131a26442058cdd03c606340c7827904f604ac51d440b800a0ee402b805b00be172c1d984f3131d0ee602f840b09de0ee43058e2f125513be277805e8773102c2e785cd077203a4009833300ce) (q (ReplayFast.packedGroup 6 0x30ee12e8c3a84a3035c1284df98b3637e2717c09f042538ae12489b09c53272c2b24cbb891216643788cba9c4f02946cb4e2584c619e464c824c8e3b0d5c0f2871c9c4716c4269471d831a0054199466d8cda1c7270ec09301cd386e6db85c094eb29d45444e199a9a1be270bc5ab12b1311e03b8ca8850b0a1462385bc8c2f0de430b4e1594f22afa709c00f02b138361ab85649c1708040e04c9d84a2327410844bd85ba12f230bc0a50b36185a704c675042530ee4e08c3a9c0f0544259466d8cda19e23e1c6e10f8535861318d6090b70f4442d4e0580c6063400880e29c0716ac3004dff80ee33326fec597134537ee2cd89a29bf30f4c4d14df780ea347a688c06f1a21195e19e86568dd301cc374497180fe25c2023c025008d280e2f18a0299cb14446724989886a26226f9c071008937c60ee8e3687770cfc1dd4d8183a236026e6c0371b99371e19b8dc699a3146c66845a381260302132c2650b4537be0368e3093c714644f14dab898636aa6f6c1e3034931260f08c489bd70cbc196837f054e0eba6f4c4bb02c5379e1ae8de583ca01a26f1c3591329318e0518c629bc30fcc2e44ddd84de343a6edc1db02e53766008800b02b13506099817082c735040b14d05826234126ebc03301613756212842d0e89374e21a83aa9ba30aec3c84415813610526e6c19d096204d40ab4dcb86fe106a6e4c495002d18562cb86149b8f0a8418e4dc5898e34624b0c27912c209d26e1c355082e117a6e0c72102961cb26d6c07f024204a410482d7886e0b5a6d5c57b0ae616042c3813d03b605ba324c6490c99369e1e783d507b622aa692cc71024133c62cc848519e216f21cac4bb1a490dee212837b0729366e212837b1b35185630a85ec9b47054c2594d9f8b26163c1fc4d9b8d5a0e526cac57d0b1608f26c6c4ef0bcd0a0e1418c470b81362610b8dd08a53098c2944d878b0e0eba023c197008d361609681609b0703cc02742158cea08526bfca8916720bdc59d4d7d9afa2ae417f8bea9afb0be41788ab68b7f166c2df4a8b95162d0c1798b409af30a542f34d7185ee300a6b7c30117ed35ae52c82fd149534860e68d208a5314a433c4d69832e33326abcd5704250d9e36483669acb388c02f4397884a0e5a6b1c5030319355624385110941354e3d7864c9aa3121424f4d4f8962263a6a6ccaf0429352e1798bee93f716444fd4d478b2e17b26a2c28f025132ce65985c0894f052c28a84a69a8734fc55c4d41800e00042034d3f85ee0bf45f54d378a4231ca69ac5210bcd34ae6e781f296c704a412a8122967f2b045b180c9167d34a62f38439059d184622d86008adb10cc2f343c38b4a15b41e141638c22058a693c12d1a4b07540b14d23815e02ac21c83a89a3f0d8c68ece0f0d4d346e007801518720eb268cc35b05c9345603281289a270a9c1954d0f8b6617fa20ac41501d1342e08a85709a0f0ad42c64d05839a059a07cc0f91411340e0b18cff99fe194a680c17f0cba33fe340852e99fb0b2c01984b299f327042e04cf581f62822679c35709fe0ad419647558142028c3aa4cf18df2197c24f4ceb8a7e33a62d885fc99cb0aec66ac487093d31862b48c6099a716cc137860093130dfc23c847f083626244f64a0389162444501850499a3122c0c085068c17002c3054ccb806201523dec5b10f792c460cb8b109993083c2c6470f8e1e11b2663c4e707f526d62cd89b499771be42de4cb58d620e5264ac45b0c05321e291825b0bfd31fe10986750e0616fa63dc4a118ef1b3c3384c678142084a632ccaf04210e5e1bd839698c70de41e7839698c30e5c62cc2130cea1aca25fc4bf0b191bbe37986cf093d19de36f84fa843719dc10d46af8d5e1bba62ac5390ac9314e0f0813b02dd31460ed8b86989b05040a1858c988307142b84b87826605ba302c12d0c0929ee03f8299041117be0398075170d167e2cf85ee94f32fc417e8c0294eb2cec17e8b3694e30d6c1744a6983b20674532c1350309298e0ee829104e914a629486f694c31b2c2de4a5b95f603345714a5786561432529c2410b912926040807915f1291e00d804494870c0417e8b68948300cc0574a25804a289251fc1dd041113b627683648e1f1b1c3874a3d89ee14c251dc1e300d128de01b84b102b128b601b801694570714097819102fd28960cb8d0f008d288604980c294030d4c5004a1f83c609d250cc1b100f60142342cc950d09285608185e68e3f11b4363871e942310d42f34a0d886a0ea2504c08d01c502b6059800b015928161bf83a8940707940d24a01855a0b924ffc6cd0db927f62e785e693f714742f349f78b1e0b5e12b851f0bcd0b36166800f05ad27d601882a7059d27c6211846c93db10c41bf83aa93d70dfc1d749e7888a0f4c2364617879a185a4f1c48b0a091abe357839693bf165c2df49db83c609e24ebc48f091a005a4e9c37f0831272e0fe8dd6938f151c2a289bc9387151c03449c1988e0a024dec11b00d126d61e689a29367080c2b249ad8a7217fa4d2c135030d268e37d85be8d77367c65686ba933f0d3c4cec37300d1266e1a186c8933301e403449978016054a4cac2a5060a0b8a4c8c031009d263e01981589273020449c440785c2101c01f498d81020c6a4c5c4910a0925fe037897e9313023407880e2930f01c44bfc027008d) (ReplayFast.packedGroup 6 0xd7e417848b091e19bc0258d77105e12ac337882f09160cc4247804904ae135428e88c7037207f42b1855b05ce11741af8068918f012412b81a1031a0794463482f9b4e147442484b3034e32f40a7866f009613546bb82e7105d3c265f48c070bd630226bbc433002e0e1c0708d771b733b3c20f482f828e20ba6bbc4330836038400b466f84ae14742c888ab1b4e147424688490966051c337482f87f220bc6dc8e1b042219ac61f8f090a4623241318d768cdf20bc6dc82630cdd36e66dc883c9e130844335859f987e098c2cf484989aa2122783c5b51e0b27f42c6480784c6201a3c7c2630ff51e063c0825d0f1d1dd613482630ee9229628e818b1df2278a38fc71f11493c0e11c8f01812e163277fc06304f13bf669485649df7098c6554ef98a1614f40c240fd81fa179a4fec20b13f9228e45185e69ddb00c438c4d2980c601942a94849909234a21ebc3d707c13bae1268c990b8134a603c8974909312c44244cbd9dd6141a4fec20d002d27d61a7837491fb07a40b748a3997a0182424c2570a3a164442488a313ea0a9c21c89fd066122ae42f824909dd228e451843904ae14742c882491b19201e13488069147212401882570a3a16441678015020e22ac0dc88a3031a217c0f1806091570b7c2f348a3809204a21f5c44511450f861f083eb1155231e0dc8565127a063245ec3750ac92126018884904ae14742c885cd0916278c283885f13ea060c21c8401195922c602480689093095c28e88411dda14742c881e5077a06341ab801513b60184694484189c613842e6851b0b22095c4b38840908710e461c8017014e0eaa420ceeb02ee095c2c8851b0b9a156c2f38437020e07040a388411b4e210c47e883c908736dc4ef4841905e17ce4588ef91081167e2f9859f117a1104463482f9c362282416c82d1062210c1ee8848905b20b41f183df105d22c643788b107ba232a77cc3e307be21aa451c44b11453bde10782a8815f00d40574ef58b5e3bc2779c08f01221632778c20d04693bbe219841891fb084413188fc8cdf19bc1084eed8ab606e2775c51b04ae16442e6855b0bce041c0de4ee98b6e1632442c44111093b9e1c3841a9a8f0924760489b8b7a19e444d485f886e179a336c66d1a8d080612b8049040206f23f1c38506590f3e1e7885e87af0f341eb87e290bb0f341eb885c90bf0f6442f4ee5829636e2771c14b0ec93b862408457137913e624384f89dbf0d5c0344425884a220a76ec4570c05271e4e385fc9db710e41d54ed9888211b26e4c14b09431444250449389263722755c2b91d55239e01b88e68d770f4c35d47ff8a2a14443ff4ed79b260d8a76ac07706c91b3636684fa916f01dc0e58ccc881b103433548ad8a8e046403448a5916e22b238fc429084622922f8c71f0be113ee24384fa8de7079464d46778de6121c33b46858d0a084a31eccaf0c7939862d58a52912b398444a4ed385620baa1f5c3eb10bd1aee2cd86ba9da3019c0f28c948d6f0d54197440d8d6e103275dcebb083d0e2600880150711399e0518e669d9f0d541964ecd9d8637f275ac1351d6939de21e86009cdf39bc73b4ecb8b3a1dfa764c8130a261f5a763c8790a261fa2762c00d002a0b3a6cdcd9b1d87220c28987ea90c3223428987ec87c30f847614841915a0fa4430482d90820fa441648c990d2232c46488c705ba14946184ec3879621a2760c0c10465368e00a800f091a368a75fc35506ae399275ec40107513aee1aa84609d730d7422d4eb7821601e40944eb583b2061a759c06708b53ac6153832c9d5f227c28987f69d5b227428987f49c5f0f1c1d8437786ee38ba755c37707513aa62258d469d4f11141e986149c5f38bc1d74ea5828e356209cc13902a53a8e2228cb69d4310ac3a64e9f854e0cc270cce190b813a7628a8e629d37052c3fb4e9982961daa74bc8850846223a74ac4e308013a4e03d85649d23052c3b84e8f906e108c41a46cb8d9616ea746c43106fe0ea44f68e8b854e3a2601a82d09cbb147472e4e878b2e226e2cc889a9cd714447354e85911210ac3a44e83906e10ac39e4e81912210ac3a84e7f88620dfc01b8e7d80660eba72dc51d1cb539de73b887093671474197833106960d5c4d98e5a9cf7052c3d64e798a3e26ca655ccab0b7929862888a6119a939de2118872996b0aec6728cb50da139d60a5876098d731ac66a4e7382da134a738ce0d065d39be212842910fd22de2128429116d39b60518c60903b0f7c40e4e6b8a261f721cdcc59073537066e082109cd311142f645a78b4e183225ec4890a4a12f2733cc5918c539962d585fc9cc7121463dcc7b0421128625086710421128624386cf0941397672d8e5c9a0f0acc6834215829608542e94e5d9cba0cb2730c5111cc1396e00a800f1cb5397603380651cb9329e0f78ca6912b225428a87f29cc3144c3f74e5f8afa106a72ec2091c19396e15a82a71b45396625984e3059d395e1ef8e55814a3182729ce510e8610ac4394e51885210b43a34e4f842a1b4a630cc6118fd39362cc85bc9c9717ac13f4e49865a38361a58e0c9c8f0d2c1964e438b661802720c0a5042538fe159832c9c7b0ab41a9832c9c73121c2888c6b094138d60f58564995b30e41d483ab054e029c00b467d8cfa165c65646dd84a6237a366c6dd0d9a3352718c08d0155))) (q (q (ReplayFast.packedGroup 6 0x13ee28884fa99ab172c4fd471d8a061c7250ac51119a9011e0378046914310cc4504a0588622812375c25514290e5625d86eb072936362d585fd03d6380a65ec3ff146515462d885510bfd30262c988ec97b700d416746478c8e084a4e1c11f0d0927064e085bc90bf028463f484d8a8a270a420c1dd1c6920b62a386028fb7115c4ac471383be38da342c27100d117ce342892a83f707040df81fb03190f860248e0a864b141c62484d2813b15f42bf809c82bf1be46cd8ec682130d2c1ba40fd8fb6095c0af851d0b22092407e84ef10bd03f63ed80fd04ae0f84773814f064a054421c810887c31f6c12b832501fa10e4162851d0b2212c40e085e717b6173c19882de864b13540af82490fb6095c28e85911b1a057c12487db04ae063c07e851d01d610cc21b884d029e0c94788819d18a221040f784030ab61c4c41685f307c2165c77d48419a2a0cba192c433086e213428e848b197a3bfc7258841064a29a458ec6ed0ac9213612b851d1dce34546898f148e272f446008bb9163a2afc60481cd026213dc389459f8b3e213278bc32f00c13c567258ec31e27123c5e54f11837a0634031806703ca22f277fc4330a3a32f47258a691b453b9e28e81bf038212cc0fe848f09160632761c1bf038207f40c64e4b9082278a70fc53d10ba15926f9cd7b0f05360623c85649af719e46bbc70310531a1c4954425884a21e23edc7a707b61ea40af87a713be1c0c34387db10521e0a3edc92b0fb5017e1f7805f0c7109fe0c8827e9a7b0b141c083ae984b14dc283482993be1be465782631052084260dc17704992f6e2e689fa979714747254b89833615925c0c8a318212c465e58b1117012e0e5e88bdb03262c72585cb0b179a2c5c0ca8b88962714742b24b0b961606440cb8b1296172c2c0c98b82947f098c127463f87de018460d863e919314747068884918f018c09448a3984a17ac61348a181c23b9a447c1d90311221672d832c8337019c0cd485d83b2077c283470f801a1a860ec81848d2f05e4126464197222c740cb8bda89e73bfc51f445f8ab6278a0cdc0650411057e08e825504fa03f428e8591033610e42f385cd0b9e057c0c782031aca33b40de814f00c2063470f83191c1a070c27983ef03f21a8422f83471af6073e06a8cce82bf164428e82550872179c2e785cd01d6046431c8641039e0fbc02f80611c1a396c199405f99ba057c0c9805e839f07fc5348cd700c207e476f80690d2e073c19a83550ca2035403884b11b5e192c6a48027804e37ca320c5cf0b9a18fc77e80610522306c1f7419b84aa14742c8819b118d185609a818a8337360412a80fd0a3a04640cd8203029e06f432086150319190603381e511911856101818110ba01a20cdcd81086610840cd851d07ae190445086151d5a223c442870e8c2b277c38086c71a7a148c30a8ec287af228c42e8d768337360407b842105320a4478883d707c20f340cd4f1194d2100c5bdcb7b17a2092c5f44f0d957e2cf40648b6090bb147429d8e0d13c5066e0a381ef1e1a2174763817903353c3e031806711793c365348f0b8a3a122c2ad8506993b05e464e49978022265a6c0c25501fa14742c88d651b02179c2e684030cca18e431f83d7032e06541f7805f03fe0622766c2a7002d34f62b2836108e234f275ec2a71b4738341954d818866108428e80fd04aa35946c08ebd0c8214746b28d811d7a228428e8d651b023af46d187a713be1c043638ecd08d93b0e43087c28c2b18542208ec30f853bf6198848d054e12ca75ecebd13c53b362208ecc9d7b14742458ef91c97003400a8e589b4734f44474d818a3a26cc72d848b1b023964195800d00ce06126c0c48b0a3a141c285853b1aef396c1954d6584060702320c5f307ae19041f04d3d90c237f260dc5cd19b6359260cc4f702fd231e2f384031b4e199207ec0fd020e231a464c3751cf1231e12a851d0b22179c2e685cf09de26cc1478060916b0acc1954709818208e207ec5910a3a1c2407e484988723af2084cc391d7903f62c8884901fa1474084840108720ea4455c5830bcd042607e84391092042420083b0905f112c22288b48e13041445540fd81fa212428e85910e1212cc2c0810510bd20a633c87030d0e09fc0c88e248e1303f428e8591009a22aa1afc1e702dd03f61af870901f91c7e2b2840b83d6154a07ec8490e3e102c417851d0b2212cc2c3843301fa03cc20d40fd8866173c76780fc90070d6417240fd81fa107a38fc35f1092147424584b30e1300bc401459f84ba20a2205c40b005e231c1af84d50a3a1c64028852980f63bf2205c78309aa0d7c41788c70e3e102c28e884909aa0d7c46384b30e3e041c2c085910a52159408288ec8a5339bc2cf440b83de01ec2ad820903ba369c03382e508be0fe429488c9110a102a294c6790a521c0c3438e4b04c6306a2cfc5231b4e1e3c756859f0e111c7e463835f0be61c7c450ceaf1bf62282463c82f06be212428e848b096600bc46388a29257098c14048c780a2019419548a3891614744f1850b026a3be2417c35f109214746d1466f8652278a320c85d0a261f0a205c26318310d7e42484d50a3a16440c782570cde0d7c21b885f0b9a16042e784b30662069c0d788a30816018402f856507de13cc13b892b038a256c27b82170c82193c0988d3d1b01) (ReplayFast.packedGroup 6 0x5c4223c22515dd099e17b8e2d14aa2bdc223800715f9082627b81c51456064432e8d390d02198c6d78a3d04ce07d20b3c1d11a01031e063850315fe2bf41a481d9041206745828ae715d204b427581d50a5e1b8c6868167042e090457740c783b22c1457485870afa38fc1ab835306aa2bfc57a84d315fa256425d8279018e2bc25a5c22115dd2c1662984db04922bba580ca7d15b701dc0ea8acf85ee37a2539c1c719be33340958131031e323457542e1822e043c57e841715c9001e19c8acf0dc634b4170829d000e0a7c5398af2959f072c03b83390a5e14cc27585e9159e0b8469686a706d211947678dc300262b94087810d15e22b8c11680c2959f0a747674a7383960ce479e8ecf082e13ac572810f021a2bc45718a7315d212ec6814a73845a031252ac1cb00ee0ce465444c594422b9225fc4c5097d264e1838dc4878301a442683c112b1229e4538acf05ee308a453c2ef05e62b6a403c5150fed0fb61f383ed114d167e403859e925324a40ca8191160924a6580819316951cde05080a30e6d149e03a8d1d1e4504fe00a813f17960b52058c20301623da20d7c33906c906862c885268163163c1018249035e06842c9820301623e5c06080c912dd1a6e1fe8a328c9b3de453640b181fe02c20fec58f0b260ff20d7c64d00ea07f40d7801f040a080c0c789290d36010c70786288c9b163c1018249132507f60d785910b1e164c0c782ed0ac6156c27484b503fa24dc539864d13c2133c3e2ca590cab0bcc7c6464d9a4e19346a48dee83fb163c176859304060c041248cbc835f16442c7851f035e1f1452a836103fa0bb417e855b0caa13a20fec1af040624a452a820503fa063c03a8def0c5e1aac1b2833500d1295610181a10f8a163c2c9824914823e5c51780cf1aba28ca494c58f049224a2526c2a113a902c601680b094471a941b249d59e4613dc352c6a50f5e0c7a32ac2ed0ae6063c0ce8f870a0e293c4fc8a5505ee07445258f85099e38f431289d5149a19540988c1893e700dc16a495f806a02c23e2c2030bad06be10181af0baf163c71541bb8b22164c00685d68343163c101824903421f14005820512be01b40dd892892bf272c0d087c50b2237644d8801f040a080c0c7801300160cd42c88593015a257c09480eb125211941b68043145e18bc355836905da0bf41698a269327158c51741a18f8a080c2c782491f2e3dbc51985dd0ade177c10281fd019225bc0498069132634540908477138e042c0d089f304f2092c5114f978b1e09244a74f6f8f8a080c2c78249019e253a3e2c2031ed10f262c783c91ede0f343e243c98b1e164c1e483d30f613e5651483bf14693e4e1ad82ea9f23163c12188ee9b27364c1b24f8f98a631440df4f8d859a293a7c5c71507fe29427c4c2cd125d1c5601887149f0f16442c982cc9f0b37bc4974a3d83a228f27c1c47d0dd9104620880e4813302640714e759cea1e2259ac40f1e792ab62168876952b10dc7bf4a8381922cd2540c01b1a21086e2d480bd043529fe5408a9514fe06445414a958326065454a4a93885e107a540ca811526065c5564f81802a004c1074e098a3e237a369ca151c121b4a7bfc5cb0bcd381e29082cb1c0d01ee0df807b009d3df66298dab0a0d3dee2c7859307fd3de617b8a5c9eef105c22d4f7580ea01cc50b4f73825a08427b8c59d1ab13a6674c87be9cf739ec2c987669cf716442c98e7a9edf164c3d54f6d806e3dae2eb81589ed3163c12488ee9ecf1bec7264b9d8a2a2e727b2c2ff0602293a635c51118d5233e2ed85730a0e163c4fc89d5149a292c52a84f70976233a4e0c59d13811c562c885930e2922a61f688a88eb3028c3ac4f63814a1c9215ec2cd11ed00a601482bc809301240e04f618b26259e12b89669ebf0acc20983329ebb08e478180c0973b052c63d42298b1a134c09e8228953b2a7417c8b9c91c70034471422983ce08a40b6471386ba1c4a7adc35d06aa262a7acc2d507e20b427abc01b1c2133962c985cf0862179a365cce507c61b2a7aac035075109a6134824c9ea700d40554c25892230927a8c19700de31e27a7c08d0122106a7a6c439075d3d2e29b898a9bd30d1c6f44f4980da00fa7a3c1e503193d161a682e89e8702042404f419de602aa79fcc4d03093cf61aa8d129e7704ec25c40e7880a039a6e7cc4d191907c66e781f09b1f0b4400980aa86070c0c6c74f3986963ac279ac00b1e693cde28789a29e6b004c1684ef7802a004c77b4f33867a065c45b4e4f838a064466744a79c9e129a346c68d0c5d3cc609d81e102d93cbe1a982ad05d53cb66d58c5109653cae1538ece9dff146477f4f29869214d231ac51f0c693c9e2178455083505ce0f4817298f735642b38c7a9e4b02942168c609a5701cc695803e93e310fc4f84f23866e0d92790c03702b517b62cc85250bd93c7e2c3841b083e0ad47674f1d86aa0caa78dce0d0a76141278cc13d02e13c5626788d68cd301dc0f983650d5619a20a1c189030a050c2824f118516179a15ec29f05e20e4415e4eff8916141a77dc5390a0d372e2188dca9dcf147c6394e7784b639da725c073007d0e561a3812d072938d6281832c92ef10e46474377995e1834370842106ed181600f860512ed382e29c89e29b371be43568c849b0f361c2594c258a2e309227cc51109f1)) (q (ReplayFast.packedGroup 6 0x2bb42238af1013a2bfc02c8ae301262bd41df83b715fa2bec25cc35d0bf6187a223c4b91f3e027457f805915c604340498af503a6004434f8daf04961ebc1df83b715d62bf457d8447031a13ac2818af705460c8c202847708b51a7e0498af5066a0ce434f44b9813a251c57f409d813a2ba402c8ae3021a024c57a81d309760d1c25c86db15da3e7c35f82191be22bc236dc91d097312e402c8ae3017a1afe0498af5068e0164571810d03a60274574853589761a4225cc09315ea0164571806b1f5201a457c834f08a30efc57e409d813a07840f38aeb04962bc204ec6db002202740f38b4b02d90ece2fd84f4813b114457884c301262bd402c80d3013a2b8c009800b0022245448983bf076e2bf457d84b90a6a2bb41d9878d15f2083478382371872171c1ff83131f5d14d602c8ae3096a2bc42648aff01262bd41a3810d03a615c425c86bf0022092c5758185122e063c275853501262bd41a3805915c604340e98263199d12e60f084b89c570d3457c4df183ba078c5768aeb1f3e377a6e3c33d098e2bfa498caf114762baa041c05915c624c40418af11b760864574409380b22b8c05e805915c6074c0098093066a0d641a9834d15fa2bdc57c81151f5218ec3558dc705ce0bb47914dc781260d6457e805915c60cd408a834d15f23ea40e9857102f612d4267816515d1024e009809305c51b96372803e9b87392c372c00102c1024e02c8a7d061a296a02cc0590dca2bfc0498ae5128f07ac57881e509711b960498ae500b21b94576891d83ba2bc40ec84b88dcb1b945748fad15dd1b9600986e5067a0d1c57c88f915e91b967cf8a7d0dca074c02c80670026247457a84bb128e1a4248ec2eb05c612d41768e328dcb0164033806301262b9404b809503a6004c02b8111021e2bf4578891d1be2079c57f8a7d15da2ba43728af51bd22b6c1768d4913ea2be2372c915122631b417546bd86aa2bda228cfa915f23e9453e405980b22bc46ba8aee888f0cd4008835b06ba0d5c57a8afd15ee10241518dc280b3024c57281d30022043c02c84470d7a0cd41ad835d06ae18ec57a8afd15ee0f1420482a30496114419146bd80b2025c04a8915122612fc02c809315ca004435e8af71b8e3e7235ec01300b21b947c98af5088e024c57281d3021e025404b80690d7a18ec1e2801105463e7448a891309d60c8c2028e2b0b1a140425c4e2b8bea118a372c059088e024c57281d3021e004c03486bd0c760f140088afd1c562bdc204824b15d60634275832305461b92715cae5065a371e28184b88d7b1af457e83450dcb3e4c57a46bd9f262bd419c8af90d7a0cfc57b46bd86e63b3c29c84608d3f2924034444780d63ea4034835115f101660498ae5021e111c57481d3010a004457f8dc700d63ea40348af9069a0d3c1a58af515fa2bdc25d85eb08120164372869f1e520eec228c4eb031a2baa02ccfa915f20d3c57e834b15ee102402c86430d7a037c22880eb08ca31ba6e3caff1f72024c57281d3021e111c5748e2b0c760f142b886bf02f6004c7dd8afd1f7a12ec57a8f2f05ce23e457b830715f210246e38af29f7b17ac2238ae903a6004479484eb031a2bac4a38d049f7738ac009891f15ea03142238ae90976024c57281d3021e085c3484e2b868e0d0c7154fb99f7216d40624fb981262b9404b809500222454489858d09223e760c684b984962baa223c4470971370e6e183228db700440b744b9802205b20e9c1d3038600440b681d309722bfc0eb8f9c8973074c0e180110971074e57481c715da1b6c0e98df115e11b6e57481c715da074c57881c30db6075457f81cd15d6070c008854b0319340608b80c504462bc21dac115022234021b1c469078e0cec7d4891512261b24351836314b60ab41a98c5d05d60ed406284c100160e1c78343b5876a1a960608ae285430cf457b836309ee0a843524fb7802a0bac173835915fa0cd4176830d060e2bec53e8af308d200846fb48f9861623e27dac5e90a653ece19e81d71a653ec65788cbd82262b8c0878cbc9f5f0d8403f831708ee28f409443639f522bdc19b83629f5b08940624b059f5a045c5788b0503ba24544898dac9f5b0bdc7d4834703a21b2430d8fad1f5e12ec5748c5115ce007c01f4faf83a20d1c7d482f71a613eb67d482f7096a34c2697c2ef1a5d3066629816f15d604ac0e88c189f5706446664fa980ea29f27d3c55915fd3e960398f989f4731340c64fa186123d127cfc07314f93e765a58af09f37133c0b74f998ac62bb27cbc435075d3e361a3833d06862bd457c8af706121a4a7c2c56315f13d7e03a8e1094af104c52b8f5e9ef301fc576431f866e0a8418f4f6f8ab22be279dc1b703221d8a780cae3045a2bc20f9c1c5032207ca71fc0951e0138ae57b8f2f15e9383e1df8a549b8713ac0c64d4985ee0be457c847515f534765248339066e0cf457a8af715fe131c7974a2d855228b2681c11315de08945714d0195c632f62d18ae49883070c0e281c703962bac5748f3b15fd131608a8111098a2b8a611caed00ee072c62981f303222baa133c26706d12f2e5248a7d0cc6007c3714b05851a2bba52ac0c315c528f614c8aee8dc701d401f466385ee29f20b8cb0115d204cc03b86990d461b8c69686bf068e0bdc1b48267096a314c5c38aeb03ce3104578811315c6) (ReplayFast.packedGroup 6 0x70c0f481e103ce2bfc5758af1017e2be419e815715ea0bdc0b48ae7026605c407084b50a6614bc2f584f715fa2bdc51b80071a5e2bca070ca7d01063e7c06c81e903c22bac05f8af902ae2bd417b816915ce07bc09d8aef01c2171c58984e882af04ec05f8af901b2078457581e915fe019c0418f9f14fa3c542678af314020d0c57b413b81b207a457f8083017e2be40f08aeb03ce2bc40e18f9f14fa0bb40b48ae70276055c57a413b85da0cf47cf8a7d027612d46a08167026629f402c80190042005c57982c302b1055e53e84cf03a2074c57e40bf81b2020c0ab81c303d22bfc0f08aeb03ce2bc40bd8f9f14fa01640f982090cc207dc577827d1aba02fc52d42099f3e1a64364826b0a6107ce0f48aff068e06fe1858af482f729f47cf82ed00b213ac27b8af71e722bcc010803f0c362bbc05f8ae302261b241a38e3d15e905a600f803f0c42199c0f9415782ae1f6457a415781b2078457581e715e207a457f81c301063e7c1a3815702d22bdc79c82a718ae13ac77f82d105c200dc2b88ae70cb628aa0b4c0d903c22bac0f48aff02ae0d1c0f38af101063e7c0b4820915cd05a60998a3682af29f457982f302ae03640f08aeb010607bc0b48d411e762b9a0b4ca7d15e60bcc01080d903d22bfc1a381e715e2070c0418f9f14fa059e6818e1082af03640f48aff068e07840418f9f14fa12d4261816902ae2bdc0b38af300420a7c179840682cf309479c415795fe2bac0f78a7d063213dc286879705e62bcc51b8ae7036e06443b740d981b22be467d8af702ce055c57a416781b20ee457c415781b22be40ab831b15f9055e06c8af9010629f402c816705f2156457d8aff02ae072c7cf899b0cc2072c6b38d5c82cf0cfc06c8af901063e7c53e855915fe072c1db8d311c2212d400f8b8715cd055e175811514a90366041816715ea036425a84c915fe072c09dc13b1f3e29f41b180190006008400f844d15e62b9c34a84b10266199c268815682770ce453e82f71f3e186c3118ce30d56099a06cc16715ea020c0f78a7d170e2b9c00f83630c42199c611816f027601a2041caed01063e6457c80d915d2076c0b3c4cf055903667cc8af91f522bb404180d915de06fc25b8167066a0d641ad8ae715fa2bfc0968d2703aa05ec1508cde837f2bbc7cc8af91f522bb404180d915d607346908d0d02f606fc034833506b215c457e82a19a02342c57141bf9f52077c0ee8aff15e23ec47d941679f322be4576808314fa12dc6e6835315e62bdc01082a08107158c04140c7842e03145714083810636ec5748af915ea156c2628afe81072bd406c8a7d122a244c0b385e10bca0eec25c855b0ac62bfc57c84c515d236ac7c781bf099a149c57b835515fa2c1457580c701061632293ca7d05ee3ea47168d2d0d4e3c8a262c1d514fa3ea456744b984060eea0dfcf310d8a06fa1ddca3d0335059e57a89151226059c0cd85610775059e2b0818f01b20cd453e89151226156c2b18aff15f2179c0cf81ad15d62b9c0978b0502ce2bf427b86bc87772524577436385ee1b8a150c2fd0a4d03667c28a3d122a244c06c81d91b5903667d4855b15fe036457484bb15ea12d41508a0115ee29f457583430fca2bca1a1c34305fa2932150c2ed01b22ba451e855b15fe0754185830715f22bcc1b184b715d612d47978af905421194094436386b22bf40e8c30d15f60bb453e83b506c503667c284b518a62bac2ad8aff03a2076c03484b915ea29f46288ae7003e05bc09583351b5601647d482f7160a2bf41aa8561121a2bdc15184f7098a066c0c78f8f1832095c32c865d1a72038c00483c51b5e2b9406c83ba898b314457382030f2e1dbc2718cf68973076c1568e2a827b04f40b7445195ea2ba40e38fa9066a01645808aff06ba2bf433183b50ae21b240bd861b1c1e085c372413b95fe0d7457e8fa9066a04cc09d8ae715d607147d583b7898a0bae08a81171e010ab67db8f9a83a70d6417581d315f60c047d48015053a0ab457b833718a623f457589d515fd074e186891882db071c02c8d731a1a370c52d82170185049e0e38f9f1b8e1b22070cd41044a296a04ec48b0965026e1528992812701640604083843e2bba02cc01301262bd404e8ae500b20cd41a2833f15fa1afc57b405981362ba434f8afd01262bd402c8ae3076e2bec0708fa91f3e114457c8aed00ce11d404181df03b2116c57f8aeb097634146a9816c81c3024c57a805915c60edc57d809b15d21a7c57e809d15ca074c0898af108ee12e453e8aff01c2263457c8adb15da38dc1488d1481c311dc03180670c3e116c13880e1024d074e02c8ae3017a074c578809315ea016457183b715f61a7c57e853509722bfa0e9c09315ea0164571809b15d2074c10c8d331ae6343431d82dd0dcb1b9453e463b83a6026c3488ae88a6b026c574809315ea074c29a416d813a2b940498af5080a105c1dd8af68137026c0f08aeb03a6076c5768f9f00b22b8c0f38af1022618ec1e281e915fe019c34f8afd013a2b940498af5076e2bec23b86db08b62bdc20283ba81370274572809b0026002c0088915122605b40b784c31e0d1b6e1aa8f768d7f105c195445180d63ea4034834f15f1111e0f28d62813b111c04e8aff03be38dc04e8aff00b22b8c0498af506ba114234fc09315ea01641df8ae2888f))))) (q (q (q (ReplayFast.packedGroup 6 0x6c7a4476f8a2e3bea34ac51f0d291ba621889d28dcb145c7a546dd80fa2642366c20d1e0507ee12981fa8d8b145c77c46bf8a3e3b0a35ec33d116d1ae628e8e588d5f01bc51246a584e23b4234fc43919591a6628b8e1e8d2b094c6b243cf87b60f3a348c5110d991a062168e568cef0a9415783ae8cc7219c22288628cc31414285835b1bc9197603c89908cb701e46c142b18066328a118c0ab015a00d4502422b8026030c11582310561196612b86a08ca700c415382d08c8b01bc6b442898512179a321c1e50a06269207bc0f7114e0be417a82f1159903de07b864305fe0bec5694643983a0c0456540f781ee307a31ecd4317ed18ee21a83f3090108262bd85890b020822249c0a9014e124a315c341038116fe28f8f608ae314fc6ee45698d7216fa2aec45912b1153e28f82030682359229ec0fd09d114d61f983aa81770fcc060808b012e374a05bc0bb016e3382299c5911a6914c628f8c708a5f10b430b45278b262842286c2731a1d03de07b8c2889ef39fc460413b84a604ea268c4d119e10e4e1c98cf089a30ae472686f906ee1bda266c5110a2a1f7a262c97b0839130e22c8940892b124424a818c89730ff41b783fe896f0e9c640445188fe1bb2020c04112522c0a226c9971bad101e03f8128878b02f406843bb867a311a11cc2370472079c09e43b983ce05d2170c2e10c01027628c809c876f052c63243b59aee277a1a1c3d30b7d0d060aa81590a3e36fa184c5b108ae153c2fe42eb8b323562170c29b0e2617fa150c2a10f41010602089291692065c5a942d98082064c58842c385620b8a156c06302410a866e8879a84d314e46ee42678b62180211ac8270c01089e0f38274843f0c2c47842198a361b72049c2530125034605080d10c7a084a104c2b105cd07ce28583571a25078641788ca83a7144444141d18a2219da0dfc25d138106a62e68c9e82f714f449341718ad210b4357416d8026003c055416987ce22a20b3c35500d105962f1829a82c72d7c59d80c91579032e78680cb164a033c54640cb819a032c54441578afa162c11b413b84060a6a093cadf15c217ac56440f7914e0bf456a40c78a4212ca05cc17904d1024e28f8ce4810716242bd823480bb0cec08b86c880070cec038840901be191432183c50c560c74001804480b300c476640079b4e2cf2000c001000e01fc6208aec8003001c68e800115d201745778221103500060008ae7025a016430d8cef02c2001c03580b90d9101660008ae714fa007c049800700ca296c524815706c6020c579400180023434003806b02e234ca000c007012629f452480c70c36055c579803700020174577828f14b636240b0400194fa055c57980590256000400b8363054a2bd2063c05d01262b8c003806b00b224544898cef0d9202e4086816106422b940958aeb01c632346f680f70352179a041c99515e901760038f79000e01ac53e809315c62bc40898d331a1a1b2430d8065024e2bcc02e8ae904321a446e1813b096a00ec1b1808280bb01740498ae315e2044c003806b0d92186c0938af300c632fc0638ae6824f001c53e815714910176578805d024e2ba2063c00700ca031a093c09315c6044c003806b14fa1b2430d813b024e055c579413b9492001a093c09315c6044c003806b0d92186c0328059122a244c577821f044e02fc57380c797963c5457a40bf826628b2041c8d715e901760498ae315e2044c003806b00ca29f452d8a4902c62bcc4ca8af505ee04ea003c0bf15ea01740038359076a2bf2003c05d000e2ba40418a7d01262b8c089811515e22bf451d8aeb0172296c37484770ab901760938af900ba020c0038ae9038e29f47cf80c715e6058e01082fd1c21031e02e80bf15ea020c0038ae9038e3e7c1528d3302c6017405f8af50106001c5748f9f05ce12d40638a7315e1058e53e8083000e2ba40938af91ae6055c57980bf15ea0bb4182816c82af008417e86e2824f15640ab80bf15ea05940938af715fe02fc57a834d02ae059c0b18a3b15d613dc0038ae900ba020c0e38cff1a41059e05f8af5069a0174041800715d2071c7cf81671bbe031c4984167817e2bd40ab8165896a3d12063c05d0106001c57481c71f3e0164063869082c72bc41a6811715fa246423c87bd08c1055e05f81be824f02fc57a830b0d25017653e809314b602fc57a8f8d15fe017457e833b06822be457b830919f6150c500405d9f1a2bfc05f8af51bc62bcc02e8af9061203662638a7080bb29f4010805d017e2bd4041800715d20cdc17e86e315ee186c0938f2e817f016405f805d02ad02fe02c8165042e29540b48165017e2bc453e8083000e2ba40e380d915f2059c7cf8163022a2bf45778d491a8902e610b8059017229520b8c05901761a920b2c00715d2036457c816714fa020c0e381650ca61a040b48f9f0ab22bfc0b182f915f601640608ae3022a2bf41a78fb50c3d05a602c81578182055a0b3c4bb1f4d055e5718083000e2ba40e38f9f02ae2bfc25d8347017a1a420abcf6f01b30b64041800715d229f456d845115fe03646f28aea827734cc7088d0d000202f40b040d9800e2ba453e808315b62bfc16c845101b22bc4070c1eb00d103660038ae902620ce404181c71f3e016465e8d331a1a0584063c2190d4902fe08980c6800f020c7cf8a7d01b2) (q (ReplayFast.packedGroup 6 0x30ee1ed8c3b0eed05ce6ed81730ac936be27782d693af02a405389d69b5710e46d54dad84ae36ae2718cd4987730ec3c14da3855a26626a0c5cb0b7d1d166a087449b130abc1d4413f826604fa52bc35514ad0e9608183a50159360e0e38f5083e707cc28343bb83960eea6bbc59d10bd0b660f782d8827f003409f4a578566295a001c1110005337666e8dce83ab07546f44cad8c920532489c57d1225328e651832d141232b26b4ce6f1bf5359e2c580991e4d2f6e2c682a907422f6a6b2c2b91429358e3a684271105354e750888c993f327c3cd4d49818605f41c18dd29a8b004c1964d439baa26d421388709a83108c3a34d39884e1e72556caad0e9534d63a6842d10f134ce1a78351144934c65ad80cd156932f60e38d2a9167111445948218b3a1664410481f84a6147c65e86349033207c1ef8818991f14742c88c8e88532034214880a9a5f091c14d4d2d8e7210ac4064d278ea210b443e4d21906610b439e4d1d8f3e10ac39344cd899a39ac4254d0d901610b439c4d0b8f3610b4393481b885e206a682ccbd0371206e2bd881a99ab335407e4d0380f206f242acca313d91f863f0851310a9340603e81bc99ff10bc3ef481b8b0e115440d8ae699ef095c2994cf39dfe24442a5832a99c3314c67048cd8b662332678c2730a8e343a674c437191d08e62bd85890b02161c2c88dbd0471338e031899099c305bc0ed81b88ffb16643fe47ab879a1eaa143c2870bcd337e213888080bf017c0304cc190c20f7c7634cbd91a606f265bccb71cee0a02462c42f0bcd055e0ab813c916723144594cad9b960d54651450987560c3c1d7414382861422651c37f086232863ef808d083d327e214879e8a9f094c2a74c8184e63162632c5930b9e0dfc2c6405f85be017a62cc36b06e201a23d5c3d30f5512560f1849498a30e141c3832d01c610724e0c1b9138206f2623cf550755310644a86e089ef0dfc27b434d869a0b0a61bccd306ba37722b4c4230ad110361be842708192ba62178ae889ef164c2e784f6985311145244b4b96961cfa57acaf5109d308e6618122983f004c0714c1d84a606a257dc0c516c129f6225866287cf0f9c53e498b95f6262a498c9311d9d3066626818a95cb14e428b8ae513592f2e2d585391cca147c29c89ad0452078c57749778b2625da2b4c3d30ad11346242859909a11aee06b86ba933702844cd44fb82f213ea572cae504512e5615c809f1c5d037606e85fc96a710d44f684551e9e08c25a5c42710a12026759827484bb20c412e88088fff0a443ff449b9dee083c24d410b81d2042a5a4c6011d7217fa489c5870b16244a3b1c1970ec52c9608f884c962711643014b05840e2c12584c7bd09d12c16649884d1db92c0e08f80689603166c3bf4569887e15a23f1c4551e4e1f8c20e4aff86e60db434285590c052bf64d48e9300a52bee34984d295f3095421981a90ade15744d68af782321a1257ac42d0e7d2bce2d989c689ff14e422a8ae709fe184c2d98a1f0edd2bc60c68f4703c617fa192c49106492bbe3ed899f1c512b960f185cb028622d46e74229927e2b943b741a199d61ef429f85b10b96145c24886e5184a3d6c62e88b5065628ec71183250452003c10281a10bbe38842b249418a2e12443728f5b18ba0cac00a8e72916b15f445a8a1112812bb61658cfd075d00be02a8ccb005e027227fc42f08aa161c2bd841909fe2b9a575c48b0edd2ba622a80dd15cf11542fe4ae5892e3c72571cf63109d2b3e28d85e6959b15246744acb81e20482546c2911b592a0e71f80c0872b0a7c1ca4a7f84a614ca53ec0a318fd29ce21a8f7e94b710bc0d449eb886227aa020ca7f161603340204a5599de186c72540df880a037a526c5910a42316a13fc25d04fe30da524c3d30ad102be1d380ae8b5b16b42e44a3f971a2df425d8b94947b10d424049ff83c6161227cc9ff09f128b65168b1b00ee2c52516c06f00e22f62515c191161128962fe827a9423104c1aa88b493bf10d41d849d5870e0e1400b49d38bfe118a4dac7430e9e37544da40dd8c020374240495f9bae257c25949c1805e05624cdc3db1965264e1b9856492f72584301417f88023a32098c131039a05fa24cc51b0932060c283495995062ad24a4c3571c69231622588c4928f36dc2dd48cd818208f2434c42f08a610723ffc5ff0e26180220ac3db07aa21a2208c415141210441d547f98ffe1fe428988cc926305b46f5492984ae1d3a493c45519d524762f18c250dca067c6d1491780ca048248ac5b308aa1802489c2c309a50f0e1e8837d087e0f0a486c5390bf91abe0e486ae91e315244c54841908209e246bc5e5069a33023adc0a301421d6a206c0d7081a084a40ac03709622052096c12f025a2ea2323c10f021a2d9a077c42701ae028432380ee91973d0c090439798b20e5a3acc0a10eb1230e2c482389183026464880e2916f22443a8868110f922a62f285e30966027478f48a790663c9439e467d8cfa28fa433c2530491218e0c681b6905f38140db482784ae177c2ec8e071e81206e67984188b0b15fc2bb85850b163e8a3efc0e3083d1f6641788c281bb020406e45a18b4239a23d7c33d1da914d628b8f1a87c309541f0422d886a14d2104c573041108662e68218844f08b411341a7834e328202fcced00bd18d610186348f1b) (ReplayFast.packedGroup 6 0x1a520f9c1f3030202741f48e2b110509fe03d8c3b04fe09542dc8daa86f738d43bf427f89aa14742278a951cde09fc2ce85bd1032355c37c8ec719821ab41bd82b9071e1bc2227c07b086630ec2e78c8e84ff113c2ce85bd0df21c0c657867b0d0e08443b2827f0f052bb62dc8882952b01ec2dc854d04aa30ea397c8830d4a0632391c09d07d2220c7198eba8a9b14742c88a951105113e03d85b907d314642e6897704aa027428c85911106138c2b685391d7239e42a641e38df232bc633407b80f61e6c1e6807b03c6343463080a50e71078e2ce8d57014a1c9a03dc4e300f502e62c8809d074606a203dc07b01721e7c1f4879081731ddc6bb872680f710d461d85910172094c2908533118a160c2e685811dfa2bb4063806100f633140f1899105be113a05cc0b9187614742c884350b72091c2dbc4ef12b902e626a80b9086a16e412384ef13f6361c5ad859b013e161c1d483c718fd02e62dc8247187613bc28e8591059612a405c87231a9216dc7a080ca8e472d4c77c836d0ab20dcc3428dd6817330ec28e8ef7078e166c2dd86f9195e19ec57f821301421c84399872301721cba57fcef908ea2bfa77ccb250ac93bde61d809d0a323b744c48eb89dbb15946f4c11f02f533fe6f486e086a30d441ae848093ab320c76282cf13aa33fa76acbe517ce0bdc55a4ed18bca0702715c5391c560a9c4f14e2b8a7238ac4f14ebb8a723aea755c5d1190a1e6a69fc55b1d75338e27f8124961f0964672454d8a3202742458ec519063aac2a68b0f030a34fa0fdc1fb19c60632441c4e301f9014e0298d2915f90dee4418ec706f61faa757ceaf1bf53aee4f185191d7215940cd8d129d73156462b89e28faf14543eb4eb58a2a1d92192c51706493ace217841a8d431a847854eab9dfe278c0c280671a2512fe2e584be82d305a46fd4ea18ab203da0b4cf6702d13a4e2c68145187138b629c8e2d127d39de2f1856506de13a269dc4970a7238ac49f4131864234ec0984e738f261c9429787989cd72c2c3b24e6986a20d3c3014b138b96324c2ab8b129cb314e42d884dd131712444c549f18a72159462c84e88ed31dac4f887689caf147c2fc85fb15dd152e2a6854b00d1012628f80489c6b38d43cf4819903237ea45ec53f09ba22f262ac51718a931362e58c4d15e115461388550903320643bf475386f20df43a94489890e12243e34e3f84e2316473c46bb8f6e1cb435d87be904b16a42d288249c7b00dc7ac4d3d886a34f271ac4230f3938ce29c848b1dfe278c719832700c61a6427183749c672994789818491073b1c289837b1105388614786109c3f121c3064d45824201fc32e81b699e715ec710827899b7387c51e4b2386ae17f215bc2b7002d24462d980c1046d0ee667982a7122107a61f98c5e82eb05d41dc81e8964335140714b1f9896336c2ff4b1793d627b41898400961f003c006854d0a960614195850a95b72c8c58b8a8716422c7c56d8b0e86c7007c1b14e2f8bea3c74282450782f6141a15bc9d5056d38b620785fc9c573c744bd4e2183d6078c2834e1f89ea048240cc5990b3a2062572c53915ca17f2702c5150fd9367674688549a3334a44c94c118c6e319245fca01117e14125e4cbc9150d154e2a98564915f280468c8015115d235e46b82e895872b0c7028d9c981b0f645fc4ac3981a2b0c17c8c109c1f030c0654d3188fe34c2702c2ff05e22b122b6c5cf0ad922be24b86c490f7140c0c5432990ea14543f442b786520ada03dc07b03710aee43d88af0576225a43dc2bb10f534c66988be8918b173c4624df1982e2b2417b8c149bd3109c43fc42b10fd34661728d191402019c0a146c58a2e1b142824d9d95920bcc60a48b99b3a22e267fc32919fd1f6675d841a83c3078421f87d896b71474259495992b22d6a6f2c2bb10e5377e25884e89b9f00543504bc997922c82607cc0f1b9e0bcc17e8c12981f303c56182f718192b4e1a2833b15a52db600982d294872db45218a8e97c32acc5f082f717bd2d160648b449bb710e41664dd78c66180a47cc8f909a50c9629b83249b9f2b141778ac697930c0417b8b1e95732ae45e44d7d8d2629c44f14bc5978a2a8a5aec0c916b935c663786ec882b0f6420a4d6f886a31c26a5cbb9019a2d42553cd7d15d12a9655382f1154934fe04e8ecd12212f265fc8d71157d2f165d982f7176d2e8e54f8ba305ee2e7a5e1c2cd01ed1c3662d870c96c309c41e04aa996c22aa417a8aa696c30be41808bc4956f2adc55544cb95562f1c17b8bc88587132c1614ab797860bcc5e34a7d80c6048a435cb61180e0efc5fc4663833a3ad2327ca7d0cc610fc43544f989f23552325c6510c960bbc327463d8c7a2adc6a58abc957334fc55e82f5157134fe17c8d6e97fb0efc5fe4bf1923229c47324ae995d22fc266fc0bd0ef12ade69f82ef156d2ba655f82f317f122062e784330a6521462d98ae8897b2d2c2cd888110a212f421387509103337c3a54851910e214425e8880905720ac25e88388fc716cc217845515ce13141ab832d183e1f8a6e6c5b315cd371e213874682e305c44d141e983d217fa40ec81d102d203e288880e8de31bc424184b29b87144c6fd4049939601240344d438ba2350a6c3c5e50bc6361a2d3c37d0b4d359e6b3858c9b77121c24f8eab0c1936e61bf8db91b95))) (q (q (ReplayFast.packedGroup 6 0x27f41c7c4a90b19060e03d802f0b66172c0b48591013a122c16582c513fa16346328c390772060c572427f8b8237ec13f86f881731c0c34387010d8e223441d8cb70e9900be1ed802f1d0e02e211cc249047100be01c802f1d0e16ec38186870dfe1b64271838f125620aa1c7c92b107507ce2d181f284ff33fc3a241f3849209fa017c3db0072049474385bb0dee30fc01780b990be1cca017c169005e027405c809d059616e401c82490a321734293843500f6122c16281770302060c629819f187214d40f98eb90aca148c7548e250f0d07ce13c82330b4601a420f8949132502e632e81f2805f0f6c0178169013a00e412c8da5079a0e3c69f80b90c810f3601c81690b9a146412c85271d0e16ec38086c70ed21464587438f8a3233920b4c169089e01ec1c784bd079a0f4c1be88710fc621ca25ec44f071e05a403d85b30072229c2e087010e061b1c34384bd0fc61d0c65b8872897b113c0b4887106fa0f3643c8cbb10ed05a61c7807b0b72113c0b48e51076b1f8c6a14169879a05a429085c10df21bdc356859b0769113e03d838f007202746788ce31c550e3e2dc838f1b4e3a1c1c785bd0e021b1c227887d10e63a8c3a1444f9d0e0e3c2de86f70df21ab472981690a420ed61bc8c85057212cc241860c871f0f6c0b48e870a4200e41c783b510e212f406b8742876b16e46a185bb0df21ab464282b90966120c2dd86f71caa1d4c306438f82d2113c743852100720e3c25988a90906034c1da84bd914e19f443e43b58b761bdc1bc860c871f00e41c784bd0072229c1da887c897b3a1c25e8d211a6a2ab469385250f1d12f615c8d9b0b75113e0b48521089e138c25982090b7200e4271824907fe2ba4739444f871e05a42908f13089e08144c886be889f070468c8990871f00e42dc809d09c635f412483ff079e2fe455f8e73071e0bdc75c8c02871f3a1c2dd86f90d5a138c04e82b902d200e44ea803103e605dc1c78c851a423894693438f8f0a38943d941f39dfe156c0db416983e616e42278e531b4e0e3c0b4444f8b721b1428e80390b2216e42278d4304b22312227c1f31bf60e3e2e88e6d1d8d07ce01c812509c607ca149c06704f107ce01c809d1d8a09640f9428d8b0e275c7a6427f8b0e1604461403989c600e2041c85513da28141538ca280a726cc16f403987b601ec04180530071020e04181fb8b7203f2085c439001602a4085408389aa00e4101803900f6014c01c851d01060e3c2c8827f03f610842db427f8a3a1644146829319ca26cc03085e7084207ee0fd85971d5d07ee13f89a2810700e4101807b007207ec227851d1e2607fc259816f0522020a0fdc1fb0072081c091444f853200e213fc3e90b4107ee64180e300720a641488297071e223c2c8851d118a3a7c16f89fb08f62dea063ca931e56106a029c55b1bb900e626a85b9007209fc01c838f00f6014c2908253037207040638ddd186e07944cc40c7818e14842a940c78a42094c0e085911ade160432e80c680a700e41c7807b0b72014c0fd826f19a630dc3078931089e193c22d41fb83f60e3c28e855283f700e428e838f119234640fd8e870b761bc437f86d9097908e65ad82391b0d07ee42a86270dd1014e03d803903f6014c14a8c370b6614746728e2080a70e3c28e81fb0e4616e4029863e8e4706246258f0e8de316842cb87fc8c9f100442a455394fa31bc37685528c7f10047438b0b0b4107ee28e8039086a16441c788c90c7e0a1c0fd45a190be1cd225ec3e91d0e1dfc25e87a487d3144c3d241fb871e00e414a851d0a4e339477e8060807300e403d85b90a3a03f467885b302320f0201cc039071e07ec290825307d206e2246cef11d810fa67898a7d031907ee28e85b9007201ec201838f1e26062c1f481fb1bba332c4d48055001e371407b87250f261a043ca43e9871e014c0fdcb0b0e6e32ca01cc5b907d214740fd838f0b2212cc2c0848f0072094c0dc8c711e8e11f42b24039871e07ec2dc84b3091e062c01c800b00aa0ffc735403983f601ec1c784b30b12123c01c8cf104de05bc4664039815a12cc246848f00a600e400b41fb8b7207ec1f4c2550a9907ee28e8ec5071e0fa412981fb03710fa603d83e9089f2c946ee43e999963b141c7818b0b720ffc1f44429852a27ea1f4cb0b0e6e365c3b9438f87b613541c7809d058e10a42dc8401085201ec04e838f058e09a424583e90a3222fc22782991d7211746038bf918062afc17b864e889f01ec04e82691d0e14641f48eb90aca148c21485bb0dee30fc3cf85a10f510fa62dc809d071e0b1403d82cb13fa0dfc21883e9091631942d98429162e02ac04687d8871f0e3c21487aa871f16e41c783e9089d0e3e21485b90e460e3a214c3db08511b1627183ce885310a404e85190b9a164421a848b0d8a3ae434c895d0a6a2c0a362c4350b9a179c14b89891db9113e04e865d0d290b8613785b305c110a628c85cd0b2233a41c7c09d0572342c2e08dfb0df21ab475541f38a32164424588c50d423af4362407b8b7201ec0f98c3b04ff09546d541f3952a01ec0f98c3b04aa16442dc851d1e2615b413f872f0c6909fe0f9827f09aa2a542148ec9103107ce04e844f0b7201ec1c78519091607ca227c07b0b7210cc6d6838f8b7201ec54a872284ff01ec61d827f0a4216445768c73020e) (ReplayFast.packedGroup 6 0x78c0a48435037e0e441da827f07250ed64cd8750872314443a6889f0b9616cc2b380ef03a509460a481e304a2173421a81bf0e4e0e442d985671a720e4e6fd84f1172a31a21c8c1e30f5109460df8515133616020f1c1e3009613620a4c2511ca605241c9851118d637ec63483910f350e4e3a688790d0222320a4c2511ca62c041c982511ca606fc0258149116e16cc29c85fd087a185c5248872829314542758e530e7a1d1c3a8874307be16cc29c89ad0b82386c2fe825b0df21c040a4843d050619ec363846b0d6a09321c9c04b0cf21c0c34384d9125615b2128c1bf0b7209441c983b9076a349a1dcc39304a206fc2dc83b90ea21d343f1851113690ee61dc8c69078702943cd43b98a2214bc43c439384a20e4c2e883b8872719e437c8caf0f86144443c8e410e9909460df804b04a234846bd8d270726109c2168871122a214412d83c719f10e4e2e887431baa37344288549078e1d2c1c98cb284a306fc01783c3160214542c08585084a09422c2c52f065116063a88735084b16cc212456d9c4e20ca26cc6790e061a1c495873c890f020c1e385c119661be404f865f09b109fe3f1859b1ac616f4530848704fd159e2c9837f1036359a212c53919e210942fe45198b26145c6728ae485d70bac40841bf8eee012c0df87828a2734ec3b745098e72029440544f18efe159c37744d99aca27aa25ecb9d0e6905c6052817082cb180c0b28d8089430eac6238d8f075112562188db8844f335c11344838b9625da211c4231b8d11be2c38a56884b147c577440d89b223021f4c53712810f86101881e86f709bc466422783ba2a3210dc2f314a107462be8eee8097012c0e8821b186e22b46ee421b805e012c0e885b90436147c10183e103e609c442683c11c7e16c4274421b8096086c0e8821f8232213210dc21b005e087c11388950b360dea1f3cb9d0ec9089e025859b005e0744219821b043e089c12d8cb901a60ddc22c8af686ef397c2fe43219b161be2113c8950b7207cc2ff856f0b2a089c1bd42299d32251a113c25508662c4a10fc02f009607442dc8af90a2e087c13881a10849087e28b8af903e617fc309857b1c5e373c114421b823a074610d804b0d2a074461b8cf113310746025821b0c6a1a542dc802f044e34741bb8177043e148c29c81d10f49087e2dc82271e6239e41b0807d043e0c842cd84e90b7a38fc38086030d8e10f4237879e86ef16e4017804b0436089c3df872d0d021eb404986ba86431ef424a8e22844f2c94101851f1cf2264c1b6836f0d0a2c2210dc04b005e0c8410d822704d215c444a8d1d173a3d9c3b642278096086c1908ee30ae209a4137891519a610f425082eb0eba22ec050840c8437086c190802f02be34745ce8ecb0ebd086e02583e7064216e4025802f07d2096c10d814b1b920ddc17587ce84371d7c10d822687d316e4025802f164a180c22b8c931cee34ba1bbc51707d209c41bb842594c627c21f4c377160a13a41b78c5487cf0c244e187bc86ef145c72c8c49184909fe37c86f705720dda025c04b0f51094669387510c2e21f2025c25104fe094c01785b90a3e080c31a8695023a0f8402583c30b2610e42df80930352160c2bc85811b3239c4030825b1a2e310c00885230aca087c62284e90a120c541888d2284a319e437c867b04fe18d40bb83e7012609420f1c1e30cf1094639382510f390f9e33c86f9195e0f363cd8e410e4d0f0e2cb83e70f350ee668587c2871f164c2e6851b1add09fe190827f06423b943b243258d260c92190c02f0f4109fe5ce87f684732a5c1798b8c844f319c39041fb98ce37020f9c2551a5d060e6f2888882d31d540a5873682bf3ad43d0414d9f02341a0a2c14b0ed904b612a856c80f73814444403984ae2202017c4d509c608e403d81fb02d200bc01c85b9028a172c2df8da70b9616fc7898257031e14742d98217093a33842018249157e2e445dc801f15e204b45e8814d0c920c820a2c51d005e057c0a2828d0965051611c807b03f6057c67881890b7200e412482cb058a07ec0b4802f00f616cc2e5859113fa100442184a9002205145ed8911044e032a0afc23902d214742dc8da703e6057c25984830305057e2dc8da70572057a0f9c5b903f6147403d85b3005e00e42c8856d04fe12cc0f988a8830717040c185b91b4e35a443087e10a261fc41e187ea82bf17040af8d6884ff05a464f82b902d216e46d385c10df21ab411c8dfb190a3b1a11cc07b03f600bc04e848b0a3216cc2e5859119e22bac29c85050bfa2cd45088cf71e7d07ee0fd802e82d3138c017816900f616e401c83b90a9a08e416282cb0b6633c42e5859104fe27f41ce838e877301ec0b485b3005e16e467883ff04ff10dc4e3899f1dc1060e3f983e90df21094370416995da00be1ed83cd030605a42dc84e3005e09fc2008082805f01ec01c8169005e060c28e85910b721f8c539823904b2092416282cb0b661f6c21a8cf10a3a01a44e589fd07720dcc4c98383073a12041d98910889f0f4c44543cd87b61704287818300f600bc2d985cb02d200e42c885b909c633c41e68401017209240418efd180213c45e88585031a314c2478f5c879b00bc0b4850f030601ec2d985cb007216442dc8a730472096412483cd073a31346a243cd8b2212a44138a8301950ee62d985cb0b22)) (q (ReplayFast.packedGroup 6 0x1bb212ec4e1029f00bc3d3401782a2053c00b420f848216bc12441d383a62bac10784e30c260d545348c550c2611e4376420f83a6122c2718aeb0c260d5428e84b31a26115471d86ed18a9074e3de851d0b220a1400a8013054e0ad415984e30966074c27083550d6e2214207845518e6272c1078cf1170e351a107c5cb041e16342fa8b1c83a714742598493029e390c301855906ae3d1c2ad832f007214742708423048630ec27181d309e218f412e442384a6108a278c4e109c6074c60787990e4a30ec29780930f250a16142832c89271b5c44282859d9e0d5c30141d389aa138c50041af838e36120b5c62f0d5606ba054c17f0b6a02a2085c03700623b0a054c49d0152042c025803703c61374168410b87ce16e4124810b0b2636ba085c10b07ce0f6c05482b91a82074c2e7816a83a7170437c865f142a1c043638e3509e2074c4468ed9113d05ae2c983e70a3e259a054c3e704ae147c05484390b2622ac1d740a9820205ac2c9810b02fe16e424e8285049213bc05483a70572027c21c84dd11da0b441528ab90da61e5a142c0a90926150c2a0828482d705fc21c849d0b7214f41d4858302d6012c2df815482d710e41d483810b0602a42c98249056e05ac421453d878e027c65944938152012c0aa81e302b2124c73c816b11f10a1602581551162153a0bfc1a11875042e08584dd0b9a16fc2da82848217124429b86e5184a12742dc84dd1e6214f408583a70a2e14dc6128f310b2e173442481010a4d042e28b853709ba30947988597034212743728439075e3cd44718653054e3b340bf8d1300ce3094085891d030905fe37285370b2617342488c251e62145c2cb8439075e3cd44718cc90b6233cc2dc824302fe030c29386590aca15a469845978afa262a29ec4391d1a3174269857d188e0ea4471869e87bb2aec560840915210ee609a8c8d0c2a23a41dc85390a6e14f21dcc3b90c2a23a409a83dd0866055407e8cd50c06196462a859713e90f76474861502aa03f44f183dd0c050ee621b88e9026a055407e8cd5095637b412a86d7114a18541dc860309fe3c722cbc06314c916164718a368b03018c13a41af85de06ba2b6c8b3117115a63ba87808acf11dc0718eb28a932b1417a8ac68a332cbc55780c916a9145668a86ec8a1f31d44fa450980162db2280c063127913665488b7905ee2dda1a4cb19150a0bdc58d434786920d1c5fd44d1923229c42fe423984722e2a25ec20d1921123e2d9826f09190ade2be82b6890f276c6c881bc88e304746d3444f9e8a0ba45388b8886bf0d7c47e8c9a88571484247814f0965109e2c38e07187110960b68d1a8847340c68243d187a217c2162c5b30b96164425482c48827066c231413f8a3a3cb409f816e87bb396c78e40538a3a16444ae85cd0b9e014a157c9191e5e0b9c157841887a716bc6f043cb8b2216cc29c89ad15d617f44f18cdd06aa104c22d43b99896140443d88a482730dfc2e785931cfe04e21a9c3530cc10ed61ee885a851b12a4146415b82b63c8473e42c585960e741628f048727145c2e684350b260dbc4ae8edc842b145410a42e184a60b820abc5af0b1e055c11943918022082c48843799dea3b021b5c5a30fb10ade2c3858b1eb9029e4f580a9014e18dc15b434385a20eb2192c379079632d2175c99903790a1619286e484ff145c283421b8b9a2b3a0b3c1671645080610d8a5c83c7005470941a1829216e424e81e300960944101851f03e609c40d082010b6217dc130ce3f09d1080628f82030782080409a8af083432be40d089f084bf09c434283c10af614d20f1c1e30096051c3d486790df2197c6aa87a483c712740a4825f040616e402581f304b604740f1811909d209842918c430f51098612a851f040639e424c836b1476270212fc49d04a3055402541bf848e04ea0a4c49d187606fc0a441e38a2e3094372853702aa06747068e7909ba1bb20dfc59d034f3a9405c4149829202e40a3880d1a5a1ce471c8813037e3094372853702aa069c73c86810a9e202c0078e7f189d06fe0a382ea829330ec0a480b9028e31ec2888f711025052605c851702923094372853702aa080c73c8181132633ea0a4c0b9028e31ec05c81471ee202e40a388110fae39341c786f90a12353205cc02f0172266c3a440b9809609440a480b9037e2c042118d53090e21fc3a241bf837e097c0f1851b09a234742788dfb072631a415c83c70862027c1d6844f116a23c212fc8911d0237e20f1cb9d097a1fb42158df8837f19e43e1870310523a0a05cc251037e012c28881e304be227c2d9888d06860f4c05c425f83c6012c1288149037e09fc1c8825f086209842d982850b6633c44d6851304b605dc126867b0d060a02142c835034226b406b883904b6093c64c8e4c84c30984448425f8a1e05242c981bf0096097c14285b319e214e40d485130bfa067c63a83c0850b06fc28781490b6600bc6788539135a157412d89cb00d2159403e8c81036e36740bb83c71dd5097e02581bf0ba20ed428a889104be09862b4888684bf05242cd85bd1aae0a143808703013e1b1c34389ed05020f1c130825f149211c42218dfe876b20dc41f85b30a7217f421e8a488723012c39e87470ea216cc29c89ad0bfa096c21e85d10a1e166c1e98cab194e322a13fc259100e16cc28c425184a2) (ReplayFast.packedGroup 6 0x33c5dc802317620c34013c2fd0f21008e00189cd139e08ec59680c9019e2d445dc8095060a031415b8c6d0fc9000e01180031a962a8a001c04500462d44586808f139a273c55180c9165a089c5d780270242101c56580eb0202040c23b8b710bce2eec0448002804f009c5d8802316a22a8c0648b2d074e00d4023811d0165011e022802316a22734047802717622a8c0648b2d044e2ebc0898b0d139e048c07580f10dd62dc404480471776000e001824b176a2e9c27e81d903460622023c071011e378c5d9833904962e9c6f38bbd03ae36d45234023808a009c5d88b0d00e2023c4e689cf1b7a031406085a3165a00440428b7100460a740768aa3019e022c5dc810d080211dc5dd800302222ed40238187045e2ebc0a981d9026d061e77885fd0e3504360608013001603142e183790d9a25c425480bb05a5022e6de8b2d004e2ec406783131771011e0ef8ede808b2a8c18e802717620d844e689cf01162d4402282ed178a0a9404a82e7018a0adc6364045808e03ac5868aa300362eac0228b7d01b636843714045804e2ec40228bb5054e0eea022c04701d62c34551801b066e0112045c047004e2ec455180c9165a03c40808b71021a0e9c58683610626061c5e2808b0599061e5d5809b102a2ef47998b7c81172eac58684b1095a2df40e08762808f009c5d88aa3008e0c4c0454047804e2ec4551804701172ee46a580cf165a022c7a94047811e189c5dd833b004e2ec45518bab161a0d840238bc501362ef40e581870d7a19140c78b7d0962239a0c3c1110c91011e00d807109da1b8a022c0711b260112013c661161a011c14e8071030e03ac6c98026830f27341138baf053a01c44a983650d4629ac14b829d00e20d844e689cf1926061c5de81d70d920174089810f17762d445b884531c39061e389855708f616da023caa317562c3415f86290d3a1a9c6f780470f5e063c0c98b7d177a2e9c09a864303ca061c5da84eb063d0afe5518d730f190ac60608b50853b0cf419d8bbd0e262eea0accdcb0159054e1258ba6826f0614223818f177a010c0eb8db4811f023c5968aa30586032404a8b50811f018c0328999161a2a8c00d82c30afe162c17d8081176e27344e7808f0c4a187409b82b1053a05640a9849d0962063c5d889870d1a0afa30ec06300ca26645868aa3003601fc5d582fb00d62df43c681970e221872312c07f1756018c0328999161a2a8c17d8081176e00cc01a8b7d17621e340cb8da1130d025604a80c088d33b5c01342c395460b0c18ecbb91a96033c32742c380f22c340408bb705862ecc0328063154638dc18e8081176e0ce417d806b1b2601940318e37175637bc0c781930cb10c765d58b7d06c6368402342c3863a01944e689cf061a0b0c48c431d81022edc03289cd139e2eec33e846917720c745d9830d01b20ba44898c6c863b0c745dd43bb89620c4c700431d863a2ed4031806501022edc4cc8b0d154601fc5d5833b05f618940c7819703262df45d38643134a2ef427581cb0776195c22488db0d511896031806501022edc4cc8b0d15460cec17d806b1b2637ba18ec081176e01fc5d5806300ca26645868aa306760a8c3438def0c4a1a2421f831c8d0f02045db82fb00d6018c0c7819703262df45d389a509d6288a33ecbbb00f219f45864649822a19221b1caa306c62df2340c0cf165919f6551801b01022edc19d82fb1bed19665328ba685f702045db806505da19645dc82fb05ea2ec466c8bb28cb31964032867d132a2ec233ec081176e198617e8aa28cb302045e2464f9b7a2cb2324cb710b462d420bcc179120119062e38bde8c7f028439446379476379c4e9463583523c5c2f3462f88ae25ea30bccf1186e2bc458f81350c1b266434a459d98162ff45b245499be216742a445bd89c6135419887e10df516de2408437084228f42d085b70b7a18344278e550e7d183e1248b3c8c1b16dc2dc85a1147a0f3a2dec4810b4210dc2db80b9147a17c42d085bc8be312c416645bd81b23a822dbc5b50b421e442d080d9147a2f0a2dac4e10f4d168624084370b4202e427387a68b4328f427181e309ba27cc7c9831681870bb43f282e71e8a004c0618a428b3b0c0417c8c1289972aa42654599880a1172003c403000d165e0568f090eb62cf22a9ce910f9514f60a3804a8a5f2e8c54e830105ea2a6a283c3810b16160c2be8593069a0b8c1ac863b1a29140e79e8c57090113c631e8295053223142a9445188a23e0c6bc8aa687c3138427183e1092700bc42b43e1828e074c27084e309aa084433a870310ae0cc62de86790661035e418886510de1d0406b8d608663166443642b5849218f2142ce5b06560cc40d28c4f056a14741ab806705090ad6032848b0a3a141c033818500223b020d2c4e109c6135412e84b1034a1b5c62782471402081631e8790834b138412381a5027630ea0cec55b033a3bfa0d2c25d0962074c26a84e3140213840d280650656396c0c78205048e04ec2cf8be3175e2f9455a8bd70042071c1798d2a834b097425884e109c61354500851d034a1b5c627832b00ce0d5c159828594f615920d2c25d09c612c426a8a0109c20a1412181a5056718f43cc41a589c613bc2ac834b06ea391477f8cd1034a2932142c1d309c2138c07e851d13660f8410182530b9a140c7068565149a)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc793841d06ee15d41c28357183a0cb2059c56310c50226270888280e3156c301405383323422007c0530a3a003c23e847b08e616dc2b2843712a5014e007847d0a3a11ec23985b70aca097421b843509c612c42708291053202b4301859707b6215c3ac8a74801f09740078071023a047c469805301da27ec14a80890a3a003c03884e300a6097408f811d11a603b453f86d71c9216444cb80e30c2a27ec14a84e109621354070810505ca049c2628495016613c41e78477089a2b8c59e4127823a049c23f84510fc22d2c3e187e707b62e0a093c63d0fc22d2c3e18858820b01c4007825d09c6047c08e88d301da29fc070851d00a61b5c724899701c627ec14a84b106da21a42b28dc506a218f41e387e1169637f442c40ed8b9e26cc02f40e189c201c427180530a3a097425886d701c211fc2b28dc50f3218f4325842881c3097427180710dae138426a80530a3a12c407084810aca200c750879881c301c408e85910a3a138c12e899701c6003c2708ead0dae047c46984b109aa051c1b680ed12b602cc02f8451169618c2038c5910a3a01c4082825d01c203b402f8c5b08fe138412c81010492265c06080ca81db0db4007888481c301c408280ed01c10416270825d100201342a640ed801e39147238039183e02ca070c59100be0b5c0388373024101c6270851d00e2159412484e301b2138412e84b1028e18f442b80d587b6386a038c25d09c2003c23286630ab624b403889fb035a253406a86031106254a06ac25d08ca003c25884e30cc6156c496807113f606b40cd894d09c203542ff8d0f0dae083c1718c3b0565035606a825d08ca003c331855b125a01c44fd81ad0825035623b825d08ca003c25884e30cc6156c26a892d00e227ec0d684e108aa0abc502888301ee2bd42de885680e3173c16f8cd71bea19440fc86390d6e1b5406a807106cd02ce23e847906da31447594095869213640768d7e81132c942e5851d0b2215940b2847d1e21016606280ca801f097404a80b31cfe164452d848b006e138400788830066016427184d50a6a0ba4070855908fe11e477f89e31bda0f841e780890eb62a2a070c25d0a3a122c270805909aa138c29a82e90aca37a406bc0e10f2102ce12e805901660f5a007c25d012a003c24580590a6a1644575853913c60cac0e98ded14b502ce04a815104b9025606b80b309c2138c245851d012a0f842858db10925025606b84e100b2041462a88830a3a1594059848b0a6a138c093809512be04dc1ff85b6826f315430f8de915c60f3c30741278b9a1474293805918aa122c34c828b04f10416059848b00b214d408240d781660164245853501ae04161b985591dfe278c51d83e081af016428e85651bd2049c082814700b231542c885cd05ae138c27084d501ae36dc1984127820a016462a848b0d3217342c8842f14b614c4501827907c1041627184e1092502ce270805909c61354245853505d202cc2ac8de9029e038625882b48167016428e8d6d0916016429a851d021a04140598f431476038477f410d88fa11cc2db8564816701642458535020a3d0c03484d5020a12042ac8eff18a6278c271851d19a20a146688eff0cde262416780b2820b138402c84e309aa122c29a82e90a3a11e476e8249157102ce2458db10965016627180590406156c059870f1dfd02ce22f82031cb6122c2e6851d0b2202cc35c843512b9016622f848b0a3a21742e680590ab63bfc05984b3054e0b3c293819f192d02ce2ad8eff033a36c202cc00d08be122c28e885d0b2204142ad86a11dfe067c02c8a5b0c5e02ca082c48b0a3a12cc0ce86a080b31354270800b001a117c245851d10ba164402c82cb027e156c3508eff033e296c2438d47034902ce245851d0656344c72d819d096502560058013132e1ae2048c75f02961dea047ce9b0f99022e2a989b081132b0c0938b8105e630bc2f58c3080db080c28f8253186e16cc67882690c2e0baa02dc3070fc9015e4de805588aa2b9c0f58600808f1dc43e985531939010e7c98f811da500b61ae85fb0815008e23c89f480072a8c18e8003176e023c23f8123005a03ac0118b0d1546006c0368003176e15642b18bbd1756072c02380430c5a199c0fa827d1ab9011e0c78193032e2e9c1dc8b7c808b02b405580910751008e0118105020e000c5db89cd139e23b2016c003062a2eda011c003176e023c551812308fe2ee46a580cf005a2cb2001caa300460114001808f024611ec5dc89350d01008e02280031546015404780450242011c02b805b04fa273c4e6800300462ecc0c78d25036606c45d581f106c5011e02280031546011c02ac71700aa2cb400580c90561011e4e789cd011e000c0228aa300ea09f40118bb3067206cc6928b7d035606c4023404580462ecc19c800306c2023c4e689cf01fe03cc0838b2d16e22a8c5e280c9003a2d440228129012a02240458bbb020e022c07f80c50182123c15b88a1075e028c1f587b2811703040628097091e022a04ac08f025204440878bbb175e0304062826f012e022e1b5845c811309f45518075139a273c0448f1112ba2ebc5d581c91ebd0226018808f0e0e2df44ba8a190356011e5d58e4f174d011600180ff165a2a8c232801d00460d845e28bb300ea0ce468f402d805a31f2011c003004608ec59640239546) (ReplayFast.packedGroup 6 0x2d3c547809115022c1a048c1b50e15021e0e4898301d61bd458380ff01e61c2c0d58b4704961462028c0c501d6055405e8b4f16ce2d6474c81c90dea2c1c08380ff01e625d40288a8f01222d1c1d88b69003201cc043864705420bb4708803f066a110c30d8b6f02ba037c22d40bd817a1dda048c155164e2cac05e809081af31dc6a840cb896200dc2a78154818712bc0e540bf8922131c62e8504816737144ad8e78813f1384166404d817a0b741ec80c316d605f45a1404589ce01142d6879107b22a9c7a28e14808b138402284e710a616b43f2804d05ba3032022c04d090a0ae402282130ce21b3c24f84a3028e12742e485790b5a139c3c887e51572057c1298e090d2a376c36e4095956e2a9417f82f91781020e0418c31184e0bcc57040838106308417c8ad081070bc417f8ad8809b13842e4857d009a020c04f80450b5a025410a8892813f10841d48c9e812b01342e485950af216b462f87c10fa21db4129844509ce382409d87910842096c1e840838b5a020c3b684e1057201142d687c70296129a041c4e10106139c1664083809a317c6528083043210e4611813a8107020c02685ad18be139c28f813b04061bb438f4083809a17242bc85bf18dd01362e4857d009a10d408e84e709c2128202cc58f0a62147c101810c809b04740568ca500b101162e4809f0afa329402683ad09ce1384022404d87861c9c05185c9013e15f4652811d1db621cc66f83d515f5011679a8e0e804b2a3c56f83bf15a9005e00b82530bc617647b08125008a0fcc01283f108fe245c02682e30106094c06b408384a6049448b886705c613a423b847f035a178c12985650992376476081f4809b178c01282530bb23d84092816d1a7a078a00bc2530bc617647b08125008a0fcc01283f108ee11fc1e3804d055a245c2f2859304b609e44b085f704ea01540728083002e05b41c086771f2e1e44154821d03d2025467c873c802f0b8c00b40838b260e0c007820d097e12f200bc01704921e4471e863c808b00942f185d91ec2094c15681250bca164c022808313be374c2be858b070602cc2408cdb018202fc0658e571b29032e6e983830182094c12080ca8167094c09285e50435020e01285e30bb23d841298125001e1b9a022c5e30bb23d8404140258bc617647b08253055a245c09281f1004a372c71b8477133206dc4f6818d002208c2012c5e30bb23d841298125041e009405980b9008a0fc41f9885712a604941f983f1122e0ab40db818d002a0b8c15a4045804a083c2f185d91ec2094c15685e50242011403f800d10c502ce012820f0bc617647b08253055a04942f2847f008a003405940258bc617647b08253024a1794012847f043711e44654025841e178c2ec8f6104a60ab4092802507e20b24090807f036e063400880c10156139c01ac2490195009612985e30bb23d841078917055a07c409280b90b2633640f4886707e6336c2d58035004a08b20f4c5e30bb23d8412981e90436215a0f4c3f303d2336a10dcab907e60e9c04a8928841f178c2ec8f6104a623d20facc3b0f223b542cf826709d107c6034899900fe20ba0f5cb5901922aca0f3c4c7120a39920efc0f10159075e5f8863c8397147c0aa41b39d7e0cb2022c0450761043623d810c8313028c31f4025870200940e5879107e610d40c48299052a237c0d9863b120a03dc2a4865d095a0f642c28be117921abc29741b3839610d4604418984820dfc48b85070afa162c1f984350176232c4e9823d1272118c26480f706be003c47140258f220fcc21a8025075215f42e4828f0a0e232c49c80f6804b0fcc21a80250afa06ca012c43507e6164c0e58035075627b428185c90f221974147822704820ab428388cb0242085c110893900d60ecc26583d917c22b6c0e38025006e14bc0d7819718f1009626583810b16161c2c98c3905a204ac24e84b113c614bc7498189031e06bc0128cac806b00d40b680ab1d1212a477941cb87e610d42c185cf141a08b4281823b00bd06ce00784a08363139c3c841a5993e399a0d1c4e50f2105962ba8164833f166c365419d80aa2f2a011c0810045061e2cd882482cf14446dd41658b06244a063c42f018d012612b804882b3019c69941538a2e22ba0a8c5590a1e17f20a4c4e10f5904fe00f8a55035d04de25889910d29049e11f82e081db164469b40e189f6321c34b4057828e02e202ac92708aa10bc07080ed023603c4793841d0afa01540b3805681db11540708a0902b103860708dcd0a72038422a8af30fc50386070845501da16ac11a40ed81c213fc61d800f08aa10bc23285cf1132049c09f8ae7026e15f42b784191e4e3cbc2c08a6304ea019c0f3812101da091407580f500060d1c47684bb1d6237ac5168bf716322fac15d8468827f049c07086fc826f038422a842f15ce15f420c8f271e5e2884122859c824f038427f8455085e1804301857d0a8a151c20c8f27137a2c82082c75902921d52076c0f31b45038622a80e11386047c416806881c3019403380e108aa10bc08e84c506963afc0b384810afa159c4cb80b90f4d038622a842f0b9e094c29980e1023a03b420c8105064e0d5c07186030022002c32d82911a2e37640db4105885e115408e8253020a086c2b789c30c010416217845501c203b4590841881db0e1c07140e188aa)) (q (ReplayFast.packedGroup 6 0x34c6e58043193e02e40a38f7110461cec40e8817101e05c2017c02f000e334c0d08055010e15bc2ca83db011a02e474281470112268a046c4331dcd021e66981a1000e015430085fd04b6021c2a28af6810f02e47428087028e02267b8880f1045021e2e9867f049d00be017800719a606846758821043e00bc02180d30c060f6c12d83210b75010e219841b06ee10741c28357065900be0f480078b2200bc00384af0259001e021808d000e022401740078086023402a8007010d023602a87aa810f038c0434089828e3862043cc9f0e6e370c3ab4043886203b4021407983d616d2027c0d90ac900e600785210b22094c10180ab000e00e427084d509c6022403c8565011a032c05e804f0c6a10ec09b8401084a027405980868197148410180790aca138c055808909aa1384003800f1a520364065809d010f051c20084151d42021a065c063011a12c4306408d8a42080c03c85650156022412980650a76013e6828f47001a013c046407989c602ac044820304a6003c2908559019610ac280807900ca383468289e3031901e6271800f0dd900e627184e101fa037c27081bf00f239e427180ab001e00e44f18cc3021100e601c800701560224290859104a6179c03c8e7901fa12ac065842b09aa138400789ff0876109c77440fd80f239e4065842b0072003c271809d0a020632065c0ab011212c436e869480f3138412380ab0072079413d813a807302ac10185210112108a003c4e3019601e42ac8039012613840078403015a001a03cc28f00f1032e12985cf0b2239e429080390e1901e62718039027614840498203001e03f411f83f918de1bb42b284d514e2048c03c869501963a843c840fd89c206fa055c5b5005e135405581470b72061c6ac40df840614842e685cb0b9e26cc07e806101be33b2055c06d006b13840558cf109aa04d412e8b87132e0dec01a413589c616cc26a84d104ba12c43c885b31d422a9c10e85fe81ab33c42d98069078230dc0cd40ab801e02ac1fe40358156138c00784e107f209744cb8a41018200d2055c4e3029e138409a804301c6147400784d5089e02ac0c28147027205442b280d508023a8206ac14101aa3a5a0c2c51d008602ac270800f0966161c4248124829f138409a804301c6147400784e30ab639740cd85ff0bfa116c0ee843106fe339420f825919ea09d442482c51db505063f08b0110ad04d602185b30b5630ec3d3404380860b1c055c4d509c2377c0a740438a3a120c071804308620dfc4f58ca11cb6328a021c00f01c602ac2a2814109c6172c09a84d50b2209bc021802d09c20a3c0628415080221aa0a0c00f169204d605584d50af616542d584e316b629c40a38d590f32003c74a8ea08157003c28e81d316b613840a081850afa120c4cb80ab026906160f8818483a7003c0f8851d0af606162ff85fd18ea0a441e0414182821384255814e82833774270851d001e07c42718cfd030a0a442b2850f028228920c2c00f0a3a33f427085ff028315f409ace950759038e007848b15d604d40c280e316b636c45328e7f0d49038e0c2851d026a120c7058aeb0596074c64680110282038c1488ebd1b9617e46084185801e0f2c5758e0b143e074a09ace0b15d6122c0c28b5b026a32340e94185801e13842718aeb09aa377c0c28c551e261a820c2c5011d8a06120f8c06704e2151c64a41eb838200ba0f4c1550171072e1ae8804800f369c0038abf0eb22b8c05c85f114f107060a380d4836b115c31b41ad8b8e18f20d5cfa3071206320d1c5591cc9064e1ba89f51c2d05f60008a5282cf171c56a4103847e09bc081415f87e600020aec0011cc10436025810780da0552081c5ab07220d7c24640ff81fe06540cb89ee81ff26ac0c989ae81cb2c4416c8195170901c62d985ab048e01c203fc459192501c614d807f00e207fc07286030a8a01a2077c13b02aa012c3d340e588b238da038c29b160a039414d843d00e103962d587a70f3e38d452440df91a6200426a852880fb0d2c03e84e706e903465988b5701922ac205ec26d00d10246101851f16c100ee01d8790811b36fc0e040879c362194077874080a3018c1038c5918a901364a789510bcd011601b84b103c6139c1684019920a137c48f4001994a011402883d90f22137c02684e507aa000400c8087011a02441c787270142084c338866b0d9e02f43e387b90f9e0df470f40bd808a000402883d507b21e4427284df194a0134046838f017a1edc3e484890b4d02f6022800100a20f541ec879109ca137c652804d011a0e3c21a84850b4e059c3dd409183f619ac3d187a1090a169c3ce408d8e561ed43e087bf0142084c1be84851089021e022805107b21e441ea8001140a27b41608231011a12541c9879e80a301441e2801880a300043934045994a000402280511a16318c3598675079901463948cdf01a10006000804587b206c2000c001008a10e43328c8e809b16942d4877c808b000426b8ca50eee1e8c3cd80a3009a068a00ccca50eed00060228255194a163c13e828f0532031408c811d00a2021c0008695020e19944fb4001831e03ac2c78665012202f400c8a870192000408189f6817b07ac5998bdd01e2263c5b9813504962f3200cc0190386071c0e48cbf177d006668880190681021e0c780eb13062d9c5ac81c9010e) (ReplayFast.packedGroup 6 0x16442c982cd00e601742c780b9010f11d41fc407384020bfc17c8a4a80bb024c039805d00ea01de2c88593059a0a84528407380ba163c2c984b900ba0dbc2c785931b4e29dc0598a5d068a021c5228117009a286c0e4807700e60bb402e80b500423842043c56f016601741b780ab0ab217f41e48a7714ba021c1df8980810f17742ba82231442106c04340b586222942059c30b00b902ae02e807500ba163c2c984b91465024e02e858f0b2612e203bc05d0b1e164c03a84b9120d01d62c785931b4e0dbc1e7405d809a01dc7ba80b5016617742c8856f0b1e15d402e8a1b146612045368a77130235d419d85a3148a180420d811703920784055856c80bb013403b8f7501260bb405a858f0b260ff4232807512de25ac4be898504920cec147836912e61a8c0e4805c80eb163c2c983fd009a137417685db0aca16440628dbd0182085c0088dd911fa032c0c4811d0492175c03a8002819701344a1894b027e251203bc04d01260bb405a80b30b1e164c475890312162364483807706760ff42d188ef08ca23746ba8369022223cc35181c90d91024e059804d0bb615942c7859301b2024c3c8858f0b260ffc32640b99496293c17b88f6816b01342ed85650b2202d40f180bd02aa063c30380b914de242c50e8a5f13d2071c17b83390cd102e608a83bf017102f61ad868e8173013452c8a0f13b201dc19d81c7199902d6059858f0f4e164405a80bd0b1e13a405c8593000e01342ed85650a46032c3cf8ea70f51032e02685db0aca163c2d0811d061a09247ca40bd809a176c2b285230b22163c2c985370a7e150426e854309921e4405e87cb0f5a1f347538f250f7e26f439640bd8b1e164c05e87b10fa60c9464f842d137a1cc205ec56f0aee164c0bf823d04b61fec3d9819f0fa901de0268f7500ee23aa059c5dd078e12041e440b1800e3dc40b0889b19623dca055cb9d1999022602685910bbe176c0998088813b013407f892512360644490407f91ee23ec470839511c900ae03f88f700562382044c9c102a901c60f182e2806f00dc2c885931ed501362ad804d0b22163c274804d0ade176c0588089131601c2049c3ff120d02262b184cf0b22022402687910b26240c47d82ef0579022602680890d2616442c784e901621b94038c071009a1e442c8858f0b261fa43fa87ef033e1fca044c04d0f2216442c9856301120b346b540898ac601343c885910b260bdc32a40718b22063c0aa807080ff008400f89b680e3063c038856300fe01342c8858f0ab613a42b9856f11a223842a9808909a6076c1288da8811316442c9804d0e2a0a8447b407f809a1e442c8859300fe24dc17e8f8880ff01342c8859300fe022438a82a1149d022602687910b22164c3e2407f809a1e442c7859305ee0bf4180807f07fe297203fc04d0b1e164c7c5407180fe063c03881d914f601ec0268791136228cc1f18e7a80ff01347bd4071809a16442c982cd00e201342c88593054101c64db819513f101362ee85910ade15dc2ef858f0b26176c04480ad12a60a641488071009a08dc3ac807f018101d6176830d062a0c4c23b8a29145e289c51a83bf00ea0a7c4b78605010a0302044c08905da163c1248f690ab628e40498a33061a0c545148a2f00ea075400181db0162325a049c5dd0bbe176c06680cf12de36f402640898b1e164c14c80888117163c123807081130474238869a810f16442c781e102fe15b203dc5910b1e055404540718bba16442ef858f0b26176c05681050099015e2e384ee8093171c5c54007987a1be4657800700ae0842003c08700e2012403d80070a2e14e4678855d00d202047144007809201c44d6825b19e230f437c867b000e306c289407b987a1be40498c9f0dc2024c024807900e214e42fe8c3d0e021b1c64f832900f210f403d83df08d9012604e80070a3e33c403881c10092019404483c104b607bc1ed82830f0502760498c9f187a1be401a8c408127021c67880710fb626f4046c1c1017101c603885b3010f001c61d40718b561e9a028c4e100a2136c000802f09ce24640118791035a16ac000858f0b96238c1668f35073a040c24d405189b601442738e03051e39942ac81d70f2101467018001051639942c785cb09c20c4c16683a30aa900e62648ddc805f00bc2d887ff159a154401c4043962203945158b14805f01c4021802f09d20144077851704d2298c12f4071851e0a5403889ac808714e46ee8c9b1cca09c45318039931a3152017c03901c5001e0f58251010e010c086802f000e0234049815915ed024e7348610812332242e0408d87b6165429e8946811318041ae85fe810f00bc08c884d1cf101fe6ec804a80870474017c02f0086068441081a68087041c05c402f8ae21ef429f8ceb0aa216c400380b907d2094467382530a3e080c73c8d010121001e003802f010e010c049807f0bea13dc05c407f87b6010c003859b0126015411480071bba068404380551d0a00bc2cd85bb0e021b1c03f843d08d60d8479b85648087021c00380550172051c021806d0342166c1f68946810f0464043802f08b216e4342806919e207ca043c07f005d010e0038250805f00bc0218119010e1a142a58602810f0c9c0e884c2808700bc486802f0af6001c05c85b9159a14e4309876f04e20984532402f99a606840038055005e))) (q (q (ReplayFast.packedGroup 6 0x11cc02a85ab0c6e018c2e5819d031a024c47180170a65026e2db8e648037006c0a64093803606aa048c01b0aa9022e00d834c8113006c09e408780362b9203fc01b050d01ee00d8c1880ef006c541407580360b5a039c01b081901be00d822a80d7006c144405d803606a2029c01b1e7d013e00d8f18809b006c366404780363bca01fc01b12b900e600d88ec806f006c63940338036316a016c01b0bcd00ae00d858c8053006c7bf40219e5e1ba41ac8460803f0b9c02d8d88803b08fc24780390205006e2b7801d0036007c2ac85fe803f022400e401b80ba013c00e836f06e20d3c00d804d0bba16442b9856f0bbe163c2c985db0aea11846408b611476116c13f8007083e391c00a8243138201ea00ec5dd0aea006c00e841f00ba01342ed856506ba013c01580730b22163c2c9845b08c611dc2a385fb062e26f45928020803b017402685db0aca0d74027801b005601cc176858f0b26007400f85470bf60154034806b1332369c1fe8a6d120e279450d8a5d148a24ec4d081c70672043c7ab401f809a176c2b2804f09ba017400f802d039637a4420401f803e017402685db0aca0d74230401f809a176c2b2804f00e600ac02e835d0b22163c2c9801f00c611dc4de811f062e0086045860b1a8d007e02e801d009a176c2b2804f00e60d7400d857502f6031c30f8316803b017402685db0aca066418c805d009a176c2b2835d0a4616442ef858f0b26001c62a833303c61c740dc87cb0fa6154c27c401b80ba006c20b8355009e01342ed86db00a60dbc62a832e803701cc027801b003a0c5c02e847703f90076027801d00ba15bc1a7837106de156451d85ff12d1006e2c885931eda0ae400e8177009e137402e804d0b26176c18885650a460d74014804d0bb6013c18885650a460084015807305da017421e801b141e27644dc81c7003e34ac0c7807480370134027831118aa13ac02e801d0bb615946f380211eea00cc02782ed00ba00dc00d82a3007d006e00d801f123500fe19f803f0c361a2427a8405064500de015804f05da013450989dd137624cc0e3801f032e34aa019c0310cb5008600e8073009e0bb42b985db11f623fc19f82a3004213ac282817b00d60dc45118902804305dc02784dd00ba01342c985db00420ae418885650a460d74014c3bd000e16442c787d30d221f2a010c04f0b1e01cc01584dd05da01742c988f7004201fc487835d077a001c3d34021809e01cc47d804d11d616442ef8db302aa23441a0818f00de25fc019862902d62354345890300520c54483401d809a17742c885df0bb615d403b8523003a00840aa8dd9037a03a407987de8043017421e804d0bbe176c47081b900e90076010804700ba013c1b8831b038606ec187836f05da01342c885df0b1e164c2ed803713820074776809d1a561dac3b3877107be286a023c0210bbe013c2b984dd00ba176c2858077005a148c21e804d006e06e40238075135d011e00e8047010d007600e801b003e246c07c8942808f071c02685df0bb606e40278f7501a61374176805d087a16442c78593007e186c67780750162011a043c02b009e0bb44e889c50392269c00f81911a55008602780730ae600ac26e805d0bb6142c03b802d0a460bb40268021010e3dd4048809313b227844e88339039232a408985a312c9024e02782ed00ba10f42c881c7197a392c0c7862102aa199c0fb827d00ea175a048c04f00e615cc01584dd00ba176c2858077005a0bb40268a17141e282c4f789c90672073465481130b4625aa043c05d009e01dc1b8836f109a25a2010c01d0042006c4aa80f9125d01de02e804f00e600ac26e82ed009a163c2c985db0aca0c441b8831b03da01dc003850d04e2233c7c88243004201ec5038003031e32f203bc04f009a176c04385648057164c027802b06de0dc402e834f009a15bc2ef858f0bb601dc0488007117a05d461a800d026606e438c809d0fe902460158089809e021e1b7896900b901de027802b06de0dc402e804d0bbe176c26e8c53011206e406a8968805701cc027805d087a01342c885df0b26176c2b284dd0c0e148c47e817318a606e40068015025601d447089bf135e26e42f789ab13620ce40e2822512c60b5401589b7053e02da03ac5910b1e164c03a4073809e017421e804d0b22177c2c785930bb601cc26e830b0aca148c03b860718a623840dc80758aa6001c03a407780ee01cc7b4828f11dd01de02685db009e0c2c2b284dd0ade15dc03b823d0c123e4a03bc073009a177c2c78d2f1f2101ce027830b00e501d6336808e80e7013c0268307061a13742ed856500e6164405e8f2f03c601347ba804f05da00ac01f86230d5601d403b804f05da01347ba803f0c461aac79180cd12f901de066897880eb013c1768a6d1e46299a039c04d0bb601cc2b28609017901ce185804f80ea013c3c8807305fe024a03ac04f0f2201cc03a804d0bb6159404d8f6480e7013c3c885910b1e164c7c388f707b60aea027c073120e01742c9858f009e23ec3c88f8711ee0bbc043890280e701740398077009e2424528404f80ba01342ed8d9f08ea013a03bc07300ee01342ed804e80ef164c2c8858f0f220aec003805d00e601dc1ac847508c101ce3c8805d087a16442c78593059a01cc04982fd05e60aec52c8475193e02440c140938f22) (ReplayFast.packedGroup 6 0xc60548b3f011e110474c402f813e00042e384ef12ee157c04f800107ea10e42e384db005e0814349891905ce027433b809f07ea081434980f100c602f2017c09f08720954000802f00ae237a017c09f0baa00041ce843904aa0fd40af85c7095a157c02e8e090ac200bc061818b0062010a066c7e51e8a2f8c0138be6811b2ad45f48091011a2f943f28be2819703c409240c997422e940488aa0818f139c04f40bf985630cc0488adc80ff027c21c843500fd0276025809c817b0e7c0788049013902a654b8b4d01922ca2028c09516ba2ce2018c653006203cc028806105a2166415280a881570124031c063004e0f72054c04907ba02545fd8b7708122fd2053cbe301522f92050ce89075101c65af8c03019a2af2032cbef157a02a45fb4049817a2ffa01ac06506a5003e08e80a100e2029c01a811d0142003c055800102d205543aa80ab059a01246e8863e814f047405080ab00ae0002038c0710155028608e80a102be029a05ecc0508122de2002c5cd1e72001204ec045013902e60258045075502ce16d879081630bd43c840a985e61e4204ac2f70f21024617c8790807b00f43c8408d85fe1e42043c3e50f21020e180879080fb0f643c8407385ba1e42036c40508c501ae20d879c80d310743ce4061883e1e7202cc3270f390156219879c808b10c43ce40378b9e1e7201ac059013d0036006810a805f1384034401b89762dfa003c02f013e139c0038d4109c20b3405b801700362fc41fd80928037027c273801b04fa005c28a402f813e13843d087650036027c2d580b9076e1a0c140825b135a1e9200dc01b005e02a200dc0350f06049c00d403589ce1e442d584e1016e005c2e58155003633c400e8e75006e015412d80450a2e14e4486814302a603540308847042219ac3398d5f0d6209340bb846f011200d451f82b90b8e31d474683b500d5018600d801d006e138473a8e9d0ec1011612d8e7500c239d402240618fba05e442540558036007427087890036138400e8e75006e16ac4d68045899a398a01bc0b7107100d611c85c701060154022809509760bfc5cf4007803601b405b8035000e00dc00e84e8806f00dc2e5807d012201b412c400780e6139c0368035000e02c405b80b300c2398a01bc07300da00d4210808709ce023401b8006810f1784039806d006a16cc05b879109a2021c0aa84e90b8e2c7c05e85fd017e2bf416681ad0ac6010a05fc5e1002e10c463a80d4817b01b42d98087016e00d427484d10f22005c2ac83fb074606b2043c0b700da00d400b84e900ff0004092407d802e3774092407380da33c42d985170a7209a4486814304b20174207808680db006c0368017024901ae64f8c8510e901a627388e2806f02c471c401b805e006c04f85ab002e2d244048234805f014404f401b813e139c04f85ab02fa027c00d8c9b002e01442c081288037027c017801b0b56138405b85cb006e0dfc218841f00e603d4048401b8b56172c00d81b2806f005c1fd402f813e16ac4d6855d006e01a40178580806f027c2d589ad0a2e139c00b85cb1c5a01ac62a807d032600dc2c0406b80d6255a03ec09f09c205542d58e2d127e139c4d68517002e172c62a819300fa160403f804380861d9205cc14b042219c433586df1abe038205bc4db013d005e00b809e816b147c3154007800e225a059c007113102c600385528157001c3ac40a9800e20f2053c0070e9d027e00387a6811b001c44e4061800e00d43fc404b86fe1e72003c00703d61e82010c9eb0f39001e04f804b000e0f9c04682570a3e02a4030883f107219e437c86f70e02197c61f86c70156149c41b84451d4e17b4291883b093202c401080a7057235442e889e6816320dc7478c28815717342e7883b0f3a112c2f6406180c216fa04fc00707ce3504046404b9af602343d483e71a82001e00387a91be60704025409d88321e7204dcdcb0f390186277827d051e07e403082990b9e17340c783ef0392356c19786b7066a073a038c3f70001015602a8a9880c72fcc5f6840916e9005e0318477002d018e00b83f707e6027c00b8e6500c60fdc3c885c701b218f2031c071002d0066254802a802f0574031801700b60a9418381e6802f006464d8e0308e6213408d8c9b0002005c2e5825901210066273809b1cca09cc4cf8c5f002e00641398221013639943c88217129a0f643c8852f0996115c5f081af1332360c56d409b8bf6156404d406389ce317c00085ab048233c426d87db17e22674049405597320be45cd404595360bc454f401991d2005e00c8e6500aa18cc00b40198ab2005e022801700c6078c00c80bd1cc9018e26b84e517e1011600b8063008a024e07b83170f21018e031807188ea068a031c3f700c62fc426b801707ee018c5f8830900e1018e1f983f70f22138416681ac802f005c2d587db139500a628f802c802f02ac04e85ab036e005c01480dd07e6363402a85cb121a024a014c0550369005e1b9851f00c602ac00b809d036e00a405884e70f22235c07b406387e6018c05581b700aa16ac2e5819d012501a60348a3b0de502c626f8791061201542d585cb01ee131c05f84c1099e326c0b289ff005502ae05583f70f220fcc2d584e1059a136c268847f035902ae2e58075000223d200bc017036102762f08ed0802f06dc176809b08ae)) (q (ReplayFast.packedGroup 6 0x242c5808b000202ac0058923005201fc01c810100f20034047807d08962dbc5a28024801b01e40aa80c908961ea2000c00b0012248c000804f01a201e42df81551d32003a005c015001200dc022804b0052002c05c800d00c2104407d8038801b01140258029188e0ea401b8063054e27f400c803a801701140258029188e0ea405c80370136027471880fb054e008401d4009801200a400580b880131ea405b8029003e003403680cf06ba02440048263009900260398009186230b40418ad88003119405b808508c20ba40148027001a1194000400b816e007c002801080130054063807d018e002c03c8155006600a429284b50bd2054c0048263014201cc5cf4009896a054c014801b00122b2425d802b1555006e25a815300f20554014803d003a00ac04b802300362e7a011c071004612ec016870517a9008e5d687051751007601484b5012230545cb856309762f745df870518a62f4a005c5230a5a14ac292802f0066146c06380790932063c0118029096a17a4039807d006a00fc01e8043178e010400e85870b12125c0054043805200ac7be8c15005a09ac66640418a36063c01485e902622f540c08e290ac600b4666826b00a63052005c5e900ce033c0b7823d182a36f406082631686002c051834300ad007628d850506960d5402c80cf0122003400e403585d2082401a403f80e601f456a40338a4a1e92018c5d1071a0e2c06b8212805f085c00a4009813e0022016c0cb001100ae110800880530124004402380c60052002c07900090086256802c801b02bc06880be800b0e8403f8e8b094204040788061001a008c00280010abe00ca006c3a100fe12840808e8b0476017c00685610059003600488e31a9e01941d0807f0942040474482ab1d1608ec6de805f0056001c00680210052087403d8091008202a2013c0b90086026a00ec2cd000e1ea4150807d1145005600e80088023002402480928013001c008804700d201e400480bb002a0b3401740158022011c03480b709de0ba41738209002a01bc013402f808e0044034847f04090056008804700d202dc277801505d1009e0048063019e009a008c0b70021009e03b8232802b002403380cf01690046063801100d6011a008c009008e0fec03184ef0186009c008801504160b9c3848205073a0222013c16f004e002401880c0804f0254004c0c50011005e02a80b2801302dc0048047002e017464f80271cce015a013c009002e009c017804700ba327c1e3846d0d861ab401f8c630ef100fe02383c708da1b0461f82650025009e0048017004e00be023805d034a21ca013c4450025005e0178007007e02f40138016805f01e40038047059a0e9c01f80bd12b1009e0668ab4802f029c55a4009804e005c004402788fe011a00bc08d008e13bc0348017017a2ad44ac8027005e2f8a046c017007d011e02380c7016e026401f808c808f018c023409580a608ca048c091012a020c0588ac481232b1c6098091182d02565648095182902fe05f80d315ae02c456f40d38106025461740d1887e112c448408d817a0232000c0010a29027e0b3809e819f000414940cb8c82027a061c001118d02f6000856881770f4c04f40b582ae027a059c9f7013d02be31d809e815702ec04f40a98002119a050c0011ce9026662f809e812f0004279408580023452038c00113b501ae0008d5c80d30fdc04f40658b8a027a031c5af013d01761fa809e80b700043c44057800220ca029c00104f101460008120809f0004092404d80021e2a024c5c7013d011e2e4809e80870004065403f800209da01dc07f0096028405c4031813e0004008816f04f23bd2009c0070f51002651880c70012058c03880130d260194017c0af096e027c2e184a9008d004e04f800902c601c41d2801307e611dc0ef804900d1004e00080c70012058c03883a507f6049468a839f017a03c44b680608013000404f8abd018e00ec51885a31b7a03040628b3b0022004c0428097041a16bc067802b180600bc1f981251a2a231c20380eb08720b8c4cc8bd91d6e2fdc58d8257051a056c0298b8f179e036c097862901660022017c09f0b5e28c4106802b018e0fec23b847b00d60124349806509521422010c09f0a2e237a00fc07f003d00760008240801f027c06485c7172500360be809e8007052404f4001813e00042e3809f00060004006800f198d003604f8003003a02b405b8001018e00845448b3b001a016c7d08b37004e2cea010c09f000211fc0408123003b027c0638003000204741fd400d9512025459c4003813e00042e38003004200bc32e40038006027c00080210746086412984e10a3e080c00680b48007027c0108001000613bc1d18039013e000c0af808116c5000e00e809f004200041fa84db0fca13840aa800709de0e8c1d3839d005e057c13e85c3009e031430c800302c600c451680a9167e01440688e99011e2b4c2248a85038e065c66740318ac200fa00ec09f09b60084000801d0b5e0fd427783a7073a00bc0af84e114fa022401885891e6a1c22018c09f0c3205542d784ef0056013404c80c10062026a010c09f0086008426d80010b8e00bc1fa815f000e166402b82050d260b9c00980e70155015e04f815f00020fd40178d708087027c017815f000231bc1fa84db02da0b9c2e386ed0409) (ReplayFast.packedGroup 3 0x638079016e000c00080091ba2001400180870146002c0038213073619c433985d10d9e1ac41cc856b028a1292005c0a3010e0e5a004c0030f8d00060008876800b000400482cd015a002c3cd8dd100021e6c05280870009002e00180b70e95002600180b70f8d00160148b4080070024001801300f2028c00240038002000c004c0010f36028c006800b0ba2031c6e88d510da21ac4004400d818e021a005c0c701463744043839a801337441cc80310735001e01b8016800b17cc02d4001800e031c004802900fe00041d483ab06060012000c009010201442c1801500c600242c5808b000201d42c1801500c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27867 : (runProg 6 (evenMask 217) (s27867,get4 s27867 0) p27867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h102 h107 h116 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4757 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s27867 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5309,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1222,Z6476,Z1222,Z1222⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7755 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5727 u38 38) u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6719 u68 68),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2501 u128 128),Z3613⟩,⟨⟨(R u80 Z690 80),(R Z6008 u68 68),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1836,Z6903,Z1836,Z1836⟩,Z2758,Z3863⟩,⟨⟨Z1053,Z6218,Z1053,Z1053⟩,⟨(R u121 Z2117 121),(R Z7502 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2958 121),(R (R Z5101 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1372,Z6532,Z1372,Z1372⟩,⟨Z2348,Z7802,Z2348,Z2348⟩,Z3357⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5752 u38 38) u102 102),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u1 Z1666 1),(R Z6803 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2582 u52 52) u58 58),Z3670⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z6054,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R (R Z1895 u5 5) u38 38),Z7027,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,(R u126 Z2816 126),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1105,Z6278,Z1105,Z1105⟩,⟨Z2171,Z7549,Z2171,Z2171⟩,(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨Z247,Z5610,Z247,Z247⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6580,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2404,Z3443⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z5834,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1740,(R (R Z6845 u28 28) u68 68),Z1740,Z1740⟩,(R u116 Z2642 116),Z3758⟩,⟨⟨(R u65 Z854 65),Z6104,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z7148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2857 120),Z5000⟩,⟨⟨Z1128,Z6392,Z1128,Z1128⟩,⟨(R u43 Z2208 43),Z7605,(R u43 Z2208 43),(R u43 Z2208 43)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5671,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u29 Z1556 29),Z6644,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2452 u79 79) u107 107),Z3545⟩,⟨⟨Z632,(R Z5974 u68 68),Z632,Z632⟩,⟨(R Z1788 u3 3),(R Z6880 u68 68),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u120 (R u116 Z2703 116) 120),Z3818⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6172,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z2030,(R Z7253 u28 28),Z2030,Z2030⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u71 Z1167 71),Z6430,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2255 12),Z7723,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u126 Z3207 126),(R (R Z5247 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5452,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1229 u84 84),(R Z6496 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R Z7765 u28 28),Z2310,Z2310⟩,Z3319⟩,⟨⟨(R u1 Z398 1),(R (R Z5732 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1634,(R (R Z6738 u28 28) u68 68),Z1634,Z1634⟩,(R u57 Z2518 57),Z3620⟩,⟨⟨Z695,(R Z6016 u68 68),Z695,Z695⟩,⟨Z1849,(R Z6949 u28 28),Z1849,Z1849⟩,Z2769,Z3873⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z6232,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R Z2131 u107 107),Z7518,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 Z2962 121),(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1378,(R Z6542 u28 28),Z1378,Z1378⟩,⟨(R u62 Z2360 62),Z7823,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3375⟩,⟨⟨Z484,Z5769,Z484,Z484⟩,⟨(R u65 Z1694 65),(R Z6813 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2589 116),Z3694⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z6062 u28 28),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1914,(R Z7085 u28 28),Z1914,Z1914⟩,Z2839,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z1109,Z6352,Z1109,Z1109⟩,⟨Z2183,Z7574,Z2183,Z2183⟩,(R u57 (R u43 Z3034 43) 57),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨Z287,Z5636,Z287,Z287⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6600,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2411,Z3489⟩,⟨⟨(R u12 Z548 12),Z5848,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1753,(R Z6852 u68 68),Z1753,Z1753⟩,(R u116 Z2646 116),Z3763⟩,⟨⟨(R u26 Z873 26),Z6124,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1997 7),Z7203,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2862,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u7 Z1137 7),Z6406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2243 43),Z7623,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3120 u128 128),(R (R Z5179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z5691,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u29 Z1566 29),Z6664,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2459,Z3551⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5984 u68 68),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6888,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u116 (R Z2716 u84 84) 116),Z3824⟩,⟨⟨Z956,Z6188,Z956,Z956⟩,⟨(R Z2055 u56 56),Z7268,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2940 57),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),Z6438,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z7737 u28 28),Z2259,Z2259⟩,Z3211,(R (R Z5258 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5459 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6508,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2325,Z7772,Z2325,Z2325⟩,Z3326⟩,⟨⟨(R u65 Z422 65),(R (R Z5737 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1640 80),(R (R Z6769 u28 28) u68 68),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2544 121),Z3644⟩,⟨⟨(R u7 Z720 7),(R Z6028 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1856 116),(R Z6972 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u62 Z2777 62),Z3877⟩,⟨⟨Z1077,Z6252,Z1077,Z1077⟩,⟨Z2151,(R Z7527 u28 28),Z2151,Z2151⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1387,(R Z6552 u28 28),Z1387,Z1387⟩,⟨(R u126 Z2380 126),Z7829,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩,⟨⟨(R Z491 u90 90),Z5788,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z6829 u28 28) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2602 116),Z3713⟩,⟨⟨(R u1 Z823 1),Z6076,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z7118 u28 28),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R Z2849 u56 56),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z1118,(R Z6362 u28 28),Z1118,Z1118⟩,⟨Z2188,(R Z7589 u28 28),Z2188,Z2188⟩,(R u121 Z3055 121),(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5655 u38 38) u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6614,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2425,Z3505⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5954 u68 68),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R Z1761 u102 102),(R Z6862 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2658,Z3782⟩,⟨⟨Z909,(R Z6132 u28 28),Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z7217 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2869,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),Z6414,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2247 43),(R Z7648 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 Z3191 62),(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5709 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1588,Z6680,Z1588,Z1588⟩,(R (R Z2480 u16 16) u64 64),Z3568⟩,⟨⟨(R u80 Z679 80),(R (R Z5992 u28 28) u68 68),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1820,Z6892,Z1820,Z1820⟩,Z2729,Z3835⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6196 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 Z2075 120),(R Z7322 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z2950 121),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R Z1203 u20 20),Z6452,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2279,(R Z7744 u28 28),Z2279,Z2279⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5263 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5468,Z35,Z35⟩,⟨Z1358,Z6516,Z1358,Z1358⟩,⟨Z2342,Z7791,Z2342,Z2342⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R (R Z5745 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1649 80),(R Z6798 u68 68),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2551 121),Z3661⟩,⟨⟨(R u80 Z798 80),Z6040,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1871,(R Z6994 u28 28),Z1871,Z1871⟩,(R u126 Z2803 126),Z3881⟩,⟨⟨Z1089,Z6264,Z1089,Z1089⟩,⟨(R Z2160 u58 58),Z7539,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3020 57),(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5603 u38 38) u102 102),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1391,(R Z6566 u28 28),Z1391,Z1391⟩,(R u126 Z2393 126),Z3388⟩,⟨⟨(R u12 Z499 12),Z5827,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1712,(R (R Z6841 u28 28) u68 68),Z1712,Z1712⟩,Z2631,Z3735⟩,⟨⟨(R u65 Z847 65),Z6084,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z7130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2853 120),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z1124,Z6374,Z1124,Z1124⟩,⟨(R u43 Z2200 43),(R Z7593 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3071,(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5662 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6634,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2441,Z3521⟩,⟨⟨Z612,(R Z5962 u68 68),Z612,Z612⟩,⟨Z1765,(R Z6868 u68 68),Z1765,Z1765⟩,(R u116 Z2695 116),Z3789⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6148,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z7244,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R u116 Z2910 116) 120),Z5019⟩,⟨⟨(R u71 Z1158 71),Z6422,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7692 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u126 Z3199 126),Z5221⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5713 u38 38) u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1603 u79 79) u93 93),Z6700,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,(R u80 Z2489 80),Z3589⟩,⟨⟨Z683,(R Z6000 u68 68),Z683,Z683⟩,⟨Z1827,Z6896,Z1827,Z1827⟩,(R Z2740 u61 61),Z3859⟩,⟨⟨(R u29 Z1032 29),Z6210,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7357 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u121 Z2954 121),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z1208 u20 20) u56 56),Z6462,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2289 u107 107),(R Z7750 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3256,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5312,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 Z1223 120),Z6484,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2294 u76 76),(R Z7759 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z370 71),(R (R Z5728 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6720 u68 68),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2507,Z3615⟩,⟨⟨(R u80 Z691 80),(R Z6010 u68 68),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1845,Z6905,Z1845,Z1845⟩,Z2761,Z3864⟩,⟨⟨Z1056,Z6220,Z1056,Z1056⟩,⟨(R u121 Z2119 121),Z7508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2959 121),(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1373,(R Z6534 u28 28),Z1373,Z1373⟩,⟨(R u62 Z2351 62),Z7808,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3359⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5761,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u1 Z1672 1),(R (R Z6808 u28 28) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2584 u52 52) u58 58),Z3689⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z6056,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R Z1897 u5 5),Z7033,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2825,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1106,Z6284,Z1106,Z1106⟩,⟨Z2173,Z7557,Z2173,Z2173⟩,(R u57 Z3031 57),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5615,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6584,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u43 Z2406 43),Z3446⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5837,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1741,(R Z6848 u68 68),Z1741,Z1741⟩,(R u116 Z2643 116),Z3759⟩,⟨⟨(R u65 Z856 65),Z6114,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z7154,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2858 120),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z1129,Z6400,Z1129,Z1129⟩,⟨(R u43 Z2210 43),Z7608,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u116 Z3105 116),(R (R Z5174 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5680,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1557 29),Z6652,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2453 u79 79) u107 107),Z3546⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5976 u68 68),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6884,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u120 (R u116 Z2704 116) 120),Z3821⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6178,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z2052 u38 38),(R Z7254 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6432,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,(R Z7733 u28 28),Z2256,Z2256⟩,(R u126 Z3208 126),Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5454 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1276 121),Z6498,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z7767 u28 28),Z2313,Z2313⟩,Z3320⟩,⟨⟨(R u65 Z415 65),(R (R Z5733 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1635 80),(R Z6744 u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u121 Z2538 121),Z3635⟩,⟨⟨Z703,(R Z6018 u68 68),Z703,Z703⟩,⟨(R u116 Z1850 116),Z6955,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2770,Z3874⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6240,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2141,(R Z7523 u28 28),Z2141,Z2141⟩,(R u121 Z2963 121),(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5587 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1381,(R Z6544 u28 28),Z1381,Z1381⟩,⟨(R u62 Z2364 62),Z7824,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3376⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5772,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z6814 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2590 116),Z3696⟩,⟨⟨Z811,(R Z6064 u28 28),Z811,Z811⟩,⟨(R (R Z1919 u69 69) u102 102),Z7091,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,Z2842,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z1112,Z6354,Z1112,Z1112⟩,⟨Z2185,(R Z7578 u28 28),Z2185,Z2185⟩,(R u121 Z3045 121),(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z5639,Z290,Z290⟩,⟨(R u29 Z1461 29),Z6602,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u43 Z2413 43),Z3498⟩,⟨⟨(R u12 Z550 12),Z5852,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1758,(R Z6856 u68 68),Z1758,Z1758⟩,(R u116 Z2647 116),Z3776⟩,⟨⟨(R u26 Z882 26),Z6126,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),Z7204,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2865,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u7 Z1139 7),Z6408,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2244 43),(R Z7633 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨Z334,Z5692,Z334,Z334⟩,⟨(R u29 Z1569 29),Z6672,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2475 u64 64),Z3563⟩,⟨⟨Z652,(R Z5986 u68 68),Z652,Z652⟩,⟨(R (R Z1817 u67 67) u107 107),Z6889,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2719,Z3825⟩,⟨⟨Z958,Z6190,Z958,Z958⟩,⟨(R u120 Z2062 120),Z7274,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2945 57),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),Z6440,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2260 12),(R Z7741 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3231,(R (R Z5260 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5460 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6510,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z7777,Z2332,Z2332⟩,Z3328⟩,⟨⟨(R u65 Z424 65),(R (R Z5738 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1643,(R Z6794 u68 68),Z1643,Z1643⟩,(R u121 Z2547 121),Z3645⟩,⟨⟨(R u7 Z722 7),Z6030,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1858 116),Z6978,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u62 Z2781 62),Z3878⟩,⟨⟨Z1079,(R Z6254 u28 28),Z1079,Z1079⟩,⟨Z2154,(R Z7528 u28 28),Z2154,Z2154⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5598 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,(R Z6554 u28 28),Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z7843,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3384⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5817,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z6835 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2611,Z3715⟩,⟨⟨(R u65 Z840 65),Z6078,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u69 69),Z7124,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2850 u56 56),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨Z1119,(R Z6364 u28 28),Z1119,Z1119⟩,⟨(R u43 Z2194 43),(R Z7590 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R u121 Z3057 121),(R (R Z5156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5657 u38 38) u102 102),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u126 Z1541 126),Z6620,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2429,Z3506⟩,⟨⟨Z599,(R Z5956 u68 68),Z599,Z599⟩,⟨Z1762,(R Z6864 u68 68),Z1762,Z1762⟩,Z2665,Z3783⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6136,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z7227,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2877,Z5013⟩,⟨⟨(R u7 Z1146 7),Z6416,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2248 43),Z7656,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5710 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1597,Z6686,Z1597,Z1597⟩,(R u80 Z2484 80),Z3569⟩,⟨⟨(R u80 Z680 80),(R Z5994 u68 68),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1822,Z6893,Z1822,Z1822⟩,Z2731,Z3840⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6198,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u120 Z2076 120),Z7349,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2951 121),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z6454 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2280,(R Z7745 u28 28),Z2280,Z2280⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5264 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5487,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6518,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2344,Z7793,Z2344,Z2344⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R (R Z5746 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1654 u128 128),(R Z6799 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2556,Z3663⟩,⟨⟨(R u80 Z799 80),Z6046,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1885,(R Z6996 u28 28),Z1885,Z1885⟩,(R u126 Z2807 126),Z3882⟩,⟨⟨(R Z1098 u30 30),Z6268,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u58 58),Z7542,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5604 u38 38) u102 102),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1392,(R Z6568 u28 28),Z1392,Z1392⟩,(R Z2396 u102 102),Z3390⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z5828,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1726,(R (R Z6842 u28 28) u68 68),Z1726,Z1726⟩,Z2632,Z3737⟩,⟨⟨(R u65 Z849 65),Z6086,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z7132 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2854 120),Z4960⟩,⟨⟨Z1125,Z6378,Z1125,Z1125⟩,⟨(R u43 Z2202 43),(R Z7594 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1553,Z6636,Z1553,Z1553⟩,(R (R Z2449 u79 79) u107 107),Z3524⟩,⟨⟨(R u29 Z615 29),(R Z5964 u68 68),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u43 Z1767 43),(R Z6874 u68 68),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u120 (R u116 Z2697 116) 120),Z3803⟩,⟨⟨(R Z915 u90 90),Z6152,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R Z7248 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2911 116) 120),Z5020⟩,⟨⟨(R u71 Z1161 71),Z6424,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7693 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u126 Z3204 126),(R (R Z5236 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5715 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1605 u79 79) u93 93),Z6708,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R u80 Z2493 80),Z3591⟩,⟨⟨Z684,(R Z6002 u68 68),Z684,Z684⟩,⟨Z1829,Z6897,Z1829,Z1829⟩,(R Z2741 u61 61),Z3860⟩,⟨⟨(R u29 Z1038 29),Z6212,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u57 Z2089 57),(R Z7358 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z1210,Z6464,Z1210,Z1210⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7751 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3257,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5432 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 Z1224 120),Z6492,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,(R Z7760 u28 28),Z2295,Z2295⟩,Z3317⟩,⟨⟨Z387,(R (R Z5730 u38 38) u102 102),Z387,Z387⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z6721 u28 28) u68 68),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z2509 57),Z3616⟩,⟨⟨(R u80 Z692 80),(R Z6012 u68 68),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1846,Z6906,Z1846,Z1846⟩,Z2766,Z3866⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6222,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u121 Z2126 121),(R Z7512 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2960 121),(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1375,(R Z6536 u28 28),Z1375,Z1375⟩,⟨(R u62 Z2354 62),Z7812,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3372⟩,⟨⟨(R u26 Z459 26),Z5767,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1689 65),(R Z6810 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2585 u58 58),Z3690⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z6058,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1909,(R Z7043 u28 28),Z1909,Z1909⟩,Z2836,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z1107,Z6292,Z1107,Z1107⟩,⟨Z2175,Z7561,Z2175,Z2175⟩,(R u57 (R u43 Z3032 43) 57),(R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5627,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6586,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u43 Z2407 43),Z3449⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5842,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1746,(R Z6849 u68 68),Z1746,Z1746⟩,(R u116 Z2644 116),Z3760⟩,⟨⟨Z859,Z6118,Z859,Z859⟩,⟨(R u7 Z1995 7),Z7167,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2859 120),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u7 Z1132 7),Z6402,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2212 43),Z7613,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u116 Z3106 116),(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5685,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1560,Z6656,Z1560,Z1560⟩,Z2454,Z3547⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5978 u68 68),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1814 u67 67),Z6885,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u116 Z2706 116),Z3822⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6182,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7256 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R u120 Z2928 120) u128 128),(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u71 Z1171 71),Z6434,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2257 12),(R Z7734 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u126 Z3209 126),Z5256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5457 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1277 121),Z6500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u61 61),Z7769,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R (R Z5734 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1637,(R (R Z6754 u28 28) u68 68),Z1637,Z1637⟩,(R u121 Z2541 121),Z3641⟩,⟨⟨(R u7 Z716 7),(R Z6020 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1852 116),(R Z6961 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2771,Z3875⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z6244,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z2143,(R Z7524 u28 28),Z2143,Z2143⟩,(R u121 Z2964 121),(R (R Z5123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5588,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1384,(R Z6548 u28 28),Z1384,Z1384⟩,⟨(R u62 Z2367 62),Z7826,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3378⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5773,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z6818 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2598 116),Z3708⟩,⟨⟨(R u1 Z814 1),Z6068,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7097 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,Z2843,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1113,Z6356,Z1113,Z1113⟩,⟨Z2186,Z7584,Z2186,Z2186⟩,(R u121 Z3046 121),(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5652,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6606,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,Z2415,Z3500⟩,⟨⟨(R u12 Z555 12),Z5858,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1759 u102 102),(R Z6858 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u116 Z2648 116),Z3778⟩,⟨⟨(R Z887 u20 20),Z6128,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2010 71),(R Z7205 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2866,(R (R Z5008 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z6410 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2245 43),Z7639,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5701,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1584,Z6674,Z1584,Z1584⟩,(R (R Z2477 u16 16) u64 64),Z3564⟩,⟨⟨Z657,(R Z5988 u68 68),Z657,Z657⟩,⟨Z1818,Z6890,Z1818,Z1818⟩,Z2722,Z3830⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6192,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u120 Z2064 120),Z7283,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1177,Z6448,Z1177,Z1177⟩,⟨(R u12 Z2261 12),(R Z7742 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5261 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5463 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6512,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z7778,Z2334,Z2334⟩,Z3333⟩,⟨⟨(R u65 Z427 65),(R (R Z5739 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1644 80),(R Z6795 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u121 Z2548 121),Z3649⟩,⟨⟨(R u7 Z723 7),Z6032,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1861 116),(R Z6982 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u62 Z2790 62),Z3879⟩,⟨⟨Z1082,(R Z6256 u28 28),Z1082,Z1082⟩,⟨(R Z2157 u58 58),(R Z7530 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3018,(R (R Z5131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5600 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z6558 u28 28),Z1389,Z1389⟩,(R u126 Z2386 126),Z3385⟩,⟨⟨Z493,Z5821,Z493,Z493⟩,⟨(R u65 Z1704 65),(R (R Z6839 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3722⟩,⟨⟨(R u65 Z843 65),Z6080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z7128 u28 28),Z1977,Z1977⟩,Z2851,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨Z1121,Z6368,Z1121,Z1121⟩,⟨(R u43 Z2196 43),(R Z7591 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R u121 Z3059 121),(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5659 u38 38) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u126 Z1542 126),Z6626,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2430,Z3517⟩,⟨⟨Z606,(R Z5958 u68 68),Z606,Z606⟩,⟨(R Z1763 u102 102),(R Z6865 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 (R u116 Z2693 116) 120),Z3784⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6138,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z7234,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R u116 Z2905 116) 120),Z5015⟩,⟨⟨(R u7 Z1148 7),Z6418,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7669,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u126 Z3197 126),(R (R Z5189 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5711 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1600 u79 79) u93 93),Z6688,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2485,Z3570⟩,⟨⟨(R u80 Z681 80),(R Z5996 u68 68),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1823,Z6894,Z1823,Z1823⟩,Z2732,Z3854⟩,⟨⟨(R Z969 u67 67),Z6200,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2078 u102 102),(R Z7354 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z2952 121),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R Z1206 u56 56),(R Z6456 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2282,(R Z7748 u28 28),Z2282,Z2282⟩,Z3254,(R (R Z5266 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1368,Z6522,Z1368,Z1368⟩,⟨Z2345,Z7798,Z2345,Z2345⟩,Z3352⟩,⟨⟨Z436,(R (R Z5748 u38 38) u102 102),Z436,Z436⟩,⟨Z1659,(R Z6801 u68 68),Z1659,Z1659⟩,Z2560,Z3665⟩,⟨⟨(R u80 Z800 80),Z6048,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z6997 u28 28),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u126 (R u120 Z2809 120) 126),Z3883⟩,⟨⟨Z1103,Z6272,Z1103,Z1103⟩,⟨Z2164,Z7547,Z2164,Z2164⟩,(R u57 Z3022 57),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5606 u38 38) u102 102),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1393,Z6572,Z1393,Z1393⟩,Z2401,Z3433⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5830,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1734 u38 38),(R (R Z6843 u28 28) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2634 u52 52),Z3754⟩,⟨⟨(R u65 Z851 65),Z6092,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z7133 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2855 120),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z1126,Z6380,Z1126,Z1126⟩,⟨(R u43 Z2206 43),(R Z7596 u28 28),(R u43 Z2206 43),(R u43 Z2206 43)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u29 Z1554 29),Z6638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2450 u79 79) u107 107),Z3525⟩,⟨⟨(R u29 Z618 29),(R Z5966 u68 68),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u43 Z1773 43),(R Z6875 u68 68),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 (R u116 Z2698 116) 120),Z3805⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6160,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7250 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2914 120),Z5047⟩,⟨⟨(R u71 Z1163 71),Z6426,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z7701,Z2253,Z2253⟩,(R u126 Z3205 126),Z5241⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5716 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1606,(R Z6713 u68 68),Z1606,Z1606⟩,(R u80 Z2495 80),Z3593⟩,⟨⟨Z686,(R Z6004 u68 68),Z686,Z686⟩,⟨Z1831,Z6898,Z1831,Z1831⟩,Z2755,Z3861⟩,⟨⟨(R u29 Z1041 29),Z6214,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7491 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u121 Z2956 121),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u120 Z1212 120),Z6468,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7753 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R Z3258 u128 128),Z5306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 Z1228 120),(R Z6494 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2304,(R Z7763 u28 28),Z2304,Z2304⟩,Z3318⟩,⟨⟨(R u1 Z392 1),(R (R Z5731 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1633,(R Z6727 u68 68),Z1633,Z1633⟩,(R u57 Z2512 57),Z3619⟩,⟨⟨(R u80 Z693 80),(R Z6014 u68 68),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u116 Z1847 116),Z6913,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2767,Z3868⟩,⟨⟨(R Z1072 u69 69),Z6224,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2128 121),Z7517,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121),(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5502,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1376,(R Z6538 u28 28),Z1376,Z1376⟩,⟨(R u62 Z2358 62),Z7814,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3373⟩,⟨⟨Z473,Z5768,Z473,Z473⟩,⟨(R u65 Z1692 65),(R Z6811 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2586 u52 52) u58 58),Z3691⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z6060,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1911,Z7049,Z1911,Z1911⟩,Z2837,(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1108,Z6350,Z1108,Z1108⟩,⟨Z2177,(R Z7568 u28 28),Z2177,Z2177⟩,(R u57 Z3033 57),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5632,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6592,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u43 Z2408 43),Z3454⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5845,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1752,(R Z6851 u68 68),Z1752,Z1752⟩,(R u116 Z2645 116),Z3762⟩,⟨⟨Z864,Z6120,Z864,Z864⟩,⟨(R u7 Z1996 7),Z7184,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2860 120),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u7 Z1135 7),Z6404,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z7614,Z2242,Z2242⟩,(R u116 Z3117 116),(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5686,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1563,Z6658,Z1563,Z1563⟩,Z2456,Z3550⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5980 u68 68),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6887,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u120 (R u116 Z2709 116) 120),Z3823⟩,⟨⟨(R Z943 u3 3),Z6184,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z2054 u38 38) u56 56),Z7261,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u57 Z2939 57),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z6436,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2258 12),(R Z7736 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R (R u126 Z3210 126) u128 128),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5458 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6506,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2323,Z7771,Z2323,Z2323⟩,Z3322⟩,⟨⟨(R u65 Z421 65),(R (R Z5736 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1638 80),(R Z6760 u68 68),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2542 121),Z3642⟩,⟨⟨(R u7 Z719 7),(R Z6026 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1855,Z6967,Z1855,Z1855⟩,Z2772,Z3876⟩,⟨⟨Z1076,Z6248,Z1076,Z1076⟩,⟨Z2145,(R Z7526 u28 28),Z2145,Z2145⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1386,(R Z6550 u28 28),Z1386,Z1386⟩,⟨(R u126 Z2377 126),Z7827,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5777,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z6825 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2599 116),Z3710⟩,⟨⟨(R u1 Z817 1),Z6070,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1921 u69 69) u102 102),Z7114,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R Z2848 u56 56),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨Z1114,Z6358,Z1114,Z1114⟩,⟨Z2187,(R Z7588 u28 28),Z2187,Z2187⟩,(R u121 Z3048 121),(R (R Z5153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5653 u38 38) u102 102),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6610,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,Z2417,Z3501⟩,⟨⟨(R u12 Z561 12),Z5864,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1760 u102 102),(R Z6859 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u116 Z2649 116),Z3780⟩,⟨⟨Z897,(R Z6130 u28 28),Z897,Z897⟩,⟨(R u71 Z2012 71),Z7211,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2868,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R Z6412 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7647 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1586,Z6678,Z1586,Z1586⟩,(R (R Z2478 u16 16) u64 64),Z3566⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5990 u28 28) u68 68),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1819,(R Z6891 u28 28),Z1819,Z1819⟩,Z2723,Z3833⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6194 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 Z2073 120),Z7287,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2949 121),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z1182,Z6450,Z1182,Z1182⟩,⟨(R u12 Z2262 12),(R Z7743 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5262 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5467,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1341,Z6514,Z1341,Z1341⟩,⟨Z2336,Z7787,Z2336,Z2336⟩,Z3337⟩,⟨⟨(R u65 Z428 65),(R (R Z5741 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1646 80),(R (R Z6796 u28 28) u68 68),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u121 Z2550 121),Z3651⟩,⟨⟨(R u7 Z725 7),Z6036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1866 u68 68),Z6988,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u126 (R u120 Z2800 120) 126),Z3880⟩,⟨⟨Z1088,Z6260,Z1088,Z1088⟩,⟨(R Z2159 u58 58),Z7535,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u57 Z3019 57),(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5601 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R Z6560 u28 28),Z1390,Z1390⟩,(R u126 Z2390 126),Z3386⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z5822,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨Z1706,(R (R Z6840 u28 28) u68 68),Z1706,Z1706⟩,Z2626,Z3733⟩,⟨⟨(R u65 Z845 65),Z6082,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),(R Z7129 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2852 120),Z4927⟩,⟨⟨Z1123,Z6370,Z1123,Z1123⟩,⟨(R u43 Z2198 43),(R Z7592 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R Z3069 u107 107),(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5661 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1546 126),Z6632,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2435,Z3519⟩,⟨⟨(R u29 Z609 29),(R Z5960 u68 68),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1764 u102 102),(R Z6866 u68 68),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u116 Z2694 116),Z3787⟩,⟨⟨(R Z913 u84 84),Z6144,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7238 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2908 120),Z5017⟩,⟨⟨(R u7 Z1149 7),Z6420,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2250 43),(R Z7688 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 Z3198 126),(R (R Z5211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5712 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1602 u79 79) u93 93),Z6690,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R u80 Z2487 80),Z3572⟩,⟨⟨(R u80 Z682 80),(R Z5998 u68 68),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1825,Z6895,Z1825,Z1825⟩,Z2735,Z3858⟩,⟨⟨Z1023,Z6208,Z1023,Z1023⟩,⟨Z2083,(R Z7355 u28 28),Z2083,Z2083⟩,(R u121 Z2953 121),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z6460,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2285,(R Z7749 u28 28),Z2285,Z2285⟩,Z3255,(R (R Z5267 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1369,Z6524,Z1369,Z1369⟩,⟨Z2346,Z7799,Z2346,Z2346⟩,Z3353⟩,⟨⟨Z440,(R (R Z5749 u38 38) u102 102),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z6802 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2581 u52 52) u58 58),Z3666⟩,⟨⟨(R u80 Z804 80),Z6052,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1894 u5 5) u38 38),Z7018,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u126 (R u120 Z2813 120) 126),Z3885⟩,⟨⟨Z1104,Z6276,Z1104,Z1104⟩,⟨Z2166,Z7548,Z2166,Z2166⟩,(R u57 Z3029 57),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5607 u38 38) u102 102),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1427,Z6576,Z1427,Z1427⟩,(R u43 Z2402 43),Z3441⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5831,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1735 u38 38),(R (R Z6844 u28 28) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2640 116),Z3756⟩,⟨⟨(R u65 Z853 65),Z6100,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z7134 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2856 120),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z1127,Z6382,Z1127,Z1127⟩,⟨(R u43 Z2207 43),Z7601,(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5670,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u29 Z1555 29),Z6642,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2451 u79 79),Z3531⟩,⟨⟨(R Z621 u5 5),(R Z5968 u68 68),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u43 Z1779 43),(R Z6878 u68 68),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u116 Z2700 116),Z3806⟩,⟨⟨Z917,Z6168,Z917,Z917⟩,⟨Z2024,(R Z7252 u28 28),Z2024,Z2024⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),Z6428,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z7714,Z2254,Z2254⟩,(R u126 Z3206 126),Z5243⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5725 u38 38) u102 102),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6717 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u80 Z2498 80),Z3596⟩,⟨⟨(R u80 Z689 80),(R Z6006 u68 68),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1833,Z6900,Z1833,Z1833⟩,Z2757,Z3862⟩,⟨⟨(R Z1046 u5 5),Z6216,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u121 Z2115 121),Z7497,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2957 121),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u120 Z1217 120),Z6472,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7754 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R Z3259 u128 128),Z5308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27867 ok27867)
