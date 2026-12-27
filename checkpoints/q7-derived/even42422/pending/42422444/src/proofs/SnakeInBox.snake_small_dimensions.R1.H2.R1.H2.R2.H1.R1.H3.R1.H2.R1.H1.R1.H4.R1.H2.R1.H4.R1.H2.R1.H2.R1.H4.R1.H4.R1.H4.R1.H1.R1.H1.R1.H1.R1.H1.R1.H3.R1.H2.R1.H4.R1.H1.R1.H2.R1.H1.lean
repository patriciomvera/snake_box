import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 7674755369545411149892) (lf 57349)) (node (lf 14966579355) (lf 954848888547246108) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 8265006138411358617658) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024035) (lf 7231799291609604079624) (lf 6913024035) (lf 6913024035))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 12482838586) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528713) (lf 126450683002952) (lf 4899528713) (lf 4899528713)) (node (lf 15570960560) (lf 7010438364923710062604) (lf 15570960560) (lf 15570960560))) (node (node (lf 11879587985) (lf 94564711235595) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879504) (lf 9371783753541599313964) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 1103486371437723656) (lf 14295916691) (lf 14295916691)) (node (lf 16376365244) (lf 8191246162823429537812) (lf 16376365244) (lf 16376365244))) (node (node (lf 50031738724379) (lf 139646433148939) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 116554004594740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 134702523777060) (lf 6510321755) (lf 6510321755)) (node (lf 3326241) (lf 7674737337554715590692) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 85768618557468) (lf 12953329823) (lf 12953329823)) (node (lf 5033730115) (lf 9371900854828492554298) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 738665113061720072) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6346382602072256233604) (lf 85767678558219) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550758563) (lf 14227767368) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1008922871206690900) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 7674566187574735667212) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 837769590141796363) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 8043735273822407524396) (lf 3959840787) (lf 3959840787)) (node (lf 5839151175) (lf 134702523580428) (lf 5839151175) (lf 5839151175)) (node (lf 3285391) (lf 8560181045397803286550) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 1144037459110920244) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329564) (lf 134701315375142) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457325) (lf 7305766428382346068006) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 116559775957036) (lf 6644097059) (lf 6644097059)) (node (lf 55530236715075) (lf 1008911876090298432) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076843046387410583718) (lf 7305766411889671651336) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 12886040640) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 819286) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 123152013983830) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7231979437793722482700) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 1116994970222805003) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 1116987273641754668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967253) (lf 1103492969312894996) (lf 8120967253) (lf 8120967253)) (node (lf 3260685) (lf 8191246166121964421146) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 774704904525938716) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 864791190724673590) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 1103503967650562116) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522871) (lf 7305793455477668479024) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 819252) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 8486511185782886891584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15168258218) (lf 5534689831825006821388) (lf 15168258218) (lf 15168258218))) (node (node (lf 2214731789) (lf 15436144742) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1144037459110953056) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 7305604288900155785236) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659209) (lf 126453166161992) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 1116994970222805044) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 1103489671180615706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162395) (lf 8191291205416773091360) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 7084369465202851627036) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866527) (lf 100062269718582) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332555735073) (lf 5903588682303826657288) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457347) (lf 7305793463174249873470) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548869) (lf 3391829) (lf 8560226107782356140102) (lf 548869)) (node (lf 8191210140627843104918) (lf 85768618442780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 954865381221662778) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859747) (lf 5903651732698609958920) (lf 1859747) (lf 1859747))) (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 1035927981531652230) (lf 12483067962) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028805) (lf 119853479051336) (lf 7047028805) (lf 7047028805)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 100059182432267) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 864785693166534700) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1103496267042521096) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 7305631311597431685142) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590831888008332066826) (lf 119856096378970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399648923) (lf 1117009263874179124) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 891802894427799588) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 8191291207615796346916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 8486484144393913319452) (lf 15100813469) (lf 15100813469)) (node (lf 13356277955) (lf 981886980059775034) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 6494019600652427411464) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 85768618082315) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 819272) (lf 26941055131661) (lf 26941055131661)) (node (lf 5033730061) (lf 981901273710936148) (lf 5033730061) (lf 5033730061)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 981884780365135883) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 6376054807) (lf 1103496267310956556) (lf 6376054807) (lf 6376054807)) (node (lf 3449251) (lf 7453205266386399789082) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 1144050653250650164) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 134703329247300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 7305793449980110340134) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 11543543852) (lf 12013838499) (lf 12013838499)) (node (lf 6778691653) (lf 8265096213702441074752) (lf 6778691653) (lf 6778691653)) (node (lf 66527500755045) (lf 7305793433487435923464) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 1138760) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 123159932829786) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 126450683117654) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 7305793435686459179020) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 105558888153099) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 864791188308672564) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956272724) (lf 1103469879702585366) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3260687) (lf 7674593220167616217120) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 837755296490618908) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 981884780365283382) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708908190) (lf 1103503967784779846) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 891817192172601406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 11544076450) (lf 102266795671606) (lf 11544076450) (lf 11544076450)) (node (lf 1035941177349128326) (lf 1144019866924908608) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 892973) (lf 6124985642184786214924) (lf 892973) (lf 892973))) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 954857684640104492) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 9372063008604333998182) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521933496) (lf 7305631310497920057364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376969) (lf 981901276328181844) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1008911876090232884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 1103472079396962336) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 9371765730346996776988) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751548590) (lf 8265123229802647207990) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025212065) (lf 7231754255613330292744) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260743) (lf 7674737351848366751806) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 1044957166723465310) (lf 286739)) (node (lf 53330676293661) (lf 8043735265026314502172) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 102261292859450) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162274341) (lf 7674566185375712411656) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1663115) (lf 85765396856839) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 116561118134336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416009) (lf 123152013983816) (lf 5436416009) (lf 5436416009)) (node (lf 1007667) (lf 7305604284502109274124) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 116553870114823) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 94563771940908) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785941) (lf 666609718516678668) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204243140798) (lf 936849887629803542) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407194837147) (lf 123152013983755) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 126450683002932) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 1103503965503078436) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 882806693175001126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 9371954881531346681884) (lf 12953329809) (lf 12953329809)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 7305703361494888349704) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 90119) (lf 1144000075715018763) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 14227783764) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241787917) (lf 9150593983432754987092) (lf 6241787917) (lf 6241787917)) (node (lf 991349) (lf 7010528436916257636364) (lf 991349) (lf 991349))) (node (node (lf 10182836931262867980292) (lf 102259413696523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461703204) (lf 1144008871808516140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038389123694614) (lf 1103466581033435156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 8191102050933888303130) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 10469802012) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356244527) (lf 837769592020877366) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 134705074077790) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 8560289140584953397286) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 981890277923536960) (lf 116561454579844) (lf 116561454579844)) (node (lf 1621353597059760200) (lf 882780301137838088) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1433735) (lf 704523) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 139652607492186) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 1144050653250650198) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 8191264172823892541452) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 1116998268757737483) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189267) (lf 1103489670912180246) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195157) (lf 8191210140623480274976) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 85767678754844) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372703) (lf 1116992771199664182) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915530023070) (lf 1103509465611436106) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309887) (lf 936856486981271620) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 11544076420) (lf 12214517814) (lf 11544076420) (lf 11544076420)) (node (lf 44535120453701) (lf 1008922871206674504) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 7010429357724455305228) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5436219409) (lf 837764092583575563) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 819749695013699628) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 7305703368091958116372) (lf 1007675) (lf 1007675))) (node (node (lf 12416458889) (lf 1144030862041055243) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184567) (lf 116553870278708) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 1103490771094913056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 999900283352629284) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 8043618171436002656284) (lf 6375596055) (lf 6375596055)) (node (lf 9371806279240076607646) (lf 9150593966940080570422) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709958095008) (lf 5903624711100845686792) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195211) (lf 8191291221909447508030) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225552) (lf 9150539909450900865052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869299194036617376) (lf 8043735281518988918842) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678076771388835266596) (lf 7305649318299359805448) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3020136461) (lf 864776894657298443) (lf 3020136461) (lf 3020136461)) (node (lf 11745468587) (lf 12885721152) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 136347495727176) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 693631315811188748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 6711312395) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1035922479140896812) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 1103466580496564236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 8560145016600784257046) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 139646433263627) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1035947767908483124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853149) (lf 134702523793446) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9372062984415078187066) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 1138740) (lf 647199) (lf 647199)) (node (lf 11068532859376786243596) (lf 136353669906516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124504285802479628) (lf 9372062998708729348180) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2040053) (lf 828759097855049740) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 981886982677020730) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1008900881242652716) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 134702523645972) (lf 6510272585) (lf 6510272585)) (node (lf 3326217) (lf 882806692369694746) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875768844) (lf 6862963500321660567580) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823350956079) (lf 864791188845625398) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658223678075989245982) (lf 1103509464806129726) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359031) (lf 7305793452179133595690) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 14227767348) (lf 1351717) (lf 1351717)) (node (lf 43435608825923) (lf 1144019866924793920) (lf 43435608825923) (lf 43435608825923)) (node (lf 15235375275) (lf 891787500392595464) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695919) (lf 819207) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 139653010145376) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1035947767908565082) (lf 14966989007) (lf 14966989007)) (node (lf 17114783975) (lf 7674521155976508391444) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 119852807815179) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 102259413696564) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1103509462121775126) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 8191237162221244547104) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 1035913683047710748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911309487) (lf 954863183272247350) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338129) (lf 1103509466953613406) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 999907981276201030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416071) (lf 1144030862041055304) (lf 5436416071) (lf 5436416071)) (node (lf 15638077617) (lf 7674512144379207122956) (lf 15638077617) (lf 15638077617))) (node (node (lf 14026940557) (lf 94563771711499) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 7822257251347178405932) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 738665113934135304) (lf 5839151123) (lf 5839151123)) (node (lf 1711434936395595868) (lf 7305793440084505690132) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165137297544) (lf 6711590923) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 6711476276) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 1103509462792863776) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 7305766427282834440228) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 864776895194464284) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 864793387868880954) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 7674737355146901635140) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 8191291225207982391364) (lf 90117)) (node (lf 12819095703) (lf 85767678918684) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421857) (lf 864793389747929146) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892579) (lf 7305586267904576503816) (lf 1892579) (lf 1892579))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 819750800901554310) (lf 116560715481146) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 136347495612488) (lf 57729259986953) (lf 57729259986953)) (node (lf 15570960560) (lf 7674521151578461880332) (lf 15570960560) (lf 15570960560))) (node (node (lf 14027071633) (lf 94567328940076) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 864785691287486508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 1103489669972656136) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 7674755343157132083220) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104749883086422042) (lf 981901273039798324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869909) (lf 1103486373316771876) (lf 6241869909) (lf 6241869909)) (node (lf 3309861) (lf 8191246171619522560036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 15100813471) (lf 1116978477548617756) (lf 15100813471) (lf 15100813471)) (node (lf 5570601027) (lf 102261292974138) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 828753600028393480) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 702640716170477700) (lf 981870486713761803) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6862972516324592599178) (lf 704584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 116554944135252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 828752500785184780) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 8265096202707324796972) (lf 12550856883) (lf 12550856883)) (node (lf 5839151127) (lf 1103486371706159116) (lf 5839151127) (lf 5839151127)) (node (lf 3293443) (lf 828750302701420570) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539877081226) (lf 102265050841116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 126450683117620) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1103489672254357546) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 8191210143922015158310) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 11543429164) (lf 3422904355) (lf 3422904355)) (node (lf 5704851525) (lf 105559827742784) (lf 5704851525) (lf 5704851525)) (node (lf 1108013067185733798) (lf 7674701293364533772296) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1302673) (lf 589831) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 15435874390) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 1035951066443415638) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7305766414088694906892) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1144016568389681163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 1144008871808630828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120868937) (lf 1103496267847827476) (lf 8120868937) (lf 8120868937)) (node (lf 3162383) (lf 999883787054333978) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 8486276978811053899804) (lf 103914386186389) (lf 103914386186389)) (node (lf 96114251527134608588390430) (lf 9150449851752004452406) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 1103509465208782916) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359035) (lf 7674728336952530599984) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 15435874356) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15168258218) (lf 5682263784414951669772) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 9371981940512506298464) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456441) (lf 7674539170375017906196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376981) (lf 116557292945492) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 1144016568389681204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1103492969715548186) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833775) (lf 1035927976699150390) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510223393) (lf 6051162634893771505672) (lf 6510223393) (lf 6510223393)) (node (lf 3162439) (lf 7674728344649111994430) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 8560289158177139441734) (lf 155659)) (node (lf 1318945) (lf 1035913683047874588) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 102260353335354) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139264549) (lf 7305604282303086018568) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 136351925076026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 1035947767908483144) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 102258474123275) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 8486367059599694495788) (lf 12953460911) (lf 12953460911)) (node (lf 5704818709) (lf 1103503963624030216) (lf 5704818709) (lf 5704818709)) (node (lf 140204310257855) (lf 7674566193072293806102) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590957989897477251082) (lf 1117012563415990362) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399583387) (lf 1144030862041055284) (lf 103916399583387) (lf 103916399583387)) (node (lf 794717) (lf 1103492970386636836) (lf 794717) (lf 794717)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 9371927859933582409756) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 9150566947541339553850) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 7231889363602151653384) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253969) (lf 85771235917852) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 15435874376) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241738765) (lf 9150566961834990714964) (lf 6241738765) (lf 6241738765)) (node (lf 1859763) (lf 7674593209172499939340) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 1008906378532012043) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 1008900880974135340) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 1103509461450686476) (lf 5839052823) (lf 5839052823)) (node (lf 3547567) (lf 7674566195271317061658) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521691) (lf 10469687324) (lf 51129505521691) (lf 51129505521691)) (node (lf 864795044787617948) (lf 7084387493895012302902) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690001951) (lf 134703463465030) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 7674728331454972461094) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 14228693186) (lf 954868680830386240) (lf 14228693186) (lf 14228693186)) (node (lf 57731273498697) (lf 7674728314962298044424) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 14227767307) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 14630551642) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 139646433263702) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 100060390408244) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248285167688) (lf 1103472078725873686) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3293455) (lf 891813892027105312) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 864776894657495068) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1008906378532159542) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621479582) (lf 1103509465343000646) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522875) (lf 936853188446388286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 94569074278532) (lf 105565330604086) (lf 94569074278532) (lf 94569074278532)) (node (lf 126457193447558) (lf 9372062987713613070400) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438291535) (lf 6272559594774731063308) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 17046683659) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 981879282806980652) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751184) (lf 134700510175258) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905574121656) (lf 7674566191972782178324) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10805747849) (lf 1008922873824018516) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 105559827677236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 134702523744288) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 7305703376888051138596) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 7084387479601361141788) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751548574) (lf 981884781036519478) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025113761) (lf 7305541231908302716936) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 8191246185913173721150) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 10625612834976808796176) (lf 8265096193911231774748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305118384) (lf 1035930175722291258) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280644) (lf 6272631650169745866760) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 85765396856843) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 12885606464) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874249) (lf 1035951066443415624) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 116553870114827) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 981879282807144492) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 1103463281961631756) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114579134) (lf 7305766419586253045782) (lf 17114579134) (lf 17114579134))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 136347495612468) (lf 102816351084699) (lf 102816351084699)) (node (lf 761885) (lf 1103509463061299236) (lf 761885) (lf 761885)) (node (lf 3195179) (lf 891813892429758502) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 1144000075715608604) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 855785093397463048) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253963) (lf 11543085067) (lf 253963) (lf 253963)) (node (lf 11068532859376786292772) (lf 123159530176596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7315529741) (lf 9371954912317672259668) (lf 7315529741) (lf 7315529741)) (node (lf 958565) (lf 7453250294686092181516) (lf 958565) (lf 958565))) (node (node (lf 10182981046450943836164) (lf 954865381221548043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703188) (lf 981879283478380588) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510272597) (lf 1103469879568367636) (lf 6510272597) (lf 6510272597)) (node (lf 3227913) (lf 7305676349792728727578) (lf 3227913) (lf 3227913))) (node (node (lf 10477894764999764770828) (lf 126454307012636) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956091) (lf 8264979114614571089974) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 134705745166440) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 999890384124100646) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 12482723892) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 1008911876090413120) (lf 116561454579844) (lf 116561454579844)) (node (lf 1621361843598311496) (lf 7674737322161552801800) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1695879) (lf 14630469643) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 15033204832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 1008926170010091610) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 909804097925365772) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 1008906378532012084) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189211) (lf 1103490770423824406) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227925) (lf 8560145022098342395936) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 981870486713958428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200686117047) (lf 1144014369366540342) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 1103503968455868496) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 999906881764573252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 116554944118856) (lf 4899528773) (lf 4899528773)) (node (lf 1648386740299874350) (lf 7231790286609372577804) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 1103466580228128776) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 7674638249566820237332) (lf 1007725) (lf 1007725))) (node (node (lf 828750302433935496) (lf 119852807929867) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 5771952180) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1103492970118201376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 1044936279626416164) (lf 3473693) (lf 3473693))) (node (node (lf 6375858207) (lf 837755299309240348) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 7010429355525432049672) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 8560289153779092930622) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 10805829789) (lf 9371900838335818137628) (lf 10805829789) (lf 10805829789)) (node (lf 869298094524989600) (lf 8265096210403906191418) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 107598678076773038304034852) (lf 7674584199774221926408) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 80999653353768227677749252) (lf 85766739034123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 126456722931776) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 139646433263688) (lf 6107521091) (lf 6107521091)) (node (lf 2023669) (lf 828750301761896460) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 136347495333899) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1116987273641525292) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 1103469879031496716) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 1144050653250650123) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1144034160575987764) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305045) (lf 101166210834470) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 1044936279760633894) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 102266124582956) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 954868679756546112) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108013067185963206) (lf 999900281473581064) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 647215) (lf 12214255627) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 139652204838996) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285399777292) (lf 119853479051350) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007253) (lf 7305703363693911605260) (lf 2007253) (lf 2007253))) (node (node (lf 10537312389) (lf 102261292744715) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967255) (lf 1103486372243030036) (lf 8120967255) (lf 8120967255)) (node (lf 3178765) (lf 8191210137324945391642) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 774704902646890524) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956063) (lf 7822284278442500816950) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 1103490773510832196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 891813893100847152) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 704564) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 8265123235300205346880) (lf 56630687899719) (lf 56630687899719)) (node (lf 1851594) (lf 8191291192222633558024) (lf 1851594) (lf 1851594))) (node (node (lf 7600842271574581133446) (lf 819211) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 15435874404) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1144034160576069722) (lf 13893198023) (lf 13893198023)) (node (lf 17114783927) (lf 8191029990041315360788) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985488019) (lf 123154362794056) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 954865381221548084) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1103469879971020826) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 1116978477548339228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309471) (lf 9150539923744552026166) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338081) (lf 134705744560232) (lf 6510338081) (lf 6510338081)) (node (lf 3506497) (lf 1044943977549987910) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188989884648439812) (lf 3473789) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 119852807929928) (lf 57729796874311) (lf 57729796874311)) (node (lf 1900752) (lf 8191020978444014092300) (lf 1900752) (lf 1900752))) (node (node (lf 10805715081) (lf 981879282806915079) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 8043618180232095678508) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586627) (lf 1103473177297993736) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 7453367392674450538516) (lf 2007261) (lf 2007261))) (node (node (lf 101165808402568) (lf 9328951382) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638576050203) (lf 126450682888244) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 134700912721952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 8560145024297365651492) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 7822284264148849655836) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 7822284280641524072506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 8191020976244990836744) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 8191246189211708604484) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 8560226106682844512324) (lf 155653)) (node (lf 14966579351) (lf 981870486714122268) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 8486367067296275890234) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 7674521149379438624776) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 12482953274) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 139646433149000) (lf 5436416069) (lf 5436416069)) (node (lf 1007735) (lf 8191029985643268849676) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 1116987273641295883) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430800) (lf 8043645201829859950636) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 8191291198819703324692) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707987) (lf 1008926172627337306) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 1008922871206674484) (lf 105016045559979) (lf 105016045559979)) (node (lf 761947) (lf 1103489671851704356) (lf 761947) (lf 761947)) (node (lf 3162407) (lf 8560181053094384680996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 8265123215508996046876) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 1116994970223034426) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 7231871349203642138632) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774698310208405636) (lf 1008892084880637963) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 14630469704) (lf 1417261) (lf 1417261)) (node (lf 5436432453) (lf 1117009263874195540) (lf 5436432453) (lf 5436432453)) (node (lf 2023635) (lf 828753600296828940) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 954863182198259723) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 954857685714108460) (lf 12282388643) (lf 12282388643)) (node (lf 6376054855) (lf 1103489670241091596) (lf 6376054855) (lf 6376054855)) (node (lf 3318163) (lf 7231844337501482516506) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 136347495727156) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 1103490771766001706) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 8560145025396877279270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 6778593349) (lf 1144019866924679232) (lf 6778593349) (lf 6778593349)) (node (lf 1108012517094375590) (lf 8191210127429340741640) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 1105992) (lf 1433745) (lf 1433745)) (node (lf 103915728511141) (lf 16643981398) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 1117015860944044118) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 105557948629003) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 9371981911925203976236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967241) (lf 1103503964429336596) (lf 8120967241) (lf 8120967241)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230805) (lf 9150359765465805717532) (lf 121506572230805) (lf 121506572230805)) (node (lf 96114251522628260181950494) (lf 954863182198407222) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 134703328641092) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391803) (lf 8560181059691454447664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 16643981364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 9371954901322555981888) (lf 127007486173379) (lf 127007486173379)) (node (lf 893029) (lf 5903624713299868942348) (lf 893029) (lf 893029))) (node (node (lf 5435957261) (lf 15436177510) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 9372063005305799114848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905708437736) (lf 828750302298767380) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10805764233) (lf 116554004594699) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 105557948629044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 1103496268250480666) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 828755800930730020) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 8043600157037493141532) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833759) (lf 1116992771199778870) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600452128) (lf 6272523563778688778248) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211591) (lf 8560172060188781084734) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 999907976310145094) (lf 286731)) (node (lf 35736342749213) (lf 1116978477548503068) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 981886979388538938) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 7231844327605877866504) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1269899) (lf 10469212171) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1117012562409111624) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 7010456379322219577356) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 105557411659787) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 9150449846254446313516) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 1103509461182251016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114775774) (lf 828753600967917590) (lf 17114775774) (lf 17114775774))) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 119852807929908) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 1103496268921569316) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 1008892085149630492) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 9371927876426256826426) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 7305676339897124077576) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 1116978478555529244) (lf 385041) (lf 385041)) (node (lf 59926403964965) (lf 16643981384) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315480589) (lf 9371927890719907987540) (lf 7315480589) (lf 7315480589)) (node (lf 1728691) (lf 8191102043237306908684) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 100062269456395) (lf 46732801187861) (lf 46732801187861)) (node (lf 837769598262853778) (lf 94564711579692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641470487) (lf 134699570544652) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 6272640667264605274138) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 837769591081353270) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 134703731900490) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 8191246172719034187814) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 116561454579844) (lf 9150539929242110165056) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500755017) (lf 8191237149027105013768) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 704519) (lf 1695883) (lf 1695883)) (node (lf 846773498580123812) (lf 126458467762266) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 1117019159478976598) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 8191246158425383026700) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 1008911876090232843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 954863182198259764) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248956272712) (lf 1103473178237517846) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3326223) (lf 936849888300892192) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638229) (lf 85766739230748) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200686117051) (lf 100062269603894) (lf 140200686117051) (lf 140200686117051)) (node (lf 9371954918371161129118) (lf 134703462858822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244351) (lf 891820490707484740) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 11074289796) (lf 12214403126) (lf 11074289796) (lf 11074289796)) (node (lf 126457663250566) (lf 116554004594760) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438291503) (lf 6493920523659648335884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 94561490010123) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1116987273641361452) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507))) (node (node (lf 12416458901) (lf 116554944118795) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 1035933474257109044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1103486373048336416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 882806693040783396) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 837755297430192156) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751483038) (lf 1008906378800791606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709890896033) (lf 5534689829625983565832) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342663) (lf 8560181067388035842110) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 954848889621086236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194305118368) (lf 1116994970222919738) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304280612) (lf 6493992579054663139336) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 24740957921293) (lf 819740897712504843) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994520702000933650442) (lf 119859653066816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7047028745) (lf 1117015860944044104) (lf 7047028745) (lf 7047028745)) (node (lf 811059) (lf 7674539165976971395084) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 5771788299) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1008900880974020652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 666609718919331852) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7674701301061115166742) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 1144037459110920203) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221098) (lf 139646433148980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305051) (lf 134701181157412) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 909828290939273254) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 15101075617) (lf 9372062967922403770396) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 1035930175722520634) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 882806691161735176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 11543863340) (lf 385035) (lf 385035)) (node (lf 11068532859376786292748) (lf 14227898452) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7315431437) (lf 1117009263874310228) (lf 7315431437) (lf 7315431437)) (node (lf 958549) (lf 8191120057635816423436) (lf 958549) (lf 958549))) (node (node (lf 10537312403) (lf 102260353220619) (lf 10537312403) (lf 10537312403)) (node (lf 11363716796102272647188) (lf 8486484153190006341676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839167561) (lf 1103472078591655956) (lf 5839167561) (lf 5839167561)) (node (lf 3260681) (lf 7453250302382673575962) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875817996) (lf 136349911810076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356211743) (lf 837769592960401462) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418639) (lf 1103489673596534846) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506485) (lf 828759099868315690) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 12885426228) (lf 15235113123) (lf 15235113123)) (node (lf 14228693124) (lf 105559827857472) (lf 14228693124) (lf 14228693124)) (node (lf 16712016103) (lf 8191246156226359771144) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 15033491552) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 126458870415456) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 8486511200076538052698) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 999876090472939532) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 116553870278667) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669463) (lf 1116992771199516724) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278171) (lf 1103496267982045206) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162391) (lf 7305793446681575456800) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 1008892084880834588) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200686117039) (lf 954863182332723254) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510338141) (lf 1103509466014089296) (lf 6510338141) (lf 6510338141)) (node (lf 3375425) (lf 107764488454212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259987013) (lf 1035944469373550664) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 7305577262904345001996) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715085) (lf 94562832187403) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 7084387488397454164012) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1103469878763061256) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 7305766418486741418004) (lf 1007709) (lf 1007709))) (node (node (lf 87970997764232) (lf 123154362794070) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711688377) (lf 119852807815220) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 1103496268653133856) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 101166076510244) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 9150422815860589019164) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1144014369366769718) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 7231790284410349322248) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391821) (lf 999903578263633982) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 981870486714236956) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 954865382295502906) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 8191093033839028895752) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 954848888546885639) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774955) (lf 136352327729216) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 1117019159478976584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 7231844329804901122060) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 139646432870411) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 1144008871808401452) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1103472078054785036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 123152013983796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 1103490771497566246) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 101166210727974) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 105558888218688) (lf 1613893) (lf 1613893)) (node (lf 1108013067185963174) (lf 101164197462024) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81605370723245044590002182) (lf 12482723851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 14630469718) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285802430476) (lf 1035947767908483158) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 102263910334522) (lf 14295474325) (lf 14295474325)) (node (lf 11437260579116744491030) (lf 9150593961442522431532) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120885321) (lf 1103489670777962516) (lf 8120885321) (lf 8120885321)) (node (lf 3195149) (lf 7305793443383040573466) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 7822194192156302082076) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 864791189785149494) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 1103492972534120516) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424567) (lf 936849889374634032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 14630469684) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 981890278594658368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1851562) (lf 8560226073697495678984) (lf 1851562) (lf 1851562))) (node (node (lf 1187857) (lf 1138788) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 16643981412) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 9372063002007264231514) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 828747003763834900) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 123154631229512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 981886979388424244) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 1103472078994309146) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 8191246169420499304480) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 1144000075715215388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200551866551) (lf 9371900852629469298742) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 108864000081990) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989885118226438) (lf 3506557) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10847144912193109417990) (lf 139650191573046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 123151745466440) (lf 44535120453641) (lf 44535120453641)) (node (lf 1900720) (lf 8559955859918876213260) (lf 1900720) (lf 1900720))) (node (node (lf 11879456905) (lf 981879282806915083) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 837764095402262572) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 1103475376321282056) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 7674728321559367811092) (lf 2007229) (lf 2007229))) (node (node (lf 101165808386184) (lf 136348502523990) (lf 101165808386184) (lf 101165808386184)) (node (lf 11585104751532957909034) (lf 136347495497780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 1103473179177041956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 7305793448880598712356) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 864776897073512476) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 864793388808405050) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 828744803935240200) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 8560181070686570725444) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 8191291226307494019142) (lf 286725)) (node (lf 14966841503) (lf 1008892084880998428) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 9150449853951027707962) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859779) (lf 8191029983444245594120) (lf 1859779) (lf 1859779))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 1035927981061849222) (lf 123157785346106) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1008926169741606984) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 675616917301673996) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 1144008871808172043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 8265006130714777223212) (lf 106114751783085) (lf 106114751783085)) (node (lf 981901281160872082) (lf 1103492968507588616) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14093884496544902529086) (lf 8560226080294565445652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 119853479051275) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 116554944118836) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869853) (lf 1103490771363348516) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 891802893555384356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 981870487385358364) (lf 12953329821) (lf 12953329821)) (node (lf 97322144410151951708749891) (lf 1144016568389910586) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808365607) (lf 7305658325498614562824) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 774704907479523466) (lf 85768618082311) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131685) (lf 15033172040) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436432397) (lf 1144030862041071700) (lf 5436432397) (lf 5436432397)) (node (lf 2023603) (lf 7010510422517748121612) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 100061329932299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9150539918246993887276) (lf 12282388627) (lf 12282388627)) (node (lf 7986733143) (lf 1103490769752735756) (lf 7986733143) (lf 7986733143)) (node (lf 3350935) (lf 7305631313796454940698) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 10469572636) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 139646433263668) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 134702926594110) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 855775196047982630) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 954868679890862144) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 8560145008904202862600) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 589835) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 17046683734) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1144037459110920278) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 8191210129628363997196) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832446984211) (lf 954868679756480523) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091763) (lf 9372062976718496792620) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054145634376) (lf 134700107415572) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3244303) (lf 7305658338692754096160) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 819740897712701468) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405495) (lf 100061330079798) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621479630) (lf 1103496271203270726) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440955) (lf 882809992917844030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 17046683700) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263053914246) (lf 1035933474257403968) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731785) (lf 16643981319) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 94562832252972) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1144040757645852772) (lf 15101206735) (lf 15101206735)) (node (lf 136905708437688) (lf 7231844334202947633172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416458903) (lf 981901273039798283) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 981890277923356724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 1103509462390210586) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7305676355290286866468) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 819740900799725596) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 1144014369366655030) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 6493884492663606050824) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227975) (lf 882809987951788094) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 1044943972583931974) (lf 548875)) (node (lf 35736342732817) (lf 954848888681562140) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557105825) (lf 1008908577555415098) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 7305631303900850290696) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 774704900767711243) (lf 1400971) (lf 1400971)) (node (lf 25841543503907) (lf 12885491776) (lf 25841543503907) (lf 25841543503907)) (node (lf 7047094345) (lf 1144034160575987784) (lf 7047094345) (lf 7047094345)) (node (lf 1007699) (lf 7231817308207136849932) (lf 1007699) (lf 1007699))) (node (node (lf 5570207763) (lf 4832264203) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 954857684640268332) (lf 12953460909) (lf 12953460909)) (node (lf 121510330785989) (lf 134699302109192) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114775742) (lf 891813891356016662) (lf 17114775742) (lf 17114775742))) (node (node (lf 102815008792731) (lf 1144034160575987723) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 6711590964) (lf 105015911276699) (lf 105015911276699)) (node (lf 761941) (lf 936838890701586468) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 855785095410728998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 9150593952646429409308) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 1008908577824047162) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 7231916385199915925512) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 1116978477548142603) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 17046683720) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436383245) (lf 1008922871475208276) (lf 5436383245) (lf 5436383245)) (node (lf 1108019663920054450) (lf 828755799320117260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801122309) (lf 864793387331960843) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 1116987273641639980) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1103464382010146836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 7822257256844736544822) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 134704134553680) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391797) (lf 8560181054193896308774) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 139649520484396) (lf 12013854883) (lf 12013854883)) (node (lf 13222035588) (lf 9371900858127027437632) (lf 13222035588) (lf 13222035588)) (node (lf 66527500738633) (lf 8560172030501967134728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 1106006) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 136354072559706) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 1144040757645852758) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 891789699415851020) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 105559827677195) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 100061329932340) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 134702523662358) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7674701306558673305632) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 954848888547082268) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372719) (lf 1035927976699035702) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621381278) (lf 1103496271471706186) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277119) (lf 909834889216999492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 94569074278532) (lf 116560447045686) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 981901273039798344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648386740300070958) (lf 828743704692031500) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1144008871808237612) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 7305658332095684329492) (lf 1007707) (lf 1007707))) (node (node (lf 12416360585) (lf 1117009263874179083) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 1116998268757737524) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 1103489671583268896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 891813892295540772) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 7822257242551085383708) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 8486511180285328752694) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958095056) (lf 5682263782215928414216) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162443) (lf 891817187206545470) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 8486457122796149047324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194305052832) (lf 1144016568389795898) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678058756990325784612) (lf 7231862342004387381256) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1946296333) (lf 837755296490422283) (lf 1946296333) (lf 1946296333)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1144037459110920264) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 8191048000041778364428) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 119852807651339) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 94564711465004) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1103464381473275916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 136347495727115) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 119853479051316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 101166210785318) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 936849888703545382) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 11543150636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 1144016568390025274) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 891813890416492552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 425995) (lf 647179) (lf 647179)) (node (lf 11068532857727317475340) (lf 126458065109076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124504285802479684) (lf 1144030862041186388) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 958517) (lf 765688909849247756) (lf 958517) (lf 958517))) (node (node (lf 14295408787) (lf 981886979388424203) (lf 14295408787) (lf 14295408787)) (node (lf 1387172460461588500) (lf 9371927868729675431980) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120885333) (lf 1103473178103300116) (lf 8120885333) (lf 8120885333)) (node (lf 3293449) (lf 765696606430642202) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 139648446742556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956087) (lf 8486340043499488362550) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 1103496270666399806) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 999900283755282474) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 589876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1035933474257289280) (lf 1630279) (lf 1630279)) (node (lf 16644907238) (lf 8560181037701221892104) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 9150593986731289870426) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 7305586274501646270484) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 9060401224) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 864793387331960884) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1103503964563554326) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 7674728328156437577760) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 85768618278940) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200686117023) (lf 8265096208204882935862) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051105) (lf 134704133947472) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408193) (lf 936857586492899398) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 12214632502) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 1117009263874179144) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 7453151215494289850380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 837764093523214380) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1103472077786349576) (lf 5839151171) (lf 5839151171)) (node (lf 893021) (lf 8560145015501272629268) (lf 893021) (lf 893021))) (node (node (lf 101165808402580) (lf 123151745466379) (lf 101165808402580) (lf 101165808402580)) (node (lf 136352328261814) (lf 123151745351732) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 1103503965234642976) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 7231979450987862016036) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 9371783744745506291740) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 9372062982216054931510) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709823778976) (lf 7305577260705321746440) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440973) (lf 1044939574537420862) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 1008892084881113116) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 9150539925943575281722) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 8560027915313891016712) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 95118293049477) (lf 954848888546885643) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550791339) (lf 139650862661696) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 1144050653250650184) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 139647305891892) (lf 12013723795) (lf 12013723795)) (node (lf 3959840803) (lf 954857684774584364) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653250196) (lf 1103473177566429196) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 10469408796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 1117015860944044084) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 1103496269055787046) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 7231979452087373643814) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 11543314476) (lf 2886000675) (lf 2886000675)) (node (lf 4899512387) (lf 981890277923422272) (lf 4899512387) (lf 4899512387)) (node (lf 1044962122311188646) (lf 7231979435594699227144) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 15033172054) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1117012562409111638) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 936849886958714892) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 1116994971229945914) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 1035922479141126188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510256201) (lf 1103490770289606676) (lf 6510256201) (lf 6510256201)) (node (lf 3244301) (lf 7674728324857902694426) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638235) (lf 8043555121041219354652) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216705591) (lf 8265006136212335362102) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 1103496271069052996) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473719) (lf 7231979457584931782704) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 15033172020) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 1008911876358930496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1654954) (lf 1044909887723470856) (lf 1654954) (lf 1654954))) (node (node (lf 1140957193) (lf 15435874311) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 17046683748) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1035951066443448416) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7231817312605183361044) (lf 2039929) (lf 2039929))) (node (node (lf 10805764245) (lf 9328951368) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 102261292744756) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 134702523695130) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 8560181050895361425440) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 6863008536317934354460) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 1008906378532274230) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321697) (lf 5682227753418909384712) (lf 6510321697) (lf 6510321697)) (node (lf 3547567) (lf 999913478834339920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 6711590984) (lf 7047028807) (lf 7047028807)) (node (lf 1704112) (lf 666609718046916620) (lf 1704112) (lf 1704112))) (node (node (lf 14026940553) (lf 1008900880973791243) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 9150422824656682041388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 134702523547656) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 7674737328758622568468) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 136347495612427) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 139646433034292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 1103478676735262756) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 7674728330355460833316) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 9371810766343270563868) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 8043645209526441345082) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 7010438362724686807048) (lf 6913024067) (lf 6913024067)) (node (lf 3211601) (lf 891820485741428804) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p36626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c8bec47d08bd45e68bc80bca2f703e416a51798e8e1ccc03c5177801201da3a6c74d017945d638283c4a2e70ce414150458bba41128b8c4830e3b018c38e516f8e8602f2138c27104f5216643b88590d3145b61d98a68a2d7018c01f8074a2d30c3c20b51678e661e9a8b2c0e705b61e328b1c0630082123403b516187ea0c128afc5dd09c9437e38286748f1b018c885882b0f1a09e4008800721bd442e03187370eba442a87cd0f904f91f3e42787cea2bb0a9418a50eba1fe1d9238cc017017a43ac38c479990561e623f6c7d30fd9456e12382668e8b1d1405e5045817a13948228742a2b303dc18a50f3848a43ca8abc06301be026c03b87330e7d4556088814a85230dec14851538b0213d42d2855ca19301bc864515183fe0bc41f6514f810e0a4289dc6b1227545361d983f6a29707c40f790b706fe452644287c590ee1f128a3d0ff0ef91e5e427879688cf01c426b842908cd451607b82c70629450e43387d8a2830bbc141513f8dc244f637c886510ee21d2864c2ef219144ee35f86e0a14b221440ec87710391f0e85287c290cf21a4433474b8e9602f2404c877101144e635b831b066542a61fb90a90f851c2636485a90e1144de18d8330a26b19248125133863a0efc1bf48819106220485b47518ea221c439851318d620c6c1bf87c31106218c370472781e61c9a893c6b70636449a897c0670e921e2c05e866b04fd1e4e14980bd21d61e4a3c8c86f0f211e264308788a25b1df4399c8610e6544860339120a257019405e90fd02a544a607880bca24f0cc484c837ea24b220c3e151078d6e0cc485a86e0814b022c052473da20e1cf2891c793220f441c1805121807a01d288fc8710e7943468688300a0531a6437c902910ad44763968708a2371ac439690b6a233185486ac69921aa20d2887c08700ce08fc88782930f0e43ee4388792a1f343ec3c4478580ce443a393c08b009a0282392c7ed017a1c9c3a647178f0a1e3438b87250e5e1fac87c51178e8e02f238ec0bd0e861d1c38b871d0e5e1f9c87cd0f900f1445643087e6a2271e3441587eaa2231eac180510f847e09ea886c4250a5e118a885c075000a052a884c0512091441e43887a4a20b0244881c4d501b5440687e80bc8e431c8405e50ff90c21d6287ec75921f721843a347218e421d223d5c7250f5543e6004845e8eab21bc3aa50f780ca00fc07390f580ea433e05e90cf0e5d43ce17b806f069a0a0a3adc84f0ecd1c86390875b029543c604580a2a1b7436c3c250ef83d2052a876c86f0f091d8e43887628fc721bc3f150eb90e21d12204c40907d943a638b90e78ef20852872c78510de1de20cfc08d033d438e0618314a1c31d6c427878aa1bf052c03a90dd8eaa436e437872ea1b31dec86bc8710ea143564418856a1a71c943c642718f1a02f4392874a84d309a400f82708347023408e81a2a1a302f43d190cf90de1d0a866c0c3018a0fc2865c06f05ee4326122828296631b0c59850c780e210a423550c5804200d413350c380a640ea860c7070e5b2204396887390e61be280fc08d03451f0626f85d087d71afc80f43e987d603541f4472b8e561f0284cd0990f8542fe12782510d5d42f636990bb8d720dd437350b98d761c0285bc6bf2139423e84787c2a16b21943d7c8770f5d1ca643387290fb20fda859c2f907ed42c60818236a15f138433f50ad8d720dcc373482f81b2173a2f2c6f90bca20bc43a43718dae1ae41b886e6a11b1ae484650aba0ae00da854c72d0fa9429e3658708a14b1cb43ea83f8a1470fe41a090a18faa1ee644187b8905f21dc417509f84220fe284ec6ed0e111ec63d883f90e521f6284dc8812133220c3d650978666416637c90590f61216e42d8698901721a4405481b9036220c3b650958da61c3a849c82310661f22848c8831035423e4418862a11b1954372508b82020c52844c7290f7a0d02843c55d0d32207c434885aa10b1dc4841c8690f614206189830b01b541fe1d38700a0fb0bd4151507b8d960edc19f5079803a00cc2265077879a0e5a821c431208541d68348e5d08fe394a839c3010f0a21bc3d1507187420e6a837c0c3018e1722836c4df040a1722835c3a50e0141a624784791cad419e0388466800300240028001098611e4295845d029a41963f49063909e1d6a234c46920c318b431886aea0bf03340698036a0bb1acc30d905b8df220e482cc86910f1415e124824b0d5d415603884db08cd414e36985c6a0a313648274edb9db614ac780504f83f61722826c5a70bc91bae35c86eaa0971ae436986e680ff01ac07e807ea09301ac03f50478fc6411643787fca087024426d84a2a08317b4380503f8bce1c0281ac091085640d281ec4d70b9701c421484688b8f172c06b85c6a07701ac07f807ea07307ec2f584d90b9940de03584d708d140d626a84a2a067135c23350318df20fdc43a88770fad40be1d48700a05b156c815c6f9103640a64418872a04f093415150258d621b8430a8865106f21dc41b42b38566408e37c87a110aa21ea810c5810ab9407e370870710c640764418880a03704940ce501989fe140401b4ff58de20c741d7837c9f473fd47f586291f45405e12682f3051540562c086ef0b4a13d42ad4c5398a614ec29e8c4098a730f42a28c52a027404c5e3854517bd404e29d853d1795) (ReplayFast.packedGroup 6 0x124403b92218e72201c272521f80aa029290ec40507cd439e3aa90e6a41b0fb41f783a32419486e2c08856a34f01b48d352198bf6186290bc0d909d548562f58236a427081c1f3521180aa43c2903c0f700ae481a907c3ef241b0c8c1cd520b87520b4a1e5c3cb01b54826178820722e5481e16380a4a40b180c3305203883e1172900c11502b947fe88f877aa3fb163c37c51fb89be11ba8fcc2db0c4619c28fbc4df08d947d621491f389be419a8f8c761031147be18d837ca3db1fe425d51eb86720f9a8f4c3310f5e1f5c1fb51e78bc608528f2c14d23c7418c38f51e189ae13aa8e5d1cb0e5d477e2149066a3bb00d422751db8d721c028ecc5db0a5208548a3814ca3af05343aa874ea3ab14bc0a951d39066439a8e8c7cb0d31473e2858132a39b06940a150eb829a43ac0c451cb847e43b43c88279052a0ce48e4c37907cd471e30e846ea38b015c87851c38e461eb28e0c41f08bd46fe26b846ea37b013487842cb80ae03d416581cf014146ee82d8618a37303d405251ab81f2467626c84eaa32303e4275518581f243c28c0c37907e60f9a8bfc0f9014945be2148450a2cb032c1f351618df21f741fc515f885e10b4357515780ea4374877514b839e07443805133867e44c63dc87aca2470b64153823d22460a4a39ec10309d50dae25b87fb10e9072e39e809a814701540e580a286c70d8c353836aa227444c22f474780de1d1a86fc4d321bd09c60338270a1f3019c87c511d8dda4472897c6c52261449e174912e88d301c4234511b81124602392c4c90e49443e0f4914a8e2f01a438b50f783c643da148c08705214436262915ea14f0b748b05075811246422dcc4d30b7141a61739184a043132c88648838dda446a43fc08322ad0fae37683ea90fb191c83a487b83c646aa43cc071233921de0f1916490df130c8bf486985c2443a430c6f1224d217e378913290b7016c13348558dda429a429c49120d101d6031807480f7018c03d407780c601da03ec06300f9158e37785628abf1bbc2af455b8dde156a30bc6b30c2d18663598618830f02140c3427980ce09e2149c087052506260428188831b02140c6445f80d2117a04dc08301351176034845c88c701a4231446180d211820c5c085031509fe033827e84f7019c13d427d80ce09f20a9c06502a50536032814c829f01940a7415180ca05420a5c06502950cd635b833486671adc19943378d6e0cda286c6b50a190cc635b8330852b021c14a449d81121272370c6b10dc10df6378837c8ac31bbc2b0455d8dde1572428c6ef20410e0e378838287031bc41c0437f8de20dfa383c6ed0e0d186e359861a8c271acc30946158d661852427c86910b51ef643487bc907321a441c484b90ee217a3fac8770fe91e7643b879c8edf21dc3b7471b90c21c6a423c861108d205e43088168ea721843a9483390de45ba38ac86f0e291fbe437884a8fbf21bc3f747dd8fbe1f723e5c7df0f951ede3ef87b68eef1f7c3bb4831906620c2411c8331045203e419880e8ff720cc3fd477590661dd2213c855084d210e42a88428ff321543fc483b90aa20ea391c8830e451f4e3e98852905b1f4c41648078fa6201a415c82b10a1212641588488f0720ac3c14829909e20a240cc84f10311dfe427877e8df321fc37c487590fa1be242fc8750df1217643d86f890af21e437c469990be1a623f0c85d0d311c8e42b8698884f1f8421340178e46005a38fc71f002d1c6e38d80168e2b1c5400b50ef8222019487751b383c246ca8c9c4d7232545060379140a26f1adc89b51538dde454a384c6ed0e1141f6047907ca06701c481944a38122128a141c06f05050a2e037828a850f01bc143428580de0a12144c06f05110a8e04782a2a04f023c81346e58d721b9228cc6bb0a310576036815c8143022c05040a78116029a28fc6bb0a3d146e35d851a8a2f1aec28b451d8d761472374c6b90dd11b9e35c86e6a037023480d419d811a06720cdc08d0335068604681a088d701c4235446d80e211b2846c6d5211941562189054a36f014403f51b581fe442280bc06f202d46ce042810d034e061a8d8c607006d1e8642a87a0a24303a489041d5874a0b320e9c1d50dfe074a8d7c04d01e641228aac1eb00ce0cec8aa50518bd64142051c08b01ea028a237c07108dd46b687f87cc8f2f07ec2e747678f2e1d9a894d10b0fa320ac3e847f38fa61fca3b0c86f0ec143a604180e3055e011404d474381da022489485e321d21d0a8d5c10b029546a6046820122e5469e0fb80daa34b00d422951a3848a09b28d0c157024d467e06180c70ba11d2626c867e817b1d2405e5129898244a28cec10509ae036a8b9c10513d7136406d49df93be0edc4f54759844e106a3a3c063017a018c3a388610eb245cc0a5519b854a0c028ccc3f50425465e3f1872e8e4b018c044872522f946563b187e4a32701bc31a846ca323109424e50f9a1f202f2438c7fd09c91fc63f288710fe1463e04782ed01b501e603180bd0e8621bc3978079000e09c28c6c31101b516e638285b8a1fb02f487e814c8fcf02f43a1874710de218439787e700ee002422e5047a08e13928c5c06f05de036a8c2c1eb010a46128bbc06322ed462626c85d0a30f0cec3c6518582220cec89551839056214433a518181d213248b8517d8982018c212917ca2ff)) (q (ReplayFast.packedGroup 6 0x14fc4ab500da3860cc2805d36706613ece8b3830091ab233c46a853911893ec613f90e102a53eb68058fb11f5a18847d9500ba022402c311900ca02318943149010a7d30edc42a93e787ee4f963ee888aa7c716640cb81d6a7c3166438053df80e201bc32153dd81a60304275526183ca49829edc2db04e11c5e38b827aa14707a40f590a2a7b30e841cb53d7883e11cc22e53d5944214ec51653d384764f46174827aa79f167c28b53cd8c6a4c829e5c6030c754f2621584a2a78f1b6c38753c585be038c88b53c38ade407a9e0c559031945d60f982eb22e94efe0f4811102a54ef603281f10e9510e621c86aea777030405f842b00ba00da9dcc57120854ede170827ea76b04840ae53b383d204440d390eaa76308fc9d6c27b275a1e3a9d7c2930f364eb63e986708937126c33853ab83864b3a9d4c117203d4b661cf92d8a74f00a400c844ea74b01bc142802d01b54e8e43288370c25421e2c386ef063a060484353a1903606d29cfc39f0e014e7636c870ca73713fc2275399a6ce0cca9cbc69506694e562ce85f2a7271b6c1e98710a48313f42f5857724824afa9c8c1f925e9487e90f81d6a71f192c2fd86650c2612dc41ec7fb10794e363348099271721743fc84bca71316042d3855aa70f0edc1fc52058122023c90253618d6e4d829c2ce231f2211dc7c9538390ae420c1985381887a146a919d23300ed4dfe2528f90a6fb0eb49bdc6d90e1d4de61578eaea6ef17ec3599028a6eb17243865373846a05da9b8c23508354dbe1d3936d8d7648da772c5c90e253b767728edd035239ba9b5c66512054da630a936790761eca9b2c31906654d761d3808b011a4d729b1c5950e01126e415874a8933126424d8718a58f4b1c37c5361a0b244da9afc8650f5e44da9aec59d045e07629adc091011a165c27e857aa6b3006c0168266a6af022c04782d2a6ab168c42a5353874a4d46045801b011e00b413682d2a69f217441d8612a4d31324934534d85a6006c016826ca68b0d049a286e0a6971bc442553498122023c32f5347a112221a999c7b726654d16395886ca6870c6c84b53418b4e157299fc6c5063a0ccc8988340a67b089c20a533b811602342ce822903b14ce6362831d075e428a74ac1af034e3a5299bc84f110d4cd637f841aa66721b4370533185e60934142532f891a4cb63078aa8a65743740a5532985de4c82993cab5088a2a82992c25304aa1aba991c08705b21d2a990c24505094c7e8bf83a921e11fc6264842508c61fc424e531d80ce08ec38a531b8202104418a5319899a10943148462a62f18a42305315822243f2989c2e703e6445a988c0e301da3782987c5db0bc6396a7acc5d90bc63d62986c1ff0722066a985c6c70e0d4c2608081f901b54c1e080930583f6036a981c2ed05764c0612382a29103220443152ffa5ea036c046839aa5fb129c2528e72a4a7494c22e52fba14a157297cc4a30cc50d1608180f51cf10cf619e868b0689061e0f48111030d4bde17883e6a39f012c8e752f5811e0bd406d47518916142c3a88076a5e7042c0888e628ea31d4409952f18bd2074411b52ef8246407a87ec06521f94bb602f826ca5d7017c01b52e98c0a1b7435752e785b208f41538292a5cb1344310845ea5c70364063828525c3007c82452df83fa04740ae52c989b64b22880c1e32202054296ec1ff07220bd41f352db872241f296cc3c706460e5296bc41b241217da96ac5fb0c2944662fd9118906320c444452d38b3a17c2968c59b0a2d4b3e08b819aa577199495d52cd85ea0fba965c4fd0a2d4b26218846ea58f1ddc0db44558d7240ba225c44b00421152962c3190f6e0cc2961c80f10e94b0610585f0a57f165c27e8518a57b163c95dc44909754ae62d88562a56f13f428e52b587660e02959c319076e0d02958c7c7210644e2957c29d20e14ab61d18700a5571a8438052a9845e1052953c3ad072d4a962cc81970aed4a8e2d3855ea5431a5c1c1529f85ea0fb293ec58d24f94a7627e8574a31b0c248c6529b87421c0293bc58324ed4a668a183f8a52f08b410f80daa52b04f428c5293825a06da948c3ad07f14a3e892876ca51b1a7432e528b853a1972944c873063644941c15287853a0e52942c3cd0e1d4a0e187867ea5030c6c1c1527f8e160e5a93ec085010649ee10881b4a4f3136427480daa4ef13c42b0527580ce1fac88a90d3222e003413d5273811213344195271811603d406d526f803a099a936c05921e149ae02d826ca42b040c90a5269884a120c92a526789be07d4925856f045a1722932c1fb020627aa43dc0650a5e408483281528e77010c03280e124c621ec3aa873aa4c706bc04d526185ba0fd41e0525f808203a42468076a4bb180c32d525b85ba0fd43a587d1078149662ce81dca4af010423b925588be494e8cb8076a4a312042458fc09d973b4c3148ecaa49f0074878524d83fa04740cd524b8ade406a924c6210ce147fe04d91ff0429491e07e924580a64122921c1ef0676052a920c11703ea06ec0cd523f8e5e01da91ec059014946c630491b0a477153c2e4523989b2173a91bc59f0e0148d636d870c886b10d421986aea467436c13d5231867645548708278881f103c380522f8a520532916c5a5042948ae11d916b21b609e2914c4c51065489e036820301b548962058700a447) (q (ReplayFast.packedGroup 6 0x3eba39fc67900e200a400c844f081b12442458ff8870f1aa432e42cb891a36ea161c1ef1d3d0286036804700d604a40ba406180e201ac0238e3700c20282068c70307dd028603580710052006405085090a16113472440a180d601c409480a101a237ac060801921e201ac038806d01a237ac094817500d601c4682914a81a301ac038806d1c06042c0688e0b03d2475c1c340d1808601ac038806d1c06042c0378e2701a2033c012819d203e0694099874f0ea61d5439f9243029a390405581e30722026c7078e2d054a0aa498d8e3081434afc4b14061808e01ac038806d1c0638dc0948029003223546fb8e530a5214f429a84851caa392471785f71dae018472080a11c16255c0e7d2bf08990286035807100da380c085806f1c4e490c3ab90d7039e43ec17380c100320e1c6f582cb01420b0c70c82a51c5a08ec1484387808606b409941cf80d601c40368e03021606940e78133008637aa030c387081a01ac038806d1c06042c06880cf00c206fc7058085261e0f9c1f683390b7a4fbc72c88ad098e073c39080e51bd522b61b9898b115a060449f530f80d601c40368e030216030400c8379074202946f58043035a061c09991cb8ea61d920dfc0cf004a06fa1c3c06b00e201b470180cf004a07bc0f48e411c1606fe0df838703353b5e717807100d634143804e2f805200642cd844c9bef011c46a81291bee01ac03681749bef01ac038806d1c0617ac2948e549beb16dc416875e9be306f48784957819e009480f83a3033921de3db8336808f3b5c0148019008e16742cd844d004a00640a1807100d621dc6fb848b1df121de24084731be9011e9ee8ed7008e168c7178df1239605b4987887700e201b44ab848b09223fe478f85150a52258a987c5a3239601ac4ab848108f2149423989630a2a392a8e5c16d0be93b5e0238ed71c5e37c498793110b4601ac23c85250bde25d40b691caa62301c403585a300da394c70185d90a5217bc4ba530f80e201b4240849126223c7a76bd30f0902011c9fe93dd0b4601c4036940728063b5aa03d311008d42d637090b50665501607482db106643f4397800500e94ff69878071008e01b42408f0f262314a4467530f80e201ac9878e3708e64e9c71a530fa7ba011c988930ea7eb11fc2448e48a623168ca01530f80e201ac6fb8473274e37d26f8c0711be212042488efe9be301c40358df11bed472e2ed8e109c5f01c47178fc5890212447eb4faf891612547fe4f5f89023d562458dba9caf371c2438dba90ef168c038806d00d6383c9878e030a5225d2023c047090221da71dc23f04e137be3338261066e37b69b3861a90ef37b446a804700e221dc24584911ff238ec7eb478585c21e1243bc8d51bda011c72b85eb00da01ac0bd8047092a23546f68e570bd6179c0388f551ebe372c43b87011f5e37bc7f64faf80da01c479081e301ce01bc74f8fae9bdf0ffc6f78e4d06ed21de03680711e42039c0378faf067221dc7e2833900e2372c0378faf01a203041b783150e020b148078f8505d248aa7aac047091623546f68e570bd6179c98893f5274e03a42f585e701a2033c038806f00da3d5478d8fa91b7621dc19d82db27fa1c0419c8fe11d920f9c01d838500ea472c7dc53f580e201bc03693a71eaa3c6c7d48dbb10ee0cec38083ff1fc14c4633c8071274e494272bc0711fb2122ca038ffa808f23546f6807100d6011c7178e571ca6121471d8e489caf38bc035847908e638ec7254881910244ea71dd40502da17da717c07100d6216e71b84791c71011e46a8ded1c764fd4038806b00520064023847f0912113c72440478bce01c40358047274e50249fe8deb08e637a2023c07100de01ac0148019008e389c239844f1c49011e0148019089e17ac038806b1c5e19e442d80471c9218a4728404780e201ac23980471c6138be038806b1c1b395c2398e4e90b717ac038806b0cf2216c700ce2f08e638c242dc093010601c4036806b00c20b6c98880471c9238047068e510a56078c26890fd27ee004c231404780d6024c988807100da009c23980471c06383c0f1941123fe0a94157885b1c315046067807100d6009400c81a50352050c705924b25a1503e323940d85f219f29fec0c100324ff2a05c78904f55026038806b1a0a11cc6814e4d8da61b9271dc07100d638ec72a84731c9a501ea0194058052006428a844ca80705b42f854018d160cca9ffc7af26c93c062488495201137b66f680711e023bfc038806b092237da780c06b00e237b4780806d27f623529fed31f0e0137b62408deca7f717ac0ba4dfb8ae24f226f8c4791bf137b60358dfb00da37b49fa93fb1be211e42958df90bd625d29fdc06b00da082c0ba53f98db2180c32253f78fd244548319117001605329fac5d311a93c9e2fd86129d3f0b9c8c346438f5e0cda31fc6430d4618fa748ce911e4e06b474f4e91835e069c74853f38eaa052a9f8c33b05ce44029f7c06f00e201ac71382e91cb14f7e36c93dea62b0ecc85b4e0983d24c526f7c0d1019e0ffc1f74de18f5e0cc26efcddf1be237740d48dee9bbf377c6f081ad1c11377e0d781a71bbd4fb613086670c35495600a800724a94f8e1d193e2a7d70e94187841aa4af160488e51e9a2d61cbc13b8832a0230c648f4495b883e495a4abc95712b614d44ba49578a66) (ReplayFast.packedGroup 6 0x1ddc84186f90d220ccaa8bd36725a9542e333950aaa2b13d42ad551384c22cd2a88c3b70e11543e1308a46aa1b16142c58cd6a72f420c9cb550b84c24b12a84c2611499541e2d885a7198954162c5858518b5540e1308a44aa03123c244847f1ff153fe929920ea9fb1aac1ca54eda10620e419a94ed0c3153ee09481b6a9f3165c27e8517257e53de21594f580ba113aa79c12926c953c682a863ea9df14f466054ed887a04a428e54eba6d20cdaa74c32307b20e52a73c5930b1628baa72d4e326c9177e1db85df0baa0fe49f28854a9bf162ca6f54e382524afaa70c593135d537e2c98a2ca9bb162c2c98a30a9b7162c67054d984224e1a4eac58b0b262752953c17f254d4b1635b92c4a9af0edc81854d58d6e212aa69c26115691ca639486e0a9a30be433f54cf86460e72808c3b72021533627a8ca4a997199c42554c98dfe16740ce839aa98f13bc65f54c584c228f2a61c82b0fd5530611381dca97f0a0c32254bd8f6e52ea815c6b5205552ee3458330a9730844a2354b78d361a7431d520f833a483c1cc53838d6e4e0aa5ac01f228152ce35a858f10b952c633394af84c244d62fd86c1226952b618c86cf0e4542ce1d690b2a8b3516465754aba6ce0cdaa54c53b1701529e2d4911ca94b14dc2a18c7ca9470cdc19986970d16143430786e0a9431b3c3598649227d51e63609478a93f191ca4ec2f90d01526e130949986320cc221cc437087121de43b86f8a92f14dc2a08cc0a92b026425d5493820a0c52857c2f9215d52461d181970aee1a7c38052c5a58a1be2a47c39f06460f1c1cb548d846a17c2811d023056d27ee2c989faa91714ec507548984224582a43c4e10971521617c82cca90713542f75447876e511a1fdc7770fba08441d09071072a05fc1d6927b07f6024c17c82d0a9031ee419f547f89aa19faa3ec4e3271d51ee3539076a8f31924370468f8f6a1edc40786f90d1e1432a3bc66511a951d61ee86db0e2151ce19192e8a41f06749074a1f8a6e287aa38d05b0c2951be3268adaa8db0604504546b857a19faa34c0912032145c28c842b027200daa33c5b10ab5519636485b12239468609b91a0a8c7035c1f75461874a476a5d2c6b10d662e92a2fc1ff07d951760948332a8b70be41fe54598a76328aa2bc6cb076e1c1a10dc21b01b5515608181d8a8a7463433f53438de21adc9a1508f876644ec84791eea8a3424c93b544f8db219128e1c31923864d92a26d09b0e0d512e1b3944983fa04740ce54478f624d92a16c6ed28595006425885710ca420ca0086e0a88b05fc9ec52c3a5861432a21c53b0a8a31b2a20c4f1271121f6369870c90a721f4429543f8c9e22027d1c3b71f4550f6010826ca8771a6c3805439a78605eaa1bc30d05a942669409099226d50d66a28d3b0e0a351aa19c6b10d6a2e22a18c1f501b550be8419364a85b212c432913aa20301948805085a10a0cdaa15c6d30e2150a629f85410a66320aa13c1f5046d50961df885f22921c1a944c6f125114b1e35a812d258d508e29f854116f94e362c9938ca843017c22751ff81c247faa0fc20502b947660f391d8a25f1bc4897530f81d64c3a46ac64911a94f1604193c4a71f11149c7531380ce4c4aa0ec0e7042921ee0f8887aa4931344924523185ce48c2392c0eb0e49443e376910e9f5f12047d753c183da4f02920c59b24814b4e11492d2a62f134498b52f183f64bc2984c2f12611498e0219262a57313d495c52a38b024a8a148c2e305214436077910ca14f03b48535075899241d22dcc1f30b714086034902090ff00ec43f43eb8d620faa826c5812099500e2cb9402a3af017c8eb4f3d84023cf2a0dc201127d50661db8854a63f03e498f521583f6485283bc39f20ed4c46100931092eb18bc4ba536b8cd24daa925c2012495409e1799026a82f18a438b5415810a021c94054138dda2172a08c6ed0dde263aa04c261056d501e43386e0a807065c89053fd848a0a0a9fdc32306c94fbe41c8614a7bb1a9437243d387a64f1a9edc2ef0511494e018801d04d91f9e3f38003001e494a9e8c245050d4f0e900817ca4ab03e40534717a4aa1c5a9dbc23f276d4e9e02d8142a747166c28c4ce98d9a1b0c3648ce89e03041408085f490fb3c0443e48539e02214c72e4f0189023c02988c12527854c3e24885e309c9490e8708150a46b08ec1738278a37b03cc8de51d78576456a890c4fd0aed40a610092ce9ff704942b9901e9eab0fb491a83e69e7b13742b885cc9daf26744d88261133d38c62ce902e9c5f080c1f74e07853a0b32702c227074e10524bac6a30d3a1aa485f896b85de0a124b1c6650c25235636085fb27461b82467c8cf12d614ec4b148cf8a8214dc4ba440d863240a2023c62927a100a62068029008e1204036806b08f2381446a8e2f1c0e14944674e2f80da01ac09493fa9c171cbc03a4df784764f6a4c5d0d304f5255e15e8314927f15c40ce48ad83c603b487e478386724b72068c675080a034239fd06508c51036014852b119d09963c18264837f07c4069c52f029900a69d380288143073c81a4061a06a196a014c0a100c2011c038840d005201c49288f5500e2034c060806f00da122c78d8fa902164484397875509d601c40368f1b00de3ea49218fe1208217ac0df8ffb1e7a07b4917402980e200a400c873f089e)))) (q (q (ReplayFast.packedGroup 6 0x4c7671186291c6d48fe01f931d247d589e18e83af067d5896187867ca50f0e8494354fda5160a74a7e55918b32564294ac59f2529381e1d08e06a5e303d4978526381c2498aaccc5992b3130b63768c2ca597165c9654ba58d6e2e92856c6d72159103635b840ca3d3019c8f444998112126286fc2eb21bd4fc603393f08e43019439050a383c2428a92dc1e524b54fde03293f6a22718a48898046ac47078cae85621890e010403b561f80a242aaa65c6b329950c1e186830701b558762c28856ac1f1654b07455d83021572b0dc4e92c215866ab1937aac2f01742265299a5321b82b0ac2f10cfd584e2df870cac230f5c1ea80daac1f16f42f9560d8b4e2152b05d2d9078e0aec20b5437813a50da813c65d204e1912906c6a50d4e049a011c3a3011a023c06480cb241a008ab04c0f30149581e3b18730999b1afc6665605874e08bc92c560389e21432a14c58f2851571626a84ea97e357145f8560189fa140480f55ff83ea407a193c327203d54ce01b81932a6557f609e82290be2074c9888518a89b0ecca269136abf7577c33f52c18b464b041fc4c47988e14dc2a18c3cabf3163c2c28b82a0b31adc89b858520b157de2d185f0abeb436409955f38636578aaf8c3a3079557be09e92beabdb0a9c1fb4c2d8dde1bc461655eba26e0a9c8f755e98cd2215aaf3c28d23dd4de6046808f07353ed6aec867e9ecb3ed49bc8f649fab3f1c7e987051fa9575604895d49e7b173479e95e5840e0e5aaf1c3b306fd56660ca9598abc3173c2bc55d981b25762aefc2ed0cb95776981865cabb70bb4151554581865512871c0d521c557660638314ab67031406c95b2abaf07fc80f526f806249baaeac42b006d570ea3f84a29837570c60785431835570e2a095c2aba705340058832aba3042c0a655cf861e0b5266bc437094532fea838cbf0b52335aae2cbd70a8a57123d8c7b1066157360e48700a8671f1442c855706fd33a635b9432999b33a466655cb85ee0a12ae4c1bd038205f2959c6cb2565531e1d983f899575334a638caaa263526489892b2ab8f06442bb55c5978a2f2c2a08bd0a2db1b74adb86ae953f0ecc5d64a6b94fa2a341d78a9e918b23148b68a6aab8715146044c4d989a0ecc60f55c1818a030c1f655bf8b16212aadbc3252b6d56f602c917eab772c6c59e853f164d56e6102817aab6f0c9c01b48c5876e0efc53f402980522312a02c067280956d61d9909d22920e02ad9c4eb0cfd56c62d38a74ab57167c80c803702721462ad4d5ab196756a465955af8d5a0d92944c6b7251156b61d983b717612fc65f88bda989331242a18541188156ae64f8cb90a7e3392ad4c5430a82325aad3c3b306f92fee196915e8fcf01a43f34bbb97f60efc5dd55a58f7a221aad1c59d23b52f9608c811b0d5d089635f8be48437089410d55a18b3215d2acfc31b06322eca9afd35f22755536aa69456ab3b02740ec559b8d862b1aaccc5050aed559e1db95668797167438043c987920f2aacbc59d20d553ae13094ea963f2c7c2a1853716212c7e58f853d161d311e61d853d188d0cbe197850cab2b13c42c19540ab274b7c0ba4ded9bda0cc2a8fc2612a3d56460cb857a999b1b1c666558f818a030c1f7558d845217daac5c4e709d24bfaac4c2f107dd561e1ee937aab0b0edc1fb558384c22902ac0c88728ad55fe27385f6aa8355044394be58d921b2c5f2557da7ca1c1aabdc3a307c2063c1cb557987be1c3aabbc5bf0e25533627894ccaae70c64ab95575a102106aab9c5190252425a805d00b0c2955c634b855caad7199cab5556f900e1e02ab6c53b0a822c7aab5c6b304c2215c41c9083066e0cc409486950c321472ab4c3190d96213aab3c5890b4e4d048528854aacb192486a92d4aac74e7433e92090cf5558616f90d08dd31b5432a86e8aabf1b2c3688cc6aabb55043d6555b817a20a42db500d8632403297dc6c909ea16c497d909caab3098452755558b3e5552aabc5a32239555685d86a52529554e1ba933caaa317ec42c4619887a1862aa7d4192a9b426ca4c554b8d8e4472aa4c4dd0b914a462d192912855551e21a846ea3db47b4410554581ae13aaaa1d0d70fc95506848855caa7f46e40edc05903b554f6a9a857aa59b0e6c96683968a0f00c401a8506aa770bf417d80bca953031c2e754a58632425aa21c5a3273946e60eb91b903b5469600f91a4a853162c638534189e24d02659ccb30a8a31e25f8cbf10a7e2f42652c3190d8a0cfa624cca51891508ea118b7d173e14fc5c45423a852508ca54542996ee150c5c24ca58a8a30ea5ebcbd70a862f2a011c08d004654ca650cca12852510c6524cc586560e52650cca1294a3312650cca1196214f46384cc5992a14d46624ca5994a14e463b55398a762dcaa9bc4dd10f954d626e85ceaa670e5c1cc808f065554c6046808f073154aea958ff10bc63d42a95c5db0bb23d3a195c329065600da915c2e72455425e35b9096a8f751eca95552f81b21722a96c13321b20852a95c3cd0e21546e2cf951aaa5314ec2a28c84a98304f4a60545d89da1a5ca2e53e7a7ce1c1aa93d457076e4f9aa2ed45d0a39549612c9106a8cf13d4a33552386460f741cb552190961f5c1fe5519aa3206e2a8fd13b1bc3409443286951bc1402e345900aaa3b199443a551b827a147aa8cc6b70ee2) (ReplayFast.packedGroup 6 0x43f49fb973f80261172b9ed07103fe0e52b9dc2230be957862f6873c989f088c2f8440b9c9a1ae433d840b207e5cca0cfc2010ace067a5d9c3b3076e2eca2e6c5cd2bc2036a205c40b0dc9255e091819a88171a8c32e867b1c9a5ccc37586a32e6a13a433e840b12ad2a7e1db8a9e984f2f7461083af189d2f9e6138be7075e3162a62ca55298a2a62b9cc669056d5cde35b938cae6b577c33e573389b255142e7573196ee44e460756dda48e1a0a826c5652d4920c6418904ca01b1b1480654a3825a528a8cac12d2db924e637786f11271424e84986ab232926162c2858b130954863589520a417022c047920a92d3163c2c289689d3b3a74a0c55e1819a0324048808d2bc15226045802b003602340a1816d03b1424e1cf93789dc3424c2b04e918d4e1aac31d4e158b1a52226f3c08f011a0c8c8384de39d223b8246ec08b011e237470a8de3054e379a70ac2a905563852b97c0bf00364122a67ce670c1e39caa35c5cf0b2a15ea902c08f011a0f74a6751958122023c3304e2983520852709c02f0036113a1ccc08f011a0e7c1cc4de5a04246549e048dd9bca384c1578e289193481447288dd0c962322349d46b0cb90cb601a80330659186627686930c325afab96c3a1057e0bc41cd81ff01b55caeb9585870b0627bab95c9f10b223062b94c29d0742381cb93c2d32e4b03dc878557d876655f4a6357219a1a5c846ea4727857e1c9ab91c44917115c8623e8dcaae3f15c4827571d84da5c6e14d82d0a2cf459c18257199b1a19e46bf57178d8a4ccca4c570f8c565c3c19e5715aa1e2b4ab89c6651bc15c4634a8330a9a7534c35d8a40a9a71aeca69570f8e562112b86c5f719415c2e028826d048e09a437e91af236e0b42b84c7e310295c1e35c86bb19415c1635d8ab2ae07530c2305197a32e593289ed13d28f15b5633396d4ae0308bc2f850d5a1aa184ab7fc48b092236fab7ec2db04f55bee638812d140d5be60f795d0adef17ec9a756f581d65882b79c12d141925f637d8223040e17c2467c6b90d76036c467897cadcb13a4b7256f180a645bab77c6bb22dd5bb610d80db04025af2b73c6b92dce2b142a18aa2add7295c09689a6add3112c68156e78d762ac2b72c2330bed372629585291b915b8e9ed867ca8f707ec0fa947aadc3045ca0d5485875e3fd41fb828d29095b7e04e82d4adbb164484b56db8de240c2b6cc49724b95b5e35d9237875248dab6ac2611bc15b4e3578645217e5b4a70dce1b09023e028eec01f23b95b4e17b835705055b4626e925cabcb0804af256cf8db218f2701c06300ca01a470142178bba085ab66c06301d20b6405e569b848a49aa8d0d69b22d5066627e832303324682a8fc6bf0cce547ab65c6bb0b2e1c02a96c10b03c654b2b64c5950b3a0672b63c6ff05a158260269608ad8b017428b56bb877e0c741be4f238c06197274dd6bb1e463a6a839c2af01c641cab61c7a706015b0602a917ead7f167c28e56bd8dfa1bec0eb56bb835e3a6ab5cc2e704f956be35295aea82f1344a0b56b781be01dab5ac1e501de1d329f2c4d708d942a67fa83af21513c9622289629d3b4f949c34d5b9d3a356c0d78d189d3b06b40d38d1a9d1f3a3c0d681a71d393a3e74781af1e493b867708e749dd340cc773c02120913b7e76f81a91dcd3b8677481a91dc13a6e74d81a71d153c8e0d68f22ad672b74b58d50914c95abe01f80768f531dfc3d456ad85120a141a990be813700ec04d56ab82220532b54c11103115a9e1d381d8a64b4c941514dfb89ba37eab52c4dd27915a8e2db81092d43153c0ce569f885e113ab4ed32520f95a6e8b382fea173166c85c569988021c02b4bd4f90af55a562958546ad2700ec03b56918d8a1b0c5e3568f8b3605f42f881750a320dbcb46c20527695a2e2cd85f6ad13066cb41c01d2d055a1e18e837ead0b08040cd4e89810e021474456838066113a5fdc03500662feab40d0c30bed59fe16c8304acfb0ea4ad151e781de479ab3dc24d05e60a0ab3cc105209159de93a845f2ceb003c00a8270a987530c338567389a619dab36c06500ce0d0a8f1c3432cda01948f15671a1fe1c6c27b95d0a90716542de8576a01716eca4185749bc33784343900a9bc337843704fb381d23ecc03b566f8b464fa2b36c33f068607bc0a65337a66e4272b35c4dd094559a6a3f865aaccf12842ba56658f6e44dab31c52d068159863588593285945a61d29168acbf0c742c6927b075e1db4892837eacbb017caea51318d9644c2b2dc5591e5d4d1e365934710a9440e0fa808d0206440a204c1f9081159660e0819ca2f3018c8bc48b5811e022c16788b4acaf00f408681a701ce0624b038076acab07c429495d0aca7133c9eb5651898614ac9eb49eb81fe01ac10389eaac9f023c17980daac9b1324212845cac9704340f0818884ab0a8c12a865aac93176c0f3941cac8f0474a0d4751807a1d42b22c4030e0147560f891d4ac8703e426a90f10042128ab1cd6390fad44862cb9120ac8316648ed563f8c064a2a9ffd3ff1109426e84d9138a4ff1a9c3528197254a0e8c93f563d832e0e8c1cb511389a208ec889563b892e196ab1cc7c52c6558de0c09152ac6b04b49b2563386360dfab18c3a727c158be0738213225a01dab16c59f20fd58aea2b95a520f558a63d786f106361c8c425857f28b9)) (q (ReplayFast.packedGroup 6 0x346c33c80e700ee1cbc39a87550efe233c69181e5042a34842e9837702c60ce468b8d9d02a1233e6968d2b011e1a7434d81ff072221e47aa863b1a4e46a431088e08813023c0b6815f1a6207e420481a5045221fc6948d9d1b5a233a204c6bb0286006402e84089a631a6c35083672cf6353c6908da71b32037c19d922a88131bec0fc92f5046e139c69485ef09ba35720accd7d0dfa055c12c82d300c6053c34d86a106220c2418782a502b2350c689808301be21fcb498d47034a1cbc6a08d33242a1c346a284d31ab234c40f6883305d60ba469d8d3703f21024037958b046d356634d92150e1a4c34a1a8aae9a83069404181a91a624c3469d81e505d620cc93984d31a82506c6a241599afa1bf40ab825905a6053c37d8311061e0a946cf8dbd02b207749114159861e1ae41bb8679011e1a7434d86fd0612059c0ac88790c765d642288d591b9614acb7341598cf21bec34e869b0dfa1a7c0fd81f503f215dc0ac97590cb6410c31d4dbd9a4221fc0d292229b3f023c694887f034a06bc0d68d751aca4c340fa819d284e36bc6c1c6fb0d361a8435c869f06ee059c1b6900b231535f60ab86b90d765d2c33c86570c3a360c6948dd71afa367c31a8d959b8e364623b97569afb037c6be4d8ba1da37226c1c6b92e96195c0ab80eb08fa360c23e84870d76129c2258dbd20aa36ea6c1c61d1a5a349c31a8d1f1afb45ac86d93d29abb373c6df4157a0f25d3c0ab80630dfa0c44184830f054a0b4c68e808f0106037c01d914500ee21fc39781a51aba3634ba392151b2a36146c884a909a6362c26a91a71a9607c441982eb05d2360c6be81f900de4bd26aed74f1a3a12bc6ae532d898a4a362ec8da0a28b1aec17c974b2e32121c8a2523f80aa050a911c6bb2dd5055e0ab86bb20f245162258d849abf01740a14d5dae8e36120abd74f061e0c240ab8d5d1abe347483cc2bb2519357e0a786b9054a357cba584870cae363415d8f229b9f12a46e74d5f9abe12bc6c64d5f8d7621fc0d281af274e12bc6a14d5d9ad235d48a284af1a35055eba386790d3a1a6c0ab863b09ae419c82a8035004209b46c28d8b251a0afc2548d1c9a5f34bc9318d1682af1a740ab93310cb911462288aaa82af1a7433c974702ae0aec32e41578d76364c6ca8d7d1b0a188c56d8449156d055637e8311231a463c045934c829f1ae4188830f05f20074929814f02aa045408b8d5f06ee05b409a833902ae352c6ae8d6921de039c831873520f25c64ba5969321e2347283cc6bb092241e4ba241578d7641e40a7803f061e1ae46af83770672055409a816d022e045400e8311247e055c911523f81ce037c8788d1a82af0c3c35c8d5f06ee0ce40aa816d022e04540a7932f007e01d4397875502ae19e46ac90ef1acd055e37d86bb0bee5bfc0ab922d9542150455352239ac2455c6a84d5f82aa04540a7830f0622494c6c0803f1abe0094015918d244601cc0bd5223897e04d411b85d309ce36846d74d5f81ae055408a81171abe494c6c080310612488c1038db1247e48b46d4523f8d7641e2916c14f004a00ac184803102aa04549298d81022e357c91193091ad6039c6a78109006648fc39787350eaa48b40df81a91b56348423782bf1e4548feb5796212e9619e46d7522d83d2418c3ad877f029a48b40c452239a9e1a6c35083671b4e0a0c6cc823b2461373631a867a9b931cbc8b541578d722ab20aac14f00e6009401583110612055c6d680db0d421a7c0aa812703ea05d26d6c6b90d76139c6504157a4a6009401586fb2e0e174c2fb85ef260e137c26e84bf02ae059c6d68d351a8600fc6d04dad807a5b9c6d08dc70a5635526d0c0eb2445055e0399253021200c40bc8157023a0a0c6af8daf1b0236ac6d68d99010a03ac2488425247d053e00e83112092053a6cec6b91b3a5c1429b8ad69b3b1ae435d85330a762ae26abc52b0a4a355a5cfcd531b925b9a228c4510c4618946e644519b4218846ce414f803a053c68486792e9634349298cf700661aec228932d1a0517ce29b8c7e829f1aec83c8b9f0be61384187867b1a06343c26384e12dda055c678833902121ae432b861d2e92341420f845f0fd2418c295814eae93055c012802b0df61a6c35086b90d7618d41b6930909be17bc6504b9f803a00cc35d8451090a340a2f9c30f003a5bb40ab8cf10672494c67b810900661ae435d8cf50be65d24228865703c6052c681861d1a1e1d7423890d31a0a18d467d82e9047609fa2f9c311173e17cab76c6b906ee33fa5cfc1350066007435d845321e2340c2578cec8be70c4400e8033004a00ac35d83090be6114c68184a5095e341c67684dd2dda43c22f9ccef19ea03bc27086fb0be6342c88685dd10061dfc0f382150d725c1409696e70a6e2e7a6b9c4a7035e35ca0acc69b0d4205641b656ebadd62a82ba5d7532e965d1c6e1847f1b755d66998932905a55d2eba597532e921aecbabc44b1b7d5d2eba597532eae119c6815757892a5d4c35d844b1b855d4e2459752aeab134c87b575389123434ba5975188e6372aba7c69d057e19726d9c6b906ee36caba6c44b1a495d2eba4831120920084029974b206636faba5d74906224124010848920663752ba4c4852e915bbe02c96eeae931aec225848f1b855d1e35d844aae8b03acb5796211b095d0e1728672ae83) (q (ReplayFast.packedGroup 6 0x39b407882df26620c041538e6a8b5716ac2724d6b82ba39826b3c01f2092031c01a90669acb4f5c8618e729a4703ac03b47a581e213923cdc2a706011e661a88e6e8b5711f4268886f22fa11843cc8e770b56348c73d430385b2021c97382a70f3643ec3e987a50e8a5d0c1dd83029abb52d48244d5985ca4eba2b4ce7f1cf6134c176831505760a742b48e671cd20ba4338884d0f124f4a2b4d33105da0c5415e86a90d4a344c6ac8e791b9a15a26abc34d1cdd15a61768315057a10dc68987010ad2355c06b84a29aaf4cc43528e7500d239fc263861d00de355c7fd8e711cc60bac04281eb0ce21f4c737874d2d6a03ac73281711bb9356e82a8e749ab319e4380863b0ad2410a6abd18f253e5b443864d55a1de398a337c7030cde39fa6a9c0871c75353e7358d4da5ba398a6a4c27d21f243b40018e0a9a8f05c47374d459a3e46d473c4d1f85d218a426880f11a82377473781711cca33bc68f88049a8718a426891150f12117c00a80469a8303c41748d3f88fa505a69dc0ed03ce34ea69ec2a710d134ee31182db1a7200349d64d3985b6019c24d4d378006003491940798112130403c4d338e5e01f2698d0551ced34be03e8ddc9a4f461c7304d238986349c426911508be005420f8d231ce5349e16f84c30ce1348e16f84c32d4a15c473181eb03d239c47308d231cd218a49d64d2386ba34866808e6e8f33107c739800f083a0b7c07884c300d21d343a587d30f3219c430e86291cd2508473392e7266239aa423c2df0c4211ec26188472e05347e4158670908f0b7c31084c3108e2134338484785be03c4310847b0986211c32992490fde1ff429d84e49a2f39bc687c16909023772680c1671cca078496f8e6299fb008481d4cfb82d239ba67ac629083e13442314cf3a56258ca600c385075241f25fac3a9013a07725e0c519252a4b3a3a4c0db0e921c32467ce9b1db91ffe55d83b3150519065fa8c69075e30da228c45117820efc6014451876e0ecc5da4409977e0efc600436d9b1a36142578d1c86d3039c10941c187425cf20acc5992b8d055697e8efc829f053c78184a91cf1053e25784a51ced01b6076912280330064036815519ea05640b38cf12dce14ac2948d051a1601c40a741598032055467f41578cae19ea0aac30f0d7205541bb806d1ad605946a7806b2dce14ac2948dab1b62053e0fd814e82ab01ac036869b0d4205540b881691a921144b73852b0a520db46b88d77040e053a0aac06d1ad601acb73816500da35ac34d86a11a9e0d9c295852903f236ac6d8814f89be0552036c01906220c3c03683392dda0a44187806d06721ae41bb820b0df61bf469c814f03ba345c33c974b2445053e187806d067200640ac406d8416053c0ab8d1700da05dc027967882af082c204817a829f0da41058019029e1bec35c830f06ee0d441a6864119e205d4680969b19ee055c3ff85f71a1236742f18abe82af1aec15282bf247e33f40e0823d02ae33ca3ffc6790d3a1a6c37e97590c761a7439dd0550cb519061b4820b08a31a7434d86fd119e19e4228863b235e5d62228d033004259e21b4c019054a0da467d8d9902de05a469b8d4d0e7646bc68f4409841601b21b4c20b06d201b6b83806d0df617dc2f884e7040a05521b4cd0f06d25d3c0a782a508a2190420487ff1a4e354c39d8d3e8fff03bc67788010ffe43fc88f8d2f173f078c29581508c831aec0b7804f028606946908d4f1b5636bc0f185e3000247fa228c6792e96343c34d836900d61a84184830f1b5a0554064845106da27ac5cf8d572dcd114634d869d0c8211446d94d0f86d25d3c00c8cf11a0a33b40f180e10a5605443af87ed100e33bc68486792e964c5c6874cef8986178c23c84e486d35d3c10580190df61a6c35086fd0d721aec184830f054a0da41bb836d1a4633c4676873b19de5224b8680710d3a1a6c33c88792412343431e8d0f12fa342c31185290bb6330a691c69b0d3a0c4468b867909ae18f48248d1b804211ba68bc20b119f1bec2fb9706881334a46a1873b1aa90da600c869b0d420c4418782a506d25bb46908d4f0e7634e4148c04f209105668d796ec82af43bc3ab90fb05210066ba78157007e09640a786fd06220c3c1698d7d0032138407580770e5e1d540ac8d210df65b9c6ce85f704521ae41bb833902ce102468b90ef1a31056600c84af02b20c3c1888d7d054a21fc0d2801901d6055c01f8077095e1cbc3aa84e10dfa09641698063029e1bec35c86bb06ee0ce44678d1b0286058c0b6805d0bee35bc6a88d9d03c6054268dc019095e1aec2258d3c919f069404181af035a233c6b98d5b28364c346bb8d6d098a07cc41982eb1af5233e35d840908963582204c08f261a07d4a138d830339056635d844b1b5100666be86fd02ae0964169814f0d760c44184830f054a056420488cf0286006402e8d1b01be21fcb49872f1a464c3469886791a6606a46bc932f1add34ce6b0932f1acd34c66ba81a91ac9348e06f808300c6348c6db8d751aba07940d48d652836375c6e982eb1a5b134c4194d2381be020c03186791a4612a49978dd11af2376c6dc84d503520bac0f2918f1ace20cc10084d31bb1348e0418db51b8a35bc0f282eb035220cc6b084d32352370268dcd291a4a19e49978d2a919f00fc37d86fd0d7206940ec887f1a52) (ReplayFast.packedGroup 6 0x39c40ff8e63010a081c73d82031cc202ec73e80cf1cd2077c267852f280a4ff20a2c0bb1cfa4ff40a28e6103ee399407381fd1cc602141028e7b019e39a4173806703be429c73f8d2d0f4505160678e69017639f40ef8e9f01d24ff205dc0cf1cd202ec0738e6503ee07d40fc8e611cc639c419d814524621d74831800721a61cd40a8861d2d7102ee05d80cf1cd2077c6b28e750c4a120cb3b82e71ce2034c86e807c9acb415473b8089019e39a405d81df265e39fa693d1df1ce502ee73f80af0176033c73481df09a639ec10282071a4e39c26aac33b1ce1345607680e91a2339946a38ddc81a7077c10181ff040e398497980d31cf5093e16f8304841303a48b5415180ea01ec075848d090639e4739903d1ce905160fb81f51aaa3982067c145019e37743cc92e0819f033c0a281f71cca039c03182051cf6080c73881df00ea1ccc0a8967b1cd6367c0adc4d31cfd05463cc8144819f051406a80cf0192344c01f80411cce39cc122828505061b741ad815b1af105160a88e61028a39940fc8e7103f639ec0fa8e6301aa082414282830c3a0ce473f90ef0eba20ac86f42099cca07e473881f51cc6035c06a80cf0192344468a824f048a09347338e6b073a0dec111821b04422a1c4d18a7f0b1a06e43bb87750df21f6c1568a3b28b60b3a0a2ce7f1bba039c0ef8da7028a35940018005007e1c8473382df05ca0824736934d1cd535960a280e703be359403a800b2655359603181df01ce05148ab90f51cc60bac0ff8e7082a34b846a38d1302ee0d241a981511ace10d46e391a11b3a1a020a8cd4702ee398497083391cca39d42958b9f0ebe1fb40a88e7b099e176c6b2973b157d054673a92e106a60d241a693d9266218743018e7f02a218ea9ecc2011cc639c4735839d06f62a12970c0d50506030c97051718ebe1fb4230415189a2030c9228e730672351c73293d91cf20544738917101da4ff633c8e6ca7b3134420f80ef08e245c422f8e710fd207fc103906325e6475473d53cd90521fa29dfd3af1cd9369e26884cd1b4d49262978460828b0ce406180d5050659ec1228e6b1cce021c172814524924b846ee4145867259ec73582e5010e035414182451cce007c14480c3209237740a290f71cfa134431a8e74a75f19e473c517183be0bac268910b0a5e39ec1008e6325e644a60428720a2174fdc880808704a3003c73584630c3a4cc2104c1451cfa377407380d5048a4f349908e750c3a39fc268895b25da39ca0a2ce7f1bba039c73881df01aa4ebc0a28e63040239ec38282511cda082485383390f4e4ff4399916b1ccd09466ee80e7028a398c10093af1cf6134c12883392192399c87b83c3acf6021c73542519ce239ec38284d301ce077c885882b21be1874389932911d643dc733420981ce0fd489483c2828b4ebc0ef8ddd010a051473a862109a245c20a2c20b028a05fc1048085275e035c6ee8d13277e00d41288245049a399c237863921ee42fc26692331ced4efe9d78ddd277e133473b843127af035c83353bf822202140ef80d50e8d4ebe06a8ddd015a0b9417582df1cd639c4736824d040607fc7308e63269a399c01f9157275b0ce4141534da1920f6c981532f80c60ba431192eb84e2382e41980071c1547e603888c901b64bd416b82f705e239ac7348e6d047e451413d878f0fa647e22d7c2e9097e137c26b84db0cea39ec73c8e77092603ac03c85af09c94a7e0759178a49307e41038e652eaa39ea919c56d25f148ae1728e7ea447080c0ae521dacf639aa8d3ccef1cc9468607e82ef050a4604824518799de201c3af518185de01bc737834d069219ec73e80531ce612247388051299e03f4464836f062a310cb0c8e7f19361c141d98e7b182246a49ec473f8202469a0a8c2f701fe351c73281e32e5e430c82489eb1ce6007c73d841f050a14bc30e873f02a140de7739036a29f123423784291ce545163118e7ea1b7187486d8e7905e639ac04382ef1cda39fc03282d7264620cc41587790cea036406a87030e0a39ec2e785d30bd63994879c3f50431436e1798e6b010e0bbc7368e7f00ca0b5c07884c7093541f60f7806506763ec488b912b0f12004413f4fb1801600347d84d1f85ee347c734507985ae0bbc1788e691ce208fc19d827f21c24efa822c2cf054e28fa805c2d90f353c0e1428035018e11ba76ece77259239d274dc2d9054e46848c0914e9c7714bc6b54ddb898a41126ecd46b0ba1375e90e8e6e9ba739bc8798e66802b004c00a814d21c209ea6e8c7e90fd6418c869814d002209ea6e7c6791cf937368198e789b9320043fe90ff2ba5371e31a92e308dd370603580fd01b536f619c835d21de39826dcd6470ae249641d181a29b6f0de40d2819a9b6b079416e88329b3f021c17191169b1b367c6c68db182ce39ba6cfc1651b62367c73c4db39b0639d26d8c4c31b5b13046d3cd311ce936360be83511cd2377419c80af097e344c0be835506960d3c7388d9f1cf2130c2488e7500fa551c397861d1b19367e6898cfb02fa0d541a58d831cea367621a90329b1b43b4b5c4d8389a239fa6bec431206535ee73783511cd135e68af92ea9aef07bc6bace6f06a239826b9cd751ae639b26bad24725f935ce6b981e319f639826b9cd6f00d2022426080ef10661ff46b8c0ef19dd35be16f8e7e9adb))))) (q (q (q (ReplayFast.packedGroup 6 0x4747318085246200ac01280bb0842036c06e874b105619c473f4cbd9cfe00ac01280bb0842036c06e86391cd2047473192310c52134465e45b99cfe00ac01280bb0842036c06e86391cd204747319231099a16e473a8629197b32f473281e11a0132f606e8d47068a11e4a0b8ddc8b7316e42108121023e00cc689846f0db24b822dccdc71cea39fc26684970056009405d842101b603742dc8e710c7239a408e8e63024248c4084803308de187465e8dd91cf5371e73f86391cd218a401580250176108406d80dd0c7239a408e8e632462132468081e11cca351c1a284790e2e3772680cd172ced32f6033808503da43e405e83390eb60fc41bc93c08fe70d3c737457da30e1d32210c4210c7239a408e8e630242344473c8e7f09ae136426a8e751cf615f473b86290ab21fcc6ee80e91cda14948238cbc8fe7398c6888e7909aa39dc26c8e7b0ab2135c73f8d471cca03b47368dc71cd2344473c84d71cea18a456644218b7239c42108e6f069e3402210c4bf0c7239a4033811d1cc60214918874b105639fc21084db25e5108608e8e630c7239a473b8e7f097e021491880670e9a1fcc3a5882b0842156473d84df25e739d43148670884312fc019801d093a10842278e72973f43ec14a45b9823a398c31c8e69004a00ac05d8e7f173e037468880db1cf2135c26c84d51cea39ec73b85590a4a4c649e685b8973f39fc979811d1cc6021491881eb0c7239a40338edd0e9620ac0198b9f1cf64bf4314846b1ce94bf638292312ce52e7e76e803323f639d473786391cd218a4033811d1cc6021491881eb222e1ccc88a81691a1e2e7c6ee4edd89a2133476e52f39cfe18e47348067023a00cc97986d925fa054626384d102a239e297ec61d1cfe398c0f5808524621d2c05e882b0eb61dfc33b87051cf65b440f58109004a00ac05d80db0ba2173c2a785d30466063473283b304314bce090811f1a264b8630186ae8c731e6497046378c6e18e435752319cfe48c416b803105060bac7388d5724614b860188282a46b21ec7305231a2ee39a28c3c7f3093945de1748e7ea2ab1c34351865a9bb707cc680834f1ce1362e0f881e71cc235ae6d88e648b5f00d4235449b83ce376a13fc62305d209ec3c788070fa616ba013c031017635ac2638d110c3a0194013827f1cd20934735808705ca126a13fc0271a2208e401680bb05d209fc04380891cd639dc176824709b6399c6e08ddd1b1609ea13fc2e900ca131c68882390176445c3a58789105609fc19d8e6f1ce20bc40684027805a009c0f881e303de39ec7328e7109be4c22894c4c709a2133473c8e751cee024443c511383de0194688912922aa1cbc39987550296002c88951559a22344cb108e7322be01dc23e84931cea39f431a846aa25307bc0328d11000600140a590ff222739fc86fc4c705d6445a704ce7103de39840f2882d82ce39923a1c52900ce02240f384c50bc6344405d82db0e861d3470490fd034a20b4b518e62a0d3039c03b504788ae371e33c863e9b5b1e3c87687ed0e5e117c004807a828b11f42688dad03e607c47388e611b8e18740a24dc788fa13446e381459a2214942ec81449b8f18a4734835d27b536b623e8d1109a201a4172808710661cbc6e38dad0c5239a499496af1ccd36b604382e509a201a4688874d0fda20cc397847d1b59371e0348d110e9a1fb4419872f08fa18746d6d17710dd360e17282929acb03fc26c81df1cea02ec8da8e671aca39b4923972f1ce6462c20f84731cd2444c73f4d65a186077c73a8e73083e11cc7378d6f1a8e399407681691cc2078c2958d8319fb4fdc22e41dfa3e610c42148e73029e33f48f9415b81760b5c16f8dc11cd9034e19d92432d71033e86993b68177034c6ee80cf017639e40619245090a39ca069c0cf017639e40698e7501ae121c69340cf817639e406780d31b59033e05d8e7903be056c73280cf1ce2080c0ff82071cc24bcc73d8529029a371c3af40cf817639e46888d65208e056c73280cf1cd2019c0ef82e720d239841028ddb1cf541a60678e6900ce02ec73c8d11208e077c17391170f120cec13f80110e41411e0698e7501ae022473b843120cd40f639c8dc7900e44320adc0bb1cf234440678e6903be07dc0fa81f902b63982688c0eb01de34426b2c61d01a639d405d8e7901ae355623792c9085234b697e8e76973f01dc004845e81a702ec73c80d31cc207dc73282051cf617742fa84790a4a31f20adce711cc64bcc173833b22510516823846081a702ec73c84c3019e39a429580d31cca351c0fa81f91bba398c73880eb20d1034e05d8e7901de461c0678e69173e034c6aa40bb828a39f405d8ddd0186430c82491091ce6533c0108aa908ea05468198e74828b02ec6ee8d471cca033c73486791cda0b6c07680cf1cd2359473d815b02a202140058e6303fa07fc7308e71028a0cec6964d659aca08147304d658402398c1038e71019e39a419d91551a5b438473880cf1cd202ec6ee91b5246a399a0a8c0bb1bba033c734806703be02f48318cfb1cc2054473d8207040239c48aa8e6282a302ec6ee8d471cca033c734814525e607fc738852927e105160ef922e8177033c734806703be02ec73e81451ce207e40ff82071cca398c73d80e7010a054473a815b0cf2119c7368e7305b6010487a4151828a) (ReplayFast.packedGroup 6 0x39c41e082511a2a39b417783c58cde0d9e30e828484a339c412881951cea04240a88e61078247543af87ed21fe049c73481f10a5e011c731812300ca48c4018912b1b3e003c735846305e618741458e7f06ce1b6c382898084a3065473a810902a239841e091d50ebe1fb487f81271cd207c4297806524620f148958d9f04a10f160238e63024a344c68a8e6d05de5ab430e866e8783049c73483c51cda345419c81511cc207c4018828721b60a0a093c1511cc20f0419d81271ce10f0639f8e6d032a39d473f86290782054473081f10a5e48c4084866f1f6244aa093c1271cca1cfc73681951cea011c73181511cc248c4084801d067239bc20292dd1cd6021c3c380dd01ce41246ee478783e214bc87e41278e7e39b40ca8e751cfe18a41e081511cc207c429780471cc648c405d8127010e02a47d88e6b20fa0ce47388e6f080a0e441f341278e7e39b40ca8e751cfe18a41e081511cc202ec3c381270cde0ce419d8dd71ce10f060ca8e7502a2398408482ed05e239ac738833b078247523c3ce7f0e7e39b40ca8e7502a2398408483790f0e0bc4738833b22ea46b48ea4787832a39d473f862902a239840f8852f008e398c9188025024e344473c91031cee3744810473f9cfe34540a88e6103e2065473a852f246218a4068412782a2398491881f1032a39d4297810921f9034693a967508c5011e73f81271cd2054473081e9032a39d4918862909a2011c0688e6d1a2a1e1c19d8cbd1ce1034602381951cea049c734862902a239841768e6b0a5641e2023c1951cea049c734862902a239840848025005602ec43d804701ba344468a866f01b639e4736833b09b213547388e6f1cf639dc20291c91bc9011e0ca8e7509a2049c73481511cc207a4042806524621d2c86980d11cda1cfc0238e0b1bb903460a88e61024e39a43c38e6f067639c40ca8e7509a207a4918808500ca1d2c415887b0c5202ec0684787832a1e1c73a487b832a39d426881271cd218a40a88e6103d20214918810906721c84337c1951cea05447308109004a00ac05d80dd1a22036c73c84d909aa39ec43d8e76824f00c4093866f1a2a25ac736466f824e34040188d0f0cdd34060ca8db2824f00c409387cf85ee11a66ab8282824f049c73e84691a2234549df44699ce2049c73e862f08d2065473a8e7f0f0f1344337c1511cc202140f4810924621c82234c1951cea39fc26881511cc207a4042806524620424019803106720f147368d15050659ec3a280d91cd61d8c1bd818d0a9e4be2093c17f032a0544323920d1d2218ec3548126860b135c73c419582a23984019819503e247cc73d4195832a39a401581511cc211a419d8e7124621f3c30e8787197a0ce405d8e6f060a39b420288791cf234441f780651aa639ac96e8e63010a1d2c415866e860b48c468a87870f9e18746a98e6b02a23984234833b1ce20ce473f8d39060a02141f98d4c860b345469c8305001a502c3d34cbd85e20bd47368e6b1a2a354a0cac78708d20ce40a88e6100ca00c48a0967b050639b473582f71a2a39c40f7819526460ebc3d5967e973f031c833482d82a23984012802b017648240828e7123160cec73447d1894a4ee473b47cf806611aa234c46909be39ec0a88e61097e07c426b8e791a22042491884db1cee022439047cd9a6e43e21e0d0e1276d065604381511cc248c408480bb03de065473683c11cd20bbc1e28721225239fa1e2c2ef00624eb21e0c1511cc207bc043806524620cec6e384bf09be02f473d8e7f0f9e45d20cac1511cc207bc0438065246200cc4168e631a0239dc65e8e6906761f445cf87cd222e0f041e292610982132c1f987031cca39e473d9215032a40e23e8c4bf09be4c8c73d87d11cfd32f64168e63024a048c0a88e6103de01940188d130c6e32f406c84bf09be0a2c9918e7b1cfe0ce43e8c7d122e932f6689882d1cc6048c0928637197934064168e63024a048c0198d1309b637346808e689b9b136c6e3c1511cc248c4019823f06762e7c3ca8294973f1e248e393b6905b054473081ef021220b40c6854f173e137c26d8e7b0ab239da5cfd23102a239840f78065173e4c8c4158e7f197a351630e86709a8744ac687c339050d2e7e73f84cd208639da416c1511cc207bc043806524621d6c05e8787897e11a6019906688430cec13c41519cfe10840a88e6d05da0bbc7358e69173e1e1c234861d0f0911a65cf842102a239b41778e6900ce04747318469010a48c476e874519f639bc6ee80e7105932f6019846e973f0474731842102a239b41788e7105da39ac1bd82ef1cd208fc9188b9e82a3108406c8121023e00cc68981511cd232f473a8d018c6e11ba65ec1511cd2345467d8ddd09a239bc08e8e6308d20214918803106a20a1c30e8d0f0e391cfe68a86291bee351473341518066054468a846900ce047473180852462445c21080d90066419c73a8d171a8511a621080d9018a04747318121023e48c401980ab017207840f58e651ce2351c17b8e7f1bba39a42348e750b731204a0b44698176344c8fc84691cf91086090811f0066009401580bb1a26108406d8cbd1cea16e473281030e7e39b4237949f20c239f22dcccbd1cea39fc01985b9098e373231ccd011ced16e608e8e6303c232f473a85b91cee18e4680c61d259118e631c8e6900ce)) (q (ReplayFast.packedGroup 6 0x399c00a827f1cea21e41288e78878b42fc142427f82b63774241803f097e009405d926900ee39dc39784dd0fc639ec23092491aea38ea092ce7f1192056c6ee80bb05d201e48c780db1cd605443c290ed0e5e09fc73a84d1024909fe0ad8ddd229e0f1203cc2e91192056c6ee80bb01b212fc00a81251cea21e426f84db1cf239ec73b849300f209fc0f681f3047e398c7388e6b07224c0c11d8e66824b120c38b401582b63774092801486b7056c6ee80251a260014020803f1ce6399c86482451af20ce41ad9234878b34bc0adce7f078a39f40ad86211cea188c734861d08c603147814463878a39f40ad861d0c4239d43118e6920924b8c68d445f81fe40da0efc2df222d056e0ad8e79078a39f40ef8e75218639cc23a80ff2212533c6b28e7b0a4a31fa0adc46311c6077c73a83c51cfa11ec68884d100d223246a38e6519de2004403911508be118421285250a5639dc73d8e6108d213740ad874c88c7077c73a83c50c7e0f1473e88471cda03f482491811ab9077e0ef84d7078a19ea0efc3c51cfa232405d81df1cd2118c73680fd2315118e0ef8e691ace1cfc1e28e7d1192056c6a38e6508c61f3c738446389a61c1485386750fde1e8a0efc3c51cfa23240ad8d471cca077c73d81e70cee39c43a18e6d1a2a118c853474383be39ec33b8e710e0a0f1473e88c902b601ac05d80fd231e39ac3c2878f0fa659ca33bc4d3078a39f44648d471cca02ec69d8e6d05e23702231c067078a39f4464806b004a1e9c3d1878924e609ec9e98e770472399c2188051006d0f162318e7e801f130c0f184790a560f14007974088c719dc7368d6f08c639e46888d471cca33ec73081e300ca131c3a18e7519de14ac6e443c588f20f123a1c73f0e8e39a469886771cda118c73c8cfb1cc2351c3a18e648e8f18d4971846c8cef39fcb9792471ce633ec73086770a5614a473a873f83be39ea33bc4631cf212146a38e650bc6131c6888cfb1cc2078c63e85f503be39d46b9841f19fa39dc26e815a88c74ff423185af81fe3ba2231cd6f1a2a39fc67d8e611a8e39946b28e7b09a6078c73a903b0a5e007c02993f71ce633d420f8e6908c61874687910a88d3399405d81e703c239ec73184dd1b7215c42e443c583c614ac67e43c1898611c48e0425184a2136c1a9ce77094a431c739425184a202ec9d2434d89be355214ac0bb231609469ed81051cf2093e737819586720d441a68353069239848898e7082a74c34731412581ce35aa00ac8c91a2a39b46888e79017601cc0a888791cea39842958e61119234547368d111cf202ec039815110f239d424180af015602b40928e7b22e601bc7348625002a374422f41259cc2232468a8e6d1a2239e405d807302a221e473a8483015e054c092924900de1894734415389061fa43f690630e7206fc002807a82a3377468a8e6d015e0bbc1768e7f1cd239ac311878502a239d42418dac82a337740738e651b62398468a8e6d05de39a41788e71067639fc31182ed1cd61e14876872f0f16418c6888e790156052c002807b091a119c7394125817603746888e79119234547368e7f10f2036c73a84d501a2109473b410985ee049473581091cea049e31a85af0509049624b925d2661042617b83ad084a01a43f787df0fc61e44266808920ea16140848d1525ce20cc7339321219618741ae867708c639840f492fa821313343ef90750a9e1fbc7368d4505ee1d543c8802501764f6c1428239052a0de480f8dbd1cc5034624192e4819f02ec037964f1cd61cdc3d5872f0fde018c46480db23160bdc7368e7f1ce234542669273049e0eecba14047869239ba012c033032a39d40238e63004a12fc26784c9019e39ea012c0251cfd033e1e28e76804b033c0938e7b004a011c73180d11cda46a473c83c1024a39a491881951cea18a423c94c3262d03460ca8e75024a39a431481271cf6033c12883c102a239849188025005603440f18e651a8e49946ee8d411cf1033e1e081251cd2065473a81511cc248c423480cf1cfe18a483e8e7105e20bd47368e6b1a3e1e1473c878f0fda4c6467a8e77206a39ca067c0d90782049473481271cf6065473a81511cc204240558d111a2a39e4736882d05da054c73f8e6b0eba18a406744699cfe011c73181271cf615c473b854f0782049473481951cea18a43f843c1832a39d40a8852b1cc1049609283c105de39b468a81511cc20bdc73881ef21b50f060a88e61032a39d4295812505de39b468a81511cc20bdc73881ef05e639ac0439231021200c46a14125878211a46ee8e7f008e398c09281951cea00cc00e8025005600c46898283050a45b43178e7d2342211c736446982a239840938e7b04a248c408480310e7e1d1c0f78e71006211a23c3c4dd2e3d1cfe0938e7b008e398c01980891cee19be26e83c58ae2128a1e0c1271cf609440ca8e7502a23984012802b017639e493284d91cca036c0f180ff1bba14ac0938e7b008e398c0ca8e7502a23984918810921fa1f9c04484771cee39cc2b8903484a3009401580bb01ba344406d84d91cf1049e01881271cd2094417b93ad024e39a412882f702a239840f881951cea14bc0238e63024a048c91881090062344c8ea875f0fda0f0489580870112003c7358e7708c61874145865906be1aba1e0c031078909460938e690062) (q (ReplayFast.packedGroup 6 0x374063815b1bba344c00a8e79068a0414732817d1cda0d441a78355069639a4738954705b6079430e8d48802b009405d815d1b1a0ce400480dd018e056c6ee8d130922005473681011cca05f40ca834f06aa0d2c7348e712a8e0b9c0f2861d0f9900560ad84e100120be46d88106801301bc73a807b0012137c6c58e7a801301bc73a8015001239a403d80cf1cc207bc73880bb00e24bd473582db1a2a0424397873721da1eac3c283010f3618741528e67218a11ba067c0cf1cf201bc73a8015001239a416d80250176057419c81090e5e43b413e861d1aa904260678e7900de39d40ad8ddd2dea349a03dc0cf1cf201ec0378e75002a002473482db02b6377468a81091ce6010424391791a6e022431c410980de39d4214806f1cea419c0378e7509b639dc044846b0c3a0422067c06f1cea049406740d183c63992067ce7f00de39d426b80bb00e2033c06892f51cd60024734807b002a0b6c9d840cf819e39dc044810900de39d4092c61d27c9042603d8015001239a416d815b1bba345403192ea81a339c426b80bb03e6079473d8e6523ee17ac9bd85ce819f01bc6ad407b80de39d473f84cd1a6101e63148e7e80df39fc0ad8ddd002a002473482db1a2a16e2023cd411cfd002600a800929a1009e39b87ab2015002600482f31cd6005468a80272246399a013c0091cfe009c73e815b1bba0bcc0378025048a011cb2e8e73091a3c8c9648aab0c4239d2023c245002a056c6ee800905e60b5c06c80cb00de009473b80cf24be39cc02f8037085e198a013c027232639d2013c00905e639ac73f802709a20bdc73880151a2a056c6ee8063008e0c0c7334047848a4bb2013c15b1bba39cc23b802700120bcc735801505f2011c9e890451ccd011e0ad8ddd1ce611dc02080091cfe13441798e6b010e0bdc73882d7002a34540ad8ddd1aee45e2013c00905e63c8a004c06f0176002473c91051cee011c0138e74808f002473c806f0176135c06d802f119239f431a91be804f002473c806f0176125c0138e7b09b2593c32f402782b6377424084c90112005468a815b1bba009c73e8e7f05be011c38e91790c3a00fc9908e66808f056c6ee81f31ce204246994027802a056c6ee8e7f0c420b7c6c5911a8013002400a84e12939002600a81271cea009c30e8e7f05be011c68a815b1bba01e401c8009007e21bc73387eb048a1eac8cd826a808f130c0ad8ddd08fa345439787390fc6201c2d54027824e39d400a82f902b637749908e67007e01e439b87ab1ada39fa00ac15b1bba39b400a8e7d008e01ec73c80271cd20bbc31a8250804f01ec73c8d111cda011c0388027017639bc092918f01a212fc26f84db1cce39ec73b8e7f047602249e982e921a6054413841259cde01ec73c8d111cda011c0388027002a39f40ad8ddd00c602ec735808705c21e143c490d3028a049406d84bf09be1d2c73d81519bb64ef473041258122049447241459cd6021c688815b1bba018c1788e7f1ce2382486f41258c5a198a068c07b1cf239b402380710176463c8eb84db1a5901ee03d8e6c808f005473e8679008e39d405d8e79024a39ac047918b01a239a2092ce75004e056c6ee8e79024a39dc8be87eb21a6054413f8e6905c24edc0a2872506723484730427f851a049400a827f1cf9054614681251cee39d473c80151cfa0544734827f92ea198a0a8c02702b637748be87e521f608fc17087251cde39fc7048d8305e245720a2c4c302b6377468880631cde10147388e090676367c3c493b6824b011c05d8091231639a473c8e7501a30a0473f40479cea009c00a8e7d02b6377468984bf01a21bfc092827f0cf239fc73c82811cd225d4bac81510c660a5473b84dd1cf605147358569008e1aba14ac15b1bba11f468880bb22fa445440084e5094a174c739844b0b3e08dc8d3428185d2056c6ee8d111a7d09fe187812482a359ec86482d2824b00540138e7d1cfe056c6ee86791cf211f468895d9097e018c0928e6904d2399c7378411080a3994738819503ca59ec73596af0e66367a092c15b1bba11f425f82e91cde10442028e651ce207943928e7709ba39ec886870523062012068cd13024a0344aec4125854a009c25f8d131cfe1c0415e82c51cd6399c11e8d5881a34894737407b802a373a03cc47d1a45009e00a8e7d275e39fc0138e690c5239d430e92c906a5009e00a8e7d275e187400a8e7d266239ac05d8e7f05de4e9403c8e7502b637744ba81451cf61374330401582b6377446480150c3a009c734829500f239d43108e7e80f30bbc0ad8ddd04a20c12013d145002b0054470801500e201bc323863e802b39fc464864702b6377405d8015004e39a431f8079231e036c735815105e2021c3c28e710f1243b4397807d02b637742468e7323ea369c9898e7a804f005473f88c90c8e056c6ee80bb2316009c73a8e910906049473c84d509b239dc73d842501a21fb439c827f2192399c01f807a84ff056c6ee842501a21fb439c848311921b741ad807a824b056c6ee8483119200946898d1104fe399c86482450dba35e473983c100821fb439c8d22804f12fc17788c9004a02ec43c84df08ca39e473d81250072417c1408026824b056c6ee82ef119202ec43c8e79092634446918739100e176427240159192056c6ee80bb024a39a414a82ef2652) (ReplayFast.packedGroup 6 0x2194b1488628b87036c2e191548e4b170c3864721a07e46ac16a471d8746590238bc6b30d6a31ca34cc0870f25095e15082568cef0c6c19a437b9f160dec7c746758b4644822aec5b10ab9198e9b28ae68c73428419f46378d8a18ce358913e8c5f1bc418e8858865f202435b832f10b116e635b885d0df220ec3db85b88c5b199c13088370f5e16e6b8886148b5717e432e4569a68e221444587af0f8a1f7489c94c72766578a249c3b30e1111ee64f8c970a763212234c59f03ba074c1d1960088cb5c741344463a3621982230c1e3042910462fd86cd0d31101e18d8dec87871b64b0943c18c921b048834369a16e22143e2881d2ae20dfa0d0c19b034208042ba436781260aa47b24365886a419a1afd32706be110c554435f88924c9a05cc36f267902be2a38815102e1f8c3be845d017202bc10a435b899e176c292845d2e12151a1abc20305ee0f9a1aac3af077e31121a9c4d509450d462459649225a41a21a7d1e721b2473a1a6c10d0ea10d2e0ec805503ad0d2642b868d0c250d161d296ca864f01548c24305886a11aa181d5ad17790bce334866516650a5665f8ce485071b64369865685031954b0c427f87224c4213ec5c7040e4dea13cc29d07420b4a138c6b7206109ae224896284cf1a3481242518752075a127c6c31579093604884dd260909161cf841483bf1bfc20a4195840255220adc323064d054e1d392a882a30c3c2094145ad3e196a093d6132dca036a092c6690132164c81140c187460302084c3410a522152068d6bb10be0a4c3b38188819f044487540c1a54a5644af295348177081c2e7407987464db2038c6ef0d6a5652037c6ab0d460d92023c1172cb1009607681de802b0e9c20b400981de48a2003c0592ba90016003833900de39a4002922b2439001e0028007000a00249158e6a801301e4738806f1cd20054730815b1bba011c00480dd004a02ec12680711cc6455c01c803f1cce0aec1334079800a0bac73f407187224c3496d901f0b322fd2037d1770009011e00280090202001e6b78e6c800b00146d38e7e800b0054730800501a2001409387370f561cbc3f180151cc207a4731806f000e39a402380711cda0094067835706be042473a80791cce0304735824d261a4b6c60082d48183002406e900a80f300241a280c5018202fc0128d13048a01e47398367078104260048345002a39840f88e7b03d2398c689834d24ce18da067c009000a049c3978791002a39840f48e6300de001c734804700e239b406e80c502b6377401280bb021239ac0678dd282134c3411592dc819f08f474d400580de001c7348047002a398400480dd02b6377403190f5000a00fc3908e670672033a023c0151cc2002406e80c502b6377401280bb1a26021c04480850166000c0058e6b1cee398c03a824d07224c3439792db203e1d542b5814b17ea59148f5400780de0054730800901ba03140ad8ddd004a02ec0238e670476001c39787350f2243b43bf8279067239bc0848e6d1d3639ac09283f3080e39940f1836921ee06940428152824b056c6ee80bb008e399c11d800901ba031403780070e5e43b413c83390f2204247368e9b1cd609ec00a8e61024a4b748f481e91cc5011e00480dd021239b402383f322ce001e00480dd02b6377403a81270006001a023c1091cda01bc00a8e610012056c6ee8125000e078c7328345024e1cbc8768145008e39d20a2c009002a39840f18e65068a07c473d81e91cc6031c06080bf004a05143e88e72828b017c2148037047209ec30e85ca824f002400a8e6103c639941a281f11cf603740ad8ddd2c4201f4739847923ea39d2003c1091cda0054730800901ba031c0ad8ddd00c620cc88b90f5280a1cbc3c4800700fa09ec22d861d08da39d2092c0151cc2002406e815b1bba021c04280b31cd6398c3c1878c821301bc00a8e61001203740ad8ddd020239940f1878d1cde0ce42028071010e02146a74071802a398400481011cca078c0828e7901ba031c0ad8ddd00c620cc87a872f008201f4739847d23be39d2037c00901ba056c6ee80151cc239c40f7806f1d3e39a2037c06f02b63774038803f1cce033e122800900f703141414071802a398473881ef02b63774031800901ba43d403780151cc239c40388e69067622ea038c3c300df00547308e7103de002406e80c102b63774012833900de39a403880870112002c7358e77049a01ec739965d1cce052c86e916a80f701c400580030672005473081ef001203740ad8ddd00f639b40828e79090e4cac03b407b80e2021473180891cee021c735800b002a39840f78339002a39849f9815b1bba00240638d130e5e497c73e93311cde18bc36e83490d5e15cc66b40718672005473081ef001203740ad8ddd00c620cc88b877921fe01c400a8e6103de002406e815b1bba018c01280bb1cf20d140828e651cda43bc1fa925b1cc636dc1b44079848a35e2038c15b049e3772037c0151cc239c40f7800901ba056c74f8ddc802b009405d815d1af6005473a807900de39b416d815b1bba005473a8025017605746c6800901ba345c38b406f804a02ec0ae806f0fe639c2037c0151cea009405d815d1b1a0ce40378e6900f2002406e815b1bba0b9c0808e6503ca041473c847d0f9901be01280bb0f32057200ac025017605746c683390012)))) (q (q (ReplayFast.packedGroup 6 0x31c437a86f31922281c5e584492df61a3cb1a5129a21644a4650514398ee112464c513f80521414b338036a2534374894912b8d4643aa894d0dd2196448e2ca85bd0e26197487583852875446e4e682611411442e88592bf21b9444e01486d30b2e13f49ad86bb1bea53e435791130af5444601491b0a217444401490dd26b637d42cb84fd2196442c2bd838b0cc1442e01490cb21ba4d6c6fa910aa2270e3c3875111ad964372885c4a11a820a8432e50f9978e2dcc501963518d943deb798c76a1db4afc62350eb8b7a1c32870c4491875437e11b94388b87127c2e150dd8dde2a9286dc6072cd543660ca865aa1a714ec6054c09981614dc60450cb8de22a02864c5bd2906313c5e04135832604d285fd5ff03b942ae2c39540a05b1bbc81650a78cca3c5a851c5a30f1542861ff8700a13738c4052507d8b2e4ada83cc6e50d4a4e8a83ac3ad2c79417e261845c9fef153c2514fef8a9e06227d3cff71f4e18947f7505b875e57b47fa504783ae4c7c0e95045887a258a81cc3a905993c5e377961c9cdf39bc78b4db3863236ca81bc4490d1d40a633296f6a04b079c10a50238b461c4a7bacf6f1ec618a47ba50218252147a805c22b2b393fe6150839a83b701740ed4fb1a5564aba7acc4fd20353cf6357839326493c0eb08870e9dbb2ab456e864b15c12d4e18e831b16a53afe34783330d221a5c9614ea38b3e147a74fc0fb248a147a5f2c6db1655144e35d8be50a2621ea595c3dd0e1d2c8eab68b2b0a6e2c8a74dd05524b93a4eb8a8a5e9d233a440d681a91dd53a4600281a71d413a260c092889cff0234a184e7d9cfa3afc0788eb89cfb038c0728fbc9cf740cc33d4e799eb2400a73bc2a71d452e7e2148b9e83df078c0f78f4e9ceb020c0448e9299af15b426e8cd69ce7060497d4e718b36147a737c5290a563faa736cd410a3514162828e6c84a308a42ce82509cdb140c01b4e698e1e17420a5ce69029539ae26384e49cd314ac8b84e6780a209b2732c5f703f617ba731c6d70dcd398602b826c9ca7162ca704e3b89d219fa714c6ed0de230e2170c665251108fe11f82e10525373e69096071b9d382e304829b0cb938261d0829d05a127de35b8591025a21da210c1ef0676490c21049e18a52211a4abc1ff071e255a4efc9df13c227da6fac6070c1235026f8c9b50c9226ca6f6c6ed258901ee03d90489bcb09849b04dddaab2299a6edc5930b1e280209ac13503a5114e02984529bb32e5429b8b8a870f0e1c2bb4dd7a33a19fa6e9c6a90cb537460e981dd0b32575a6e7c03d01ce01d26e6c08705b2445a6e4c2610781067e9889029033e14626e3c5250a523c4a5a0c6650cd22d026e0d6d10b911e9e32587a69b7b0d943224db9875226d26dbc6c70b4e427231cc63907f11f0e1d787c31ab536ce36290b49b6319944f34dad8d62500260bca9f182d369e1d98d749b1b58e41fc4d8b8b4e0da23aec3af063a1b143dd87d7067e0d041fc83f72c4603b416d875c9b071bfc3eb888507f235ac98a4d7b8f8a1ef46a9833e994b1b141d7831d267e0ccc3d687af0f7244943eb8ca52d0e0fe41fb82db21460444076814d0ebb44443ae4d77a7fe50626bac3f9228644ea6b9c28526620bbc1674d6f806600840a14d6d851a3c8a4ffc1812aba44e24f4c9e90ef90da60c0858706d1277e4f089de93d343fc42349e193d227fc1df89e09ad7082cafb4d678de20ebc8b04d65a62a4524af94d5d87661bb4439911d224a1a2caf14d5b875e5a1a069c1ef01a527a61d983af13d1356680e930a8ad30ebc18e85692831355ea17877085c70b9c1718f8a868f0d1c1f44d55a1364c52320c1a7298d114622886409aa75a1c1be884721c21e126a7c11f244535360d0857a9a931aac39d4d47877e1c226a2c2250da22fda6a1ccbf19b9350609b813f006d21be0f0886e9a7f0784b2b435180820d42210c2e70841003e077800e9a77021cb664d39846a5a3a69bc3a7286d33ee3768cfa99df33bc9bd4d338b224a4a1aec58d24f50d5e1ae83569a6303f46ae4d2f8bce46aa696c6032d9d075618781d49a4f00ecb5b4d238a4a594a690c1a72c9533363818ccc804700bc0114d1f8b2e4a7268dc0831d11068e0fe81a29a2f03e49364d158de250ca035c06b2c3d344e26e8f3c9a230e8ca99468f8d6a1a3a687c591258d34062ce95fc99fb0e94b054cfb8d6e55a267ac667281133be9ef9562997b1654a644c9f8b3e51a2011c01b0045323e1d295ce9803160c9a04bf58b1651f25dec59929212af6327946e8a3b10a4219851c92eb31ec64785a9190d25ae6fa95d0848f09a413682472d8d239607a926c91c303d46f841958ae2065243dc05b215521be0708e28908f07a4b55482d8442106204dc2a90135205e1d183a92bb5202602c842b089d20160ff92f48397038c0e547f38fe6120423c84731c951fce3f9848b090a394a3f9cff9092239223f8c59b0bdd1fae17b82888fcf10a4227437f8d2e0dfa3f2c46505a91f463de833e8f9f16a43d147cd86ea4faa3d3c5fb1e4902e61d380b88f47084474e479ba15a05723ccc59b215a1e4e9da92010a31054e2ce83a725ae054a3c7c587030255023c6c6b128591e2e2ce97008f071b5485d47678d66192c2fd866520b63c923a8c59b291905461d281508e8f17dc3a1d0c302e91cfe46a843d28f2) (q (ReplayFast.packedGroup 6 0x3202390c68f26f61c446098721191547a69d08560a197432c6a851c782fe06048e38c8ca3af497436c8d2ea3ab1a3cb488632a3a331c428c50c98b3613f486451c98b1a2a9a8e3c4fd290547064f6858d181d46c64f68587181946ae2c991aaa35b081ca9783e6859f35e416751ab8b16281a8d4d3492309469eaeb901f23431704388519ba342295a85fc59f257e146428f850109fe113c8cd8059217d468e60a8d0110c1435609e859f045207742fb95bd1d4540865fd844e8823104486a87b7087a408489c51a184c228fa8cdc1db089d463e5bb96d516294636a9c8b76a31753e468f51558b162dda680cd0116f9411e649853b19010cb619683649b7b1aa43568dbc9a03098458d46818b3e340494a813d04523a8c2fb85f100b24c448234399873e0f341cc868118f61c3c38986a309ba196a340c41704621c4c8ce86809dcb0f34772927f0e1d3b961e68015043a4a1477286a32cd13816abb8c7a9017381450647178c8e5b520a5c14b1541144e369957926922034387887d07c2144a1c2c3851aa1052e0a5880b155250a438b868f0cca4d2472688570502191c8aa45138b92031caec8748805300a42894e7f805239fa282c0290a0939b60148e6c9beb00a46fa487b805221ea6a0c0291a812016014880482a700a40a944638052118a126c02904990a060148280824f00a4093510580524412003c029000d35e60148d788e9300a43a4518780525cb28b6c02922d9173601485cc998b00a4662430780520c1a8c2c0292c21440e01491029a2300a4688421b8052086a8c1c0292b55460601495d4879300a41e4517d805256da195c0290655327e0148c9ea2f700a49c851798052463a8bbc029260d45d601492f4a2e700a497f516b80524c228b2c0292319455e0149270a1ef00a494b50dd805249e2840c02924c941c60149208a03300a48d44f03805245ca63dc0292101036e01480da806f00a401b4c718052406261dc29d18e127de347863729424372408cbcb2b0e324a406d28b053a1aac351865f20e20654386480b9942052e4058e4d0c8e42340a58aa90cca21f42de880d09de13c463d480d8b2211244fb850d101a204441d87b704d63c9c34a833316f527de0968a568297052c40589a70d7257c2405cc3b101628345be859121ee320c0a5914309de143440887b726ca2f945e8480b9876459438b868f0b1e1994425885710ca420c4058e05294627da702c537140531c66a8870c987700a40a583a326761674af886a10d3655ecabc812693ef14dc5b945898cce162230ac5bd28e9170e888928a8b1309844fb43ff8c2a599441f414b8b8616240a583ff00521bfc3698725269230ea1ffc5c30b121b4c35c87010e1e0ffc8254c3b86ea3c0c06182312ae916262c48e0518e6170c0a5871718762804369868f21d61c3c63883ad0cca3852702caa10b86052c36987250b124d2401483a706ea089c70283d72ae9162601487170296170c8758aa9154e162434793491c9a0a04323866510ae455641c916b06be3c9a805d15509ce402a2e1d15702964d242e1900b194145c692e860320aa1912805c029269216f4389961b22a908ae01483a70b324d24380869b0d3a1c94387870d0cb658442b8831304565af480596a72d8219fa2e1c02901b2031c06b85c2a2d7324c2998c80a2cf1c4c38686a50d461b6c2bb92dd0cb945962f98c98a2bb14ec63f515782963284875c5bd21d644ac38986a50db6197496e9482a2ab08d4b0751458bf645128a4c02905024dec0649164a28b0c7436791d11ab543768948c9286ff161c439912503024e749bd85a3075a0dfc855478fa8861e3a813d25d0cad37463238cef191536ee30190269a5f415481347218b461e3a0a5c14b1b7600a436986b926921c3c43e83d707aa35448659461074a0c3c705928321b6168493287211a5e49ac9298dd0a1b700a4b09927928a5432e17a825521f25a726ddcdbb0295371607b81d89b771b4c387887d040e354417a83e71ac30dcc8254d518cbe436c32e44b780524e749bd82070db2180c92e8f232da2410c87c84a325ea513c81396d300420c448d186fd22f619fa1b5c67d229219ea0a5d14502960dac36c939d26f60f4c1ea837d8c064974b68904306fa128a1b5c36b15521c5c25b8aa098ef195c33e44b787a61994347844909e212dc64e8bd10bf60c743678edd21a912de1e984b718df192455544b789e2432c22486650d1e17ec360853721aa0c745e3437d806a52fa0a5c14b06d731bc646853718f50d5e27084b682972aa43328585228a1c5c347814b18ee1be43e5835718ea4e7492e937b1e46168c24b83ad051a40b434b837c86af1a3c89e414b9552112c224836b0c3a1b64301939d24ba4dec791966b208643e410382f50066513cb69901f07ce0d5c6e28d511b76358419c84d1022207a40a5436b9552112433285850e2e1a3c86e86470cf613848a7849706d5453e014867b0cfa4d248aa865b24121a8c38750dd889219942c2868f10ae20e479390dca29300a436d93c724121c328a2cc09182944a63238ceea217060404c81b6a1f31a9466b870ca1bb3274865c537190140de1d2841a9f630e847d8468f8dda1a3c5574c858a6e3212347d1290da6442c86e90cb0e3a1c3c87583dd14ae1a3c5508a570dea1bcc29989a718fe43e409690368d1f) (ReplayFast.packedGroup 6 0x428c44046cfa8da32221aac80b14010a0e1418bb905060d545fc4283982e0ebc54f8bd282970a0c85e814a8a270b4482b8e6082970a0c0a585130d9e444c95f451385061b3c289828302961b3c369859b26922042367c283215a1b3c0a582830da621843c7895c90c30a0c367886092bb1c3438783e7018a0bc46eb48618da61c3c8d6887c8fef432c38746cf8296166c36786bb0d020eac38046cf850642b4367478f8b8a50ac0ff91208d9f052c1418aa90d9e1b4c35d92cb257e2fec09f844e8d9f42b4b6b91491502269c55281810d661a3c5478a6d15462aac27a914487831b4c387887d040e4d243878d5105ea436a141c14b059e0a0c1cf83cd07320ae638787130d4e1a8c86c839685070a0c64c82cf02960f0464a91550f1e218437f8b7d1a02305418d8a0d0b1a2c6c33380990d9e323427e8c13193a17eca76879f0fee33d415c828d05f2197c33f8497290d1b3e1e98bd1182a1acc2a786ce90c30a0c3c78a0d0782325464c82cf02960f4c5e88c150d665b2c64686cf896e327464185fb0d9e169427a90868f1f257c16743c18506305464c82cf02960f4c6418bd1078228348e3878f10c232342de871290c34dec64e85fb0da21acc27a9023210d1e3e5be86bb0b3641ac1d691a287830b3c0a5837f8d76166c83f4283859e0f4c167828302960e7c4ae83cd26f60dfc1cc8aa900f246ac34786b110ae219ca3c8a0b07810e661cf90b886ff052c1678283079a45a4a3d86bb273e15fc1cf90b907a64dec4ae868f06fe0f0436286330c8e0e621e0c6b10d1e44f45e7437f82960e7c85c90d485070a0c33282cf07a60f041bf8283059e052c3c781a513ee2bdc430858d16962814347950b23192816589859714092d2e3478bc916962bc427e85972ad521865a98c1310c12bde3478c0d175a2d648e084fd0b2e55ca4fbd34902961aec347834520d630345e4857f16ea18dc39f8dd08f1f0b3c1e0837f0506052c347878f13ee4dbc4e689bb2356542a502c68f15ce2c4c27e957293ef2f2411589e28f1f0d14b6b8a0487830b3c1e98a8105061ac434783c10f1e06042c389f710e64494b4383ad26f65284505c68f16f6542c58c49f78d1e2d2c6f28af08f1f0f041bf8283059e052c347878f13ee26ec50389cd0b02542a4fbc14b059e0e9c09e90be90c32c546498dc916ed1e3e35d962d13c50f06167830f0a9e37021bfc283059e2bdc1bf83d3029627dc50586bb0b3641ac609878f063a09841e088611915304e36c8b118c0634bc92e486189fa16f4a41871302fe0eb4430478f8f1e2dd2505d0c9179127de35d859b20d62c4c3c7c5bd0ea10dfe16783d315ee0a0c0a589f70b361aec167906b06fe2c4418e9349141606043c784f516e609841e08c8110c11e3e0a5859b0d620b3c347878f0ea21c842df8c0b8cae31ec33e4a0b8d621a3c4e68a03223613d480683c10bf2475c5054b11ad221ac43478b4b13c62f1c18d826109ea1e3c5e785fb2ac90dfe358868f15ce26ec58884f50f1e0dfc58c4af782961aec167859b20d60a0c57b8b5904c2302c60685bd273a4e4c6098bad22bb0c641e04c0b96b2052c60586bb059e166c835828309ea2bdc13086b10d1e0f4c5d68319201a0f042fc91d718250a0e14191eb22ab052c1678345061e370625b8c768507304435882cf02961a3c5bc82831922257c504858d10e642446e08c8909fa0f4c2cb957317993706b1b8c7e92bf4dbc0a542839822257c35882cf0296166c63f86c313ee282411a87510b4617042df85bd0bee0f4c64484e921ba2f3427a91a9210e1c3c2fc82832e6927de340814a859f2ab41678a8e90231c846e042cf90221994167881112ba0e848f54961a6f6195a4aec665029642e4334880d162d2046167896122aa1ac40a5895d13ee463c8ae91c90d621a3c4088e15075a4dec55548118d1e2c54a858810a31f1a3c32486c1231e163431949f7829601e44d3495d8d621aec34796d7253615fc37c884b0fba2194a3c89a712ba14ec640909e92bb25744fb8810a2bb1a3c5bb920d16f545564b090d5a2ba324282cc59f25592586167814b15521aec2cd929b0822295c4d390590b26166c39089610db24decabc83dd024e23248ea49618b361c8435d929b0d1e2c644b0956b0d4a370282cc68f0c921b042c986329b8355e409347218b82313a208c3a321a90b3e1678a8e86ff1b0c18d86b10bf61924208427da73a09f46e042cf95521994554814b059e0dfc540872122aa1cfc35d905909fa411c36c937b2d3a3c8a82ccaa70b022a9239fc5fb0d821cfa390c68f231a4d841308b150a762c421bfc2cf1552052c358868f0d02432482c859310962194a3c8a810e424d841308b1306fe2c6282cc68f139a26ec4f6911b20b22812167caa902960b3c90491c924291cfe358873ea42b4824358868f0df2212c3db886528f2485490e918d29c644e290ec6b124121a3c425886528f24854555868f06fe2a92390c68f0e4148563478c0f182648369be8e14a4135b5c4d342cf82965b5c55482cf23f3164c4d342cf8d1e1ac442588650df21edc0a590c92dae51e44d38a81059e04a489c872196ea0dfc5bd42cf829643242cd96d70d761a3c9d1851f09da1a9435685012c261c841d691612062082c17c85f10bee17042748d1723ba384c8ba82cea3d719a458b4c81a6fa))) (q (ReplayFast.packedGroup 6 0x1bc49b04b23964656ea662d5311989284e50985412915329e3528dbc98ff1ab463f948295ef2bdc29e8543194d39861f083df22e537962c98a329bb70e8c0ee4191818606426ebc58f0b162aca6bdc197259931f60bd8d7b24452f5e2c98c7c97ab2f5c2a0853b17a937462c98585135937262c9858f139d370611a817c9b171b0c3628be09af705f408a817a9aeb41c43864d65a26e52645da4d558d5a5792697d16505760702680d49728b1335654c8649153532762c5858f1709286e2c9858f143527ee2c789fa9933163c2c98a14981b163c6064c958b262672648c59313cd32362c989b09917164c4cf4c898b0a162c66a4c85861e3b925e7cbcf0599320e07a82d096972d2c95f4c8190e64074a0c83b70bb6458263fc5bd12ae1c4263ec585144d31e61db8aae98e71eb43dc907a98df0e840e082cd05a21a8471891c498db14f42a18ca2914f22a445391d296d3162c5b44c5381aa54ba621cc170db6166c5dc812698831b0c3608b90987f47ec3864c3d80ae016c0ee4c1787c64f1a60ac59d20fd3046ad0924c981b164c4d44c09875642e25fcc5931365287e27484e7244d284e50f8a1297a355148584bcfa38a0b425e5c5a519c52f263239624978f0bbcb564bc5818e035c11b4bb98db60f948d04bad8b361aec09e82290d023a8c2fb83a3253656f40ee4ba18cca56fa10ec21d15bd2d661d394c0843b19245714191843a0e9c2cc819116b118163028abd957a31bc55e8aa884ab095432f4b7d82ee05ec5bdc04f20752dd611a968a96cb41f4b44912096b3487cb534b4b89fa165c6a681170af52c6e35485749627540c52e4ae7818652a2505c53d1581282635d84fd0d5d280e2c58ba093ff0f8c06d49f987b20f6c06d49eda0e219ea31dc2cd1cc20b42302c9ed0dba191c3028e9b0c7527b632386dd1cf64f2a4f1d6c50a3126ee10380da92bf16c498a488386460f1ca25948e904f1bc4a65480b8b0e27fa122c3c704891e2e2c38e728ebb16442c18a268e5b04e401b46cf8dda43021e8c3d101b5198e1d094fc8c17169ca018b128ad3164c4dd4369863254921aac19f155909468b08d6b2239067e358868f033e29b423d835506d209443ae85690c160d1450292bf0f5a04a49b2866310e61634b9846638cce2b9a2b4c3bf1922362c6448b79140a4afc3d694f284a30da4128819f14da11ec1aa8a810ad2164c358868f0c160d1450292bf0f5a21cc09486670cc5182e55286b10d1e19944054569877e257c64485870d9e322497d8c7e86d309444d3435588f629b41288355150217cc6ed831d077e1b1435883690ad21eec442810918d915a6332934a86d31a3c29b83690f5e58d45b94369863a0efc36286b10f7621941a0833f28f2354c3e582838cca1be20cfc25102960a0c30589e308f6067c3ae8c530d8a15a4396878b0422209c2d18369213a321c44292bf0f5e04a4b9848278f16084418e86c5104e217c3e387cb0f7a222c0848c7c904f05fc0c09121190d1e2e18e86c507f235d474e93390c721f5c32485290f151cb618e86c5140e27b429d85db110242749a38649110a35ec443456994123244108872c833f278c362814b05061ac42b4819f188627e441385a306d2427461f888521da1ebc094936516c9209e2cd868f0be217bc9208665101630fa0cfc31d0b36174c362868f033e220c413820b0be2168c440909d0c92221444387c50f7a5aecb43833f0356532c4344883863a174c36289ed041617c42d18881213a4fa49a38649110a221c076910f0f8a1ef410a96bb067e220c3be49ed9d3a4ce42948a02833f166c504872d041617c42d1819f06d2322427e96968e5b1f0c50586ce8ad3166c3478c1117f227b42b4820b0be2168c84e86650b261cb22b4cc111d3a15a42d1918b2361278e0a5828317a62f345d689e31772404c35f86b10b362c6ca63820b0be2168c332859322392c6e35887d70cca164c9a54a9f8b3617c2305c2511636052c14185f3188e1a3c3328ddb0c1525d626990d0904f0c7436283f91aea3a74abe93390f8618e43eb864909a614a488781810f8a16dcb5d882711071e243c245f38be631ca3c5c7c51aa5182e358878d281e40c22b4c68f0cca4582128c25126de48b4340825114da11ec54083bf15521e2c2d18aa10cca163c441447b82962aba128c14b05062a7c128847b16962d642b4831d0d8a1ac40a5868f21aa04f494a92bf09da46344ba860b110125d64ba85a70b6231f25acc68104a12d2e12886810ebb434c607447b82961a0423d425184a248b22b4cc410a7630f2128cc0902960a0c54f8b1b04a2311c2ce85d3063a06942b48b71045217c42d1934727d23a746aa954f01da098ca9645698b3a0c7436282290a6e17c42d18881213a4d1c3248885110e1f143de8d532c4d09462ce8c7318862de411485690be2168c6aa8d652a9e4fa4094817f0562094458b45698d1e1d7429b85f10b4615a23aec31d0d62160ca3286f926c2212c84b87dd0f96416c3ae4b1b82962bde6428c78953f2a7c3408bc50a6e2f1a54fcbcb0a762f1a502c3bf203a449442a85a3140a5a1a506c5a724ad282e74e87c30b4628160bf912093ef169c74e495f8b2e13f43a8819f2d2d182e99b860b2a9d202e0c0858710152576b3d94f090c308bc00a480b90e6449442f4153845e4d740a9878a8f1f) (q (ReplayFast.packedGroup 6 0x28dc520858f29a94b8655a858f24694b6e606923493cb166c35f86ed2596147c09489e4938359844e052d79ada0ada954c4490c3545763c6858f15d12d6636f8edd255245745ac92c4a58f547cadf8a5ea58b293c56f96d514cd2d6696183a70b3e04f45ac82272c12564c0eb52c39ca648d2955cad30b1648d28aed2ab15be2b8c53e8a672ab245727b9c6571ee54ade861816f0a3d4aae95492312276218c0a98399246a43545fc91351a73164c76b4153827a054c9558d38a4f7293c56f949b14cd0056113801498f755bc8864191832258c463d869d24f54aaeb04816f2c094aa636f8edd076a2c7c57b951f16e1467e04680910af13c068cf8f00a54b4d6c27e916ca53b036c1198174882310443404b378dde2cda6b5d3151ad6531a94bccd70cb543e687c865a8eb30e9c1b7875886c74b64a47933106c54a161b78150978313f42cb8bc0992f54a49428c9696b3167c5ac4363a8920d8a949c36f26e13a265688e89136d4a2629d854515454a1629e8cc697832f0465f527b893e196a93cc78d14cd49d62c5878ca4e71b1437088650f5e5392938c30f191e345c33f5269a6962d6a933c3cd073e0ae2702ce050b821c4a4f2c6e110ca1ebc4f28632a4cb382c01b52618dfe0b5292dd72900b209e2282c5930975118e10080da8717118c8c08505071615ea92bc17d02f207dc0ae524da48a03ec0bb49e593ca4d942f952498d0a501a921c593292949062c989a4a1ab2f5c86a8c99140a324257ec66915f948d635f86ed0c6648c63329230a467191c4ae52318cd229224b5c1f112d548b66dd904324b9313e1118c4f040a1d1a915c09d28a947268e4865ea38f181c8e3865ea45305c4b40522583a60e44387521f8db245c28fdd2c90cbd1c2e38590da98770a748fd8c3aa43b07040ce4c319862307c2998c24a42b0f549bd520d8d8a0c749a2520b818a0c2417a8bcea0531b64814925ca17b13f489590bca05347248354be7889240a25dacdb117ce2ed2904c15d02e947ae5178a190a66288a8ddcc71274532c62248cb0a2873c8c9ce937b053247aa221c44322853b7e35991ba9b1336243874cb5996a00da5ffc6ef0de22ffa747ce8f1dbe00125d9d14f0fee2ecc8fdc6a30cb947ae2e083e6a3af197432f86070945363eb94805504f13626909870c99f336243478d8f08fa33e28ead66b0cb51d9e2c98766996b141465a5005a00a46328d5c6652355118e01b84a108c547262b2870ca38f59ac251871301ae3d528d0d35b23412c863438fae937b26f42c8858716412f9e5f5963717c12ece33e867b2bb600d41a947f78fee1c324dec9bd0b0626fa204cbe7176610228e0c667141946c6a7c8b4aa35b169c3d151ab8cd22d0a66ec6ed0dde33728d1c6b32ded46868888a08a31f0e541f7839503fe0e6a804c47f1fc13bee9f2867a8fa34b243e88efa9f4307dc3c94c65ab7250e2619c1970b32140c250857a97fb0364a3146218c4618847d0443b8d4a1a8c21d4be7986631941d78bf28fa3181c32d430386062f9a383c6cb0e0e1f44443430386060efcad68bfca00b2d042a18bba9ffb5404804900508f23ff25ddc6651775463633291eaa01312142399008a1bf031c06b90de996b128421d4c27ae4e0b32221c445088632d25ddc66916492ebe6138bbb07660edc5d74faf8d6651c277dc46f2592036412a4d4d8066165c2508d4c98571bbc3788c2a9a87137432f4cbfaa7a15da14accbf052a350c2d28cd09cbb3c447e5833b1f2d393e06183f09c1b00d4aed448f9c9e1254244848f1c9505567d793f51c19053e0a781551df5393e727848b090a3972727ce4f092240128a2d145154d462e2cf844a92bb49744ae8f22a30f125c9c751738b26532a8aac14b233d45162d48aae9fbb45147114e278b3641aa712ce2708e63892312d1550c4618947ee51559f2618847ce5149804211aa8a2cf9308fa3e5a89ec65d0cbe0244888512388961fca88dcf631d4a0aac7c5511387aa1d22318cc7d08290d9631883649f8b00f401d80048433039c10c4e0d9f5e383242dcfc510b543d68fb887ca1db164c4de50e1989614dc62a45f38b2617ca86ac59313e5428e85189d30b06273a851c5910b0e2e0a50ac13d21451d763ae8ca90b0e2852455d35b1156161c4c44c578d821b0c62b4b7f82962dfa320d5f30c8244e2869c6650f19432e378885693cb164c2c289e486931b844328867106e0d22864c6f10c6d430622290e09987482c8b296df01b52dce65b8537199526169ad898496e32dc42a1853d17012dc65b9853716e1283e2a2853d198528065078a1708b62802636d1af248e0b522f9c58513a50ed663685f282930ed40a48340a17b1b6463fcc7f0d5d42c61d18680a14708a42ce83a903ba027c94a939b1d45425e9ed867ea10f4f6cad98288a0ff162c31b4b9d8a762e72839c46b0866145a0cfc6df033d408e89591229dbb2af476e4e6b81e239aa6a2c6c31a89026e06f809a84cf1a14133443789ba10da10bc0ef042d31fe3538c7e9ceb1674ac64c9b8296326a6a7c0851ce90d661ac8d4e82131b240845013822659c2806c2db20e50d2635983489dcb018c87a4e7b8dda4cda1fdc58d07f51bce045918684cf1bcc133436785f20d9a6dac0ed1b6900260f38008886f10dc9194bc1ac022f02739c6b72959085e0f382169b7b) (ReplayFast.packedGroup 6 0x224c44889dd22760ecc6d3886d11020fac3ee84d303ce45340769560967f199430292789373028c1d58687167e26e436d8dbb0d0e1814b6a866518de0d242248a409373181433296d513721bc464a8b31adaa1e345988632937326e4b308b00967f028c1d586870c0a2cfc36d8dbb1c0b19946e483490892296259fc605167e1aec53386650f1a15fc3804b3f8cca37243c68b3f069131664e4966116c527ee4fd80a30d0e29fc3788605248219943c683490c6610f436192cb14aa302c094851f18ae31642cd827c93f7028c34389fb1c09383660b90db0e193816332860521820d226ddc6bb2d961fda6d6d63f2285363e791967b243d360e14695a68d0f028c33286870c9e2a3c6a9d1f90dbe25845368647155e1bb46a6c6b110961f5ca0695848d0f322c3438c0d0b2616144d0927313591a1e332878d06921114343868f0c6d1a1e05186df0d0d34e68e3865c9917322c5bfc665069211143c68b7e86af453c33d849706ad1a1e1678bd286931ac41a486870d0a4d3a69bc669167132762c989d8990304b46054c6f8b1e43b2605cdad0d0a1a4485a4bc9a596430c63242578c12095a5dac4fd1a9910de354843684a31bb41284bb38dda32025cec31d1aa52e1635b91c297031bbc85547218766360a093c721024d2d9603290129643030c6374af7a52a3282428c3a9217d1d262c391e8893703bc24d46f3a33e44fa1eac16b1d3d08ae07b86f282a744849d58b648147028c4be81530dbe08ac18793531a6e00541eb83d50e92589436c865688032e745c7422b8802028c4be81530dbe0c2c1158851079a12dc32b485184560e9c00a870f0e260ae435191d51c1a3542200c0a312fa054c9ae859d074e1b7c20088510e022bdc609869b07ae584c605497d8c8e0c2e8a7867d061e0c2c189867b220a0f5c38787130d4e1a6c80c85c520ee2eca4b0c8c90c8e33bc76e415381460f4c051815303aa323c36f84012cf64a0cb1280f923c24fe432b44058dbe195a200d353061e4a0cb128e3b09ce46144b0415381460f4c0a984010146499c4be92311ca610124bec0a302a6499c4ea923114a643245284405adaa28ec8648a3882a7028c5c093490146054c1ea8b2112fa2e1420080a30dbe2c7c130840497170c6418d8a6882a74d2405186df02a52e169a480a3170a0f545908b70970b1b7c051897d15ed2e061e1937b23520c4c71d4b218ea22dd42e090dc82a7054c389440595ee304c63b84051ee52bde609870f0e261a6c2de8657176525f636f88510145100605183d30802537c051926724622a248648a768803028c36f934910a2304c1da90b918ee10047024861983a14dc6114851a6920f34389937b02a716fc2e08c0a8147028c5e481528323566c31940a38322054c1d2885101464db465940a390a20644a6e80a312fa054c18781d51c0e0a3465983450cca3a2454648518322054c58b8af6814706444be815301463384a6d830f03aa323c703828d012630dc4288a3326de150465b48518a8232dc1a28cdb03024a043e387c910ce1dd441186e1036a1a242ed88508147054c1d2830f03aa323c7038299046a21849499169237a028c1f8820302e9064659081908733163c5c0419182a607541cc8191061e089c3ac916905ea0fc4aa2867e96b30a74b94925b1b1e007483e928b0d564874957439996b20e64729878c873319945908b592276219440e87c529be1e344be8153191e0754146829917160dbc051839924e22e1483e8bb52d76323629d8c22971707541468151075a47bc5444b858732150460e96bb17b12e0633294d496b3054c64791bd26a60754187823522d20bd433f8327143e05d2051c0a32422393c8b44b3f88922e2a430c3a5252621824bec97d14cd09161b782449643054c1878e0693cb0314727841692fb054c5e489e490c3565c1d288611c0e0b3417a897d07e127960a98a6113ca5b5c1878e070322323c04987590cca327489d8863203a21943fa867f09c212f42248b81169a2e146a38b5a93cb27944ea90d293cb279458bc6bb1c4d279618783a5252637241878e0722762194358866524d2150c0cf478f861e1d621cccbed2d7630ba0c8c22f22d20eb43c7415382a606441cc89e50c0a5b5452749e58732299a4e0c267164218ca1ccc19102a60e644e0936f13ca181496149e58c0a0dfca8f86652cc226724e0c39902a6064451b89c126de181489d88650dda27924e0c39906fe054c0c88a370c0a44ec43286ed22e6267a1ccc1530c0a44ec43286ed03220e64a8f923125c50e6651b83990c0a44ec4328c9d0dda532a1ccc60525b5064656f815307322d6464681909207180c50441919382240c36e836f044e1d641228191245927064e086dd162e2cfc35d925d0b364e7c82a8dba938318144e086df20090e660a9839916b34dbc5ac439982a60e64646c6050d7e1bb43348c8d0c652d6630292e081730f1c05c43998dbe195c1cc4b3f8a8a2ce21cccb17167e18145968efb08b60dbc7ed415396b248cc0a986b1073248c496286ed2276219496386ed148e41fc51c49e593aa532a1ccd2ab2589054e93d92c502a648c489d839913ca2194431843d106e48d486a8d390c3549ee96d8abb149e2b7c53e8a67089249ec972d36727d94b6e91886ed2276219496d83a70b3a4b84971951f14b214dcb738700a5c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x964b89438b86ae272c4ee897d06ae27744e386c50cca0e2c0a9825904ce16f430ac9d50c6516f635d815304b244d44e089d9217a17ca1c5c9cf0a6e27421abc3570c9e269a1abc15304b2199489d8865106e186c2228de1139906662d892fb034e3a720a9c15303320e2ca6f83570c0a16f436186330dde19d40a9819929be0d5c302838b08023404a718c0a8b7b054c1c580a30332537c1ab855b0c0a28844818cc1213e0eb43c693c719950d5e0a98199141216f449e861506ae1bbc33ac53b19a50d5e0a98d8b29be0e2c358885710ba14dc319853b21061fe43238caf17da4d9418c8129113a33841ab855d2701185649e85bd02a60664a6f838b0c2a14f434746158d62215c29b853b210632bca728bec8b7b054c504819929be0e2c6608a2117c22e3c2a08211194616f4323861519761bbca0695208c2b054c51094df0716165c27e95730de2308c5ac8b2d0132538ca8c45bd82a633045f085411946537c1c5863713f61bbc09492bf1975066644881530c2a32645eb81991bca1b6c2de419982a618542c98a091122181451086c30dc2326433a86bb11562f5c0cc93628c2b054c448860507161e34453895f0d8618cc37786f112c2302c29b812912f618544c48c431951185636d81530c2a16f4430497b8f1a27fc4e14961974e2e5c30a8b5e92bf18143c686b1199625ec5c786db181626e4094812d19464afc119859b2746147c3868cbb0bee13b421e85a30dde2e0427081ad2715229e302878d144228cc36186330dde1bc4513861513e5095e19482569123224449e8153114e2c6c2c9815301460e2c6658be1063243ac65d855d0dde52948ca81292746328a49ec153171e14f45bc48a79122164c0a98a090716229c29e878d0c8e1bb46a68bcc914f1bb43c686471a9a2f82448c0a302a628244eb89e7144222445eb88a721d63792453c15317ae326418c83b7257e04a49b28b3f0f5922460a989e7063228846c585d30716227451988a713e624f44488a32927b054c31b86ef2046289a453c3190d621bc46de83af04e214dc42594a50092458407687bb2a5a0d0244ec6b10dda0edc59f887291231b7c4b0455d8d5243e21c5ca0b0cd20e2c2ae889d02a622445ac8d00913b028c0a986050646156c89d886d0fba15a40a98b388abb054c505838b014618142ad855d113a4f5445386c30dc221943e28d01145624f436d80a3182e46c43878d39075a579a49ec53b19c1229e0a98c231996330436d854104221c3c65183ad236236340c08cba913b054c200455da276218c80e855d08022cdc515455d945a288424989f28ab7315429d8c5e8717282c2ae889d1122282c302913b10ca20742ae86f70cd2054c44e936b165a28a485c819905e613d42d8855a8333166c27e81992596278c8ee838a8abb054c505855d114e19a430286f702a6028c49e8c0912be1a1c5d38ccb06361b0c85a86e10252219495f93a30f8a207466d84ed0d5206042b08383092e0a34330495f8d0e28ca49ec15314521a1c5b948a795fa1a1c61b455d8d7e282c30286e110da1f74431901d0dee19a42ae88a70b3635ac0a98c23127a16c48d88c28927b054c49e86bf0dc2219440e86f7236230a427a855b8ab6125c32d86a91bea4e8a33ac863203a21943e289d7144227ccaf9895f262a05fc33a8a26914f1afc50586050dc221b43ee8863203a1bdc334855d0ba6054c43083b31b4e4c548a683eb03ce03b416f84d3114e2cdc5c78537170d15763028153014627f462a8b0916d61a1c44e8c6918060c6c36190b50dc214dc09488651896207495f93a318ba13b42ae4b39967214ec5964b3fa03a1ee40844a2b991a30ba505ca2b02a619a45058b59165a14f48c64a0b82a6282a59bc86510da1ebc3e287dd0c81282e505819e96632f8429e8bcc963714f464d4a2b82a60ed2514c153177614dc5964a098146054c54c49ffa57e336a4fdc1531b66324460549ef864615a24e1c78d196e32045d3422b845626fe355928a859f0b3c62249b997721b6c38693c70b7e27fa481c6b10fae1f64924884a913b0c8c115c2792e524abc9438e07045600740ff819d2d924a2c2dd849f163522465f291aa8d0f1b6c5dc93491c1915a694390b31c0d064617c872882a7054c3438be50d0e054c19186650c0a06442c98585181a2244b6a856911aa0c8c5ac89bf13861b7448145698d0e1814b6a84450ad21aec2bf929a9123164c332860513ba17cc89d8865106e224446a8613193a17e436e8a08912311144e641918d0e054c302819116fe1a1c302866516b20d2421e8c0b025241f4b6a878d166e2cc20c8c8910d0d054e34381530322164c2c28c0d1ca61b6c4d685bd8d7613f48958c7e8323054c33286870c0a16f20a9c1530d0e181433289fb1bc209744dc82a50322164c2c2858f113a27bc39f91b1145628a46b6908e9437180c8b649ef8b26268a44eca1b13de227444f86bf211e0ecc6d3872905b20a4c44083eb01da43ec26981e70e89064633286050f1a0d24605843d0252224483e8c2d032122463328605069211243c68aba8b7b028c36f8349088a0b3a0a9c9b913f61a1c30288911c0a2cfc4ea85f3177242e42de8152967f1a1c3028e0514a61bc433286b1069218cc37c843d0d161f2c9658c411e460a341c1899f03022972448c2a50cca181462c8b3f0b26) (ReplayFast.packedGroup 6 0x200424dc7331a4d0bfe041806900523e5c71382df1cd6126c4008f450e6603ec17f40099f3200a47cb84c51c4e037427280f51e8a03cc71180291f2e389c06e8e8900111e963d28e731d4a3a2607b8e889ce73e643d28e731c4603f4744cf8d1cff0b7c7ce4e7380523e5c2628e2701ba48847138d268f4b00a47cb8f99098a39a475280f301ee03d47c687a51c463d140148f971c4e0374004c06310021ff43998009000601da3d2ce2700521e947cb4e6f894e3e52734c0291f2e129c727d0551f29389e0148f97018e121423c8f9123be3e4a70dc1af21ce588a706c0f31c0b12bc7524d79894a3e52014c0291f3924fe8fa8f928f5706940d48f2f022e24fa0bed41b1e5d00a607f8e2301f23a9401d80dd005235e49c280771af23e4c26887ab1f3204147c682df01fe388c03180f91d4a020c0818f4501ba1cbc0be883303c23cba6bcc0291f2203e42838ea48f57040c7a281e701f23a9407f8e2309a604147c680291f22018c9e2873305fe4e14283d055072312a47ca42ff9a4e388a0bec731223e1cbc0148f91020a3e3416f80ff1c46018c07c8ea50106040c7a280dd02fa36d44198f8f03c63c342548f950ae2591c0d181a50136092e1c88f8a82fb13442668f9327723e52014c1051f1a0b7c07f8e2300c603e4752803b0106040c7a280dd1b32119c7c984d1090241a439787310e6e36d4419911f0f563e3c0f381e103c63e647978f0d00523d8c87482af041a0bfa014c0ff020605f408e80ff0206030c05f93c306b20d846bc915f0496415c014856f0a0d37d6369887d24261c3a6f2c7fd261d0ffe13083fe9b8f1814b6a4dbb832e3ec26c9c60511010a6e1d482d5059a027c14d4d8da2ea39a26c5c1e51065344e689865e9b071aac15c838d0cb931e635b86f10df21f2c6de825904e247bc17c828d20712c6e35a8ebe852f0a5c168430b8cae0c2a4ddd63b28811d0637694d6895b1adc9a544ab98f229b220bd12302950ace29282b2872b00f46d042b388e6348c3f488190a990a3e7fb818884b71d0425584ad099602240709263017a084c12d828f2a760aca1b1c0d71c6213aa189c4d9137509162a785c681732c6c576406f81724b6414f948f073e0f1c0378363062639fc12243638cfe440c20b40b9817201bc1e3849f06c501be1cf92d905420c8c92e8395078e196c1b7806e86c70dbc1b14d7584d25acc6c94d6d859e5ac26b5d28f1a65356610391749aa71be4a5e86329a9b25842514d378d960cfcad2885492eb0ecc3248da7211e5b541f588810e5203b40f382e512e907561cf829d061e075431d824b251534b6302951e99c30eb40c8863a996b11f465a4cdb9c36124423c8e188bdf5a9481a85ee998b03ec92246418fba1edc3e58640997f0e8414e920e996b3f1403b4a13942647aa657c4eb020a19f203ec0e700f9328e54e8a8b07662b9264fd1b5236e19fa64ed169074a2d7a64dc0690112132488b4c9984764034b7e4c958caa2572646c079191a5b5c648c6dd16213236301925d1e4659ec2cf94f92086191435289e30a2e477464f4c8b8c0a2702641c6651a6d055624791bf02a932069a4914f0cfa19ec08284d51902320c32e86a31aea1c3a641c2ed22f217148b387130b320f8498081529903453c33d84d50cfa04141a991d7006a00841769179054609bc1f0815307460ae263fd5e50ba116ae34a8d830b5531be445849298bf098490c432d865a419a43bc6b710ed316609e90b104524962625d1dd25d9311606280c307cd310e1c792ee98831d543f1852f099e5cfc0df4c3f808201dcb7a80e71e9107ee0fc81fb285510d621a8c3e986f371c7374a6b918a29aa617d06f233910e621c84a2985b4f7428d4c0b818a485a3f5c7eb212930268fb870c97af166465f4bcd9f26133c7cc4bc98c0a0faa5d0d3e51f6a11b25c0ce8f1bc611c45bfce911e563a4474a8ee296f33a3c2398de296e7455c16a4395a662572c1ca4b5f99062f3a2b6c56d0b912ce635b8a6091071acc5d0436386c61b744414b2b825a2ae258dcb27025a2712379c6670de52c0637686f116012bf61d4964095f314cc29f8aa294571b1c3648ac2837328ac33b825905aa0b34049828d03724a3c8f74a2b8f5a1ed4892877523de06e4146809305a128a62cf814103b65afa507d07d028204e48888cb494171acc2c78be693ff199c4ff4a0986464a1a4ffc2611f5d27ee2248cb8939b1b6c4e649f389ce19fa4ebc32307ba4a1a4eac6db16561fda379c6ed0de525ee35991188de70984359897a85370a6c37949cf941e411a0bcd24d02f127361ee93fa9387191c4c4c95d1db925f632796d4827704ec01b46f38b325664379497b90ae4e5c7d74961806a50f239ec73d1a21257e167890306d30c3c36f80a312be0da463b495f874e16741178c3d1c1609b249ed6d515f1240e13480a2915708d43a88bc916e9229e21e8616913b3fb43148fa491233c8cb3d8d2c90c317ec739473d8542331233ac6ed0b7b1bbc568438ba5aa356441a43699e464974134829d05320aeca3f92830e7a55148b48d8f07e10d5e362836902a50b3e0a98259059e0d5c3328de10c9e354a1abcc8b0cca054c12c91352466298a167c2cf0c9e2a3c16781530c8e589413442cf859e164c332815304b22702167c6df06ae0e2c32782cf12fa26da1c5c38b02a6)) (q (ReplayFast.packedGroup 6 0x3e640af866f008a3c32088cf9100fa3e5c001813d02034844702407d80fa3e440808f95000604f4908810789523a92080c0032b8903d6b84854a80fb000c02e9545181644140a2406ba092388a023c481005101164238f2e807f12042958029a32e349a007c4671f25001e0b58f448007084c75280f31c46001c7cc80031e8a00a47cb8e27207a01f2001c0c3018a031c8ab8ea5000600a47cb84af094e3e449e48f94800700a47cb800f007e3cbc0228ea5035a3bb4001805d0315000e001800f007e3cbc0228ea5035a3bb408c800722424732022c007000600fc8908f2f001e069407a8f45034e3bb408c923e807f003c0d280291f2e001c7cc84c50006030c091895703363e3c1c981f31f1600fc75280f301ee03d47118f8d1e8a34ec2ee83f50efe086201fc003001e06944ab8f8f0246030c0cd83931f16001c7cc81f300523e5c26280dd007e3e3407e8e2300c6126c6cf403f8006003c0d281230186066c1c98f8b010e255c7c782e3000e3e640f980291f2e03740228e2301f63d142ee803f21e501160148f97000e3e642628e2700764a7a007c0291f2e001c7cc85d9001e3a940038f991cd20bfc7c9403f800e3e640148f971c4e31ea007c0291f2e001c7cc84c50006389c07980f701ea388c7c68f4500c6003c1ac8f8f07ea085c3298778801f00a47cb80071f3203d47a285dd01e6037478684610efa1ccc00740078006389c0148f9701ba00fc7a28107000e3e440228e23187e010439787350ec21dfc0238f2f020212bcb1782151d4a174c07b906f1f1a153c1fa81891f1e0444035410182023a940038f910ca200a42588f96808f001c7c88029008e000c7cb8123283635e2080c0071f2200a401f8f451f2e030c0808d78808f001c7c880291f2e38340238f2f034a001c7c88003007e3d140838e2700523e5c06e8e23187e0104257872f0e6a58bc75287610efe03dc10a8f8d0ba60fd48378f8f0a9e0d640c481111e19011e0038f91000600fc7a281070d561a9c3568e2700523e5c06e80c51b3201147118063187e12bc3998ea501ee194404e8f8d1e7a4ee47c58f9509823732022c0070e6e3e42003c0071c4603cc752803f1e8a00a47cb80c3008a04047374045800e388c0798ea500523e5c023811f0089011e0148f97007e3d1400181070bc6001c71180f31d4a03f47c691ff008e047e253842b1f29041e0f281e31f1e01ae1ac8f0c808b03cc75280030d4e1ab405f8d99008a010c7b18eed023201aa080c1af0e71002669f8f2e800f00fc7a281011e1a078c0398063000600a47cb80dd23ea3e4c261810701ee3e3400487331b9a3e2c129811f011202147ca8f2f0246001a08fc073007e3d148fa8f93020e03dc7c6806302023c340f180291f2e130c00487330c1d04060398063007e3d140018e2700523e5c06e80c306b2047c0ae8f8f064a0404776803d23ea01dc7c9872f0986041c07b80071f1a3e540448db48203000c061811f02ba0c9419183591f1e00fc7a28e2700523e5c9dd8f950112130408081a51abe2d2c8aa410183ca00a47cb91e7098e1df47c6849b01ee3a9201fc03f1f2202fc06380c522ee3e3406191571d4a03ec71180030d4e1ab471380291f2e3664693872f0f22129c7ca842b0cde3cbc023887f035a3bb408c805d006e21ec1298f6325ce3e2a023c003018a02fc15282af05523d8c7c5824900be0cac151403f818e031406191570bc1003e71180099c4e01f2001c4b31f2206a471182131d4a03d47a280291f2e178c07b8f8d00c6002471380dd018602fc6cc81011f26130c7ce82df1cd6003c6d087fd1e1a000c01e803f1b6a20cc9e18eed1ec63e3c0f0811506c23cbc8af887b0ade011a263c0631b6a3792259c2131d4a00a47cb80090ca212c62528e4e842702fc0638009018a084c7a291771f1a06a4711808300c6168c71380291f2e03746cb84a7096212cc2578f951f2210ac3378f2f1f3a131c16f8d270e5e1fbc41986730ce207acaa542138352388c01d80091c4e00a47cb85e320d21cd43bf886f1e5e39cc7c884a704251ce63d58eec835300a47cb80f31d4a062c0d48b9f1f2506a60798ea501f63d1400480291f2e1cdc7c884a71f2a10acb52866f0a9e3cbc0d481e10ed634840c48eed02221ce23b5c76b100e35c2424c52b0e730584786473781e617867398ea4831712bc7c841079d4a388c0148f971c4e082c24d81070eca1df417c8d270e5e12bc7c8818b076321bc2538f2f042737ec7ca418b810600a47cb84c300d203746cb85d30bc241bc2a784a709663e542b88f2f03520784109818b10660ec4b6d4653875a0fd46da8419128919460798e231f26389c06e804100ee1ce4399880700523e5c07a8f4501ee3e3426180691c4e037425284e51f2a174c0ca8f2f010a0784307c0251f3904060048e2700523e5c0638d9923ea3e440808f9b1cd23a9407980f71c463e3492f8737094a21247ca92c90c3a1944329860f0c0a0b3c7b1809d04d139ce0148365895e3e5a080c36523ed002600480c3018a031c0148f971f3217747a291571d4a03ec711803b02023e347138f9d05be3ecc7cb84af1f223e3415282af05523d8c7c5805f22b51e962538ea480133e643d28f9300120bfc752480182be3c3224dce2709350bfe7ce82ff1f1a03f471181011e8a389c0148f97221a) (q (ReplayFast.packedGroup 6 0x1c048ee8816838713ac0ddc59b0895062e21581cf2085061e23c817da0aa3e4a0bdcf9703163e5c73790551f2e03940038eed0086024c7c984a71f2a0244215817b1e8a05f4826866f19ae5a9479785190a9e061c711809b1969061e215845282fb3e5c7c984c308f23e642ec8da109ca388c3fe8c4102ca3c320bdc4a71f2a03942f18d7110061dfc10a886f03ce3cbc3378f9882c3000c922409b800e3bb40d6810d0e5e1cc43b0911f0312001c77681ad000607b40f58f991f1e13748bd916b013504c60f180071dda042c03281af01c2010c04480031b2e366cb118e1b0eae43fc83185d321ae1df40998131095214247c88053089a467420e8f9904b61c7a08dc0071dda069c086811b239e388c0508f90823f000c88284d5000e3bb43b291b3023e3e348bc82f106f5047e0038eed021a07843b281890a9e3e7408f815fa0863e4a08fc1e1010a01a42688024814310ac02980a08237001c77681e123ce3e5c0739649069a3e647c891f5206a3e4c2a784811a7d04662a790348203082c003817680d735f47c9404581da466201dcd232a86473a003c00700763e4408080451f26135c83380451f2600ec003806b086604569688d6e820304047cb4111894a3e5a020c04120d1011601d8f91000e01ac2e98473008a14242cd851702360444786852b2d2a20543f18755188259344238f9902fa3e52088c06b008a00ec9658f9108e6001c2e9800302be51247a28f2f02c2388c02080e700ee1cd43bf886f0231011601d8f91000e000c9088ea50722000c00392111d4a01147cb845700d6174c08a8f0d0a5604445e685eb1e8a045cb708f2e822f27a4437411580763e44239800702c2388c693872f0fc6348c7cc964704910446003803b1f2211cc03585d30a56480c3f490631032211c2a68f2f02a6045c9d34045807605ec7c8403b800e01ac2e9800300763e4c03480451f2e345c7528083022a3e54264811f0222388c69380df008e1cbc39a85250a561dfc7cc8f0d09b217ac1028f4518ca21bc797808d259e036c4fc82d71b163e3a08fc03b1f2601147cb848102d504560228f9700763e4c8618e23090201147cb90c31c46001c68b8ea500763e4c02e8d270e5e1cd43aa877f1032047c2848143022a045c7868f2f0a56211a08fc00700d6174cb4a85471e1a149408a815f1f32506c0c340458076011408f41879e5e21bc7a24045800e000c022842b1f2a49b43d240458a123e4c0dd8e2308f2061c0228ea483773e4c23c8849154500ee214803b1c460584786821708ce3e5c0f98aa2807700ec2338f968077061c752803b00d6174c0e18da0835319e47c641878006001c908411f800e000c9369617023e3a920bdc101000f366403580071d4a000c02a909a82d7430c711400780d606942e980071f2205ac71181871e8a06ec7cb81a901be349c0bd87351f321dfc81241bb83763cbc0c38f4502d6388c0038f9100d6023406f81a50ba6000c2338f930902349c3988735223e1dfc10a964903ca3e647c784d9100a41c404dcf8b01363e320ddc1871e8a05ac71180071f22017403585d310de1df43998d2709021f9c7c941a9a72a47d47ee418782d6001c7c881a500d606ec10f822f1e5e20040f481870bd63e644f087570ec65aa42a78559206a3e520c3ce2301be018c0418f970352061c0e1c4c30982393c7c941a99f2e388c39784a71a4e3e5482a8fdc830f07a43aa8761106643bc0c382d7077a0ce41bc83e71f1d05ae0038f910223000c0b0816b0221001e0d480df01c2001c71141a984323c340e181a904933cbc03585d30916349c39a877f10de057c7a241c384323c3408a81a5000607f40dd81c31e8a12bc2548f971f2a44140b08e2306a23e642b8901f053e53a49004219843214ac2838f928433069410c87e904263e4c2548f952086153c1248f2f019f07a40674249a08601ac6cc81c326c508660d2806b0ba6418c3bf884708c23cbc0dd8f448427107c239845d09a23e720a6cd990e01004e3f1875508ba004c0a6417b9a4e1cd43bf83b08203000c0804119a4223a9203ec31918e64d92035c07d194201ac7c88003209604640918f97052212947ca84dd0f2e56e42e741199f321b7c0358f91000604647a285db056642347c9846b08da1b9c01080d70dae4124a1c411982d6057c7118f0d091614a4551406b8006017408c8f9302f63e64292806a82f701f465081191f26048c7cb8479154621242958f0d02be398c6324123a096136491c8797040a2df2035caa3090201aa08cc07d00ba45ba088d24502f501f6094850900fa3e5c08c8f9302463c340f982131c4603ac0888429043204f40bd8b77140e082c10b8547102a20643aa8735108e349cb5790850365085e2948216843304647c98111085201f47cb85d9042f47cc7cc421380060a420f9c003090a12447c88e2300ba4122091c07d1f2e048c24881a982c2388a091c07d1f2e04647c981a91f32176409e9055024506a68fa92cb20d9048e7ca8f991a3e321ca24965a823301f47cb847902522a8c292852b0a423e64786813f027a057c10292011e8a178c5bb8a0702324b2c0a585cf09ba051208cc5c7190e27344058c0e808b349c39a877f008a14942958f991e1a057c7a285e310de3cbc253866f1f290116693873510321cbc3aa80470a8e3e542f185d91e8a) (ReplayFast.packedGroup 6 0x4340d38559239e00ee8e58d208013000c01d80091c46012c7748f92809714940494009801e3e44004848d00c50026007807305ae001c7c880930416000c0258f9309ae40cc01780db001205ca025c0ad00ae3e54265845712b61894031400980ae3e540fe965b001100ee05680071dda003c7c8804b00ae3e540508f0d0076388c0528f93270a073a052c2d70006135c819802f244e3e3c1758f9c807702847868e7f1f1a0b5c0078f91000e3bb401d810d1e5e02340fe88791f2611cc551403b80763e2c1728f9c807702847868e7f1f1a0b5c0078f910126001c776808f1f3a0bac7c7820310f23e4c01d80071dda06940d787271d49028602b8f95000e3bb4b1180a51c4604c405040a5a0c61cd4056800f1f22458c031c0af1f35003e1058007001e430c0b9400f80ae3e5404984cb03ce02240038eed2186388c01e80e701563cbc007854f03463b947ce82eb05ca092c7c7400f88ce3e4c05290c31c46003c7cd80af00ae3e5421290c31c46039c03180930996079c044857c815f3e7416f81a8801f120c00740ab9c46001c77680571f2a024c2ac8dce814b029404981e7000e3bb42ed816b007a41a4896941c814b001c77681a5035e345c752409380ae3e5404984cd1f39024e7ce80a51f1e079402b8f950112001c77682eb01563e440578ea50086038404d809302d6018c06f409381563e447cc80931c46120449f4093815e3a9404d80071dda06bc07080ab1f2202947c782eb03ca3e6402b8f95011247d47c980690e8a447c8da809324c5037e8679068815f02ac7c880a51f1e0bac7cc80031b3247d47c98069015e3e5c26c95bd1a2e0ea481f84ea815f079402b8f950112000c07785e323a6069493640ab814a3e3c17581e500ae3e5404480411c46029e8d781068083018c24580e7219e0102052cf99040e000c05284d922ea015c32f40a5800e3bb47cb85e3014a0e5471140a5813602868d78ea48137001c77681af02f501d68de8e312c1101ae0df852f0ebe1fb49014057800e01ac7528075009a028402b818b1f21015e05281a5014210c426d809b1e5e015c7cc81ed000e3bb408691cf0e9e1d8414740a580d63a9403a804d000643c2050c06b1d4a01d4026800321e2015c7cc8f930a4a01d40038eed01363cbc08681a500763e440508f97030e2a8a03ac0571f3201ac75284971b32388c03a80af01d2039c7cb8f8d1e8a41549038f930902452c29280071dda345c0a98f910a1603d4691405789ba001c776809b1e5e04340358ea50006037c7c88057014e0294b0481a50042388c8e7834d09461d3c055854f23e1015e0038eed01be3e4402584dd01363cbc086808500d63a9400182a501ca008402680570946388c7b1854f00c6122c69f8f45049a0b5c14c8f8b047a0a4c3ca871b083e05f2072c0df1f2201ac752800321e2069408d8f4503a2039208dc0071dda026c797810d239e1d4c0f0834f1f2e047c102810081cb0ea40a640df80d63a940018d99247a4134817926c813701ac752800301be3e6404d81a5249e506a04dc09b1f2e037c7cc84dd0ae24f247c880071dda0394786810b239e1d3c3f1965102bd039606f8f9900d63a94b2395c900d63a9402680df1f3215c40d1811d0122170cb0440df81363e5c0358ea50bb2037c07281bd1e8a079c07782150f02201c0c3910c81cb01ac752849701363e5c8de80ae81bf01ac752849701363e5c05781a5237902be71180eb00e9026e0358ea5092e000c6cc809b1f32037c2b580af034a46f492a8e2300ea03a40738f8d1e8a103c1649041284d02be06f8573000601ac752809b1f3202bc0ac81f5237a345c7a28e2306a23e42057c0df0ad6001c95f800300d63a9477680af21e2495468b91c5003a3e440a9819b0a1628641d091da815f037c001806b1d4a026c7cc8091092e06f4acc8f45015e039471180e700e9039602692652c1102be2ed80071dda107421584311f223e4c28584730a4a02ba06fc00300d63a9404d8f9909aa001c77696432792410c25181bd1f223e4c20e8f450a1611cc1ad409b8ae2080433780330042181c80f928b014901ae0038eed0006010c04d8f4501c206bc035817b1f32037c7978571040240d48828f910a160394786952d0ba60652072c57103460a7c6a840df81363d140358f99000e3bb40d7817b021a07840808205023e1d4c8e7811b1f221dec81a87631fdd026e04880071dda039471180df20aa3e4c2408d2703d63cbc0d6834d013605ec08c8f9083d7039424b81eb1f3215c4828849701ca07ac7cc85711c4641547c9848109ba037c7cb817b034a591c82782171e1903960728431206605841b28f9081cb001c7c981f31f2202847cb847901c907ce7c981651e1a14ac0038eed0416365c6cd847303e612bc109850b0fd220642a3858b096a17920f9d65520ca348a072cf93000e3bb47cb817b01ca06940d68f2f02ca3c3410b87871f3217640f942178ba607cc7cc8571283600ccb3541f389863104438406b892e07ac0038eed01c2079c0d785db02f60854050877d1f22445403541eb9c46037c03acf95000e3bb4711803d00ea4cb47cb4009800e3bb40fb81fd00123d1203ac0071dda388c01e80750e5e1f8c0f58f9100d7348c03541eb800e40d495f844a839f465c03b40938126446c7b182af1f1a0a946cc8ed72316)))) (q (q (ReplayFast.packedGroup 6 0x230c0cc8a8f2a9e4fa474e936502924acc83d804901da082c094814705b608ec9f18aa509ea12649c44199954e05f40b9955503232be4550418b829605f41d18173075a12acaa98a8e830f42b40b9417d82e605f48568a6c82fb2a8c4d38187154e052c557817d151e45143d1418782962abc0be8a8f134e05cc46188c70d1e42b453684ab14ae061c550812d2c6a511c03e87ad0f5e0834107901d0fae2154a2b83f709a60ba486885891551061e52b814b02fa2a3c0b990ad095629b4557859b030e511c9b2820b0f5a17c480e9354830f05cc8568a6d02fa2a3c0a584ab155e269c09492bf154a2a8c2c3819882fb295c0a58aaf02e61a3c1b88a6d06321b2c1ba87830dd62a8c55586471552061c11a817d27d6466c4bd84ef09ea2a844558aa4830f05cc3c18aab06ea1bac55485fb0c8e2a8c0a58aaf06e229b43658a57134e1adc3478aa7228a1634332911d1f5e0eb40a8919a82fb1994554417382fa2aa48cd8aad02fa0964554866502962abc0a98173151e1ac40c3816b10c621b4433901d0fba062c5409315229a3c5c2d182f905362a920c5caad02fa09640a58aaf02e6061c0b5886d0fba27bc5474187955a05f412c814b155e1afc0b98a8f09560d54b1f8e071dba06420beca57155a05f4b898aa882fb2ab4323817b8c0a26220b9c173155105e63588d5282e72ab452b80a304b2257c0a58605155e4d7c0378a8082d7181489d4161865218ea0afd2530339056e5f78ce3076e31820acc1811dc24ad20a6c9f9141104c61f29164823b047433e41239bae1e32090c6ef0df21f2c6ae95e3256a16cc1218698823f0e841848296823b577ca49411b84b2054a088d0bb06ea05e4352851a821b372c23b8dc2820f402c875410184c236f207ac88310c903c65fd94f481df1fcc96587c081d701bc4af40e589c612f441e87a681732bb459380b91635037e0968b1a815f1c441ac86ae815b524c33d40ab8b82305c86e40a78d8e4f9a052c5932bd102862f6867e8137294451c826114ed024e6ee8ade80ef5acc6c040758d420e24380406b9dae3a4c10894c480c731ac67282111469015e0cb8599253649fc35080190e4a58f4730922b0cfd01361cf90cc8097475c5fe8662808f576487191788083412400e804f007f488c0bb403da63a38f201dc3b3179100a62cc8dba80274b5441f87b706621a442dc40098362215a003c59d02a5000e5c583328003004c7cb80010012419c01080071f22015c7ca80031b3212a401d8ea48027015c7ca800726fd00260038f910002015c7ca84d70221001e0038eed0012388c01e80010852119c8338f97097e137c9468f98801305847c88057014e3e52000c0091e8a00040b28e23002612047c94013807e004c02b8f951f2600247a28d990052452c752403f802600047c980091e8a015c7ca80071dda00fc7cb81651c463f7401e80eb039d00fe00980091e8a000402b8f951f26001c776800302ca388c02384811d4a593468b87e91f222064285854b238a054a009c0091e8a00040fb8f93000e000c00985251f32010411b803f1f2e414491c92bf2096284c1e980091e8a07dc0038eed0006057496f801d1e5e06b48788ea4807f00247a28013007d01067c985251f32004c0048f450bd63e5c0048f45007f015c7ca84a51f22129c4728ea48027004c71181a500123d1400081f71f26001c24085251f32013400e9257045200fcad7804a807f006c0048f45000207dc01f80411d4a3e5c02c80751f2101367c985251f32004c71180091e8a08a47c9848100123d1400081f700964ed40008121000e3bb401e81a500123d140fb80571f2a3e4c2128069011256bc01f8ea5011606f40208f2f1f2e0434075807500ee3e44397842d0e2a08e401b404b834a00247a28af72096048c2e3817b17ae06f47524041a4720f8c840403f80123d1402b8f951f261094264817b1a4e4144397854f0fbe1272009c0091e8a0594000c0071dda3c3408580571f2a3e4c26480091e8a000c0008f97007e3e442548ea500264e1403580631f31004e0038eed0216015c7ca84c900123d1402691bd11c2069479781e908e614ac8e780130e9d00fe78680011f2e3e4c0048f4500060104752803f1c46018c7cc81f10096038c9238f8c80c717ac8ce404b8a56001c776810b00ae3e5426480892ba243f43af87ed2c9a11fc031403f80ae00fc7ca40419e1a00047cb80091e8a36648a58d168003001c776810b00ae3e547c9842500d200247a280890006129c2528ea51f22016491e88e11e5e07a402080f11f1a0afc1638f8b1ec614ac000823d23c901060f48f9300ae3e5402090ff19363e7416f82e51f1a0afc7c5404183d2001c7768f930a565742004c0030126079c0048f97013603bc2ee8ea500823e4493681a5042a1df4025800901363a940208f9100b21f9a025c0091f2e3e4c23c80571f2a109488a80091f2e012c82f407580ae35e2020c0571f2a0024088403ba3c243c498f83ca801f00ec0994009814a20540038eed00ae3e54049800f1f22028479780890996079c00480411c46142c2ed80031b320404055854708e601d2055c1fd0b46015c6cc852525be3e4c26b903308da10cc97494731822056a052c0571f2a02240078f910126132c0f380090082388c0018d990fc6348c03acf930952478403a8ea48143) (ReplayFast.packedGroup 6 0x67c2a28af0833f0b3c4af819f0a8a052c5818b1d191a0edc58c86491101067e2d182cf06a215140cf860b163904060808ab308920304a3b8543162a324cb1f819e8203150408041238c9e051a080c545024603040a5819f161e0404b1f8c748247257c62441018cca0b3c06086b128f251dc89a886510da219c22482590f8a1f740808b2917ba0ea4a428c2100523c5c65641018c92048a060c101069e0d3406082cf0c0a5b544ee40c182020d3c060835906aa14ec6674355991a0d521acc0c106aa04041a78c8d19c50306a58810106aa0d3c33386b106b2247ca3c886510ce209c5b180c11e2e2e6a1acc101069e199ca578a028203040405182a504d104060808d2d0c0a0d6435f86ed0cce2da4319410186aa0d64080950509fa4a541b2410186b20d6c333837106ea04045a443758cce1ac4376887306b21afc1aa950b140a0efc52f8a0d16cd0dc63768bab2a162d5a1acc35b0cce1ac41ac860506e20dd4543853b17662ec21bac6b10dda199c42588850fae531c98a85db0202297a1b8c35506ca0d643248371257e3234644437186aa04f41b2c35b0d7e1bb41a68667059e1814696816b0c66218c80e89cb14be27241b0c5d526290d6e35f86ed0cce0d6c16786051a5a18521adc34f06aa008c060866706b21814324835b04c20d846468c891bda2fba1b0c355191a1bb4644950b0a762f8a1adc3590c920d5452f8c8d0a762e421acc6672a3e49d452f40c1874613f46198197018228a41954205840a41f21aac34f19661b7ca1186ed1bae34b4a858bd4869f0d3c1a8c54502950d3e52f834f1b8e257a1a7ca5f054a1c5c640434d869a09640d28152869b069416786052daa199c4e0858d14bd0cd63148c98864b0f3c1e842ff87ae0c3c889428f851e297a175c513059904de09b817485cb0c3c5af93ea85c70edca9542d7861e3272164ca9d136a084456b42c7953a26d45728ad70dda3852159cfbb1f920fd47a542478a3e014c8e84225844a351466842359d0a14ac766422789fa46220b2c3c9072d0446972949a80c3214c863848e807f0dd401f404185aa0144123403f807e296c01f8147008214e452f403f807e2aa4020804d958214e4569403f8dce1a940268041046a1bac0888227007e412c1b881650c8e0b5c18c80612a1e291c19a81b98cce545a0b2c3a502a24fac0ea81f924160fc2030c14700c2191c379820d148626ac15983a5061e4fac1df820b03710186563853915b10136373837120961bac026968324ae04446af85150082059455486e9218e1a8c35c939f23b60b1c42d8679105a2f0403042c7880631f20b2c2c706e20b240b282d794e2083453a42c98dd21bac86383712096013416382270bf610f401f86470d7209a404d8617106a20fc80e87b70cee29a41cf82c90836104c5388a7d028e0eb466d8709208229d2164c3710dd6089c2fd82c72096013437490c704d2026c21e86470c2e00fc41f87b70cee29a41cf91db0cf215fc66d8bd30de62bc2163c319044e17ec21e803f0dd6191c19987b31076184c30b82590dd2412c1b8804d028e431c42d9231074a476c9f58c8f2316040c93642b394860754542404da48e33141599245009a106215fce25091612047d442a385463ffc2408e50854711cc2458e58846b15fc28b8dd6844f010437481df95aa083456141658d7241ac9f5830f014101061b8823502ca31940be904b06e201020b2c2350dd617c42fa8679266900fe0b286e914c600fc0ef86e902ca2ada0efc1df044d05960b282a3156200fe094803e8567491c662841a854704a401f82a302ca04a41b881470a722acc11a93731b824fac96f9609119d0a8e0888165025200fc4d44165854604b40b2904b022226da151c1652096299a0b2c16503bf04a48258371046a37040be80418b2a077c99a8f010081059628486eb0c8e375c0b2822715462e3c2238b8f0dda19948d14227825a05944d5811186e204420b2c147054604b41b8853f135e04461d382272aa618c420d80fd008100fe37386a50a365a0c28c86ff06e2044492b8165007d0a8e2998a5e807f0dc401f841485371acc59c42919552151414842978dee3782148d4ef15510a3e89c8a8684e3036cb0a870e84b747cc43e425381864912126c6d326e9092e3db9710849344dc54341a7ac66069c89c423da4a2380211bc31922664d92117c5fb13fd087e34582198c0a1b8210bc6b704e236f437c82f904b21f2caf382cc83e752ac0f942138cce545ca4d420f9566083629c8146827f04fc09b8bb522fa4682102c3a30b3e065c7d8953e840708140ba92450a3e146c37f8d5483fb07ec11b41f78d3e329a022c1e5008907ce3338c5e83db0ea491541eb8cd2490a0f4c107234d074608383c0839f160cb0141bf83d25aa20dec1ff188506a64c28dd681a7034c5ce419b8d662f9a0ccc5c10e15064635d92a483170ea46614187876e50fa0a4c6d1029105f685685f70be2319481d8b7d003a507a0b9cc2f0e19051e0b9818b02fa04f495f8aa52aaa2a3c0c38aa714ae051c5408aa30d6e052c5548851155e28fc36483b32381062e0c38191154d061e23d8a5702fa05cc85692d314da168cad183a707522a3c51f954f04c22aa20a3c17d02e60e8cad1814b155e2a9c551818703161c2444387bd110a20743d78a5714da0c648a286c902fa)) (q (ReplayFast.packedGroup 6 0x31ba0e3c12506ca0214043927d0eda407489292b5126a1c24a8881c686e304941b2890d125e2524a0a87cb11161c246a381c7a15a071a170c1250d7201c41b2808501060b8444c894d0b2a4a6c497890d282a1f243ba8d33128e0d5695f81290b2606da170c6ed024a01c417083a1069e264433288a50b261acc04280890106217437c87f90eee12ec0db843d089204a483e8ab2869f16548ed42e18dda049403882e1112e24ec498908d0ece238a170c085010e4ad43e487750f8e20e417087c71072049448c908d0722243a170c12500e20b84454908d0722226a170c085010634cc03891b111950b460388365010a021c44b92b51131063e687890c824b0d944a88071115e0214092899324fa1db484882d1031e2632168c99700e222bc1b28951024a264c93e876d224a0dc44a087730ff21dd43b8858d0112020c359866510ea1414376868d0d2211244cd896f17ca13f42cb891b101a35b4a76412585a22634083899b0dda265c3598071115e021c48d82e1120a098409242e192360d3c4b786bb05a226342ca899700e222bc0428087253625042c982e0869f0b444c6810713361bb403888af06aa246a168c071115e0214041854f0b0e0b444128777036e06d4094820b068e0dd44b743478b365a2c73893a31a2e40d42f8924b1a9d0b46042808912fe13d413fc5850ac1063e8a9897e80e323a41b2834f031e09fc038898300f2259c29f895880e3063c03888d70b0201e416886ef010a022447689130cd20e22168c18f00e201e446586b711ae16043778085011249dc41188750cd219944804285876e021404492a3214a583213fc71d031f22fc46b818f04fe221445e849311a109fe04280870f8a4ad445e418f831e23aa11ac3731f6d071e49183b3124106f675386291d85068e7a18f310c523d020cac4d52321063e43e86d30e1e063c03881950346021c0428f370cba021404386030c12238c9648f330c52572c79641a3aa6e1b4c35c9095040e15b4b4e4195831e065443e418f80e21ae40c781a3212a01c40428089010e3cd417a82548347071cae6418fa12a1b4c0418089010e3acc6a786b92d3a0bd40ff827f1ea901c60de887d046a01c40d18d4f010602240438eb3031e0a1476295c110090a1604481a3010601c47698afd031e06f41428ed0846b2bf40c78071034606f443e8083011203646a7945f1d8a02240418ed1050a3b4a0d1c1bd031e2bf403886b9010608d406c80d72a6e136c1f682d1077a068c9778ffb0cb21abc36b86d507a2238c80b8403072d08d611a82d180e2346c0de818f075221f41a3915105a10d1e0418071010e3adc0de887d1d6a063c57e82851d6108d60de818f15fa01c4041887d046a1b5c36a83e911c64b2480b83bd072e068c1a343bd837a21f40c78afd00e202140418e971d320a14746434788060f4211ac1bd10fa063c57e80710d72020c82184a3087200cc1a381a32bae0f441de823508070ef404182851d9e14bc74343d181063b1c7618e810a5e25dc4c085a712e50d1e0de887d031e2bf4038808501063a5c74c82851d1a0d1c74542858e0a0ef44ca85a5131d06f657e81bd040e42542e341bd95fa063c038954920a61ae46a7901f25de4c4401886af0b92020c04480d909be180c14288e2831f01c40418089031e021c14e8eb2831f0a7457e80711a36063c2018663037a0f44a9b8bfc8807020c04383731d5d0f4635c84391c121b5c3699588850b3b2c1428ea887830d6c48e43bd929226041d9893480e32bf403883bd2dae375c042808707a20f0449b82e1122d0f0604280890dde0f0493b43d1810a021c49982e112250f0641186b32a390ef60388085011224ec4c38919282a1f24b6b8823039349dc4b6407180e2015e1d48057187501c60e483a92dae59041e083d100e219944c8894f255e0c8c1de407180e2375c04280890106100c4c18ab324ee11248f644038d660224041840312ce112425d87f92825100e042808901064a8c2d3882110461fe444484bb0892251ca0c92af06462492038c0851322261c4b685a700e10f46a088dd7010a02244c789710d6a49dc84888730cca26621e0c3a92c825b5c04280890782250c4c7897124ee20943e583c9a82a24721e0c3a92c825044b6b8dd707920f041e889670d6a21cc1f1c665130d0f460428089254620943e583d107af24bca0a890c87a3021404492a3104a1f2c04392b5079f24cc29f8930879302140448087129a260c5438ab328a24ad21e0c085010e44941e0894b131e4ad449b43c1a24a42440428089010e4a8c2b092a112850ef6042892d12da559c4c343b18ff61f220e4c1c908a90d3eb3e834e872f3ab476a86291d990d3e1b2834f116d0e566ad8908869f0d3cad143918f4e238a1a7c3a3215a1a0496985a3072a0e441a74395810a022404388f311ee23e447888ef282a1b443e495b51046241c93b810711f90e4604280872132098446d4389a05649da1bdd277103634ca1bacd3312350dc6a0a891a86cb00fc474435ba56250521acc085011249dc80a896482cb065c2cc83a7010202140448083273e2ef43508d631a3213740b280f701f219fa1aac0850106343c3328996869f24c4499853512690d364a58953020e25320cfc2cf02021aec2cf902f0cca03041678101033e2c5422288d5191a2cea0cfc0c10202) (q (ReplayFast.packedGroup 6 0x2c2090c04b0c0a1f143ce8083010e0e940388cf50cce2474090878c831f20743e28933282a02a2051c0a30095056602588650f8a505452f86f1103a1dbc43386b1010a02240418087123a4a8c48b9631112616340da838104160eb48b480a511d902c693b893681530214044891324ee245a038c04b01d623c4a0a88ec8097012c1b288be8097012c45980a90106021c11a80b10416084446b80710ee61e8446d812599ea22da038c8bb015202140418071119634cc45b4071815201c404280830b3617c42d188b7024a234c1a3858729f5049695f8107025235dc47540b18152021404180b1036a06cc2c385910252234c95f88ca81631dc48418235117622dca4d88da815301c4446404b80e202240c7804b015202c409288a3114a224c4509015103e209484187cb282a225c5f28895293209645ac412580960494054818f06ca05644c1894b24fa08443ba87db07f20eb484a415986ca22fc02580a9024a235c2c38085011249f4108876d0eea42443ed92910abd02c6054818f00e20d940428089010602c448b890d1126297c48984f104221d22058c0b10152012c0c78365036e2f940e3812d02b20d6c49b41b7816202a40c78365036e071e4b38ab3128e0d6440d927c836f02140418d3302b21dc449490832c690566042808901060dea058c0a900e20e2445240a9831e01c40548121016205644518583113d05662c3859112cd048648b8587112502c6092804b0da602a42bf870d0b46063c35c807101624a6c44b8587126d02c6092807106ca0214044941506b61f240948823274613b42b188a3129606c43e181588153049402586d3031e1ae403880850112020c058859b25361c342d180a9104a157c4518917126e50541ad87c902521dd40da820b068d02a605881250d72166c94d818f00e20d9404287770f960f5c05494151ab60dd2054c0850106225c0da81b7041602a2058c085011202c43b8876d210642440908125031e01c4451891712ce04b49b28159a15a24a2058c18f00e2021404181590162228c48b8d3312cd05660388365010a020c44c890d1a66251a058c071111a021404480b1024349dc2b084f512c902c609290ad119620943e5804b031e021404180871a6624247fa8c3b1215012e0c78071010a0224041804b131e22c4058897124ee20943bb83bc8163071c025899500e222c40c7898f0b0e02140448083130213d42b08749104a082c3bb81b7015304a41a3404b838e02a40c780851306022402592b912ed012e0e380a90096063c4c1858714be1adca08882310ea19944c840a9831e234c092804b031e504435c8159050a25e42c382a5015202c405980b5010a022404186b30cca0b8443a81210ff60b4425d8701088a166c4aa41598b0e049435c8365010a022404192b910421fe41a787010b3605644a792bb128d056604280892572208c44485b109ea161c043815928324bec1d68663079d0d3e04280892572208c44488250f9616c427a8587024a0d9404383a107ae0564a0c83ce85a30e8449a428586ca2522025c285104608d40254285831e01c414288a280970d940c787c905a20a74025434d97fa475a142c08501124ae44504235a15a04920e3c18f024a01c41b280850112021c2e9834d113222c445181c72546169c1428825112a1f2c1688323053a344c11a434d86ca063c042808901060d344c7895304221d2427a8980869b063c042808928220d3493e876d21224a8c48b858d0eee063ca0886b707c61be21a6c58d031e0d940428089121a252c35b92a3104621d4332894e831f063c1a7891d069e0d34083890b14be0e84b658390869f0d341b2808501060dc41e0834f125e0e84b6589471a6604b46ab434f86e20d54092834f07820d3435c8365010a022493e82110ee21dd484187db26ca5264b1a83fd07f204a412c82f9075a50ac95f893307424a6c16a85670aca4bc47944355869e041c1e08371010a020c1e487b50eea34cc1aa8ab28793041c9b2963529c62aca1a7c3c106e2063c1b2895307920d3c4ca43c9a4fa1dc484193652c6a04a495f89708783063c1e0834d12860e841a789952d9625c42998980869f0d340c7894307420d3c09243c1869a049435c810707822a1c49583a107910f06092834d0d720f042cb929b079f42b449043c1869a0f3c09286b907424a6c1e089250a66249a1b8c34d00e2225c1d096cb06e10f2694d83c1aa46159ca3a437180e2227c450853511350d360c78071069a22c408388a506e20e2644f853311410dc6038834d0712224a1a6c18f069a0dc41e492bf02520f021e4c10714be0e26a71835a86e30d3404280830712041c52f837115650e260c78085010625c41c487c90eea0ef6699891c8713063c1e4434d831e0d34042808324fa597c3b69125282a0e221c8c9130a6624521c4c12506eb42b4484434d8a9e01c41b2808501060d3444c858d121a50543e487751a6606dca71894686e335aca0a42e18112020c332844929661fe4282418f86e20d9417081c72d96251c03888990dda0214041894f0cca063a1b8c2e10dda0494042808706e2163493e876d0eee449495a828306ea24ea141c6b305050dd635c929b137e0a74957856b0cbd0dc61b8807111520b84044963f11c62fd444d437180e20dd417041c780e20e841b881c706eb225c16888a10f96) (ReplayFast.packedGroup 6 0x526483d80ed03ce09320bcc60502f10d96377921a86b7188444e435987461cf21aacff30bb63d4a056c0ad0cf90d3e871867c869b378c6ef82ff8902051a13ec13f10ca1814358884b0f1a16f210cc545156504fe09f860504321b0c89d8ac6827f04fc5f282fe827f1b7c650834d26922f9410c86c10d7a273c588827d2dae04fc95f434d8c0a44ec64b434785a2307217fc6df0d0e4d244dc8c1309d2055a170c26902a50b4649e8b5a82f305e43428691220d002e00591e4856f002c4ba42b58016474a012c00b00490aa6005955a850b002c8f1428180162d9213fc00b0e31093e005953a849b002c6fb4235801622b210fc00b2779084e00591008403002c87e41fd80161d3205ec00b017907ee00587448393002c3a540178016005a0e3c00b0e3506de0059126836b002c86841b3817e49120c7cf231db905ae1d4859927c250ec34e90d90e1905962df8d8c81772ff405d4159aa262e62075ca5d1ac203ac3818b1302ca0394325815901d629120b2cacd0caa39320afc66704c24da4a4c4159842629ca09cc1ff040250aa092c1fb0b8217d2075c1d1024a07ec3e681250da603aa092cd6126921c0c072828121ea425409286d30d72093406c80c705fe37d4825929b07420564b6b81fd02be059409c91af24da1fca0b2c16f0a2a1fca09cc1652d06312c636813882cb2e0480d851a82bf287429c8a2482b30e8420b85a1235e05bc0b88c9f244a0b4a020d1af008104e69118174824b21f40e88c2e8243467443e40eb81aa1c3c61d83e51b1103960a58ad0816f1b8443287af226e27c40598c18816b057ca4740b3825a0cdc127933281630aa41578f6681533d941b382ab1ed1028e23c8146811311cc0a34087ae36399a042cb2b14c9020e26c846281031b2ca12407189c24e3a025c6650b160392006c6b523f9002e025808310ca002c10c86c311a1002e45d8083110a01c404083b728ae506404280830f76003400580b7016602d4338884d21fe1e2413d922f06790216025808310ca0212040c04b0106219404088e3010b51e446d40818096020c43286c50dc2191c0408cef11d5020e09080eb0096021404189d702d606d410c40838106096409080850096054c0148c3b014502163e28071010a021c0b283951215021e07587c5009608643618915282a24d2041c0eb0096021c04181210f5e0e8404480a9217204e2054c91329322492044c12101d61ebc02589d702d60864a5d891c810f021c3e287af00e202140d98d5b282a2422041c12501060224042881d24ee142409087af016202a44eb9499125104960928083020e03ac3d7804b0272021e0438218824b020c08381210f5e275c09c408382421fd43b78085010604940c7802902b2246469988a8831f1fd43e28159031d04960448085103a49dc28480eb0f5e012c054898f293205ac49441218f3a049409081b6824b04944658089010a207493b82590fea1f1402586b102a605642c78901031e261c33483a30b32065c4258ceb0e0106de07587af009623b4a4c8331043e23ba0d9c90b29322482043c7c50f5e0214043868b07060cc4485412581d61dbc02581b3036e04940608071132249f445441b7809601c41f990b9075606dc554853d12f106de02582cf02d608645f281b58d8626020d9c6bb01d61f1402581b52be206cc0c741b581d6012c0da89910a7625e20dac04b036751e464688e28273012c0cf81b2824b01c447f927d111d03ae0da8125027203ac35d879d0096020c04388ed036e57c448c866702360ada0dbc8ed0096030448c41b5824a04e4075804b0322297c29d891483230e8485c4125827204920b2c7c5282a22f209cc7c5282a22f4075881d0f5e1e740da81910272096419b833102521a5c83e8121010a022413f88fc827306440da804b01d6219c40e87af0f3a1ac4041808702a6167ca2e813902ca33d485388fc82730e8c040907d032e30cc0a0813906563fe401b4191836a01c402580eb0d76219c3fa879d07e61ac404080890106021c21e81b702a6167c1d181c719ea1994a3b8f170976238c47e858b0c06065c619940311fe076c19581912bca041c6bd41c78fea022404189010cd212ecaf8858b132106de0258259036e23d429e88f8836f1e7409041b581d60e84b65807110da1f740da8259137e15a20dac7af10ce207419894990d2e059402586b12e2619943028f1712510596042808904fe261a092c7c500e20214043890b256a356c1c0891d12120eb49e340eb8fea1e740448083010e03ac4b6858f024a240433482b5215e12e2092c91912da0224042881d24ee1f143b780831a66261c0c780291151048604180872e7103ae3fa81591195028e03883f3053a198c014834c80e322fc03880eb009501c6025807102d6028c47540eb92be236a051c3d3117d01c645f886501461f1407586bb068a165c038939f031d01c63e2879d0106021c092807081d71f143b7812101d605944999415122505963fa81598112020c33292bc81d703ac0254121810a020c48c818f12da34cc0b288a88147219440e804b010a022405180b100de257c0e4898681471aec43287c5103a028c12c87af010a02249b781b500de0f4c0c781212172056449b894325462a1a0dac04b12be06ce49694991231063e48c9415127502c640e87c5010a0224054818f282a))))) (q (q (q (ReplayFast.packedGroup 6 0x9640868b6b2932420c4fe86b118d25c5c37680a5161258fc66a41fd86720b3c0a98259021a2daca4c87ad180609a40fe8c69013a07742ad41fd863a0efc59f8c54821b043404e815305c24d240ee880d03fa191c1b8867d0d4657720fec10d013a0b8419c815303ba096416797170801077608390b9058a0b044f991d6821b07740868339059e054c12c861d174e0874b8b41dd821a07740fe864702a6086479182bb0cf908660a9825906720b3c0868219146607740fe8b432356087c3cf908329322e9a10fc09925ad08660ee86470672043444881fd9192191c19c82cf19ce0a141b8867d0cf61a8c17c810509aa19746649179051a42a461a83e10e26170429d8cde83bb0d5c19c810d059e2e9c6c78ba2821b043432386df1dba0ce44ae410d821a0edc36286e107d62204431886d0f721f741fb82df09a60edc9c381e703b303b433887d3105607f410f80670679043636f861d021a0be463b410d876e1b14394861d1579038e076807783ce06d2039c4491dbd00e6225835f1f7d00660ec807700e605bc10c8147003240ec0b491af007205c40ee8d7f1a3a5c1c6a58d351ad2038c2e9810d035e54b20eec6fd03b201dc0b78019235e1bec0b881dd04320b5435c81532d6507660a3807703b236bc1108dab08e6430c6d4422180ee07642d78dae83b3051c23c84851b5607646d44219ae1601da0ecc0770d765bc20c7c485028d01de03b818f1d3647da0c7c18f00e6051c03b869b2e8e340c23984891a0a34348fb919322e1063e0a386bb03b101de35d8077028e063c0ecc44b1ebd063e0a3807700e61a6c35d844b0442464c8b893e4821b14d4b7340779a1601dc67885292dcd01de67f86fb0d721aec0b385f1194101ce33f801980e6051c35c80190cae3b7468680fd248e41246e1802108d65d4200cc22d00e6063c34e869b0d721aec33c801904d201dc322810d19ee2c7cb59410d84d21ae407e9247235e4124010906706da576448196b280ef08b400c867905de18d408680fd1a620c54481836f00ed043603981470d76342468284712dd101ce08693490d3a1a6c039867920664f9426b8035003218f417791412926240c10c40738d76051c0ec80730896123a0ecc10d20aa1ae4813410d828e1aec08681d90896395a0ecc10d028e1aec23e8d90821b19e40a386bb089601cc0ec810c831f0a94134818e844312542458dc283b307641658d0483b311d42418d02831f08840a3818f03b2491c8d78d25090a34a20ecc2a50442063c11a81d90d72195c34e869b19da33dcb59824d0c8a0bbc4819158849b342482a96ef1a0e12946814235828e1aec11a8d29090e5d3211ac6bb03da08d4b77835f1b7d08d60a386bb1b2907b6248814683b3051c11a8dd51a5646bcb908d0d2dde07620c7c2a50d7207b40c782a50cf208840a38d2b235e56f46868dc308ee372c819802122fd07b633c81050d72011c0f68679045b1a7439d94b684430a9435c822105da093433c822d292652dc0f6cedd120607b2126c2a504420bb437d86b90d76093498d970c849b01dc0a386bb1b02150ca698b70846b191c33d422da0aa49749f242218d76112c110869d011208b482a8660845b361c1558da4844336141558da284331bf41b78077061a0c1c1928221082901de35c826900ed07b635c8d7483b3121c6e141998c820a0a0a4c3b70f761f5c442907b02920fdca0c945705d203b42da82b48327212c37c88850499062e35986f90f6e212c44287bb0d8e17ec206945726ca0edc959941922c21d04087866d0cd605ae2968234813f027c19192af2516064c88840df8b22037a0a5c6b72936420c1b24131a54e283204ec09d0156052a080c3291ff103de04e80f70202340207bc19b013a03dc098818b06a22aca098c70f07ca4d2460b85990e4a05ac06d81ed0261062e5f2819b0e1e0eb460b813f10ca1f1404e83831a720a342a08a5f23de2a1a07bcbe5027e219404e8dd70d6203dc42586f1183503de04e8bbb0a82320a055c543043102760cc819b01ee04fc43280ab182e2ee40cd96130b3a0ea40c58e3126a2006487b80db187a027423240f7ac26167408383830e1e1c348eb85c125ba36341168c451c760e8c6e240ab820e1ac40558969240a24e49b5884a8157305c5dc819b2c2606642ce81070e1a43dc06d80ab17ca19fc4ea80f70dfa07621dac9bd21465b543ae42658c0217fc13280168333054c0cc8268850b191c8a74199820e066c387961326921c342e081991aa203148ba419b83362dc41e4419b87920ed41de81070da633a436d86d90d7a1c0c2a1853701ca2b0c377858309e20f04142864903350a1629b8b2d17c219a420683190c6e529443985ff0c02187c097812b0f720a121e0c3c9076a14dc1c183bd0db61a6c15283c11c620b3c51090e117c2308c0968ca487930f241da853502950f3e2fd840c87931b4c56243b58da62ae436d83bd0d360ed4167859d205e2c7c0a5897d16e10f06351928a877b1b4c65043958dde5502054cf65015239dc75c43918b3617bc96841d983b24ea40ee43899d2609221c1c9032c4a10141e9939d242a1b641be810707a6257c148437b906236da1bacc3715860d6c7d343718cfa1c3c4f6870c8493092452f4131a78e04c433f4367a35e323a126d4572832134c1db83190fba1edc39583f707f2) (ReplayFast.packedGroup 6 0x21943d793651bb10886110818980320622110c64f0442090e2a18229813a2d345ee951f15e508860cf82cf0452027432786c50dc22194431886d106e1f143dc87dd0cca1114a3b8f250c361a542a18221001e4f8c5d7834707ee0cfc69e8ff4845b453415395a68443193c2228585069107ee00c905523e610cc830838d0cbd075e00786b1214d005e4c5801682b3051c059815901570294167813d015506de00c80a503130b3c718819e815702940cf82cf0b3a4a5462c82292a3642c499d8a150d52202402c95bd03ae19848dd85f505424c42052c291166202cc0528bad015505ee00c92ac815702cc0a380ab014a150c5ec40ab815605662a18a90815702ac2a18b86815705641d18019079602aa0acc01902b202742a180ab17b232dc5928c1d0b3a08a40bd87210e0105ee2ce87af0f8a35947fa82a72cde17c20acc0191c6202aa075c0ed036902de6278e708167240c05b895f028e03ac1b4815304b215145f697170c8e02ca075c019074a1c040038259162e02dc4af86df028e150c5ec89c32e2d02de4af8a6081671b7c0bd400f81662a5401f800e816729740078acb01d62b440ac80b70166064c3338a44816702dc0ac800f159603ac56880b3034a2c4c05e954d2022553c89880ed0bae079c26982df00ca0ad205bc0b70afe062205bcacb001e03ac5688159016e064e37686b70325062600784550165056600790ad14e5048e94a86ad0b3e42c4114868125a655fc63f40f782f2526a072c09f04f102f618c83b70f61003e00c80b3159e02f456880f72dae003c07289d517d5039605e80e5159e048c32686c10dc2219441b87a6824702cc05e8ad1159e03dcb6b80e50246193c6468b352daa2e62091c00f016602f45688acf01ee5b5c1108b9718ba2fac5998cd9027e4dec432886d075a0f743d787c50fba0fdcaf58c28801f02f4568934902460564007912919b1056609180b3017a2b4456780f72dae03943278c8d02b25c5c5cc4123816602f45688acf01ee0ce4b6b80e50c9a003c208819e801f006405980bd15a22b3c07b859f04421c041d186c52dae14240d28b9718ba2ccc614831b2e2e0ebc90690b504be44bc94c810b001d02f65658019159e02f4059819f1c62291452e8acf02465b5205ecacf027e21b43ee8863203a21ac42188650f8a181419c86bf044202cc0d281b7049a08b458288fb15f6369c8a6803b262a079c16f80ed09a602f40fd86990ec6004412181892bc508b6567813f049a092c11688650dda34b4afc94ca849b0064059822d036e2b3c09f88650dda1ac4af88dd705e6212a116c22d049a06dc1108acf04d62c146968b6684d72b3c059824d191a06dc35f826b11f62bec59a82b715d509ae56780b3049a2eb4060424d959e04fc116824b90ca1ebc1108c5d18522e5c89b831b00d908b600c9059016506de00c81b7246e02ca0dbc019159e08840598e31045a06dc548422d845a2b3c09f88650dda092c1268b5d07323062126ce0b01660ea456786050d7e0a746708a08849700640598e31159e32a42a08cd2845b2b3c09f886d0fba218c80e886b108621943e287af0c0a0ce435f80b3034a092c6d3914d00764c5407681e705f20b7c26980bd051a40e412c91370459092e00c80b3159e08845488e31036f150462d40bd8766569c1c0869506420c7c0c487690eb620ac0db80bd0ce208d6034862a845b2b3c09f88650f8a20dc3028221172e2d9c5c185ab04d508861168acf0442257c3c780b28443006405982212b2e08b64818ace84432b3c4818cd3159e02ccb6b85411951087e33286ed043b3b7c125828283fb4e0c34a818b1dbd077600c95f0831711140a34179876e1eb43d7901d0fae4b04a0c40b3959629740ee80b701662b3c85680eb14e642345688675159a37440c540b78cca2b2a05ac447028d02ce0bc81fd016a04fc05b809d15a2087459b886d0fba1814059875d052e0ed4b95825913dd02ce0fe80b7013a09f410e81fd0c0a05e405b815304b202cc3328ca8843b07f409f886502f202dc04e8ad10dda289c1cc8a10816b02dc05a8a910a6e31420bccb97016e428c04e811b059d02de05b8179059e04fc302886502a6096410e85f30cca322a10ec7af106e190c19881290d2a229c738406d90da1f7443287c5298e453403695a682f32e5c51380b70b3600640fe813f10ca1ebc0a9859304b205e489b82f3253630a210cc019253502de05b8219172e03ac10e8b5115a2077452f89d30f9e2e3210ed0ad016d086656580b7215a19944d680b703ba08642c68ac8843303ac56886ed0d6e1be43ee821917d2064e0c58192843303ac56894d914e5077605a8a94816f2b249448ace816b086405a803f159e07741c18ad1148a34b456540b583ba02dca47803f159e054c67e81f5016902de05b8219972e00fc567838303ba17cc08dc66504f902de01f8acf0236054c12c838315a21afc0ee8605162e02da08dc21914be077401f8acf07062b443029285078e2a1c08d935e8433077401f8acf027e21941c18ad10dda08642d488831975086610c81dd007e2b3c1c18ad11b260eb494242198ba600fc5678219148a077401f8acf07062b44696853b1975086657580c1172d07760ee81fd859e2b2a0eec03f159d043600c8700814b054c0fe80a5013a09a40ee880c814b0ce4167815303fa)) (q (ReplayFast.packedGroup 6 0xa44481408195a6001e003818901a6054c04e808081a704fc43288370c0a0592060c221060902060038189000e020414880f504b21814133813f10ca1ac4332971301a50206302813f10ca20dc07a82590102181409f886501ea096413380c081eb046c003815307520ada060c88315650276b6b80079206001a01dc575001d0046890800e800f05ec00393490139001e00880c1033a001c580803b11062a1a01dc0110182001c580803b014a04fc431901d033a056406086b115de199452f8361109502760528605033a20dc003809d0db6305c1838c8d09fa095412592c90cba17e43049045141d0046052813f0c0a0674003819f002218b458080f5147605663d786b1063644dc03691ab02b21cfc6468b44833f041c36d82ee82b346ac0ac884a81eb03d40cec865027e029207ac0070d6203d404e8107191a003c5ff8a9318ae13d40ce8b5716da17ec31783071691067600386b1033a2bd4585831b2aa106763d7862d04c2526c3028649226e2eda07ac0110cca029400386052daa2c0457a83991522323439f8b0a8077001c0cf80c1160e04fc58080f4802310443328dd9188e1bb400386b100761f5c3ec87dd1096219c006813f16b600445a6403b814a18148ae80070c0a04fc3c6886510c6163c41b901d05a2244498a914d0076369c26982fd05f6079c0e4814710561e9c338417b859e04fc43288370c0a054c0b2c2590cca033e0c5861a800f0b8406780070746090c04e819f0182375c3028b2917761e3208dc13f10ce075a067c411033e04fc433813d040a075a003c5090d62001c1678605027e21940a9825904ce033c33280d39b92212a067c15304b20b3c3029712800f09a40bd80070b32003c0cf85091bae02742a7811a810319949544011876e1b1418e80cf01a61ef4b138341221e0044040885f0f860ba43e587c511161f5c85b914d09a60762008c6c501a61ef4b13827310ce1b8432383b7063a0d0406785df0afe1ac40bf8165001e00442d185290aee1a94354863d1585004674e81ab002105961db87bd06821bd42c385530aaa4fa474e884f01da090423090e52df9034e1db87c7110e034cb4390b70aa6003a067c3b7019e003c0b287c7110e5a1c2a990b682cb033c007831d0d8a1bd435888670f7a1b84b13861f0c46213c2aa8080819f0c741db86c50dea1ac42a780d310ce1ef437096270682187c311884f2afa020429181ab019d034e1db857f0f8e221cb4396bb216e05fc14685a3070d004618e83b72c4e0d04069914d07f203b416d84610efa1dec3c4876304f61e140df801123b256d2069c31d0fae1f543e28b3f01a505662c78b28824f07e48b58b72824b14d40a34115834a03a207cc6b710e503be1d3810c81d336e415b40b18746077415c40af83f6385a045c147004e166c3f8968b1cca0f5407740339fa63f3c2ac8f38804f1b4c013808b006610b421780b1218603a407c859d0b36179c6af80af02e903e60138d61011600bc369881104d503a609280b1804e3584045802f01621b4c135887d0bd22042058c1bb004d022e013844b004e051ca7a81d1007e009c208904b0b3648a443e85c10f3242541d6808b068e041c00786ef0e8e082c2f58cdb298a0a6c9188dd122c1022e013842904b500ae27a86cd079d009e84a80270da642346044027822a21f42e085bf004e13a48ba4027828e04547268679068e00ac04586d30bce049c0a3802b054604547268679068e02c411e81d105ee0afc0138a4903163924715862910d1009e24580e903d207ec0138208816300ac11e83470da602c407c887d02ca05640ce81e9054e07ee2408f7c83d312047dc419d891605660ac8139054e11cc71641599c2e0a9c71540b1847a02c40ac8e17055e37a20acc139055e11cc6f5413988e63862058c48b0902023e7be82af1d91022e11e808f011622d446e8481091602c476441258bd621f208ad0ad00563934369812510fa39d419e85bf23e60c7c0178033212a04543cd83df253900ae72686d3005642b4604909510fa0f0c0fd831e8057412c0b8904b007e0744369802b207605bc07f91af0036007409c81d3212a21f418981592af20eaa09cc1070da604e4b6481e91bb60672015c5f506a200ac2df81250da609c407e8e3a86a317dc82581252d9216740e89609068e051c0b78b791dae0d261a48f7f08e63e021a4c479090a3df21a3c1d104d10cf63f9814682cb041c2e0816483ef45d484a41bb837617da08ac87d0b7e43d412d863523be07dc08a41f384c207ca00cc01920410bae00c82ea81e30064078432d803240ba057c019015d0ca600c8362864b00646ce4321803210d218fc01906590c3600c83c4860f00644ea43058032286a179c01920510bbe00c87f68597006418242c580324182160c01926c50ade00c93e085570064850429780323052148c0191c610a1600c9698850700645e3427d80325b4a135c01917f5093600c969c84970064992424380320f2a114c019273d088600c92e8836f00648af4187803241aa0acc019207d053600c86ae8167379c14e8d43029902aea6c899c814b02ac0ac8147014a193c0598221025206dc0c3824b0485061e0cf85d3059e0694327913b10c621b480e87dd0a8608a4ac28db3030e0edca2b82df15d224441fc84d305fa079c15a424b813a051c32786c50dc2) (q (ReplayFast.packedGroup 6 0x262025c14700c6012c52f853914b5012e08f81150166011c0318147009a268451c8a77009629d2026c1470c8e01342fd815f01c9047e08a80b3008e191c0528a4b14f22b6c5318147088a0442057ca4b14f22b6c55b8a63088e044204cc09913d60d2204cc0af091604e2025c4450132012a08ac0b3182e1b6c5f283d30e1a09541d5810d0aca0bba083c6a9252d02ce02380a50cae42b4031880d013d011e023809f26920daa054c3c71dbd020e7fe814680c301840a340478cf6018c40680a907c2030c06a80c90cfa0dc438986a701060e7483b8046815302a4abc86a32e6902a633e914f020a441204fc1070152027c36980630165041e01f809e8153027c369870d0b8a1c3c39280a903ee00fc62240a9813e1b4c38685c50e1e018c8e481070cfe02a409081871889041e14292f68153027c13486d32392197c0a3870f00c619fc0908195188a0aac05480e5948614e452340b39b12314c386409f800e2e9433280b3078e027c00a806302f607240ac81651ace0ebc63c82c88167001c3328ba500c602cc841827b0392162c86540b382f644dc0e440a58db24dec9ce925d0c06335c82a827c813f018c6eb96d7068d023e0478fc080e7297c6798a8680e3062c0034063820e009c038819b2c26018c2ae870f23ae00541e6824c80e3041c0078585004e001c85c8063074a0e7c17784b7028e1a8c1e481570cb613848c34063820e003c2c2800700e61a1c6d6806307921a8c0cd865b2172051c24b80710d2501ce083830700e6066c386870f05de35441ef838d05420df41458321079209a41e383771ee901ce08390b900e61c34387838505dd01ce083855d0d460e4432d4063820e30ec3438d892c260292019c365217100a6019829d101a028479183c90742018c6f383db06460e6c0bf80070bf600a470482790622459499482590166197c8fd8497093e003c1a882950abe3eb440f864727dd00a601483a12d9600cc014880d053a018c6f3809f16b20e841ec83db002a53fa031c0330052203400a958f0176018c03c91c516b1018e0198029101a00545fe829d0742047c13c918f0d560e3c33091211a9900a60198007101a199401486ed04e500a60198015075a01cc014806280e733a41634063853a3c8c1e48063000e17ec1d082cd06124d5c01983ad002a03948c7838719d2375c18b8323022a0814112840d03ad018e019880d053a00cc1d6801504b2018c003866500e5018e37686910706075c12087b10052018a039cf230792001c2fd82591bae01cc1e18ede80e73c8c1e480070bf609646748dd7002a07540b08073152107562fd8dd7077a3b7a0b0cf23079217ec12c8dd701f23b7c7d786f9203a0e9c6db928b001e1aac01483fb1be104fe9c181d6822b003c14a8361044a39ea06bcab31522385409f4033853a00cc06b83a104320b3408a9253197904561d0816081af00cc14e8b2080670e84160800f2172005408a80d707b607fc103837703aa0e64225803283ab0e8416081dd09462584115411583aa0e840ee920b022907561d083e103aa4d448b241d5ac2642e40cd4115802a0e8416081dd197e494c11540a18cca001a00ac015061e04548b480a1030d0456187867f002a0a441d29353061e139c2748bcf05ea45ec50f83a5002a0a44b1282c1013a054432b817524ba35bc1a94015ac4a07549418c0b2a8a0c3c3ac8015022a195cb1f84b707e10756187867f1816551404e83a5021a168418781d52c4a195c179925d28fe4414af0903706de27920a8c3a5010e0d9a04ed6d7013a0e94187836f02a24facb1282e50462195c8bd86032cd102761d290b9061e19fc04e96d7068a0e940ea920b2a8a0fc425b830a813b05448b4816d04625b5c1a2830f05ae19f4b3d8657013a323c936851b0d4a1aa432291e12505027604e925c800f001c56e4115800e0452074c00701d102160038084844b001c11242c9800e0b22163c007058d02e600380b880c7001c03143c9800e2b821e3c0072d650f160038ca28787001c4fd43c1800e54221dec0072e450ed60038c30874f001c6584399800e110a1c3c00719550e0e0038cdc852b001c14a4381800e30aa1b6c0071c510da60038b4086cb001c6dc4363800e31321b0c00729990d5e003950686a3001ca864347800e539a18fc0070a910c4e0038c24860b001c5c942fb800e301a17bc00718c50ba600389b485c3001c51742d1800e2712167c00716dd0afe0038b608577001c5aa42af800e2e22151c00717850a660038bda84f7001c56b4273800e2b92138c00711cd099e0038b2684b7001c59e424b800e2c32121c007168d09060038c6a847b001c61c4221800e3342104c00719c908160038bf683f7001c65c41f9800e2bfa0f4c007183d075e0038ba883a3001c4fa41c9800e2a2a0dfc007146906ae0038b2e833f001c562419d800e2bb20c8c0071499062600389da82f7001c5324165800e2a720acc00714f505560038a2282a7001c55c413f800e286208dc64b028d03d6acc800e81a713f400740a58532475a043d1af236e021a04ec9610576570a040c155028d01b683a800e800f4a24036800713622b4c53080a5027e21943d7815304b209a419b9137025a2a240c88ab480db0294003808114c2027454c8007027e21943d7829103ba2a2489b831b00da067c56f409d8102) (ReplayFast.packedGroup 6 0x1bc13940bf8b3e33a40548023023e07a454881fb076601be2bf911d199a15fc88e868900dd02a6023859d032e047a037c57f2db240b2011c13900520e8c00381dd0202008c02380bf00de0f1c33381410d661bbc42b88390c32065c0a0859f072a05fc0ed8ea280df00a405f86ef008e07740808139000e199c0a980cd073202a437786670d661a5403786ef10ea208c07a406f8cce075c130813e8047008c02380cb032201bc35383230656180c791925d053e10c4a5f406f805204e4003866703ba01bc0808023017e011c065819104de09140cb80070d660f1c92e8f71092e0ddc81684ed0181008e1e481dd020201bc09c80070cce1acc1d18047004602fc3778875104606440a5815309e209cc3639377019a300418b8130819b077409c80cd14bd06460188123806a048a0a5c1dd0202001c09c806f017e1bbc01191830c0e06440a58a5e832331c42cf956a829707740808007027202fc37786670d6621d441181d70b4e196c24b9515060901be0ee8101000e04e40bd806f008e01e411280bf06c2065c5f886ef0cce1acc18c902d092e49749bb83c8820304046eb409181220522080c0290b0a06a40804121824217c2091c037054244f2090d57f02a104061d1812301a628a42cf83a302460484080872d237104e6014819081eb17e44dd40cd817e160c37780070cce0984224821c817f048c05f40cba126008a05fc047023e03d404880bf0192032c066802302960a5c2e640f583ba047c023813901ea04ec6e9814882730e8c14f839b0d56197207ac11f02420e8c080821b069634441958037073603d45738d588243048409c8148805300a4331414b8246047c0a541c981ca21da0dccdfd05fe3c3a04cc5fb013208ba05bc1d7025a06fa042c0b7052e00fc04282e8816f04a4023875116ea4e8c05b8226836b00fc5e840338c8e00cc0dc86d50dc901d608e80750291025e08e803a8067001c1038097008e09cc37684e1087a00cc5d681b4806705940bd859b008e09cc376821903920a4401980e50331025e003804702ca09cc270843d04f6162c0bd8097043e06942cf83c706ca0432103c4e1087a005402382730dda4dbc0da4205808e09ca0dac19102f65cdc17440978cca162c13886b307e61c0c37682e9058e0b249c683bb07724e2c44185e5012e1f5c2d681b507f907fe4cf8e5303ef19940c941b98372077e0fb811b03bd07de569820d15810756069811d0a3106e63238edd0dd641e40b681b9153d074e53c811b14ed06e6323840a833713547fb419786ae08242d28220828f11640a34195887e051a0c3c471028d05ce245814682c311040a341598912051a0abc495028d05462a785d0801f15dc007414b8af2003a0a4c57b001d04ee24f800e8273128400741358b76003a091c197001d0486281800e823f1664007411d8b2e003a08ac595001d03860708e1a81d357bc09140b78b3602da005c065001503962c982e8815f0edc3eb814907f1026637b94ea811f03fc02390c3215a423422f903b028e46bc00f801b0042013c01f808f1ce2546c28f8e6d17a21bfc275919d2a8a1ab49da8f5917fa4b345bc89df186e26aa047d0c30072423422f80990cf246d48d780af028e039422d853514820d7c04740e58a6a2ada057d0ad0072423404c81470c8e02bc32380e51582191c0238ac70dda282a072ca4114de2ad42fd815f14b102ce2c786ce8163116c0a340a58a563c6204fcadf15a6529c5604099807e00e437286a3023900e601c9625009b03fc884804d235e09e2026c039215a430c07f8047209246bc00d801d0042013c819867d061230b469883e901fe1bac025817102d2051c0268fe51dee142c7f6863f06ea3c0c19481472d0a2de4500404d8912402201cd0ad008e195433c903b236a46bc0a8801f0036013c9308d730432091c861845f00960fa401c404b828e0c0c29a8bae807346bc1af80391fce3ddc7cf8fe1066a3b02023c0630132027c40680470da6027cabc804b074602943f5804d07e6018c134934901621c346c182570e3a15740a68d510c0e4b74059867f22b2422c09a813b03a502ce02386d300c605ca04cd0ad008d015e0a38535157d011e02b809906d2011c37881c8808f011c02b8099014a0f243238063000e17ec1e392d51f5e20fc2c587b70711026602596d702a6015c02581a501d20e040238007014a0f243238a0a80af012c02b804b00c601e41d180a50792011c3238be5000e0da415b800f01322acc15782990296099a04cc00f0dde282a026c04b008e191c0268099059e02cc03c8a9101ca092c5f282a3000e112408840e58096015c059c04d013202941e4804b008e191c17d86f101665b5c0038a0b152102ce023804d01320bec16780a50792191c12580070bf6199c1ff409980c6499c059404d8096018c0268099190a02ce1e9809e8133012c02696d7028e2a4429a8a92809b1b4c0528269009a305c5f283d3298a026484a83ad0e1a09543e880b318062dac89b87ad224a47bc1468437061a0dcc7ba40b3809a2f941e98099008e531432380b314fe28f40dc91368167018c0268c1717ca0f4c04c8255092e051c5fa8a5e813301345f280470c8e0294a628b6d18ce2c2c60286670316101a026c269028e1b4c02580a500c6027c1d1926700f255e415c8d8326f25314386844b21ea)))) (q (q (ReplayFast.packedGroup 6 0x914846803f00fe020473c8091019a08447b081871eb9024635b86110d5a13b43779031072a0eb4a228a6a80e3166c323811d0afe01c2042d3b502e901c6003908d15aa2b4c377801480bf191c02f800700e204742cd8047048a167c01f90ad0afe42345d0826900fe032c040c0071f060bfc0518e1d011e3e2203fc5a7013901c62cd8ad280bf011c33280070b3e00fc8568647023a1bbc2cd857f0196062c82e405da11a001a026c007003a006c856804d1a2e5c94341925b0dc60062026c007215a006c00e908d0dfe309c08e859b008e091428a803f05aa01343718c6d0cf2431c2278019036e0e341c9834d01e9013600386ff05aa42b400e85150b365a0c923817500b655140ae401d8a2e4b4428d93cf0036007400383270dfe00fc026908d0fca041433c86e501024f94ae2843a80b326c454c8ad314ee2b7ca5c8a6080ab298c53c8ae3153607dc56d401d800e146c00e86eb0dca1b54027c16f00c1007600385170dfe4f3c968801b003a1b5436b86e3009e01fc020404f800e00fc19e90df08d90076003851b0dce05bc19e801d058a0b2a00ec0070a361b9c0b78d490679006e00389e30042006c28d804f00aa4234235401b800e278c2cf859b003a145402c805f00a6498400d81b52a8a19e437286d72411006e003908d000e017c4f1805924c2014c02d801b003a15fc2cd859f023a145417c805d0dce191c37f82d305da1bbc01f90c70506011c856807102ea082c5e281270262021404880b90b4e083454983fd0f461f5c4418be08173091455f8007007e30dc2d8815b03460e5c0d68eda81232b64377820d01222b0a04ec6ef03221694048c0151995023680382ff1cb502160038245007e021452f89c713b2272c4ee89d10b523e8a042c007007e091437789a507fa02143eb8a33110628c2042c6b707fa26ac3eb8c3710960edc6d84071800e011c122803f02ce38bc96f80bf01e9017600386d70dc6495a02dc0070dca1b540304055800e008402e805b00aa0cf49308679211a0202014c50f2a8a0cf2011c08d0121001e003820d033d001e003827a802b199405c40078046005402383c5000d003682a8096800f00345d68023008e00342cd80cf000e1acc072817b005208f418986c90cca0942014c02301ca011c1b680cf000e1acc01481bf0cca0272014c0e5008e0db40678007033201c41b28665042d008e0bd8007010a0984014802301ca0da410286ed03f90216023802900460da4003824307820212067c01502c902a6364909d0b4616c400840a18252075204ec6f90f96215c84181a722c1021637680e503f901c60388369033e1bb407280070d660034a32811d01a655ac0bd40718dda0da400a80e5000e1acc006824b03560b448b086c91c2a082c88e825b0b462a7a00ac0470152035400a839f03b5005605080151922005400680a90b3602140508f2324ba03bc1e389c3051a125c04e80cf066e075c15f819d0576062403896bb076207aa067c0070f6620ec06740d5802a0034054859b045202a407c80e501aa13d404280a124ba2c441e384970dba035c19b87ad2122519c2b081bf030208f207ccbad0019035e0eb82bf057606241df878a81ab02a400a81ab001a166c06a822906250356182800704c2021433b87b50eea0354072910b02a903561bf800c8173062c8d140b7823a0522054c19f041a09ea04bc0d3012d028676e80a1013b003404e83688143003404e83c7008e0f2400385fb26de04fc0728fae80df0354417400d82f6003400a804704e61bb40508ca1010a0f1c14b81c8801b05ec0b2800d015201bc67480a11bae1bc44399125095a1f5c18d80471b7a02dc0fd822d04cd02de6eb80a11b7a33a43788873224a12b43eb831b008e02dc2998b23045a082205bc221045a06aa054c00d0152008c1da40a9801a0e64050815301be055c170406f801a01bc054802903ba2a1a054c0a102ca00346eb804700520db405483a9078a085a054c06f016e0592037c04700520db4006816519d202840fd81e906c607d406b400d82a605ec1cc8047014201bc3db80a903fe1bb400640a98de20032037c04704e6059403786f106f2174c1cc8ce901420ecc0d280e5109603e443a86f90fae449440795f302fe073c09680a90171073e28681cf09da1a2408a9557001d069600386f10ba6069489b8261001a02e618d87dd0f96531c8a695f32b4e03b40f082d906021ea410a406f800e0e6402380a103fe02e40378023065a07e4376800704c2163c10e40b98dda03941cc80a101be08740e88261005202e20ffc23d01be008c0df41f5808e07ec1d980a118f20a446eb41dd8a660c4a054c047037e0744054831b045902de05080e502f64d0c023802906da05ec07280a1016e04b41d98365042d076e08a810c8343047c19640a9a26e02a419b4149834205220d4c2ff1eb5065e70880a31c1d064656185b11795055e29981548297045410c40b7816e07ea0a0c3190d9618e209fc6ef06da04741144139a9ea145a098c1f52d4104066fc81571e0d03d602389b701ea279c51682e313f903d64d081ff1349033651989e727d227f2065d4c51d26024c04d806b13ed03060f68e36817f377c0f68b7e8153074409681e880df02842ce8047017e01bc57c82f680df047c2ce859f19d202a4023802300de0ed41d995a880df) (q (ReplayFast.packedGroup 6 0x1ee03185f70dfe5b240a74045875a00c400f814d14be2acc070814301ba0364022807b1df1038601a802d003e0d6206ccab301ba01147788eef07ea0cec06c404583ca038409696f91d76451c02240dda34a3c6a021c0a3029a3c242108f46800b039c07980ff0156037411c8005027a3c2c7a48ea11eb605340f7810b05ce010c1008147001504f607380f301fa03fc09e8eab1d7a3a0c19d83f5020e2be406c413d81ce03fc002813d029b0494107413d808606bc0f280e701fa03fc11c91a5027a5be4085800b21fe06543be80451f8504f678f80891e39012e025812382463fa40448fe28247063c0518fe0823f05bc0aa40e781ce040e018802d003e048a073c07101cd040627481bb0679039e061804700ba031408080c7006a11bc8ee80e681f707b40cb40e7831600a2055c035018e419c055408d811a07b40518e548157040c07d91dd0679022e2d285b115b1016e0c5801c80af009c50b404183523842001c005016e05bc00180571ade016c19e804123e6053202dcd6f2c2d015e0018e7500b6015c559405b80062be41068ab08007011c05b800502de047c002813d016e04fc0b680190bee01640b7805b0c8e021c0b1843d1bde0174045908300060cdc9b282190135022e01580190bee1f64443808b0432291c51c80ab01b5022e0158a2b003217dc0c581051e2a3d3c0ce909c810f04f40434041816e00140b7833d008205b473a808b0bea35bc8f94041816e00140b7833d027e058c0b6805d0122425c0ab835f2592392c7ab8f1d1f5601040738d6f058611bc0c48fe2823f0cf402e809080830e8c086811f038a09140204157820a056c7f1815715f2061a0adc10502b605cc721415b82ae02d40ad419d8a52176c55f40cb803211bc2e584ff0a2d01060209002807f00fc54b4059807e016202ac03f00a900e601f80ca800f00e4003404b807e012a035c03f00d5022e0458006815b00fc056417d82fa001a0cdcc95000d066601f9588831700fc5354189807e2ff20c3c03f081105ee01f830282cf41e40034165807e23120adc03f08a1056601f94c482af00fc5d74155a096001a0a9c03f2bb1054601f958e829f00fc966414d90fa001a0a4c6eb000d04fe1b9800682731b9400341378dc6001a09ac6d7000d049e36a8006823300fc54c4117807e2302083c03f1521041601f83e8820300fc1f340f9807e0fba07ac03f14a903be01f831481cb00fc54d40df8dce001a06dc03f1479036601f8bbe81af00fc53f4005816e036406b8eff05fe37e466291af248a05a477580050186031c76c852b01b600640ea85192d1611a4280923b2d423c1477185db022d036e22580d880f7014c8d2807a81af0364863800701ae195478340d9800e3bf406b8f0702e637e48d780891dfe1954964814e81af035c323949f1de6491c08040d782b23bf206ac027135102ee01f80ba819f00fc54940cd8032034c09c81d4817f296c5608261148502e6023802a816f001c84680b9017e02dc71c40bf800e02e4375801b08d6031c77340b99fae0bfc71c91af000e00fc17f8e3901123f449238fbd209639f43739683248a331436b80c50186031c7a681bb2b1e0a242e7815d1f963f7c7888e5d05ba133c2948212816f05cc8638fd0801b47d4006409f9c3e0bfc7c2409d81a64a52015c02b15b20834563402b80562aec0928ac680572b7c3328a6701d226dc015809d157500ae00389b70b2642b453e802b211a2b8a015cac70b3600ac06981d525a204a421e934303e62a3410c8a4e813b199422480de812300648639072810f01d40238a6680eb01d452d820d14bd020e80782ff1cbd01d60418075020e4b4203ac0830b36384c03a85f71cca08cc04381d5026a53d406d842f2bf5023e2c98014810f166c03a85f71cca1c0c041815101b21374043810d0cbe095415e89f2810f00fc10c908b0cfd01d638180830b3617ac03a81190242313ca7a842f0cb50216205800680eb001c2cd80830bd605f4b4181d501a653d4a7b842f016e102c00380d30dc601d40a640838b36020c0ea80d3012e53dc28b40838b361fc4041851713c604640a240838d5213fc0cd865a804f2ac4038802700fe00fc5598a910f9e29ba03fc0471575009e003802700fe2aea015c6ef0b0e00aa03fca59156a00fc548807f0cca30340c9407f94de01c6856800680bf00fc1d68a910ffe2824537404d811e001a01fc03f000d010680085591e7d00f66fe8e37007a14ac5614029805202240b98e40805338fc17f8fe0803b38cc17f81731f92431c7e3401b800e19542364019800e006437286a50082006c00e86eb0daa167c2cd803f1df64774014826d00b62f440264041800e006437286d70daa1a9c726811d0b3e166c37f803f00823bec1a78029259a016c96f96a117a204da020c00700321b9436b803f1c9a0fa4134811d0b3e166c06586d5048a1af42bf8efb01020644918829b14d63dec08d809e8053001c04796dd0105006600386ff215a017c00c86e70d4a006c00e844f0a2a5a0c4b08c6d24ad006600390ad00e2017c323859f0dc600a400d801d0032312c5ac4029800e4234856859f0b3600fc356850f0a220b2c020833d00522f440424041800e143c08e859b008e42b42cf857f0dfe00fc0478171010e010417c820d152601fc5ca8b4f235a274203fc007008e) (ReplayFast.packedGroup 6 0x1adc36386ed019e02c43158841108a2164395852306850096083801b89de033a007c00b2936199c13087b31076046c96a400b82320edc00d83190d6e19ac33686c70dda003c1bc804f00ce189c13a809b2566028c841884f29324d9412f802527d20fdc3eb876f0a5a07c408982812ba2080400587650eae13cc27d818d21ae04cc4b5809506b9009600d86c70cda19ac02780a32106526412f80670c4e09d404d92b30dda0c6435b884f02264d9417e80251d3a07c42968200804b078c140802481471b1c336866b0036019c313827501364acc1db83190d6e1bb43ec888707f20fdca0c81e705fa028c42b82b106621eb4391852d02260802051c1e706321adc2eb80a326ca1eb4391852d0aa20aa2051c1b10569026e1db83190d6e1bb43dd872b0f7a1ebc42c888b0fb252649b2810f28320fe41fb825f03ce0bf4158824f04fe212c41484f709f6175c2db404f876e0c6435b86ed046e41ec0a08d370f761ef40f387af0fb252641fb82fd0562212c0d885d711b20ad2007c3390e0604141db801b06320a94335866d0d8e18741348a89013641ec95986270c52028c027800f051a47ec7bc40a3876e0c6435b86ed0f8e1f2c3e29083109e222c3eb9365021e50641fc816b07ed003e1db831915121adc19c86ed10be416c027817f0fae0a9c156885927d25b6c27685570b4615fc007409b8f761ef43d787c50fb2416ca4c408d8cc64a2c1d0829d011a062435486ab0d4634bc175408d9c0e198c945829d03321aac0e0401b8232006c560407b87f201ec1fb401b876e0c6435b866b0cda1b1c37688d900ee41ec95986270112168c2d485b10a5a2b4c42c92d3015e2e1409481d50035022674e807b27d1015618c80cf076e19ac33686c700aa0224311833f119a01da044c0cf0d8e0edc02a85fb06321adc335866d0dda016c033827500ee4acc046901127d20fdc13181f10fae20dc3d788590666043c044408d8cd6033c36383b700aa19b402d806700ee4acc03d8e9d03e20c641fc87d70f5e0ccc37686b70bf6216408780bd106e098c13a80898016108c4b1407b83c603aa03bc72b0f7a222c3ec909d07f2038c1fb405b8bf60c641db86c702820cfc69b81e70f7e1ef442187d90c560fdc03480ea80ab17ec18c949b02be1eb43119480809f29dc08c8ff515110006027800080a74adc000405182c60002026c16f0001012e0b88000808704dc000404182da000201ec0a31ed500ee07d8040806f09dc16f8706804f17ec013825d04c603b401b826106321b2c01d806700d259b43df8843023618aa01dc0ed00ee009a01bc1e706321b2c35b86ed09a616b4a2b8885110e1ebc42c87bd26ca4acc140877d08c1009e2fd83b706321b2c35b954f283234dc9a38e7b1d3a09741308263004d001e2fd83b706321b2c131826104ba1adc12c8ed7000e4fa4a0c8d37268e39ec74e8027910a09dc0f180ed0f5e4d9414096c2800f17ec1db8027000e0fda013c3190d961adc37687d70fb221643de92b30a5a26aa003c3b706321b2c19c86b70e060be470381051346001ca2b87072afa221413b81e70f5e1f143178d1501a2043c9b2400785f20b7c70581cb050e19fc00393e50052345c0de401d8002006428c85010a3e075409f92df02623d641298174803704b4013400180360074000401b803619e40a4401d806e006c06f86a500ba4f9400e8155009600ec058804d09ce13a402181c3089617c40868519039a2fe402a403b8076033c01e801b00ba4f9400e804d09ce13a402181c314e2290c52d80f71581012e01e801b00ba4f940258269017e3dba025c01b00ba4f947ec80df0d4a007401d8529011216c478785ed25be003a01bc01b0bd6179c0be401b80ba02dc03d801b01be1a9401e803700a6007401d8155013605641db804b06be112c7e38189014611b47e6401b8002491c00d4037a2124d64862926f00a2001401b40538146063c7b790c71ed9012e00c87f10a32145c2fb85a3025210f41058e9d14a228e453c81f314ed00f600e803c807f006428c403d80ba00fc02680b7011a03f492380a3031e00f201fc05d02aa01ec05b93e50086052433c80011c76139c0e18219020a016a01ed04922923f3201dc1550055007609a80de80030554000804d016e006c9228ae700a6037c352844b23ba5a0c00e8019230200ea00dc0a3031e037c09a814902aa3f3400d8189009500760aa82450002013405b80a301be04d402e9245218e33140a88fd90566176401f400182aa017406f807b0d4a04d405b93e50086421c605844b2a8a4774b41800101f200644f1923902ba460400e803b037200f419d82ff005656c47ec408d809a19fa044c5a30b6204542f8407b80f6028c86380c080f7063c0f68e348097028c7e684df1fa63f542ec8ad8808b00647d04043808638dc0b98fcc8087022417f8e348063007c046808b02f500b682a91f70075007e00f81ed0146390200fce4305fe3fa2002c239006a00c4016801f018a030c06380ab01ce03fc07e80f3008e0174237807102a20a2406c816f02d20374229804b02460cac03d8005008a010a06ec0e701b205bc00c91dd0a3d036606f86a501b200648ee851681b3039c02e80c701fe02ac01880c300e205740bb804702a200d42378453009600c4073801f0286047c0a880e0808b063c05185e30089))) (q (ReplayFast.packedGroup 6 0x1e2fd861d001a046c05a8111024a02e400580cf14860044aa684f1000a068409680068023002c67d9580801b000452c812514b5002608c83b714ed00161db93650f5a1ebc80e87b90fae515ca0c92b307ee0fe400584d305be07c40ec40038476005a000c0030002049c09c4001801a000c0b3800525a200048ee926a800300340018167009a0024b45800525a200cc233809f010600342cd8003027204d400080630432003c049400d800a0034026803e801b00340018001008e01e40488019043201c40ef803904d2027a006c00d0022000c657401180060182006c00d0276025a006c00301090026002801900821462002c0030d4a04e2001c0190006013400281b30a3d000e00c80710c8e0004023805d04320244134800d00f2002409480410022034c28b801b01765ccc573806f0076007c00180ef00d600f467c83f5025201c402c808701b60264072401ba9ee025a008c269008e01c412280390102022c01585a7157d0026000800d00f2006410c826900ba0244023807103aa091401c80810322011c004800b0055003602380e90002006410c800d008208cc11181d52746007435486ad09fe00444f98ff70cb50046038819902a645e41ce400d80020064023805d0122040454f800d019a0484064820302063502006c035005e008427f91bb25a253dc0a24001808e0002002c019009a091c28f80052489000603880008013388417f8f868003062c000805d041600242e98105009601040ea8245012200c402784e115860dec01540018032003409c86a5024e1464000800d0272006435285170012174c08297330066008c1aa400d803200242e981050036062c00682452a56004402981752a8a1e4a008c0670035003600c80090ba604140ea800d009a007cb99810d002255149d5401b8086006400485d3020a145c28f86ad01a60134122801b004708340bd401baa560c9401440098316041400d802300ba2b0c004805d0a12011404880250bd60104025831f102a1d5401382ff1fd63c4cb2a8ef4804f39146ff96551be5008e02e80230036041456193e50012009c02a8b7b0066019c72382ff1fd9009e2cd85f10a3e4e8cb4687428013033c5438bdf198e297c5a98cc12abe0024053930b2afa513401b888b0c82009a011c01b2d162afa00dc01b020a008c00c81390d4a049c28b8519012200cc0284023820a010c00c80230a2e147c356832500a9008e01684670032010c082805304d6013c069802303aa47746a0404f848a022c72282ff1fd500b6082859b005a17c4027805b0066019403393a32d1a1d1a033c04301e101960b380519fda0144052405b8b36041401685f1009e39c402acb7b0051013e23391f309fe4b42016c05d0bd6011461b84d70195006e00d8105004b0174048804b003d006eb458a5f2d162a1c08285092b3e0094016801b009e06040c1818515b216c40548f511fe222143d78249051e0124afa91e6809f3cecb1985b10a4e14a43e3908917e5006e00c968b02fe4b7c00d8c370252147428c93d72c0100b6b45801103aa05fc094801a804b09142d1802b0d92427444287af01420a3a00dd52b00e5003e0cd800b15b6003c005801b01ca298c33281930afe0cb45fc401b8016003c00aca6301ca292c33382612936064c05e954f0afe175c0bc8ad4801f002c0cd8a788017002c0048071001e191c3768a77002a023c2c2809d1341003e004800b00e2191c3768a6f141629da005c071001218743818a712dc63bec0428fad0e0a16a42d8800f06b629d40a581048013002c00480f480170ce4004800b054a0edc363800f0c8e298452d86670036506444288371e4e10f405a8a592a3601d200dc29b076e168c2d485b114be0454969825100ea3032007c61d2dc602b433e82ed05e2197c964835a80170edc004800b0cfa0be49f483f70fae1f643de83b706721b1c3818a610d6617ec00d8a5b063a598c317400b801229841db8009067219ac33686c70e061acc2fd800b001e019403d87d70c5e006a007c5fb0c8e0edc19c86c70e06003c03b8341063a006e45c8a53011a28da007c06700d25c3a005c5fb001219ac33686970c8e0edc363800b06821efc03b884300ce08d2005c065011214b452d40098cd619b436386ed0d6e0c6400585fb001e0024323801b076e016c033804e80370c6436386ed0d6e002c2fd801b10b21eecb368cfb0f8e21843d687e1001e0ce4336870301b6045c046816501ae0cfc1a096bb226e44e413a862902160a3414982630cbe1e5424b81c702c2109a00dc009001e002c18c861d09da006c0838019019e146428b84f509ee13e40948051087a431c01193990252191c2fd83390d8e1c0c30b826304ba02c402693651c061ecc3d681c7108644943ca862b047e5aec0ac808d01ad002602a80090c52188c00585fb06321adc363861d0dda01f4382833b004a21644098531019d009601284ed019e13d408e802d1e4201440ea407d80aa01f444283190f760424067407d8016015436383190dda1adc2fd88590f5e4d940948025019e13d40ea40558012019c007800b0bf60c6435b866b0cda1b1c37683b7009f01dc959808900f61f5c42c852d00a90026007800b06321adc335866d0dda013c1db907b00b601f40a087bb0f7a1ebc3ec949907ee18340048026809f002c08d85fb0632) (q (ReplayFast.packedGroup 3 0x4ac16d88850342000c2c184f10bfa0cba005c009008e01c402e800a8003000455b400b8002001c02b800d005626cc53c812d0009002602e80e5000f0024003800d002602e4005807114ed002e46c811900160a94a2b954d110a1ebcb1a93651362012409581a104ca13c400840098172001c00686b70d8e002c0098119149201c453b80092a4e553415880b28027000455a80078002001c083801700161b1c381800d0d6e035433280132b0606842c286cf0326017a009c00101aa041c00586c72a9a51345378a830646046c332800b00260e2c2c2806c802f001c000807e800f011c01586ed000e187403881d31415) (ReplayFast.packedGroup 1 0x5d000e000405c800715b601c4007800b001202d43768071001a001c53c88df06320014365952728ae5534b158015025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36626 : (runProg 6 (evenMask 217) (s36626,get4 s36626 0) p36626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h44 h64 h76 h84 h90 h100 h102 h107 h114 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z7803,(R u1 Z3 1)⟩,⟨(R u71 Z746 71),(R Z4992 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,Z5514,Z1634,Z1634⟩,⟨(R u57 Z2522 57),Z6756,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z958,(R (R (R Z5103 u20 20) u84 84) u100 100),Z958,Z958⟩,⟨(R u44 Z1827 44),(R (R Z5675 u100 100) u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R u120 (R Z2929 u119 119) 120) u128 128),Z6908,(R (R u120 (R Z2929 u119 119) 120) u128 128),(R (R u120 (R Z2929 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4231 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5234,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),Z5994,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7155,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z609,(R Z4619 u107 107),Z609,Z609⟩,⟨(R Z1471 u30 30),(R (R Z5373 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),(R Z6362 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3475,Z7547,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R (R Z5023 u107 107) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1666 1),Z5550,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6805 u119 119),Z2619,Z2619⟩⟩,⟨⟨Z294,(R Z4087 u107 107),Z294,Z294⟩,⟨(R u117 Z1067 117),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z5754 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2953 121),Z6941,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4315,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5269,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2191 44),(R Z6062 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3324,Z7276,Z3324,Z3324⟩⟩,⟨⟨Z650,(R (R Z4906 u20 20) u84 84),Z650,Z650⟩,⟨(R u126 Z1535 126),(R Z5402 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u102 102),(R Z6446 u119 119),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3531,Z7598,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R (R Z5063 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1715,(R Z5591 u100 100),Z1715,Z1715⟩,⟨Z2663,Z6849,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4140 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7001,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,Z4415,Z484,Z484⟩,⟨(R Z1364 u28 28),(R Z5301 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2254 44),Z6146,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3376,Z7380,Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4931 u114 114),Z683,Z683⟩,⟨Z1574,(R Z5437 u114 114),Z1574,Z1574⟩,⟨Z2437,Z6618,Z2437,Z2437⟩,⟨Z3579,Z7705,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z882,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z882,Z882⟩,⟨Z1790,Z5633,Z1790,Z1790⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6884,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4170 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5842 u114 114),Z2030,Z2030⟩,⟨(R (R Z3093 u28 28) u64 64),Z7061,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4496 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1386,(R Z5338 u90 90),Z1386,Z1386⟩,⟨Z2320,Z6262,Z2320,Z2320⟩,⟨Z3441,Z7480,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4953,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1595,(R (R Z5475 u107 107) u114 114),Z1595,Z1595⟩,⟨Z2469,Z6716,Z2469,Z2469⟩,⟨Z3627,Z7769,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z7825,(R u1 Z7 1)⟩,⟨Z754,(R (R Z4996 u100 100) u114 114),Z754,Z754⟩,⟨Z1640,(R Z5522 u100 100),Z1640,Z1640⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6764,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u44 Z1832 44),(R (R Z5681 u100 100) u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R Z4255 u90 90),Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5241 u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R Z3234 u64 64),Z7195,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z621,(R Z4628 u114 114),Z621,Z621⟩,⟨Z1479,(R Z5380 u90 90),Z1479,Z1479⟩,⟨(R u62 Z2360 62),Z6375,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,Z7558,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z5031,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1689 65),(R Z5560 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6818,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),(R Z4099 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R (R (R (R Z5132 u20 20) u84 84) u100 100) u114 114),Z1079,Z1079⟩,⟨(R u38 Z1931 38),(R Z5762 u114 114),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4339,Z440,Z440⟩,⟨(R u121 Z1279 121),Z5276,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2196 44),Z6082,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3333,Z7301,Z3333,Z3333⟩⟩,⟨⟨Z654,(R (R Z4911 u20 20) u84 84),Z654,Z654⟩,⟨(R u126 Z1546 126),(R Z5417 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,(R Z6538 u28 28),Z2407,Z2407⟩,⟨Z3548,Z7605,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1729 38),Z5610,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2668,Z6856,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,(R (R Z5165 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u7 Z1990 7),(R (R Z5802 u107 107) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z7009,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z512,(R Z4435 u107 107),Z512,Z512⟩,⟨Z1369,(R Z5314 u90 90),Z1369,Z1369⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6174,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3386,Z7418,Z3386,Z3386⟩⟩,⟨⟨Z687,(R Z4938 u90 90),Z687,Z687⟩,⟨Z1581,(R Z5446 u100 100),Z1581,Z1581⟩,⟨(R Z2449 u107 107),Z6642,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3595,(R Z7734 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5088 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1814 u100 100),(R Z5642 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6888,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4183 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5198 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2076 120),Z5868,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3121 u108 108),Z7075,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z580 76),Z4560,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1391,(R Z5345 u90 90),Z1391,Z1391⟩,⟨Z2326,Z6294,Z2326,Z2326⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4965,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1601,Z5481,Z1601,Z1601⟩,⟨Z2484,Z6723,Z2484,Z2484⟩,⟨Z3647,Z7777,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R Z7852 u119 119),(R u1 Z15 1)⟩,⟨Z774,Z5013,Z774,Z774⟩,⟨Z1649,(R (R Z5526 u100 100) u114 114),Z1649,Z1649⟩,⟨Z2579,Z6788,Z2579,Z2579⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4057 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R (R Z5117 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u44 Z1836 44),(R (R Z5687 u100 100) u114 114),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2944 57),Z6925,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4273 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R (R Z5249 u100 100) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2169,Z6029,Z2169,Z2169⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7252 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z629,(R Z4651 u114 114),Z629,Z629⟩,⟨Z1487,(R (R Z5385 u90 90) u107 107),Z1487,Z1487⟩,⟨(R u62 Z2367 62),Z6390,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3517,(R Z7589 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),Z5041,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6832,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z307 7),Z4119,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1089,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1089,Z1089⟩,⟨(R u38 Z1939 38),Z5772,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6973,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4375 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5284 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2215,Z6106,Z2215,Z2215⟩,⟨Z3352,Z7329,Z3352,Z3352⟩⟩,⟨⟨Z665,(R (R (R Z4915 u20 20) u84 84) u114 114),Z665,Z665⟩,⟨Z1555,(R Z5422 u107 107),Z1555,Z1555⟩,⟨Z2413,(R Z6558 u28 28),Z2413,Z2413⟩,⟨Z3566,Z7630,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5617 u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6862 u119 119),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),(R (R Z5171 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R Z5816 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7024,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4463,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨Z2296,Z6202,Z2296,Z2296⟩,⟨Z3413,Z7458,Z3413,Z3413⟩⟩,⟨⟨Z693,(R (R Z4943 u90 90) u107 107),Z693,Z693⟩,⟨Z1585,(R Z5452 u100 100),Z1585,Z1585⟩,⟨(R Z2453 u107 107),Z6666,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3611,(R Z7743 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1819,(R Z5665 u100 100),Z1819,Z1819⟩,⟨(R (R Z2848 u53 53) u56 56),Z6892,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4199,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5210 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7121,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4587,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1427,(R (R Z5353 u90 90) u100 100),Z1427,Z1427⟩,⟨Z2336,Z6322,Z2336,Z2336⟩,⟨Z3454,(R Z7528 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),Z4971,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1605,Z5492,Z1605,Z1605⟩,⟨(R (R Z2503 u108 108) u128 128),Z6733,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3663,Z7788,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),Z5019,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1657 u128 128),Z5543,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2585,Z6799,Z2585,Z2585⟩⟩,⟨⟨(R u38 Z267 38),Z4071,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u117 Z1053 117),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1873 38),(R (R Z5696 u100 100) u114 114),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2948 57),(R Z6931 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4291 u90 90) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5253 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u108 108),Z6038,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,Z7263,Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4691 u114 114),Z644,Z644⟩,⟨(R Z1497 u125 125),(R Z5392 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2384 126),(R Z6410 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z811,(R (R Z5058 u20 20) u84 84),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),(R (R Z5155 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1948 38),Z5788,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4392,Z473,Z473⟩,⟨Z1341,(R Z5292 u114 114),Z1341,Z1341⟩,⟨(R u44 Z2247 44),(R Z6130 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3359,(R Z7354 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z678 u30 30),Z4923,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1562,(R Z5431 u100 100),Z1562,Z1562⟩,⟨Z2427,Z6594,Z2427,Z2427⟩,⟨Z3572,Z7660,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R (R (R Z5078 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1766,(R Z5624 u107 107),Z1766,Z1766⟩,⟨(R u117 Z2764 117),(R Z6868 u119 119),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4165 u20 20) u84 84) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5823 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3055 121),Z7048,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4483 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,(R (R Z5328 u90 90) u100 100),Z1379,Z1379⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,⟨Z3425,Z7465,Z3425,Z3425⟩⟩,⟨⟨Z702,(R Z4947 u90 90),Z702,Z702⟩,⟨Z1590,(R Z5467 u114 114),Z1590,Z1590⟩,⟨(R u44 Z2459 44),Z6702,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3616,(R Z7751 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3876,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5097 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1823 44),(R Z5671 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2923 120),Z6896,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4219 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5225,Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5975,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7145,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z4599 u107 107) u114 114),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1447,(R (R (R Z5357 u90 90) u100 100) u114 114),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z6342,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,Z7532,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R Z4979 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5509 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6743,Z2507,Z2507⟩,⟨Z3675,Z7798,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,Z7809,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R Z4993 u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1635,(R Z5515 u114 114),Z1635,Z1635⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6757,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5105 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1828,(R (R Z5678 u100 100) u107 107),Z1828,Z1828⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6912,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4232 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),(R Z5235 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),Z5998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨(R Z1472 u30 30),(R Z5374 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2354 62),Z6366,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3495,Z7549,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z791 76),(R Z5027 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1668 1),(R (R Z5553 u107 107) u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,(R Z6808 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z295 u102 102),Z4091,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1070,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z1070,Z1070⟩,⟨(R Z1919 u102 102),(R (R Z5755 u107 107) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),(R Z6949 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5270,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2193 44),Z6066,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3325,(R Z7297 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z651,(R (R Z4907 u20 20) u84 84),Z651,Z651⟩,⟨(R u126 Z1536 126),(R (R Z5403 u90 90) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨Z3545,Z7602,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1723 38),(R (R Z5592 u100 100) u114 114),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2664 u119 119),Z6851,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4141 u20 20) u84 84) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R Z5797 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z7002,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4419,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1365 u28 28),(R Z5302 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2256 44),Z6150,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3382,(R Z7396 u119 119),Z3382,Z3382⟩⟩,⟨⟨Z684,Z4932,Z684,Z684⟩,⟨Z1578,Z5441,Z1578,Z1578⟩,⟨Z2441,Z6622,Z2441,Z2441⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,(R (R (R Z5083 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6885,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4171 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5186 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u38 Z2041 38),Z5846,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3106,Z7063,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z575 76),(R Z4554 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,(R Z5339 u90 90),Z1388,Z1388⟩,⟨Z2321,Z6270,Z2321,Z2321⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1597,(R Z5476 u107 107),Z1597,Z1597⟩,⟨(R u44 Z2472 44),Z6717,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3642,Z7771,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7830,(R u1 Z12 1)⟩,⟨Z758,(R Z4997 u100 100),Z758,Z758⟩,⟨Z1643,(R (R Z5523 u100 100) u107 107),Z1643,Z1643⟩,⟨Z2564,Z6772,Z2564,Z2564⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R (R Z5113 u20 20) u84 84),Z969,Z969⟩,⟨(R u44 Z1833 44),(R Z5682 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4259 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),Z5242,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 Z2151 44),Z6018,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3256,Z7197,Z3256,Z3256⟩⟩,⟨⟨Z623,Z4642,Z623,Z623⟩,⟨Z1481,(R Z5381 u90 90),Z1481,Z1481⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6378,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,Z5035,Z798,Z798⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6821,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z304 7),(R Z4100 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1082,Z1082⟩,⟨(R u38 Z1933 38),Z5766,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2962 121),Z6966,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z450,Z4343,Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5278 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2198 44),Z6094,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3339,Z7302,Z3339,Z3339⟩⟩,⟨⟨Z656,(R (R (R Z4912 u20 20) u84 84) u107 107),Z656,Z656⟩,⟨(R Z1547 u90 90),Z5418,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2408,(R Z6542 u28 28),Z2408,Z2408⟩,⟨Z3550,Z7607,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5068 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5611 u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2669,Z6858,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4151 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R Z5806 u107 107) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4439,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1370,(R (R Z5315 u90 90) u100 100),Z1370,Z1370⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6178,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3388,(R Z7446 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z689,(R Z4939 u90 90),Z689,Z689⟩,⟨Z1582,(R Z5447 u100 100),Z1582,Z1582⟩,⟨(R Z2450 u107 107),Z6646,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3596,(R Z7736 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5089 u20 20) u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5652,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2842,Z6889,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4187 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5200 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5891,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7077,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4562,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,(R (R Z5346 u90 90) u114 114),Z1392,Z1392⟩,⟨Z2330,(R Z6310 u28 28),Z2330,Z2330⟩,⟨Z3449,Z7515,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),Z4966,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1602,(R Z5482 u114 114),Z1602,Z1602⟩,⟨Z2489,Z6724,Z2489,Z2489⟩,⟨Z3649,Z7779,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z5014,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1654 u128 128),(R Z5527 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2581,Z6794,Z2581,Z2581⟩⟩,⟨⟨Z247,(R Z4059 u90 90),Z247,Z247⟩,⟨(R Z1046 u53 53),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1837,(R Z5688 u100 100),Z1837,Z1837⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4275 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1228 120),(R Z5250 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7258,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z631,Z4667,Z631,Z631⟩,⟨Z1490,(R (R Z5388 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6394,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3519,(R Z7590 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),(R Z5046 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R Z6839 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4123 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1098 u30 30),(R (R Z5150 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1940 38),Z5773,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6976,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4383,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5286 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2243 44),Z6110,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3353,Z7336,Z3353,Z3353⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4916 u20 20) u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1557,Z5424,Z1557,Z1557⟩,⟨Z2415,(R Z6562 u28 28),Z2415,Z2415⟩,⟨Z3568,(R Z7631 u119 119),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5618 u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6864,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4159 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5172 u20 20) u84 84) u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),(R Z5817 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z7026 u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨Z1376,(R Z5320 u90 90),Z1376,Z1376⟩,⟨Z2299,Z6206,Z2299,Z2299⟩,⟨Z3415,Z7459,Z3415,Z3415⟩⟩,⟨⟨Z699,(R Z4944 u90 90),Z699,Z699⟩,⟨Z1586,(R Z5453 u100 100),Z1586,Z1586⟩,⟨Z2454,Z6678,Z2454,Z2454⟩,⟨Z3613,(R Z7745 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z917,(R (R Z5094 u20 20) u84 84),Z917,Z917⟩,⟨(R u44 Z1820 44),(R (R Z5666 u100 100) u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6893,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z5966,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),Z7123,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4591 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,Z6326,Z2339,Z2339⟩,⟨Z3455,(R Z7529 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z725 7),(R Z4973 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨(R Z2504 u128 128),Z6739,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3670,Z7794,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z5020,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1658 u128 128),Z5544,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2586,Z6801,Z2586,Z2586⟩⟩,⟨⟨Z268,(R Z4075 u100 100),Z268,Z268⟩,⟨(R u117 Z1056 117),(R (R Z5122 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1876 38),(R (R Z5697 u100 100) u114 114),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2949 121),(R Z6936 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4307 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5256 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u108 108),Z6042,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩,⟨⟨Z646,Z4731,Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5396 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6411 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,(R Z7595 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R Z5059 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5588 u100 100),Z1706,Z1706⟩,⟨(R Z2660 u119 119),(R Z6845 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4131 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5156 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u38 Z1949 38),(R (R Z5790 u107 107) u114 114),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6985,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4399 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R u44 Z2248 44),Z6134,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3372,Z7367,Z3372,Z3372⟩⟩,⟨⟨Z679,(R Z4925 u100 100),Z679,Z679⟩,⟨Z1563,Z5433,Z1563,Z1563⟩,⟨Z2429,Z6602,Z2429,Z2429⟩,⟨Z3574,(R Z7690 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z869,Z869⟩,⟨Z1773,Z5625,Z1773,Z1773⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6875,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5827 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3057 121),Z7050,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z531,(R Z4486 u100 100),Z531,Z531⟩,⟨Z1381,(R Z5330 u90 90),Z1381,Z1381⟩,⟨Z2316,Z6234,Z2316,Z2316⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨Z703,(R Z4950 u90 90),Z703,Z703⟩,⟨Z1591,Z5471,Z1591,Z1591⟩,⟨(R u44 Z2461 44),(R Z6710 u119 119),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3618,(R Z7752 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3877,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5100 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1824,(R (R Z5672 u100 100) u107 107),Z1824,Z1824⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),Z6898,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4221,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,Z5227,Z1184,Z1184⟩,⟨(R u57 Z2100 57),Z5978,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),Z7146,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4600 u107 107) u114 114),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1461,(R (R Z5358 u90 90) u100 100),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z6346 u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,Z7537,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z4981,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5511,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6745,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,Z7800,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,Z7810,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4994 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,Z5516,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6759,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1829 44),(R (R Z5679 u100 100) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2938 57),Z6914,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4247,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5239,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z7164,Z3231,Z3231⟩⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨Z1475,(R Z5375 u90 90),Z1475,Z1475⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6370,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3498,Z7550,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z5029,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1672 1),(R Z5557 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z6810,Z2623,Z2623⟩⟩,⟨⟨(R Z296 u102 102),Z4095,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1076,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1076,Z1076⟩,⟨(R u38 Z1925 38),(R Z5759 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2956 121),(R Z6961 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4331,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5271 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2194 44),Z6070,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3326,Z7299,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4908 u20 20) u84 84),Z652,Z652⟩,⟨(R u126 Z1541 126),(R (R Z5406 u90 90) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6466,Z2402,Z2402⟩,⟨Z3546,Z7603,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R Z5065 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1724 38),(R Z5597 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2665 u119 119),Z6853,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1113,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1113,Z1113⟩,⟨(R u7 Z1986 7),(R Z5800 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4423 u100 100),Z493,Z493⟩,⟨(R Z1366 u28 28),Z5306,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2259 44),Z6158,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z685,Z4935,Z685,Z685⟩,⟨Z1579,(R Z5444 u100 100),Z1579,Z1579⟩,⟨Z2443,(R Z6626 u119 119),Z2443,Z2443⟩,⟨Z3591,Z7716,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,Z5637,Z1803,Z1803⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6886,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4172 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5192 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),Z5852,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7072 u28 28),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4555 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1389,(R (R Z5340 u90 90) u100 100),Z1389,Z1389⟩,⟨Z2323,Z6274,Z2323,Z2323⟩,⟨Z3445,(R Z7502 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z4958,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1598,(R Z5479 u107 107),Z1598,Z1598⟩,⟨(R Z2478 u64 64),Z6719,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3644,Z7774,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R Z7831 u119 119),(R u1 Z13 1)⟩,⟨Z761,(R Z5000 u100 100),Z761,Z761⟩,⟨Z1644,(R Z5524 u100 100),Z1644,Z1644⟩,⟨Z2573,Z6785,Z2573,Z2573⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4051 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z5114 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1834,(R Z5685 u100 100),Z1834,Z1834⟩,⟨(R u57 Z2942 57),Z6923,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4263 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5245,Z1222,Z1222⟩,⟨Z2161,Z6022,Z2161,Z2161⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7217 u28 28),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨Z1484,(R (R Z5382 u90 90) u107 107),Z1484,Z1484⟩,⟨(R u62 Z2364 62),Z6382,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R Z5036 u114 114),Z799,Z799⟩,⟨(R u65 Z1694 65),Z5565,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6822,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1083,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1083,Z1083⟩,⟨(R u38 Z1934 38),Z5767,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2963 121),Z6968,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z4347 u114 114),Z459,Z459⟩,⟨(R Z1282 u90 90),(R (R Z5279 u107 107) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2202,(R Z6098 u119 119),Z2202,Z2202⟩,⟨Z3341,Z7320,Z3341,Z3341⟩⟩,⟨⟨Z657,(R (R Z4913 u20 20) u84 84),Z657,Z657⟩,⟨Z1553,(R Z5419 u100 100),Z1553,Z1553⟩,⟨Z2409,(R Z6546 u28 28),Z2409,Z2409⟩,⟨Z3563,Z7615,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R Z5071 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5615,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2674,Z6860,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R (R Z5167 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5809 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7019,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4443,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,(R Z5317 u90 90),Z1372,Z1372⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6182,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z690,(R (R Z4940 u90 90) u100 100),Z690,Z690⟩,⟨Z1583,(R (R Z5448 u100 100) u114 114),Z1583,Z1583⟩,⟨Z2451,(R Z6650 u119 119),Z2451,Z2451⟩,⟨Z3609,(R Z7741 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5663 u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2843,Z6890,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5206 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4567 u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,(R Z5347 u90 90),Z1393,Z1393⟩,⟨Z2332,Z6314,Z2332,Z2332⟩,⟨Z3451,(R Z7523 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z4967 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1603,(R Z5488 u114 114),Z1603,Z1603⟩,⟨Z2495,Z6731,Z2495,Z2495⟩,⟨Z3651,Z7780,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R Z5015 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1655 u128 128),(R Z5530 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2582,Z6795,Z2582,Z2582⟩⟩,⟨⟨Z261,Z4063,Z261,Z261⟩,⟨(R Z1049 u53 53),(R (R Z5119 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u44 Z1838 44),(R Z5691 u100 100),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2946 57),Z6927,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4279 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R Z5251 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z6031,Z2180,Z2180⟩,⟨Z3317,Z7260,Z3317,Z3317⟩⟩,⟨⟨Z632,Z4671,Z632,Z632⟩,⟨(R Z1495 u125 125),(R (R Z5389 u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6398 u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7591 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),Z5056,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),(R Z5572 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z6840 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4124 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z5151 u20 20) u84 84) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1943 38),(R Z5777 u114 114),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6979,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4387 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1312 u28 28),Z5287,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2244 44),Z6114,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4919 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1559,(R Z5425 u114 114),Z1559,Z1559⟩,⟨Z2418,Z6570,Z2418,Z2418⟩,⟨Z3569,(R Z7633 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5619 u107 107) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u120 Z2697 120),Z6866,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4162 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),(R (R Z5173 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),Z5818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z7035 u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4475 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1377,(R Z5325 u90 90),Z1377,Z1377⟩,⟨Z2302,Z6214,Z2302,Z2302⟩,⟨Z3422,Z7461,Z3422,Z3422⟩⟩,⟨⟨Z700,(R Z4945 u90 90),Z700,Z700⟩,⟨Z1588,(R Z5464 u107 107),Z1588,Z1588⟩,⟨(R u44 Z2455 44),Z6682,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3614,(R (R Z7747 u28 28) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3874,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z932,(R (R Z5095 u20 20) u84 84),Z932,Z932⟩,⟨Z1821,(R Z5667 u100 100),Z1821,Z1821⟩,⟨(R Z2850 u56 56),Z6894,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4207 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5222,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),Z7138,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4594 u107 107),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u76 Z1439 76),(R (R Z5355 u90 90) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u125 125),Z6330,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,(R (R Z7530 u28 28) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),Z4977,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5498 u114 114),Z1614,Z1614⟩,⟨(R (R Z2505 u108 108) u128 128),Z6740,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3672,(R Z7795 u119 119),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,(R Z5021 u107 107),Z787,Z787⟩,⟨Z1659,(R Z5545 u114 114),Z1659,Z1659⟩,⟨Z2613,Z6803,Z2613,Z2613⟩⟩,⟨⟨Z287,Z4081,Z287,Z287⟩,⟨(R u117 Z1058 117),(R (R Z5125 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),(R Z5700 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),Z6938,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5257 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6046,Z2187,Z2187⟩,⟨Z3322,Z7267,Z3322,Z3322⟩⟩,⟨⟨Z647,(R (R Z4904 u20 20) u84 84),Z647,Z647⟩,⟨(R Z1499 u125 125),(R (R Z5397 u90 90) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2390 126),Z6422,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,(R (R Z7596 u28 28) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5060 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z5589 u100 100) u107 107),Z1712,Z1712⟩,⟨(R Z2661 u119 119),(R (R Z6847 u28 28) u119 119),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4135 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1104,Z1104⟩,⟨(R u38 Z1950 38),(R Z5791 u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z3018,Z6987,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z479 76),(R Z4400 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1362 u28 28),Z5296,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2250 44),Z6138,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3373,Z7370,Z3373,Z3373⟩⟩,⟨⟨Z680,Z4927,Z680,Z680⟩,⟨Z1564,(R Z5434 u107 107),Z1564,Z1564⟩,⟨Z2430,Z6606,Z2430,Z2430⟩,⟨Z3575,(R Z7692 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,(R (R (R Z5080 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨Z1787,(R Z5626 u114 114),Z1787,Z1787⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6876,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z334,(R (R (R Z4168 u20 20) u84 84) u114 114),Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5837,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z7058 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4488 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R Z5332 u90 90),Z1384,Z1384⟩,⟨Z2318,Z6238,Z2318,Z2318⟩,⟨Z3428,Z7471,Z3428,Z3428⟩⟩,⟨⟨Z704,(R Z4951 u90 90),Z704,Z704⟩,⟨Z1592,Z5472,Z1592,Z1592⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,⟨Z3619,(R (R Z7753 u28 28) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3878,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z942 u20 20),(R (R Z5101 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R (R Z5673 u100 100) u107 107),Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z6899,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4223,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,(R Z5229 u114 114),Z1196,Z1196⟩,⟨(R u121 Z2115 121),Z5982,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7147,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4614 u107 107),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1469 u30 30),(R (R Z5361 u90 90) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z6350,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7539,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R Z4985 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5512 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z6754 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,Z7801,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z7824,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z4995 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,Z5519,Z1638,Z1638⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6761,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5108 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5680 u100 100),Z1831,Z1831⟩,⟨(R u57 Z2939 57),(R Z6916 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,Z4251,Z386,Z386⟩,⟨Z1210,Z5240,Z1210,Z1210⟩,⟨(R Z2131 u107 107),Z6006,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3233 u64 64),Z7165,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z620,(R Z4627 u114 114),Z620,Z620⟩,⟨Z1476,(R (R Z5376 u90 90) u114 114),Z1476,Z1476⟩,⟨(R u62 Z2358 62),Z6374,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3500,(R Z7551 u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R Z5030 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1680,(R Z5558 u107 107),Z1680,Z1680⟩,⟨Z2626,Z6811,Z2626,Z2626⟩⟩,⟨⟨(R Z297 u102 102),(R Z4097 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1077,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1077,Z1077⟩,⟨(R u38 Z1928 38),(R Z5760 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2957 121),Z6962,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4335 u107 107),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5275,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2195 44),Z6074,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3328,Z7300,Z3328,Z3328⟩⟩,⟨⟨Z653,(R (R (R Z4909 u20 20) u84 84) u100 100),Z653,Z653⟩,⟨(R u126 Z1542 126),(R (R Z5407 u90 90) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R Z6534 u28 28),Z2404,Z2404⟩,⟨Z3547,(R Z7604 u119 119),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R Z5066 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R Z5608 u107 107),Z1726,Z1726⟩,⟨Z2666,Z6854,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4143 u20 20) u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5801 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z7006,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨Z1368,Z5312,Z1368,Z1368⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6166 u119 119),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3385,Z7416,Z3385,Z3385⟩⟩,⟨⟨Z686,(R Z4937 u90 90),Z686,Z686⟩,⟨Z1580,(R (R Z5445 u100 100) u107 107),Z1580,Z1580⟩,⟨(R Z2448 u107 107),Z6634,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3593,(R Z7733 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5638 u114 114),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2790 62),Z6887,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4181 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2064 120),(R Z5856 u114 114),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7074,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),Z4559,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,(R Z5344 u90 90),Z1390,Z1390⟩,⟨Z2325,Z6286,Z2325,Z2325⟩,⟨Z3446,Z7505,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z4960 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R Z5480 u107 107),Z1600,Z1600⟩,⟨Z2482,Z6720,Z2482,Z2482⟩,⟨Z3645,(R Z7775 u119 119),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7832 u119 119),(R u1 Z14 1)⟩,⟨Z772,(R Z5012 u107 107),Z772,Z772⟩,⟨Z1646,(R Z5525 u100 100),Z1646,Z1646⟩,⟨Z2576,Z6786,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1024,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1024,Z1024⟩,⟨(R u44 Z1835 44),(R Z5686 u100 100),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z2943 57),Z6924,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4267 u90 90) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),(R Z5248 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2167,(R Z6026 u119 119),Z2167,Z2167⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7250 u28 28),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z628,Z4647,Z628,Z628⟩,⟨Z1485,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1485,Z1485⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6383,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3506,(R Z7588 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,Z5040,Z800,Z800⟩,⟨(R u65 Z1695 65),(R Z5566 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6831,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R (R (R Z5137 u20 20) u84 84) u100 100),Z1088,Z1088⟩,⟨(R u38 Z1937 38),(R Z5768 u114 114),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6972 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z460,Z4371,Z460,Z460⟩,⟨Z1296,(R Z5283 u107 107),Z1296,Z1296⟩,⟨Z2207,Z6102,Z2207,Z2207⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R Z4914 u20 20) u84 84),Z663,Z663⟩,⟨Z1554,Z5421,Z1554,Z1554⟩,⟨Z2411,(R Z6550 u28 28),Z2411,Z2411⟩,⟨Z3564,Z7616,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z5072 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5616,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2680,Z6861,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R (R Z5170 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5810 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7021 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4447 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1373,(R (R Z5318 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2295,(R Z6194 u28 28),Z2295,Z2295⟩,⟨Z3412,Z7456,Z3412,Z3412⟩⟩,⟨⟨Z692,(R Z4942 u90 90),Z692,Z692⟩,⟨Z1584,(R Z5449 u100 100),Z1584,Z1584⟩,⟨(R Z2452 u107 107),Z6654,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3610,(R Z7742 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5092 u20 20) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1817 u107 107),(R Z5664 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z6891 u28 28),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5207 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7100,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z586 76),Z4583,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),(R Z5350 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2334,Z6318,Z2334,Z2334⟩,⟨Z3452,(R Z7524 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),Z4969,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,Z5489,Z1604,Z1604⟩,⟨(R (R Z2501 u108 108) u128 128),Z6732,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3661,(R Z7781 u119 119),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z782,Z5016,Z782,Z782⟩,⟨(R Z1656 u128 128),(R Z5531 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2584,Z6798,Z2584,Z2584⟩⟩,⟨⟨(R u38 Z262 38),Z4067,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1051,(R (R Z5120 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1871,(R Z5692 u100 100),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6929,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4283 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5252 u100 100) u114 114),Z1235,Z1235⟩,⟨(R Z2183 u108 108),Z6034,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨Z635,(R Z4687 u114 114),Z635,Z635⟩,⟨(R Z1496 u125 125),(R (R Z5391 u90 90) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),(R Z6409 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R Z7592 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,(R (R (R Z5057 u20 20) u84 84) u90 90),Z808,Z808⟩,⟨(R u65 Z1703 65),(R Z5576 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6841 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1101 u30 30),(R (R Z5152 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1945 38),(R Z5778 u114 114),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6981 u119 119),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4391,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5291,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2245 44),Z6118,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3357,(R Z7342 u119 119),Z3357,Z3357⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4920 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1560,Z5426,Z1560,Z1560⟩,⟨Z2423,Z6582,Z2423,Z2423⟩,⟨Z3570,(R Z7649 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z859,Z859⟩,⟨Z1765,(R Z5620 u107 107),Z1765,Z1765⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6867,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4163 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5176 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z5821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z7046,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4478 u100 100) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R Z5327 u90 90),Z1378,Z1378⟩,⟨Z2308,Z6222,Z2308,Z2308⟩,⟨Z3424,Z7463,Z3424,Z3424⟩⟩,⟨⟨Z701,(R (R Z4946 u90 90) u114 114),Z701,Z701⟩,⟨Z1589,Z5466,Z1589,Z1589⟩,⟨Z2458,(R Z6686 u119 119),Z2458,Z2458⟩,⟨Z3615,(R Z7749 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z935,(R (R (R Z5096 u20 20) u84 84) u114 114),Z935,Z935⟩,⟨Z1822,(R Z5670 u100 100),Z1822,Z1822⟩,⟨(R Z2851 u53 53),Z6895,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5223 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3191 62),Z7143,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4595 u107 107),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z6338,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,Z7531,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),Z4978,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5508,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6741,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3674,(R Z7796 u119 119),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,(R Z5022 u107 107),Z788,Z788⟩,⟨(R u1 Z1663 1),Z5549,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,Z6804,Z2617,Z2617⟩⟩,⟨⟨Z290,Z4083,Z290,Z290⟩,⟨(R u117 Z1064 117),(R (R Z5126 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),(R Z5707 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2952 121),Z6939,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4312 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R Z5268 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2188 u108 108),Z6050,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨Z649,(R (R (R Z4905 u20 20) u84 84) u90 90),Z649,Z649⟩,⟨(R u126 Z1530 126),(R Z5401 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2393 126),Z6430,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,Z7597,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1713 38),(R Z5590 u100 100),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2662 u119 119),Z6848,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4139 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨Z1977,(R Z5794 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3019 57),(R Z6996 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4414,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1363 u28 28),(R Z5298 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2253 44),Z6142,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3375,Z7372,Z3375,Z3375⟩⟩,⟨⟨Z681,Z4929,Z681,Z681⟩,⟨Z1566,Z5436,Z1566,Z1566⟩,⟨Z2435,Z6610,Z2435,Z2435⟩,⟨Z3577,Z7697,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z881,(R (R (R Z5081 u20 20) u84 84) u90 90),Z881,Z881⟩,⟨Z1788,(R Z5632 u114 114),Z1788,Z1788⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R Z6883 u119 119),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4169 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5182 u20 20) u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5838 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7060,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4492 u100 100) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1385,(R (R Z5334 u90 90) u114 114),Z1385,Z1385⟩,⟨Z2319,(R Z6254 u28 28),Z2319,Z2319⟩,⟨Z3430,Z7472,Z3430,Z3430⟩⟩,⟨⟨Z705,Z4952,Z705,Z705⟩,⟨Z1594,(R Z5474 u107 107),Z1594,Z1594⟩,⟨(R u44 Z2467 44),Z6715,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3620,(R Z7760 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3879,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z943,(R (R Z5102 u20 20) u84 84),Z943,Z943⟩,⟨(R u44 Z1826 44),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R Z6900 u119 119),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4227,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z5233,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R Z5990 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),Z7153,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R Z4615 u107 107),Z599,Z599⟩,⟨(R Z1470 u30 30),(R (R Z5362 u90 90) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,Z6358,Z2348,Z2348⟩,⟨Z3472,Z7541,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),Z4990,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,Z5513,Z1633,Z1633⟩,⟨(R u57 Z2521 57),Z6755,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3690,(R Z7802 u119 119),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36626 ok36626)
