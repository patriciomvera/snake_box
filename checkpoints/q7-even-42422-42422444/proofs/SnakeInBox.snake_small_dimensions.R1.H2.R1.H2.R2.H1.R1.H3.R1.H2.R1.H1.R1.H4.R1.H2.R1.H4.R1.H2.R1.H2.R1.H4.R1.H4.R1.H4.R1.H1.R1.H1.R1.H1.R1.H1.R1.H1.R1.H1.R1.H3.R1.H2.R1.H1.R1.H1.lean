import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s21845 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 134700241289238) (lf 286739) (lf 286739)) (node (lf 7449600047) (lf 8781623037976501747732) (lf 7449600047) (lf 7449600047)) (lf 6510338079) (lf 3375461)) (node (node (lf 5436219409) (lf 138001058709546) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 999890383050162214) (lf 12953559197) (lf 12953559197)) (lf 66527500738633) (lf 9150593952646429409308)) (node (node (lf 10537361557) (lf 1130534361910591562) (lf 10537361557) (lf 10537361557)) (lf 57730333745221) (lf 2023543) (lf 123158724870216)) (node (node (lf 1324114368627269666) (lf 936823494653018120) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 123709085573321) (lf 3293463) (lf 137997836664840))) (node (node (node (lf 2483134469) (lf 1130507970409906202) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544912) (lf 8560036937906308562980) (lf 864788446912544912) (lf 864788446912544912)) (lf 141302345441489) (lf 3252619)) (node (node (lf 10403094675) (lf 1130514568956166192) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421873) (lf 972874282441424944) (lf 106115691421873) (lf 106115691421873)) (lf 1630363545496207434) (lf 112161729380396)) (node (node (lf 1564831) (lf 7969660047360073564168) (lf 1564831) (lf 1564831)) (lf 1663051) (lf 136904835801273) (lf 126457528238156)) (node (node (lf 1333122667527831560) (lf 8781623031379431981064) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 48933972369477) (lf 3309873) (lf 1130488178260787212))) (node (node (node (lf 1155085) (lf 134701180829732) (lf 1155085) (lf 1155085)) (node (lf 169328146415636) (lf 972878685588357156) (lf 169328146415636) (lf 169328146415636)) (lf 57731139018789) (lf 3539325)) (node (node (lf 85771907383428) (lf 138003608961118) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 1044949475108126800) (lf 4765294659) (lf 4765294659)) (lf 909415) (lf 126455380754476)) (node (node (lf 123155906789520) (lf 8191093033839028895752) (lf 123155906789520) (lf 123155906789520)) (lf 130305886871693) (lf 2007229) (lf 1867876)) (node (node (lf 26941055082509) (lf 8191020978444014092300) (lf 26941055082509) (lf 26941055082509)) (lf 5973385289) (lf 3547567) (lf 1130525561656688652))) (node (node (node (lf 918828892453707908) (lf 138001058676774) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711688377) (lf 828759099599880230) (lf 16711688377) (lf 16711688377)) (lf 131407277777123) (lf 102265050841116)) (node (node (lf 1269787) (lf 134704133701700) (lf 1269787) (lf 1269787)) (node (lf 1468229558850879559) (lf 1071967769371164742) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 2007251) (lf 126456320278586)) (node (node (lf 15235113123) (lf 792708305905909768) (lf 15235113123) (lf 15235113123)) (lf 7449862223) (lf 3449251) (lf 1130488177992351752)) (node (node (lf 6936768500368374268044) (lf 828752501322055700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1558297154291384394) (lf 3391829) (lf 1130517865612050452)))) (node (node (node (node (lf 1335429) (lf 1130514567211335702) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 828753600967917590) (lf 16040468655) (lf 16040468655)) (lf 15034212510) (lf 3506533)) (node (node (lf 14026940557) (lf 1130514568553513002) (lf 14026940557) (lf 14026940557)) (node (lf 11732417495893935505438) (lf 7969786166841337839658) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 13282196222757368004680) (lf 7527109346167288709164)) (node (node (lf 12684861589) (lf 1103512764549021776) (lf 12684861589) (lf 12684861589)) (lf 48933703852041) (lf 16712130791) (lf 126457259802696)) (node (node (lf 126455515504802) (lf 1071931485487398920) (lf 126455515504802) (lf 126455515504802)) (lf 1008921229322191048) (lf 3195163) (lf 1103500665089097736))) (node (node (node (lf 10000343173) (lf 1130517866014703642) (lf 10000343173) (lf 10000343173)) (node (lf 105564995960976) (lf 828759099465662500) (lf 105564995960976) (lf 105564995960976)) (lf 1153045214564909264) (lf 3449251)) (node (node (lf 12013723795) (lf 1130525564072607792) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744825) (lf 12348604484) (lf 141300197744825) (lf 141300197744825)) (lf 1941613) (lf 8412670155297269645356)) (node (node (lf 14966579355) (lf 6051207670890045292552) (lf 14966579355) (lf 14966579355)) (lf 113813212455107) (lf 9187586568371679461560) (lf 136353669906516)) (node (node (lf 102816082665643) (lf 5682263784414951669772) (lf 102816082665643) (lf 102816082665643)) (lf 48933972254741) (lf 3473717) (lf 1130494775330652172))) (node (node (node (lf 9887797121270329483268) (lf 1130517866685792292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819308695) (lf 8560145024297365651492) (lf 12819308695) (lf 12819308695)) (lf 1099008067021611234) (lf 3441023)) (node (node (lf 954848892909928580) (lf 134702925643838) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 1044957171689521246) (lf 15235375299) (lf 15235375299)) (lf 131407076245678) (lf 109963645616186)) (node (node (lf 1335331) (lf 828753600028393480) (lf 1335331) (lf 1335331)) (lf 129756131049612) (lf 210014640652382) (lf 125359358771296)) (node (node (lf 97318390292645) (lf 7969732107153134878732) (lf 97318390292645) (lf 97318390292645)) (lf 8120901705) (lf 3342661) (lf 1130485979774369812))) (node (node (node (lf 1433745) (lf 137999849914406) (lf 1433745) (lf 1433745)) (node (lf 1414164371814629418) (lf 855785095410728998) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 135805324288167) (lf 7822284264148849655836)) (node (node (lf 3959644179) (lf 134705744511044) (lf 3959644179) (lf 3959644179)) (node (lf 48933166964805) (lf 1044953867785797702) (lf 48933166964805) (lf 48933166964805)) (lf 2023635) (lf 1572928)) (node (node (lf 6778363941) (lf 101164197117960) (lf 6778363941) (lf 6778363941)) (lf 14966972619) (lf 3195149) (lf 1130494775062216712)) (node (node (lf 8707709974640019669132) (lf 6494019607249497178132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 794717) (lf 3539285) (lf 1130531059751780372)))) (node (node (node (node (lf 1597603) (lf 1130525562327777302) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 936849887629803542) (lf 12819226791) (lf 12819226791)) (lf 1843297) (lf 3359083)) (node (node (lf 1450129) (lf 134702523875376) (lf 1450129) (lf 1450129)) (node (lf 12819325103) (lf 936849889374634032) (lf 12819325103) (lf 12819325103)) (lf 136904835899593) (lf 8412580083304722071596)) (node (node (lf 2080595991) (lf 1130534363252768862) (lf 2080595991) (lf 2080595991)) (lf 119311039013001) (lf 1693419988264484952) (lf 116561923440716)) (node (node (lf 3288653833) (lf 1044909887320539144) (lf 3288653833) (lf 3288653833)) (lf 1008921229187940496) (lf 3260711) (lf 1103509461182251016))) (node (node (node (lf 11074183301) (lf 1130494776941264932) (lf 11074183301) (lf 11074183301)) (node (lf 417811) (lf 7969786163542802956324) (lf 417811) (lf 417811)) (lf 843875) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1130534360165761072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559225) (lf 130854232637508) (lf 12953559225) (lf 12953559225)) (lf 7315693645) (lf 125355869110316)) (node (node (lf 12953313437) (lf 675614715459846152) (lf 12953313437) (lf 12953313437)) (lf 13826089154) (lf 25502253148) (lf 125358553464916)) (node (node (lf 95669055742114) (lf 6493920523659648335884) (lf 95669055742114) (lf 95669055742114)) (lf 134154915848402) (lf 3391803) (lf 134702523580428))) (node (node (node (lf 95118293049477) (lf 1103509463061299236) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819161239) (lf 1044925280483311652) (lf 12819161239) (lf 12819161239)) (lf 1099008067021611172) (lf 6862963500321660567580)) (node (node (lf 10671546515) (lf 1130514569895690302) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 122052099489860) (lf 55531042054213) (lf 55531042054213)) (lf 974899) (lf 112162668904506)) (node (node (lf 11208532131) (lf 8560036922513145774088) (lf 11208532131) (lf 11208532131)) (lf 5436465223) (lf 17249018049) (lf 136354743648356)) (node (node (lf 130303739125925) (lf 7969786150348663422988) (lf 130303739125925) (lf 130303739125925)) (lf 136904298930377) (lf 3260743) (lf 1130496974890811412))) (node (node (node (lf 1695919) (lf 1103496269055787046) (lf 1695919) (lf 1695919)) (node (lf 9224227824150620029082) (lf 936849888703545382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9076870068535266394278) (lf 112160655638556)) (node (node (lf 102815008776339) (lf 134704133701702) (lf 102815008776339) (lf 102815008776339)) (node (lf 57729796874311) (lf 8560262142076933308496) (lf 57729796874311) (lf 57729796874311)) (lf 2056371) (lf 7822338331533634011208)) (node (node (lf 125905692565637) (lf 999900281473581064) (lf 125905692565637) (lf 125905692565637)) (lf 1712209) (lf 3162383) (lf 1130500272620437512)) (node (node (lf 3288719399) (lf 101165002424340) (lf 3288719399) (lf 3288719399)) (lf 6510321749) (lf 3473755) (lf 1130493676490096662)))) (node (node (node (node (lf 1409359877) (lf 1130494776270176282) (lf 1409359877) (lf 1409359877)) (node (lf 4362477613) (lf 6494001601647080685604) (lf 4362477613) (lf 4362477613)) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 1543675923) (lf 134701986119728) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 8191210149419573297200) (lf 175926223028272) (lf 175926223028272)) (lf 136355080077512) (lf 7822338316140471222316)) (node (node (lf 6375596055) (lf 6124985639985762959368) (lf 6375596055) (lf 6375596055)) (lf 118761216090248) (lf 136905775456441) (lf 8486511192379956658252)) (node (node (lf 7046832165) (lf 8191291192222633558024) (lf 7046832165) (lf 7046832165)) (lf 14295916739) (lf 3309867) (lf 1103463281961631756))) (node (node (node (lf 9664798852) (lf 138001058660388) (lf 9664798852) (lf 9664798852)) (node (lf 12550824099) (lf 101166076166180) (lf 12550824099) (lf 12550824099)) (lf 15504007363) (lf 3416479)) (node (node (lf 696341) (lf 138002266783818) (lf 696341) (lf 696341)) (node (lf 17248559289) (lf 127555697705030) (lf 17248559289) (lf 17248559289)) (lf 15906676909) (lf 8412724198492798189612)) (node (node (lf 15100780689) (lf 7010501413119470108680) (lf 15100780689) (lf 15100780689)) (lf 42336231399437) (lf 2105589) (lf 125359358771296)) (node (node (lf 1417261) (lf 666609715362562060) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3408193) (lf 134699570216972))) (node (node (node (lf 774704907479523460) (lf 1130496976098770982) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107989974287270038) (lf 8560289139485441769508) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 57731273252903) (lf 8412490002516081475612)) (node (node (lf 5972877321) (lf 1130534361105285182) (lf 5972877321) (lf 5972877321)) (node (lf 97926681079912863791333380) (lf 1044949469739221060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1666396739890462770) (lf 123157785346106)) (node (node (lf 11476983971) (lf 7969759126551875895304) (lf 11476983971) (lf 11476983971)) (lf 6375989323) (lf 3195139) (lf 1103463281693196296)) (node (node (lf 130304007577765) (lf 7010438369321756573716) (lf 130304007577765) (lf 130304007577765)) (lf 136354006204616) (lf 3211601) (lf 138001058529300))) (node (node (node (lf 3288473613) (lf 1103509463195516966) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 1071957877524906022) (lf 12953559227) (lf 12953559227)) (lf 1108016365720846502) (lf 125354795368476)) (node (node (lf 102265185853586) (lf 134706147213382) (lf 102265185853586) (lf 102265185853586)) (lf 57729259986953) (lf 9224480056518695862450) (lf 116561655005256)) (node (node (lf 125355399856260) (lf 7969849198544423469064) (lf 125355399856260) (lf 125355399856260)) (lf 12396644407632502292496) (lf 3326223) (lf 1130507969201946632)) (node (node (lf 4228243499) (lf 1071957876316946452) (lf 4228243499) (lf 4228243499)) (lf 6241820701) (lf 3408225) (lf 1103478675795738646))))) (node (node (node (node (node (lf 548899) (lf 137998776172566) (lf 548899) (lf 548899)) (node (lf 11879702699) (lf 828752501456273430) (lf 11879702699) (lf 11879702699)) (lf 778319) (lf 3391845)) (node (node (lf 9731940489) (lf 1130507971483648042) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 8560289140584953397286) (lf 12684992669) (lf 12684992669)) (lf 8121032805) (lf 125354795368476)) (node (node (lf 10537361549) (lf 1130525566220091472) (lf 10537361549) (lf 10537361549)) (lf 48933166948361) (lf 991351) (lf 1638472)) (node (node (lf 11745419427) (lf 972852292208853000) (lf 11745419427) (lf 11745419427)) (lf 123709085556937) (lf 3326231) (lf 1130514566271811592))) (node (node (node (lf 4630618117) (lf 137999044608026) (lf 4630618117) (lf 4630618117)) (node (lf 105564995961004) (lf 8781397866791225835556) (lf 105564995961004) (lf 105564995961004)) (lf 15101272273) (lf 3375481)) (node (node (lf 12013707411) (lf 1103496269726875696) (lf 12013707411) (lf 12013707411)) (node (lf 12953575613) (lf 1044931877553094704) (lf 12953575613) (lf 12953575613)) (lf 1630363545496207402) (lf 9150503889449974857772)) (node (node (lf 1826975) (lf 8191020976244990836744) (lf 1826975) (lf 1826975)) (lf 5167996995) (lf 9445854497302812360920) (lf 136353133035596)) (node (node (lf 1400875) (lf 8560289124092278980616) (lf 1400875) (lf 1400875)) (lf 51132995624981) (lf 3375413) (lf 1103472078054785036))) (node (node (node (lf 42334217805837) (lf 137999715713060) (lf 42334217805837) (lf 42334217805837)) (node (lf 20669825044) (lf 999900283352629284) (lf 20669825044) (lf 20669825044)) (lf 13134568226422340206628) (lf 3359103)) (node (node (lf 954848892909928580) (lf 134705745166440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 999917876880851032) (lf 5033746499) (lf 5033746499)) (lf 16040902862) (lf 136350985551916)) (node (node (lf 123158188507292) (lf 8560027915313891016712) (lf 123158188507292) (lf 123158188507292)) (lf 129756332400842) (lf 1941693) (lf 136354743648356)) (node (node (lf 11068532859376786292772) (lf 8559955859918876213260) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 8120901717) (lf 3178821) (lf 1103512759985618956))) (node (node (node (lf 253969) (lf 1103486373450989606) (lf 253969) (lf 253969)) (node (lf 16644571321) (lf 792724798580326438) (lf 16644571321) (lf 16644571321)) (lf 128108608643239) (lf 8264979100320919928860)) (node (node (lf 1946378259) (lf 138003205521476) (lf 1946378259) (lf 1946378259)) (node (lf 1468229558850871362) (lf 972891874627551302) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 2007219) (lf 8486421113790339317824)) (node (node (lf 8338730055520019054755) (lf 7969786148149640167432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448523) (lf 3514795) (lf 1103472077786349576)) (node (node (lf 8707709976289488486564) (lf 8560027921910960783380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1558297154291384346) (lf 3424597) (lf 1103500665894404116)))) (node (node (node (node (lf 1597573) (lf 1103496267982045206) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 7010555464011580047382) (lf 11745452199) (lf 11745452199)) (lf 123160269275294) (lf 3539301)) (node (node (lf 1187977) (lf 1130517867088445482) (lf 1187977) (lf 1187977)) (node (lf 12953575611) (lf 972878685991010346) (lf 12953575611) (lf 12953575611)) (lf 136904835916005) (lf 7822257251347178405932)) (node (node (lf 12684861581) (lf 1130534362313244752) (lf 12684861581) (lf 12684861581)) (lf 57729796874249) (lf 2040055) (lf 136352864600136)) (node (node (lf 3288653861) (lf 936823494653034504) (lf 3288653861) (lf 3288653861)) (lf 941365585509941392) (lf 3293467) (lf 1130522262853320712))) (node (node (node (lf 11074084997) (lf 1130525562596212762) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944592) (lf 7010555471708161441828) (lf 105564995944592) (lf 105564995944592)) (lf 1859683) (lf 3473785)) (node (node (lf 14161207443) (lf 1103509463866605616) (lf 14161207443) (lf 14161207443)) (node (lf 12953575601) (lf 114361557975108) (lf 12953575601) (lf 12953575601)) (lf 893029) (lf 8486457131592242069548)) (node (node (lf 12819095703) (lf 6124994647185017716744) (lf 12819095703) (lf 12819095703)) (lf 113263389532354) (lf 9445854496202495295672) (lf 8412724220483030745172)) (node (node (lf 102815948431523) (lf 6051198665889813790732) (lf 102815948431523) (lf 102815948431523)) (lf 12544200349672429731908) (lf 3506485) (lf 1130496974353940492))) (node (node (node (lf 95118293082253) (lf 1103500666968145956) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508055) (lf 90164651655204) (lf 12416508055) (lf 12416508055)) (lf 9003074085041039229092) (lf 3473791)) (node (node (lf 116558702747780) (lf 138001460527166) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042021443) (lf 1071978769453793374) (lf 55531042021443) (lf 55531042021443)) (lf 131407076245678) (lf 8265060181606887161914)) (node (node (lf 2617548835) (lf 747672309497905160) (lf 2617548835) (lf 2617548835)) (lf 129756332400780) (lf 210014640652350) (lf 126458870415456)) (node (node (lf 97318390292621) (lf 8191093036038052151308) (lf 97318390292621) (lf 97318390292621)) (lf 123709622493385) (lf 3162439) (lf 1103472078591655956))) (node (node (node (lf 1695889) (lf 134701315047462) (lf 1695889) (lf 1695889)) (node (lf 1414164371814629402) (lf 101166210383910) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407143526567) (lf 105563585773596)) (node (node (lf 10404224882845128286226) (lf 134706147213380) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 57729259987013) (lf 1044957166320730182) (lf 57729259987013) (lf 57729259987013)) (lf 2023603) (lf 125357211287616)) (node (node (lf 827429) (lf 101164197134344) (lf 827429) (lf 827429)) (lf 16040714443) (lf 3244301) (lf 1103475376321282056)) (node (node (lf 8707709976289488437388) (lf 828759098391920660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 761941) (lf 3359067) (lf 1130534358286712852)))) (node (node (node (node (lf 106663500726404) (lf 1103509462121775126) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040452263) (lf 999900282413105174) (lf 16040452263) (lf 16040452263)) (lf 53332690018385) (lf 3391851)) (node (node (lf 1712273) (lf 138001058758704) (lf 1712273) (lf 1712273)) (node (lf 12819325087) (lf 972878686393663536) (lf 12819325087) (lf 12819325087)) (lf 136355080093924) (lf 105564659515436)) (node (node (lf 4228112411) (lf 1130534363923857512) (lf 4228112411) (lf 4228112411)) (lf 128107132035209) (lf 206716307161192) (lf 123158993305676)) (node (node (lf 7046832167) (lf 1071931485487415304) (lf 7046832167) (lf 7046832167)) (lf 1728595) (lf 3309863) (lf 1130531058946473992))) (node (node (node (lf 738671712145571973) (lf 1130496975964553252) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1532083) (lf 8191147092427720228900) (lf 1532083) (lf 1532083)) (lf 15504023779) (lf 3219847)) (node (node (lf 1220629) (lf 16443179076) (lf 1220629) (lf 1220629)) (node (lf 12953559217) (lf 114361557975110) (lf 12953559217) (lf 12953559217)) (lf 7315693613) (lf 126455380754476)) (node (node (lf 15100797085) (lf 6125057697579801018376) (lf 15100797085) (lf 15100797085)) (lf 1679437) (lf 2105595) (lf 9150611997831264501844)) (node (node (lf 102266259734699) (lf 828743704692031500) (lf 102266259734699) (lf 102266259734699)) (lf 1098997070630109332) (lf 3211583) (lf 138001058463756))) (node (node (node (lf 112710479093893) (lf 1103512761596231716) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577257623) (lf 1044925280483328036) (lf 16577257623) (lf 16577257623)) (lf 1892455) (lf 7527046286976412385308)) (node (node (lf 10604437650) (lf 1103496270666399806) (lf 10604437650) (lf 10604437650)) (node (lf 55531042086981) (lf 127550328717380) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 116560715481146)) (node (node (lf 11476967587) (lf 8781397851398063046664) (lf 11476967587) (lf 11476967587)) (lf 6376005711) (lf 17248821441) (lf 136354877866086)) (node (node (lf 130303739125901) (lf 8191147079233580695564) (lf 130303739125901) (lf 130303739125901)) (lf 1117015867454554312) (lf 3293511) (lf 1103478675661520916))) (node (node (node (lf 113261375897744) (lf 1130517866820010022) (lf 113261375897744) (lf 113261375897744)) (node (lf 9224227824150619963546) (lf 972878685722574886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1071984270166999206) (lf 116558702215196)) (node (node (lf 86871888846994) (lf 138002668585030) (lf 86871888846994) (lf 86871888846994)) (node (lf 44535120453641) (lf 8560289163674697580624) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 112163608428616)) (node (node (lf 94569074278532) (lf 1044936277747367944) (lf 94569074278532) (lf 94569074278532)) (lf 53331750395977) (lf 3211535) (lf 134702523547656)) (node (node (lf 4228259887) (lf 101165002440724) (lf 4228259887) (lf 4228259887)) (lf 6510321741) (lf 3490139) (lf 1103473178237517846)))) (node (node (node (node (lf 2483101701) (lf 1130496975293464602) (lf 2483101701) (lf 2483101701)) (node (lf 11215908654132681342992) (lf 828753601907441700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1585320401323098192) (lf 3482023)) (node (node (lf 1812111379) (lf 138000521003056) (lf 1812111379) (lf 1812111379)) (node (lf 21475369022) (lf 8560145030894435418160) (lf 21475369022) (lf 21475369022)) (lf 7449976875) (lf 112161729380396)) (node (node (lf 6375858207) (lf 6493920521460625080328) (lf 6375858207) (lf 6375858207)) (lf 127557309112456) (lf 141303956185305) (lf 123158993305676)) (node (node (lf 7046733833) (lf 8560226073697495678984) (lf 7046733833) (lf 7046733833)) (lf 14295916691) (lf 3440941) (lf 1130484879725854732))) (node (node (node (lf 109960827576452) (lf 1103486373316771876) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550824083) (lf 101166076182564) (lf 12550824083) (lf 12550824083)) (lf 15504007331) (lf 3441021)) (node (node (lf 5704491029) (lf 134704134553680) (lf 5704491029) (lf 5704491029)) (node (lf 17248559281) (lf 972888582535184458) (lf 17248559281) (lf 17248559281)) (lf 15906480301) (lf 123156845821996)) (node (node (lf 15101075613) (lf 738665110243147784) (lf 15101075613) (lf 15101075613)) (lf 51132727140421) (lf 2105581) (lf 126458870415456)) (node (node (lf 26941055131685) (lf 7453151215494289850380) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769429) (lf 3440961) (lf 137998105100300))) (node (node (node (lf 918820095555379332) (lf 1103478676869480486) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107986675349635222) (lf 8781650068370359042084) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 61029808136231) (lf 8486276978811053899804)) (node (node (lf 5972860937) (lf 16442245188) (lf 5972860937) (lf 5972860937)) (node (lf 97926681115941660810297348) (lf 1044953867785797700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023669) (lf 1523770)) (node (node (lf 12013854883) (lf 828759097586614280) (lf 12013854883) (lf 12013854883)) (lf 7449731147) (lf 3252619) (lf 1130484879457419272)) (node (node (lf 130304007577741) (lf 6125057704176870785044) (lf 130304007577741) (lf 130304007577741)) (lf 136354476007624) (lf 3244369) (lf 1130507970007253012))) (node (node (node (lf 5435957261) (lf 1130534359494672422) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 91264163282982) (lf 12685107373) (lf 12685107373)) (lf 1908841) (lf 1277980)) (node (node (lf 1286173) (lf 138004682096710) (lf 1286173) (lf 1286173)) (lf 48933703852101) (lf 2040053) (lf 8265096218100487585864)) (node (node (lf 125355869642884) (lf 8560145008904202862600) (lf 125355869642884) (lf 125355869642884)) (lf 12396644407632502259728) (lf 3211543) (lf 134699301765128)) (node (node (lf 7449468971) (lf 7969849205141493235732) (lf 7449468971) (lf 7449468971)) (lf 6241755165) (lf 3440993) (lf 134702523662358))))) (node (node (node (node (node (lf 1161964990027153412) (lf 134700241305622) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879702695) (lf 8191093041535610290198) (lf 11879702695) (lf 11879702695)) (lf 15034212558) (lf 3424613)) (node (node (lf 1187981) (lf 138000118349866) (lf 1187981) (lf 1187981)) (node (lf 1564735) (lf 8781650069469870669862) (lf 1564735) (lf 1564735)) (lf 7047258185) (lf 126454307012636)) (node (node (lf 86322065875085) (lf 1103509466014089296) (lf 86322065875085) (lf 86322065875085)) (lf 57729259970569) (lf 8121147495) (lf 136352864600136)) (node (node (lf 15503515811) (lf 999873890375729160) (lf 15503515811) (lf 15503515811)) (lf 114912724066449) (lf 3408153) (lf 1103496267042521096))) (node (node (node (lf 2483200005) (lf 137999044624410) (lf 2483200005) (lf 2483200005)) (node (lf 97318457409680) (lf 828755800930730020) (lf 97318457409680) (lf 97318457409680)) (lf 17248821465) (lf 3408249)) (node (node (lf 14161191059) (lf 1130517867491098672) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 8781623053369664536624) (lf 106115691389105) (lf 106115691389105)) (lf 1630363545496010794) (lf 116559775957036)) (node (node (lf 10671579287) (lf 8559955857719852957704) (lf 10671579287) (lf 10671579287)) (lf 630859) (lf 9445854497302812360888) (lf 123159530176596)) (node (node (lf 3959791659) (lf 8781695088973470040072) (lf 3959791659) (lf 3959791659)) (lf 51133264076869) (lf 3391797) (lf 1130493675819008012))) (node (node (node (lf 9887652997286160605188) (lf 1130514568150859812) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12416606375) (lf 1044936279626416164) (lf 12416606375) (lf 12416606375)) (lf 13134550210374361710628) (lf 3383707)) (node (node (lf 116558702747794) (lf 134706147819630) (lf 116558702747794) (lf 116558702747794)) (node (lf 5570617411) (lf 1044953873154637912) (lf 5570617411) (lf 5570617411)) (lf 16040902830) (lf 105565599039546)) (node (node (lf 123158188507280) (lf 8781388844198808289288) (lf 123158188507280) (lf 123158188507280)) (lf 114362968260748) (lf 1153058959936815292) (lf 1884262)) (node (node (lf 11068532857727317475340) (lf 8781316788803793485836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6510288969) (lf 3195205) (lf 1130534357749841932))) (node (node (node (lf 1216014783430770704) (lf 1130507971215212582) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 34638576050203) (lf 7969786164642314584102) (lf 34638576050203) (lf 34638576050203)) (lf 135805726957799) (lf 8486340029205837201436)) (node (node (lf 3959660571) (lf 134705073340484) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 999913472794427462) (lf 1646665) (lf 1646665)) (lf 2056439) (lf 112163071557696)) (node (node (lf 1351717) (lf 8560081958509419560968) (lf 1351717) (lf 1351717)) (lf 14966989007) (lf 3383707) (lf 1130493675550572552)) (node (node (lf 8707655931444491223180) (lf 6494001592850987663380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1558297154291318810) (lf 3473749) (lf 1130525562193559572)))) (node (node (node (node (lf 1335443) (lf 1130517865746268182) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 8191147084731138834454) (lf 12819226795) (lf 12819226795)) (lf 123160269275294) (lf 3408231)) (node (node (lf 11879456905) (lf 1130525563669954602) (lf 11879456905) (lf 11879456905)) (node (lf 12953575599) (lf 101166881472560) (lf 12953575599) (lf 12953575599)) (lf 128108608659657) (lf 102266124582956)) (node (node (lf 846763051944411276) (lf 1103509466550960216) (lf 846763051944411276) (lf 846763051944411276)) (lf 57730333745161) (lf 2023655) (lf 8265096220299510841420)) (node (node (lf 2617548809) (lf 972852292208869384) (lf 2617548809) (lf 2617548809)) (lf 1008921229322190992) (lf 3490077) (lf 1103503963624030216))) (node (node (node (lf 10000375941) (lf 1130534358689366042) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 792723699068698660) (lf 1466419) (lf 1466419)) (lf 6913040483) (lf 3506553)) (node (node (lf 12013756563) (lf 1130531061630828592) (lf 12013756563) (lf 12013756563)) (node (lf 17248559295) (lf 118759604551748) (lf 17248559295) (lf 17248559295)) (lf 893005) (lf 116559775957036)) (node (node (lf 14966579351) (lf 6493929528659879837704) (lf 14966579351) (lf 14966579351)) (lf 13826097355) (lf 2056379) (lf 123159530176596)) (node (node (lf 102816082649251) (lf 6124985642184786214924) (lf 102816082649251) (lf 102816082649251)) (lf 12544200349672429731860) (lf 3522869) (lf 1103478675124649996))) (node (node (node (lf 112710479126669) (lf 1103503965503078436) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577405095) (lf 972867685371641892) (lf 16577405095) (lf 16577405095)) (lf 1099005867797004452) (lf 3506559)) (node (node (lf 1237015) (lf 134702925660222) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 114354578571332) (lf 46734412161093) (lf 46734412161093)) (lf 974947) (lf 8412634134196832010298)) (node (node (lf 2885984291) (lf 747672309632122888) (lf 2885984291) (lf 2885984291)) (lf 1695823) (lf 210014640521278) (lf 136354475212896)) (node (node (lf 130304007577771) (lf 828753600296828940) (lf 130304007577771) (lf 130304007577771)) (lf 136904298930389) (lf 3211591) (lf 1103473178103300116))) (node (node (node (lf 1433759) (lf 137999849930790) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 101166210400294) (lf 105015911211163) (lf 105015911211163)) (lf 135805726941351) (lf 109961632350236)) (node (node (lf 102815008792731) (lf 138004682096708) (lf 102815008792731) (lf 102815008792731)) (node (lf 40136939708425) (lf 1071978764487606342) (lf 40136939708425) (lf 40136939708425)) (lf 2056419) (lf 126456722931776)) (node (node (lf 6778363941) (lf 936849886690279432) (lf 6778363941) (lf 6778363941)) (lf 16040845519) (lf 3293453) (lf 1130496974085505032)) (node (node (lf 1433647) (lf 7010555462912068419604) (lf 1433647) (lf 1433647)) (lf 761933) (lf 3391835) (lf 1130488178931875862)))) (node (node (node (node (lf 1089541) (lf 1130534358420930582) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 7969849206241004863510) (lf 16040583343) (lf 16040583343)) (lf 12986944728738600517712) (lf 3441003)) (node (node (lf 14027202705) (lf 1103486374122078256) (lf 14027202705) (lf 14027202705)) (node (lf 864796144299262110) (lf 1044936280431722544) (lf 864796144299262110) (lf 864796144299262110)) (lf 128108541542600) (lf 109962706092076)) (node (node (lf 6375596059) (lf 5460866824533992112136) (lf 6375596059) (lf 6375596059)) (lf 128107668906121) (lf 206716307161176) (lf 1671244)) (node (node (lf 7046750217) (lf 7969903241739952013320) (lf 7046750217) (lf 7046750217)) (lf 696403) (lf 3457321) (lf 1103512759717183496))) (node (node (node (lf 1122313) (lf 1103478676735262756) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 8560081973902582349860) (lf 1466531) (lf 1466531)) (lf 15369789635) (lf 3375485)) (node (node (lf 237589) (lf 16443179078) (lf 237589) (lf 237589)) (node (lf 12953526449) (lf 118759604551750) (lf 12953526449) (lf 12953526449)) (lf 7315497005) (lf 1409068)) (node (node (lf 15101075615) (lf 6493992579054663139336) (lf 15101075615) (lf 15101075615)) (lf 44535388921925) (lf 2056429) (lf 126458065109076)) (node (node (lf 102266125508770) (lf 7010429357724455305228) (lf 102266125508770) (lf 102266125508770)) (lf 134154714497172) (lf 3309887) (lf 1103486371706159116))) (node (node (node (lf 112711552835717) (lf 1130534359360454692) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096216887446) (lf 8560199067492894195748) (lf 855785096216887446) (lf 855785096216887446)) (lf 61029942616135) (lf 7822194192156302082076)) (node (node (lf 1543675913) (lf 1130517868430622782) (lf 1543675913) (lf 1543675913)) (node (lf 55531042021381) (lf 972891874627551300) (lf 55531042021381) (lf 55531042021381)) (lf 811059) (lf 116560715481146)) (node (node (lf 12013838499) (lf 6494019600652427411464) (lf 12013838499) (lf 12013838499)) (lf 7449747535) (lf 141303889002688) (lf 1103458883646619656)) (node (node (lf 103915728511141) (lf 1044936278015803404) (lf 103915728511141) (lf 103915728511141)) (lf 123159866671304) (lf 3342663) (lf 1130500273425743892))) (node (node (node (lf 1187857) (lf 1103503965637296166) (lf 1187857) (lf 1187857)) (node (lf 9224218816401005428890) (lf 999900283486847014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1108013067185963174) (lf 116558702215196)) (node (node (lf 102265185861787) (lf 138003608223814) (lf 102265185861787) (lf 102265185861787)) (node (lf 57730333745223) (lf 8781695136252470034526) (lf 57730333745223) (lf 57730333745223)) (lf 1859763) (lf 8265060189303468556360)) (node (node (lf 125355869642914) (lf 1071957875511640072) (lf 125355869642914) (lf 125355869642914)) (lf 101553310987325458780586000) (lf 3244303) (lf 138001058430984)) (node (node (lf 7449485359) (lf 936849887495585812) (lf 7449485359) (lf 7449485359)) (lf 6510321693) (lf 3318163) (lf 1130494776001740822)))) (node (node (node (node (lf 4630585349) (lf 1130500273828397082) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783085) (lf 747687702794911780) (lf 106114751783085) (lf 106114751783085)) (lf 15101321433) (lf 3359091)) (node (node (lf 1812127763) (lf 134701986136112) (lf 1812127763) (lf 1812127763)) (node (lf 21475369008) (lf 96761721421872) (lf 21475369008) (lf 21475369008)) (lf 7449894955) (lf 8265060173910305767468)) (node (node (lf 1302683) (lf 828743704423596040) (lf 1302683) (lf 1302683)) (lf 127557845983368) (lf 141303956185273) (lf 9150593979034708475980)) (node (node (lf 7046832137) (lf 8191327221019652587528) (lf 7046832137) (lf 7046832137)) (lf 116562394103954) (lf 3457325) (lf 1103464381473275916))) (node (node (node (lf 109960827576452) (lf 1130507971080994852) (lf 109960827576452) (lf 109960827576452)) (node (lf 20669939748) (lf 909828290805055524) (lf 20669939748) (lf 20669939748)) (lf 1035953273856082082) (lf 3473789)) (node (node (lf 117108525670547) (lf 138002669437008) (lf 117108525670547) (lf 117108525670547)) (node (lf 9445602264933595545776) (lf 972891881070067792) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307430383788) (lf 125355869110316)) (node (node (lf 15101075601) (lf 738665110377365512) (lf 15101075601) (lf 15101075601)) (lf 44535388872717) (lf 2105533) (lf 1835104)) (node (node (lf 26941055131661) (lf 7674512144379207122956) (lf 26941055131661) (lf 26941055131661)) (lf 6510288981) (lf 3506497) (lf 1130514566540247052))) (node (node (node (lf 918828891648401540) (lf 1130500274633703462) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974287171734) (lf 8781695104366632828964) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 108203214782563847118798918) (lf 94568469331996)) (node (node (lf 1261056275651919880) (lf 134703730999364) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1468216364308684866) (lf 936859778536783942) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2056437) (lf 123157785346106)) (node (node (lf 15235080355) (lf 7010555456314998652936) (lf 15235080355) (lf 15235080355)) (lf 6375989319) (lf 3318163) (lf 1130485978969063432)) (node (node (lf 103915460010125) (lf 6272631656766815633428) (lf 103915460010125) (lf 103915460010125)) (lf 1117015867454554312) (lf 3342673) (lf 137998641971220))) (node (node (node (lf 3288473609) (lf 1103478677137915946) (lf 3288473609) (lf 3288473609)) (node (lf 12685107357) (lf 972868784883269670) (lf 12685107357) (lf 12685107357)) (lf 7047274597) (lf 8412724189696705167388)) (node (node (lf 15944730714125) (lf 1130517869235929162) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874309) (lf 2007269) (lf 116561655005256)) (node (node (lf 1368103) (lf 74771488866312) (lf 1368103) (lf 1368103)) (lf 114912858317001) (lf 3227927) (lf 137997836648456)) (node (node (lf 4228243495) (lf 7674755343157132083220) (lf 4228243495) (lf 4228243495)) (lf 1826911) (lf 3490145) (lf 138001058545686))))) (node (node (node (node (node (lf 1204357) (lf 137998776188950) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 8560027923010472411158) (lf 12819243183) (lf 12819243183)) (lf 123160269275294) (lf 3457381)) (node (node (lf 11879456909) (lf 138000118366250) (lf 11879456909) (lf 11879456909)) (node (lf 4362592315) (lf 8781695105466144456742) (lf 4362592315) (lf 4362592315)) (lf 8121032777) (lf 136349911810076)) (node (node (lf 10537312397) (lf 1130531063778312272) (lf 10537312397) (lf 10537312397)) (lf 57730333810761) (lf 974951) (lf 9150593976835685220424)) (node (node (lf 15503581351) (lf 1044909887320522760) (lf 15503581351) (lf 15503581351)) (lf 123709085556881) (lf 3490073) (lf 1130517864806744072))) (node (node (node (lf 9463472261) (lf 1130514567479771162) (lf 9463472261) (lf 9463472261)) (node (lf 864788446912544912) (lf 7969759141945038684196) (lf 864788446912544912) (lf 864788446912544912)) (lf 17248821457) (lf 3424633)) (node (node (lf 10403111059) (lf 1103500667773452336) (lf 10403111059) (lf 10403111059)) (node (lf 12953575609) (lf 8781695110963702595632) (lf 12953575609) (lf 12953575609)) (lf 1630362445313294378) (lf 8265096202707324796972)) (node (node (lf 12819095707) (lf 8781316786604770230280) (lf 12819095707) (lf 12819095707)) (lf 647243) (lf 9445854497302812229816) (lf 1736788)) (node (node (lf 10994520702001000833058) (lf 5534689831825006821388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 51133264076821) (lf 3424565) (lf 1103473177566429196))) (node (node (node (lf 9887797112474236461060) (lf 1103496268921569316) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819308711) (lf 1071957877390688292) (lf 12819308711) (lf 12819308711)) (lf 13134568224772871192612) (lf 3408255)) (node (node (lf 116558232961156) (lf 138004682702958) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 1071975470918910040) (lf 14161633475) (lf 14161633475)) (lf 16040706222) (lf 8486403096093294919738)) (node (node (lf 123158188490896) (lf 6494001586253917896712) (lf 123158188490896) (lf 123158188490896)) (lf 1062963875027697804) (lf 7449862207) (lf 2031736)) (node (node (lf 11068532859376786243596) (lf 828752500785184780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 8120967257) (lf 3227973) (lf 1103464382010146836))) (node (node (node (lf 1302673) (lf 134701315031078) (lf 1302673) (lf 1302673)) (node (lf 32439015923739) (lf 8560081975002093977638) (lf 32439015923739) (lf 32439015923739)) (lf 131407277777063) (lf 102265050841116)) (node (node (lf 3959676955) (lf 138003608223812) (lf 3959676955) (lf 3959676955)) (node (lf 44535120453701) (lf 1044949469739221062) (lf 44535120453701) (lf 44535120453701)) (lf 2023651) (lf 116561118134336)) (node (node (lf 368677) (lf 8781442887394336833544) (lf 368677) (lf 368677)) (lf 16040730831) (lf 3178765) (lf 1103473177297993736)) (node (node (lf 8707709976289488486540) (lf 828753600833699860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1558296054108602394) (lf 3490133) (lf 1103509461987557396)))) (node (node (node (node (lf 1597587) (lf 1103500666028621846) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 8560081966206000955414) (lf 16040452267) (lf 16040452267)) (lf 14966964382) (lf 3309929)) (node (node (lf 14026940553) (lf 1130534359763107882) (lf 14026940553) (lf 14026940553)) (node (lf 12953575583) (lf 101166881488944) (lf 12953575583) (lf 12953575583)) (lf 136904835915977) (lf 9150422824656682041388)) (node (node (lf 1302559) (lf 1130534362850115672) (lf 1302559) (lf 1302559)) (lf 128107668971721) (lf 2039929) (lf 8486457149184428113996)) (node (node (lf 7046750245) (lf 999873890375745544) (lf 7046750245) (lf 7046750245)) (lf 1008921229322158224) (lf 3227943) (lf 1130525561388253192))) (node (node (node (lf 11074117765) (lf 1103473179177041956) (lf 11074117765) (lf 11074117765)) (node (lf 483379) (lf 7674638258362913259556) (lf 483379) (lf 483379)) (lf 827491) (lf 3539321)) (node (node (lf 14161240211) (lf 1103512762401538096) (lf 14161240211) (lf 14161240211)) (node (lf 106115557171377) (lf 127555697705028) (lf 106115557171377) (lf 106115557171377)) (lf 892973) (lf 123156845821996)) (node (node (lf 14966841503) (lf 7010438362724686807048) (lf 14966841503) (lf 14966841503)) (lf 13691871426) (lf 893021) (lf 9150593983432754987092)) (node (node (lf 837765199746654370) (lf 6272559594774731063308) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311307530389) (lf 3359035) (lf 1130500272888872972))) (node (node (node (lf 112711552868493) (lf 1130525563267301412) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819259559) (lf 999889283538518052) (lf 12819259559) (lf 12819259559)) (lf 1099008066820260004) (lf 3539327)) (node (node (lf 152834129715218) (lf 138001460543550) (lf 152834129715218) (lf 152834129715218)) (node (lf 55530505183301) (lf 118753161953348) (lf 55530505183301) (lf 55530505183301)) (lf 974931) (lf 8486421110491804434490)) (node (node (lf 2886000675) (lf 7969741112153366380552) (lf 2886000675) (lf 2886000675)) (lf 5436465227) (lf 17249018081) (lf 126459138850916)) (node (node (lf 95119232770189) (lf 7969759128750899150860) (lf 95119232770189) (lf 95119232770189)) (lf 136903762026697) (lf 3227975) (lf 1130494775867523092))) (node (node (node (lf 1695903) (lf 1130514568285077542) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029098) (lf 909828290939273254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1108016365787996386) (lf 112160655638556)) (node (node (lf 102814874558611) (lf 138002265882694) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933703852103) (lf 8191291228506517274698) (lf 48933703852103) (lf 48933703852103)) (lf 2056403) (lf 136352327729216)) (node (node (lf 125905692565667) (lf 972878683709308936) (lf 125905692565667) (lf 125905692565667)) (lf 1071978771065200842) (lf 3326221) (lf 1103478674856214536)) (node (node (lf 3288719403) (lf 8560081965106489327636) (lf 3288719403) (lf 3288719403)) (lf 761885) (lf 3440987) (lf 1103472078725873686)))) (node (node (node (node (lf 872488965) (lf 1130493676758532122) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 828753601236353050) (lf 1450033) (lf 1450033)) (lf 1585320401457348696) (lf 3457387)) (node (node (lf 1204243) (lf 1130507971886301232) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1071957878195994672) (lf 1581121) (lf 1581121)) (lf 136355080093896) (lf 109962706092076)) (node (node (lf 4228112407) (lf 6051198663690790535176) (lf 4228112407) (lf 4228112407)) (lf 127557846040777) (lf 206716307046488) (lf 136353133035596)) (node (node (lf 3288637449) (lf 7969930263337716285448) (lf 3288637449) (lf 3288637449)) (lf 5704933395) (lf 3195179) (lf 1130534357481406472))) (node (node (node (lf 598025) (lf 134702523777060) (lf 598025) (lf 598025)) (node (lf 1466515) (lf 8781442902787499622436) (lf 1466515) (lf 1466515)) (lf 15369789603) (lf 3391869)) (node (node (lf 172037) (lf 16845832262) (lf 172037) (lf 172037)) (node (lf 141300197695665) (lf 122058139484230) (lf 141300197695665) (lf 141300197695665)) (lf 15906676941) (lf 136350985551916)) (node (node (lf 12953297041) (lf 828752500516749320) (lf 12953297041) (lf 12953297041)) (lf 44535388921869) (lf 2056381) (lf 136353669906516)) (node (node (lf 102266259726498) (lf 666609715228344332) (lf 102266259726498) (lf 102266259726498)) (lf 134154915848340) (lf 3350935) (lf 1130507969470382092))) (node (node (node (lf 112711552966797) (lf 1103475378334548006) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287270054) (lf 8191327236412815376420) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 61029942616103) (lf 8264916049926136627228)) (node (node (lf 5972877333) (lf 1130525565012131902) (lf 5972877333) (lf 5972877333)) (node (lf 97926090784102505085681668) (lf 999913472794427460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 679987) (lf 9150539925943575281722)) (node (node (lf 15235063971) (lf 765686708007419912) (lf 15235063971) (lf 15235063971)) (lf 5302214727) (lf 3187075) (lf 1130480481410842632)) (node (node (lf 97318390243469) (lf 6124994653782087483412) (lf 97318390243469) (lf 97318390243469)) (lf 136354476007636) (lf 3178833) (lf 134702523645972))) (node (node (node (lf 1140957193) (lf 1130525563401519142) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 1044936279760633894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1108016365787996326) (lf 123155772080156)) (node (node (lf 102265051635858) (lf 134705744511046) (lf 102265051635858) (lf 102265051635858)) (lf 48933166964745) (lf 1728691) (lf 112163608428616)) (node (node (lf 1026915284114751620) (lf 855758700689211400) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12396576851988690042896) (lf 3293455) (lf 1103486371437723656)) (node (node (lf 3154468903) (lf 999900282278887444) (lf 3154468903) (lf 3154468903)) (lf 6241820749) (lf 3375457) (lf 1130496975025029142)))) (node (node (node (node (lf 1409392645) (lf 138001058578458) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 7969741127546529169444) (lf 106114751766673) (lf 106114751766673)) (lf 15101321425) (lf 3391859)) (node (node (lf 10134659219) (lf 138000521019440) (lf 10134659219) (lf 10134659219)) (node (lf 106115691421881) (lf 972874282441408560) (lf 106115691421881) (lf 106115691421881)) (lf 7449698347) (lf 8412634126500250615852)) (node (node (lf 1302679) (lf 7010429355525432049672) (lf 1302679) (lf 1302679)) (lf 1044953874766045320) (lf 141303956054201) (lf 125358016593996)) (node (node (lf 1333091880531165192) (lf 8560262102494514708488) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 1744981) (lf 3244337) (lf 1130485979237498892))) (node (node (node (lf 13422952585) (lf 134701180813348) (lf 13422952585) (lf 13422952585)) (node (lf 20669939732) (lf 936849888569327652) (lf 20669939732) (lf 20669939732)) (lf 1876069) (lf 3506557)) (node (node (lf 117108525670533) (lf 134704671424600) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 999913478834339920) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 9150611975841031946284)) (node (node (lf 105563720745104) (lf 7969732104954111623176) (lf 105563720745104) (lf 105563720745104)) (lf 114912724082829) (lf 2007277) (lf 136354475212896)) (node (node (lf 24741897609229) (lf 7969660049559096819724) (lf 24741897609229) (lf 24741897609229)) (lf 66526426865737) (lf 3522881) (lf 1130517865075179532))) (node (node (node (lf 918828892453732493) (lf 134702523793446) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989973884518550) (lf 828755801064947750) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 108203214782563847118798886) (lf 7527109337371195686940)) (node (node (lf 153937533632520) (lf 138002265882692) (lf 153937533632520) (lf 153937533632520)) (node (lf 12027736546106405347394) (lf 999910174259494982) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2007267) (lf 125356808634426)) (node (node (lf 12013887651) (lf 792708305771692040) (lf 12013887651) (lf 12013887651)) (lf 7449731143) (lf 3350935) (lf 1103466580228128776)) (node (node (lf 130303739076749) (lf 6493992585651732906004) (lf 130303739076749) (lf 130303739076749)) (lf 6375956507) (lf 3375445) (lf 1130514567077117972))) (node (node (node (lf 5435957257) (lf 1130500274902138922) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 972868784883286054) (lf 12953559213) (lf 12953559213)) (lf 8121032807) (lf 123155772080156)) (node (node (lf 1279072873654468628) (lf 1130525565817438282) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 44535120437257) (lf 2007253) (lf 9150539933640156676168)) (node (node (lf 6912532515) (lf 909801896486141960) (lf 6912532515) (lf 6912532515)) (lf 123709085573325) (lf 3277079) (lf 134699301781512)) (node (node (lf 7449468967) (lf 8560262109091584475156) (lf 7449468967) (lf 7449468967)) (lf 794719) (lf 3514795) (lf 1130507970141470742))))))
set_option maxRecDepth 524288 in
private def p21845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fe627884e504bd2fde117823c922714b40da81b3001a01b44894bf5823a2e7a5b7c12516dd2db60428b6c97e70d9c2634bf19036127c413440988121d825f7c36d098d2fb604e88c697d70d9c0394839911a20e45f4c119019d2f9e161800497cb020c5dd4619814218625f1c15102e52f3e0038b28906720cc5e787aa97c3053c22d818097bf18842c74bdd8fee1f4406a876c97b701f403c875697b3062c0c88764906707040de883297a309240a38bd90b221fd45e8810f022220645bf891300e2083400788590662127c4374bd980ea2f625e8c1470fea2f442c88bdb03ea231a5edc35506c221cc58d8876918f019446380ce97b301f403c876916ee1ea25e8c097013a2f425ebc08100c92f56049842302892f4e03e8079173a2dec3ab4bd18c3220625e7c1bb0f492f3627884e516fe096a5e5c86f08b623ba5e4c6330ad12f1e0408b1b10e515962b2854c978b15945ab4bc3805e01625e0c6330b2d2efe07386e0977b15c431885669777009c02c4bb98a5a1b840728684976f14dc013802902192dee1b18b7a976b0d6c1af88ee8abf1754032855f0af1156e2ad8bb38aea01925d8c2c1175f019416f8575175b18842e745938b2617d42e94bab84922302171c2c305c52ea600681b6974f08340db47b386be227a0a3c147172a2df412387b31101224e1aa836111162c6c4464839812e027430c881a8f67224c2c88147048e2e54108852d02420a5412888390f652c9e0158b26973702041aa8ba490731ff441c811117352e8e5d383550f0d2e6e03c81bd052e07ec5cd8073069a2e925cdc06b027a102c46083ff0d7520e640f89131702001c0068137007205cc41c4893848e224a5ccc36300e5051e1238121028d231e2be86210ae9051e1088085118e054401785910a5a0a54039829704a22e7c5cc81b903122e8c40f889309da139423781f5069a05445cd814700fa2e920a3c34d174e0d8c0a34ba783ea2e745d2c0650aee168610d855d8aba16825d1c7fd0222207a5d0c111022a20425cdcb9b00792e76040807d0f0d2e660a8802f02e52db60838b6c918f091c463802710712dc61238880918f091c0428039107320e444981970ee91ce60b587388b2316445c188b08b232dc42c885370a6a085c0f1820d16fe231a5b8c121173216440eb88b1173a1e5c2968b71052a08440c8887a973f040c5c04b9d973200bc5944b9b891a05e25ccc591172f2e0c5cac5370a6a14b40f381eb041a2e425c9c1eb1723054c0db4b8f867e23ec476890b05820b9c5c48911171b0da42074b8b8c62172a5c4c351022a01942ba8b878ab6173c16e4b858b1218cc2b94b83824214b410382ab052916462c888c6970314b407a45918b222dfe2968121054e0a5234bc0830071186609389128b2301a45be888f0d2e081c45881bb10aa06f43e2802f00b2092440a802f020e2dfa2bfc57f0c3216425bfc7eb165203543cb469796fe231c15288b10d2e05d442a818b048e21ea5bfc1210a5a0a5434b8211040e21ec458818b02ea21525bec52d02f52dee19f832c96f315742c94b77804e00e25bac6470c2718e43094b71854e231a5b7c52d16dd05ee10681b282eb05d4004817a96df029c07c4b6d805a0162359c35d11f51a5e29a84ed09ba112435986970a42231a57fc211121f05440c446b396da1b0c1428697077211ec281854b15fe144234bc6b316de1a5c4878b7111f52dce005801102e52dc617488ec96df2db424886c28c87141c2a585658c86159431ac6350a612db629a84ed09ba11221d8c4ef09ba0ec2489c52d01f11ace5b684ed09ca0a145b7891308e211fc3594b6f88f62c0e2818b0296db091c4634b6b80de0a520aec4ff0761056e0ad815d09f12da627d83cf091e148a2b1c3ad0bce14542b1862c96cf13fc2a24b6587ea105a5b1c04d06952d5e281854c8b5f2d5c2d74b618c4a169631c85a48aaf155c2eb83768b4f01c420644198a6210642d3863696bf142c27d855104c2149a5aec5e10b4f18e42fc45618b4e0a6c2b085ba96b7190c32285a296b308fc59ac531166a169a2f1c6290bc5161e2b185868bbf177c2f5c6450bd52d5e322862296ab18a42d3443d801a003c21e4b53841606c25a8c4b7068517ee20a83918c4e18a42fd4389871201ac1c84b4f89fa0ec20aac15502a62d0a5a6c2711686054c5a5c20d03612d260468038968f027c060452b8a9e14aa5a2c0c1001a05e213ac52d04f609d25a1c52d04e92d0613f8544967f01ac0378140967b022c01d4b3b8ba22ce630c857e966f14c43028b358c5218ea0abc15502ae13e2599c36906612cc6045811f027d101e0918406965f15442954b2d8a1214a2595c08b023e0502594c08b0071051e58d84088287051c0338142964f0c4c01e4b25883e0d941c74b23811a00f2590c091163f0ad41144b1d84121322213c4270a8910263c183df0f1d1016204806f08092c6e0918b19883e0d942054b178a620a6431b86390b712c56141854496270a042a24b1187da0c942568b0f87c214c42f586450c692c3610781b2835f05640d744a5895a0c942524b0b8a26110c31286038c72180a0e1c1c3161314c42ce861b0c79138627784e109761512583c3ed064a0f9a582c3e907c52c0e2898b018a962bfe3118afd8c8a190a57dc0af01e52be639e83bb0e4d2bde1cc839b0025) (ReplayFast.packedGroup 6 0x1dc3d748698b9e0b7c17688690322226a63cc87f03222162603c2130412172a5bfc003042608240f6807107be172c19882bf16fe21cc5f3c19111492dfe63986b390da064444f45cb914203a60c8886e80072fcc26380030d660f7c08a834d06d6234463f88fd0b9601fc04e88c703de03a2359c3df098e14b41b58889183e1aca074cb831141000e5f98c8316fe07e460383df022a03a42e588fd013a01fc1a980650ae215cc2ba86310c6618842eb85890b2e173c07584c711fa0d4c03f806b11de0bcc0018be7034d301e5f980e916fe07e46418c07098d30a61a982f305c1301e1ef88fd00fe04541a980650aea18842e785730c66165c2c485710c62175c061806b11de0bcc00181a717ce03ac04b80d280070524001814f05be31644374be781f614d40dc8be70686017a5f3c8fd06a61ef402183ff06e92dfe1ef8c7918fa30a444340e981ce03a46038b7f042a2f9c46b4b7f97ce235c5bf88c0980f03940738c7b190e0dc464481ed041208541078c5b1106301c44b8077002e06f45de8044990f31ec29a8c8706d60cb419882bf0696010464481ed042a316c63988ce9913320c643cc7b07be234410a8b7f117132165c188a897cf14b4132888d183e083c63e81b710ee23fc0a4815303fa213c00d8be717e6240a5f3c07f069e01942b986330ab22f9c47a4c8386d6131a640c08500e531fe4688249117131ee1ef826518f6221c4778c7d8a5a083c0db801106d60cc263dc26507be039407380c306ba30a41b8809306ce31dc4448c6b065a01dc00b80730666011c0f68bbc98530f7c061853518f20dac196833100220afc1a58c29010a31cc039820f111531e62968889183e083c3594c7786ce31d610784c698e701fc1798b88985314b40f681f300e606dc043887e8d6706dc4378153031a2112061c06d00de0474359807700fe030c3d0882916f6131c6144c6d88460e3a061cc6302460484359807f00ee316c63980c318d931ce637854718e31f045bd890298df1f145bd890a98db24042a388fe8187030c60f86b300ee01fc0918c6b18c60f7c24f891098b7235c46a87b707be316a635c88d0f56222c1ef8b7b11111ace35981210246233c6318c6a8b97172c4084c6b91f6224e2a388f48d671acc63180c3183e048444188d9112622b624f88d09127030c60f8893021e1acc63188d9110607ec032806f00da0cc445688ca8d6701b43598285023e13c42728c699642096262fc3330659315e0338c4580da08923f2c8110fca1f0404e80fd01d530a60618c1f023a23b65f8882c915b15d431085cf057e00441768c5905bd224e631835f06ba048c48847f1981a0dea3d9c24711811ace35987b30242225a3d9c6b300de01b43f887b318511fc6359889f0186307c359887f03f2043c03285750c42173c03787f1115a0be444982df057e0b0c622489380de01b4229845518bd1fc635980c318ae22c4091854711511ace037806d098e030c60f814718a20474087806f0fe220b409189110d6601942ba86210b9e0f7c480833111f60afc3ffc2dd05da23b23f8c11d0186051c60f8c510ffe043c449849f18d201942ba86210b9e31a42a384c1024601bc47f833111ea0afc3f84c6986c231a2449c10f1036224c08f80650fee15d404e86210afa033a634c35f024623d23ffc1231042235c08f87ff013a043c60388c6976b2ed447d8357120131962b8806498b72dec4684c5198ba07cc4414c0786ba233a401c80303fe0804432480390f607f446c47f198b6239a3e4c54711051e7e22d8c5a8187047c632806d0a5a1fd406187f7036e054c0c687f081873194037806d180e31943fa81f718d62044628811d0fda030c2e5c3df1011030e634811d0fda043c037832d0662201c199800f00160afc22d8803003a0bb416f85cb0b9a173c31886330c42170c2ac857505ae0014032839f013601dc3e4879f020e030a635c4f109ca04bc096825e98d301b42968149029e06dc3fb461f8c72187c26c4c67850a097a632c0cd00da13c42728bcd04bd0a26132828898c701bc03684c698c3223c619885498bf132c4584c5d83f207bc44b4c5b85da0b7a62cc4530311315e037806d08ce132a62ac3610d65314e036822898a30d744034c4f840e095a2bbc577034e16662fa8598989b034c095825698972e0c4414c47988e20b2619c1531865312609680d2988f09944474c45866222822e3c6210b8d310e0bc8c4182a6079a61fc09f187b047c06945d58b6e175261dc52d039606ca61cc209098d2d1e0838b46977b2ef40324c37805e073c0a98172970b09940328b8501d530d615a8262986714b40e481b497c700c45f14c3181aa1f62617c265034d30ae0488c2a985b081c14a4c2b96de13c42728b831826097a614c4c7116130760368c1c984f086414e4c25850e0a62611c5370a6a14b4610c1eb03d2080c0db4c1f8a5a303a2d8c6390b6130760338228983700a45944c19812208a260bc5dd0b6e15ba60ac091182708141144bc3810e075c5e14c1180562ca2607c159041606da606c4110809302e2898c098a62189431c86368b2b186c2ca4c07898e20522b1c39507860fac2b14c058a06144a5e8cbd110b917b631c85ec9807036406b875a8c4f18a43134c018aee01925ffc82116de1ffa3fec7fd17fb2dbc40f45e18c7217825fdc22f047d)) (q (ReplayFast.packedGroup 6 0xd9447e82f309820b7c1bb82c5162120e6035807104491eee5e586e08f4b000c3dd87a512020db43f8c213098d1eee3dd87a50b951eee00187a512021ece1b68c388f4b05dc0fc811300ca15c431885d700061e9419283228f4b030c20786b386ca0db4485432385e630341ba4177800605dc0618b8c82ef000c1918bb50f660804089800300ca15c431885d702ee307c4438c1f0d66030c20746b386ca222c17987f082ef1ecc1008113000620e400d86b30402044c071c5cb0186038c42e817700e2103a0bbc52d036e054c0cb883081c701942ba86210b9e030c22d8bab081e0d945f3401b80ca14b41018c330ffe06cc0db81b90292038c47785730c6615642b886310ace210c3dd801b02ed038e03285730c6615642b886310ace1e9400d818d10de1ea416180e28f4b15cc31985590ae218c42b388450f4a0b0c00b80e381c6011241cc201022601942ba86210b9e222442c88870186116c5d58b1911151ece0018323111e307c43d8c8d111e307c43d818d18c115f62be88ef110e0d3c63b88f28afb0d5c1a8888918ee23f21bcc1f303fa2172191c0c3003b0db4207400380060074191857d109e235c3d9883906f1213e4348113109d21a603b807f18e1213e48881fb109e23d41af84c100ca15d431085cf05be0b04473457d803a223460f88770afa0de2427c8f505da239a2bec20311350c8e001801d122223fc191807d00ee22a43e0857d0fff080c61d43238006007448888ff0646235c3ff857c8f671ecc43b4839818614b410388c105291ffe2968c1f041a213a191c003003a24441918c1f0af90c8e001801d12220c8c2bec49f11190c8e00e8877000624441ad8113040201941918379832222a2191c5730c6615642b886310ace00742968203187606cc0db87c10372052400b8177990e011419180e381c6001200ec003174200742be817706f201dc03f8c7f18b50de600e8003174215f40bb855b03f6315408a80650ae215d431886210ace175c2e78379028e225c467879f11aa1ffc62d43798006315408a801d174215f40bb855b03f601942ba86210b9e15c431885d7018608141bc88690f3e20e2434c8d5048e22f23cfc2f306ee0ccc16e82bf065d05de08a879f040a32543cf820502ed1e7e46c81f90f3e05de2a38c5503f201942ba86210b9e15c431885d70ace23ec458817718de242c3ffc1bd06c6317c643479f8a8e030c1bc8c5500ca15d431085cf0ae218c42eb88fb02ee242a2becba1000615f43ff879f00fa01dc03f8c5b040e324a3cfc003174215f43ff855b00e20cc415f81ed18aa045403285750c42173c3cf82070d6621a422d8bb88f3f000c2ad88cf10ca1e7c46547ff80e20cc415f81ed18aa04543ff806511b301dc03f854718dd1ffe2a385750c42173c62a87ff11f5163e17682dc8afb2e842be858f00fa01dc03f8c5b1706324a2c7c01d000615f42ad81fb1742315408a80c300ca15d4310858f171e1acc5e888d918530d8c63d4bd198aa04542ad81fb00ca15d431085cf17a2116c6144bd190ca2ee65e88860971f000c62a8115003a15f42ad81fb00ca15d4310858f0b9e15c431885d71742030c1bc8b8f018614b40bb88b7919e0a5415288b6971f23cc46cc1fb17c221ca41ccb83119d15f60018ba1003a04542a3857d00ee01fc637457d83f2315403285710aea18c431085d70b9e323c47d8c55018605dc485837986c60254039417785e60ffc16e8375057e0ccc197401d800600740bb8c1f18fe220a0bbc01d02ee0de4106820310ca064444b437982ee000c00e855b1742030c2968c8906f2200c0fa81ff052a2174152886086f314b40db8011065e0ccc198836302a606cc0dc84e509da11e462a811500ca15c431885670bae321c642805707fe2ee41bc887308b623ca2adc59111b105de00e8ba10006315408a888f10b2220c0ff857d1912156c0bb457d803a220c1038c7882ef15f441c87f70492220200ecba10006315408a85370a6a2e3c03881ed065a0cc4199801100160afc6458c1f040a221c442887f18e60074176807d18d60194020857103ce18c42b385c300920b64419843f02ed322e5c78c8b0406324264ac07d00fe324e3d78b7b114932460018547191f21ec646c1911161322e0018c8a971f2e840018c89171e307c645c547111d3226061807500fa01dc03f8c6b00e60d8c4528c3b0f7d2e3e001828510062e8462a811500ca15c431885670a8e2e3a643c017009132163d4818d0f492e3e061852d111e06cc0db81b90022054c197885506662e3c00d80490f8931ee0498072980f01ac1144ba180060f7c5d08c0711a2084410385ca97430f7c001890118f62e844688c7f9706051a63dc0c30a5a21bc2a388d1052a064445c82a51141301e1ef8ba18a8e2402001c0031742301c6414ba18006301c5f980031742301e10482131152064443b4bab869e0b0c17982de9743000c47f890311ea31ec46b889b111a301c5d58ba0980f0bcc00188ff05860d3c63f8c0691830a944604c7f91fe0d3c03f85cf0c4215d403281ef190931ee00188f505e60b0c1a7807f0226226c44681f900ca15d431085cf180f0b7c5bfc4530989226e2968c1f109f06dc43b8153031a213a001cb7f0006084c10481ed00e20f7c08a8c0716f60cc415f87af0986114c359886986ba156c43447af80fa) (q (ReplayFast.packedGroup 6 0x163e5e780d28ab7024410484f109ca2c7c12b40c38ab6000c3b68889111e0d6c061859100ca186458d858f1115186644687c9111d1646001876d111e0d6c04685750c42173c44382c310ba0b7c172803b000e034a2adc0030eda0234104807306da156a2c7c07b0f5615c601386968ab7222440d80e987be2232061c0c303f207dc43240c39086220a00cc2090451000e00c8003018616443ea81468187000c061852d0ae203e4007833100e2163a001c01901d2156c30c8019048e30c400c824700061ff22c8cb830031156e00c80e9048e000c40f40e98ab600642b8858f041a08542e585910dc2127c074458f96de2f3400c45718f52156e00c8003018613c4272852d040e0a541528bfd04b5006600188110d66000c06180190ab6307c3f087d50f9e000c061852d0ae223ec41280f9001e0cc41b488928ae3030c29687dd0b1e03e43d7800f01420cc4197834d06c60ccc03285710c62175c3df82f306ed163e001881d105a01f41af80650ae215d431886210bae173c3cf8331057e163c41147dd8006030c5b7881d105a01f41af80650ae215d431886210bae173c3cf8331001e034a3cfc003105a0d7c40e807d06c61e7c41447d586d61fc23e7cb8d0bb1006600c855b183e226c29680c301f202845b788148b97228443f849f1161156e35988690f5100662ad87f1003221b400c81910d66227a00cc55b0fe2156c3ee87cf0d661ebc263820f0032172a3e7c0030186103c2ec47af81862e7c3d7401985860d5c1bc852d018603e40508b6f00ca15cc31985590dc200643fa80d50f9d006629680c301f2028404b814f000a00640c887d48fbb156c3f886b30f53000c40e8003032220622adc6b3018614b43fb8b6f01f202843ee86b30a5a01c406187f701f200340db87e101422dbc001836d0bb20d9c2ad818908a6119c3d447e198ba314443f47a99012241c0ce88a48ab714b406186b30fee03e40508b6f06ce1efc2ad87a88f7f1f84406455b869a1acc1bc800306da17641b387bf00e2156a3fbc00306da17641b387bf069a01c440e8827105220940f9855a8d67000c061852d0d6620843fb8bfe8d67030c41587bb1056030c20784e50d6613c4403884e9137000c476480796de097a3eec7dd100d205644d8815093e1ea240ac81501aa1faa44dc03517b9202603f834d07fa1ea63d48808905713c427286b310562dbc0388c6890d32dbc5fc455780ca155c2b8485d911e116c42c482b800620b442e8c1f17e20da4415485d800620b440c885d17e20da4427485d800630cc0c68816909f000c416882b8a8e20aa421c1fd10b11ace359800310232ffc410852d01861fde07c80a101aa1f6a359c2090d8e1efc35984c68f7f000c061807700fe1efc5cf88288d67000c1b685d906d60d3435981f90d8e0824061852d10221fdc4148b6f01f2203405087e181aa1f82408c003018614b44128b6f01f2201c05087dd81aa1f723fbc003018614b42ad882716de03e440480a10f5303543ef46b38d8e1acc60f87a88f77024446c47a98006206c370cb6f0fee14b406180f9014203543e846c786ce30e2359cc390f760824001836b06da1b8435986c70bb207f43d447bb80ee01fc42147a9869a082403285750c42173c5bf82e28d67000c061852d104a1acc44346e18006030c29688190d662162363c003018614b441388890d672ea407c45d9822e046c4088b6f1055156e5bf83fd8abe2eaa191c11306460456089811511ad05de1018072803702440a04003800605dc00d807d00fe0c8c5c188688037000c061801b081d0c8e58d88d481cf021c46c401b82ee000c1b6801b119e039c44f8147032221b2073c0c300e214b40bb88b7003705dc001836d06ca006c46a80e7114a051c0c8887281cf030c038852d02ee000c1b2801b11aa0a5415288bc803705dc001836d0ab60da400d80e70646051c456432380060db407381770ab6006c1b4849f0b95039e0bb800300360da403880c30a5a039c4688295054a22e2073c00306da05dc071c49f0ab5006e001836d02ee006c0718c1f028e220a071c00306da006c0bb855b06d20d3427684e508f231e407180e70982039629686e081c7038c0fa81ff10b9006e0bb801b183e2dc4441401b82ee000c1b6855b06d20d9427684e508f2006c19180e507fa1ffc62543fd82ee2e0c3db40e58a6a010419b834701c90c8e29687ba81cb14b426086ce803705dc001834d00e2030c29680e701ca0ff4191801b0ffe220c14a82a51101006e0bb800306da156c1b4834d0f56006c3d443fd82ee000c1b6855b06d20d34444886f003707fc00d4323802e0cdc02385690c6617641914177800605dc03f83fd163623ca1fec00302ee01dc03f88c100fa21a4427826500ea030c01a84ed09ca14b4359840b11b230e444d8c6f08f22dec439841d08b60ff418c86c691b3081403946b380060da435948c196361efa44dcc39163623f424f890a90d32c6c452484f9636210e3df87ff11151ace0bb807f00ee01f400183650d6623f445287bf0ffe127c44543fd85ee0bb447141778006030c5c68176858b0bfc1ba41778006030c0bb834d081d05de0bb82c507fa127c47743fd858a000c06183fd081d1e960898bec87fb0db447d42c58006030c207817703f2044c03287a5093e15d431085cf0ae218c42eb800307fa) (ReplayFast.packedGroup 6 0x13f422542718a5a09c2291c4fb0a45112627e844888a313f4228444d89fa1132227c4fd089d0ede27f83b6876713fc1d943b589fe0ed2292c4fb0a4914a627d85288a4f13ec29342778a5a09da139c52d04e509be296826e8bb3044c2ec468980562c8a328c08f164d188600187968c33000c3c745cf80061e2a2e5c0030f0d16d600187828b67000c3c0459d80061df22cbc0030ee11646001876c8b1f000c3b4458b80061d722c4c0030ead15e600187608aef000c3bc457580061e4a2b9c4b70a8915a630d859c89bb12ec1a144098846050a19bc123083a0502144c52107b5053620e840680cb024c1c5401f970600760a6801d000614b408e80f9000e2ca43c18779023a2e0408080fb173e2dbc00187710eba2f6c3ab875b03e6045c00f8289008a15a431985730f5201943c3835916361e3a144c003037206f4489876c829b00745b784f109ca096415a8c2a822b07a4043822881fb000c3ba40e982d62c2a00ec01d01d2209c41283570aea2074410881f00061d840458c1f103607e46088039102e005401381bb04961e8441187ed00f20ce408b80e281d303a400e80fd112e000c3bc808b183e220c46885370a6a304401c883d03c600a40138bb703761f6c3db8577119503f600187790116307c29b8535066d03a627884e5081203a407e859104b103f604584dd09ca14cc01f8039176e050c09f826307a2048c2918313085103a6204808b0af2099400e8c1f0aea1f8408985370a6a14b414b8c110072078c0148027176e03a414485b30c66045445087df0f7a20cc07e8650822b127c4588855029a0452074c409003a022c29985750a6e0af401c80270052307c60882970af209943f081130426092c5f782890b6a17d42c587e507be21140a680e88813007460f840900061e0c37087968813000c1098bef081115e600e8c1f0aea000c3b6808b111221fc29b8535182200e40f18029004e2edc3e887ab106622142bbc34901fa0ce43294575803a307c29b8535012215d419bcc11066e024410282248aeb024410283790451156e08f807286f3000c15a8774869f05440bc433796ee07a2061c02b1691007600e80c31032207400187611822062c40b401d81860074432889700061de4608818b107903ae10784ca807700ac01e401d8186007443788a100061a5c3c1401d818600742c78123163615dc075855b0c320d6c1bc811300060cdc3b48bc710e6022c09f8145176e104401d82e506f617742db85790f510cde08980c306f200742c78b1b0aee048c075855b0c3216241a7835b16362e7403285750c42173c19b808500062c6c3c3835b02461e040a282c308b60b7c20e82ef0f150cde00187870a6a14b43ab8347066e0a1c36845898d121d922adc0c3003a163c2bb8b1b024603ac370834f8116156a075c379022622c443d890b069e020403285730c6616242cb80eb00061a243cb40eb80061e5c0458113111e311c0a781a7037206f43e28bbb16da03ec07587ea8aef2c6c08982970aee172c30c87650ae2304404585370a6a14b43594765800614b43b48ba3037206d40a98bd88b970de429b85770a6a14b42e586e11822078c3b28859106209940dd868c8ecb2c6c3708c11052e044c2b888331736062c42446e18006127c3b6457780061e5c2bb88b08d13022c2968c110d1200e22c7c0c30006163c3c1886f11421a5e608818b1089163e061801d0b1e1a5c37085710af91b8629b85350a5a100c03486e118221ace0f586b303691b8600185470f1d1a5e30c80030f2e15de60885768c33000c29687710116304430c86898012009c61181b48c33000c01c87708b1f00742c7801d093e18622c7c3df122115de43d818b10a9100e29b85350a5a2e4c0d9411584ca165c24f81a7037a1f1200ec5350a6e030c00e820f0a5a06cc0db815303d6002408a86970a5a083c0db8153064f000c5ec8768822b000c34b8770803b318c06183790226000c00e878310de22240a782650ae203a644488a10a6e14d429681e70f7a06f403c81a70b2e18cc2b98065080623fc58d88fd068e1a2419e88de803b030c00e8b1b01d204541938571163615f2193c26501860de40898765037a01e41ef832710ee01940a78576822b2c6c2c740e9963603a200ec0c3022a007437047a9869e2f5a370c5710dc103ae04d80ea8dc314dc29a81e7068e03a413287650dc20f7c481476587be1f02370c52d066e1a240de858f87be22a208ac3790226000c3b487870eda1dc4040834f04ca053c03285730c6616242cb81a7037206f40dd87570eca00bc5b680850eb6016404d80fb01d5030e27284f104be047c08a800301861d8208ac11500061de4061c0c30a5a080c37081b6822b14b40618203036e30cc3ff81b30372045408986e1176a000c3c1858f0afa02543cfc36500e51b8604686b28afb000c2044115818615f4035852d040606dc00181150d661de22bec203098d045608a86c70186080c29681b303721ffc61981a30afa1b8461c806b0a5a080c35981b68dc3000c2c787828d67002401c458f80061da43c387650eae07f4010833700f6038e5de80488187030c08a88ed022623440718882822b045441087b30bb104563d981148ab71b8409f40c389e2139412f80c30ab6163c35945918b222cc2370cbb700711ace0018783093e1e5a2c8cbb71651)))) (q (q (ReplayFast.packedGroup 6 0x2f360fc8c2e881707ec5f041298252102a5e5c12901e523b61048b20888f12ac2234127814e23b207bc077190d03d629680f7001e03d40378331024e00725cdc463173506be10581ae978f0d040e98bc700ba002400581b100e20caa5e3c06900d606c4008832a977b02cc1214bbb879610a25dcc23304ad2ede23e81690966205a5dac00d000e05e25d5c4f508e92ea627b825a91ab053c46a4ba3895a12ac38f4ba185e62e025cfc50d086611ba3d7c08d0451020e04187ae96ef10ec0094b5382b22d4a509ca1303222dda32cc08b11f5102e1b4840a898b059c0b586588987130c03884c49737139c26f84ed09e6056c102818897270bec19e802300f60d4416088e70b9a2eb42e285db05ae0ef41ba4b8f85820d443d28b870ad52e360a088c1027d2e1604688fa97070b9c4cc485587d60e541d5459982e6113a210c4210a89069e0d3859910a92e065c082ff060a2b9a5c0cacd06162b4a5bfc30511b52dde0c68a2c96e311245b7c4f307690a262118288809307040244b69886611225a6c62b0a2d1df615b877c969309f40794b458b5a090a59acb3512d60c0c5544b3585ee2cd25a0c51316c208fa59ac2e912d12cc61798ad4965f0bbc1748980965b1dfc174877a964f0bc4593487b87d621ea447c88f17f52c9e1758980964b10bc255844292a310cc2254907920e2542591c499092e10cc22744778b4a090a239c47709ce11ca58cc2f715712bbe1768aaa95bb12ec02b834a959713a427b825e9533169411e4a8585ce25a2541c96b15030bcc17f8aa89137142c130889a94c70bcc17889a2945f0bcc55b4a1d89721512509ca1d032e298a506c18b031a258a505c889047927de0c880db13bd24b649680d71235244e279815c92230514140814088b325c450980d513ed115e22b8a8315021154542445788b22bac22b8aec88b3116422d8af490332adc22d8aca8bef20642fb490b898e11da327c5bf0c9d241e0c58964920706440c68a28920312e422848ff886611d247ec191151d23ee18a803e91eb06dc0d888f3846623be13d827091db049406948e785820ba416e403d82ba031a013c0270079238e037806b0289237e13e854491af0b2427c48d583ee0602468c117019d00f6041803c8be3183c2f848cf81a6097a40dc2791035232e29682790a8923062a98b409173142c24a8522916f0f3c0ae45e9899e13442f448b182420832456c5030a21225e219889691530fa41ff83e0914b0a0c25d805703cd228652f8a6f093e29e244fc509113715442924897891a1122414c829082d224e11f888f8b5a18bc28a488d87960572445c4431113181c2d44887966a2fda442c625110716945fb487f885e110a43dc395075921de059810c90e70fcc2ac45e9875a08fc2d685e890df118427c486d845e2d62434c3ff07c5178e2f18558901b20341d54865841605640c4485d840a243a321c4af0982190a0afc15f02c213e242cc4f902c22d0a42ac1ef1801088604882b50441213e0ce8a76909301f403f8a2e908b141c2a54843812220f6090807290670ad4111461f84060892133c2670c3d111e2178446906326fc06c89a6905b024c04289bc905700c406348298bfa18ea106c20d00e5027604c809d135102b605680f8904f10e4412c50d09f1018622784b709720182411c35f08aa0b7a410c4a3103f0a140d1826e8457021c02e4223845601a4111481d96aa16ea40dc28b046609ba40ccafd0a91205e2168442819715442a240c58196001c06248158ffe0572408c36d099118563028614901b179c31d480987fe0fa420b48078c3a183c25347ff89e611223fec28504e116362c6863a8fef0ffc1f245e38bc60eb23fac20d052915ce27e85728fdb10dc21a80128fd709ec2a247d187d61f423f2cc090a211f7e0a981b08fbb302428a47db885e129a3e8c39507cd1f3e00381728f93150c1a147c5806205e23e0c11b0232282a3dfca99022e28323cfc12301261e7a171c2e31676033a3dec4fd02f11ede3db8aa106062a723dbc2ed05ee2a7a3d7c02700b51eae25d83488f5301ac03484c68f4b01ec011833d00911e86188803e8f2f1e5c1a9835d15b91e5e577835115bd1e4e5b68107005a076c06584ff0f0d1e3e629813e8f1707e45c2478785760acc2a24783812a08a2308c6110f030034060477d855e15123bcc3e90ab11dd610482248ee301b409f476d8556081c60c4769824204fa3b2c09107151d8616082dc8ebb08bc134475b867a011a0efc521093107760ef81dd0a890aa615485448c8b0854264464182aa05ca31fc02b007118f616082de83cb109c0a241e183ca150c0f046398a6218de2df829a8c6718ec2fe84148c63027c069425d8a42125a12ac25509d609722c9c59305bd0ff61ab83fc858b01fc162462983fa1e92171c35905c5186e0188b448c2f14b45a64611806205ca302c6290c0917fe31c86368b8318c463245bf8b8216fa2d6c5c10b5917f62ff85fc8be717fc2f945e78bfe179a2c6c5ff0b19183e30d86168c0f186c30344d98c8a13622eec6450c2116de2db85dc8b9316dc2e445f58bea183a002c6330009171631985c48a631904298463b8c7e14c231bc6370a61187631e85308ab318ec29844d98c3a1362002c55900091d5e2848b688a5713ec29546e189f62cb2359c4fb165d1a5e0498b248897) (q (ReplayFast.packedGroup 6 0x3845a181a3100e135413e8b4b00122d64059805c8863190c26084311041336e66e8cdb020a3364192827d094d3376082871099b70414396470d87d61c322fdc5fb0a29336625684af0d3120965a5800900bb0434042805c8e1b0fa41f6870c901b133c40646fb89fa10cc41246f18de20fcc37d47dd8a6216b411e84d10fb921a61ca88688d3b12b4257869c99af12bc3564cd18892114421b8172999b12dc00580530fa11c1e1de83c10e0d331627a8437169532fe10c829887570fac1d540c7801a031a28dc00d073a146a643c23b04dd06b60b181ad00e52d8e0498b6297f312dc65f88770aaa12dc3e8805310362fe40d68c86997f004400584350b3132be1ed815c8fff057429d87fe994b09f440a812104e1327611d8270990f09f411d801318e303bc5a54c6f87921c0211dc2390476004a630c43702c52056086808502891f4663783488f83080c0d8451b89fa14b411c843709f1055621884c110422112082c7c10fa2205463084a909fa09f429685450a3602fc617844f02e6055408283490d3712b4257869a98c312bc36146a3895a12bc35148158e7a1f041ff83e904fa18ec2fe88151863129c1928714978b122c294481584fa12dc5a8834906e210541dc815d076e13cc27b810519391f4639e88150a5e12a43e848158e7a0ffc1f4827d0a6218d45e285ad0bd60a141f48ccd18c213dc6188b048fa309f41ff8503102a189431185a50bda2bf42a6828518c22c14070827109ee13d43e84c618726135c5854c3181c209c2617c4f3086e10d463883b48a370edc1da851b0ffd233e25786ba902b145428983b908f62052454c4b7112d21de27e84b70c091f06190873d0f8221dc454832d06d630c41ff86a1195e1b0243bc73d04fa13f419088770a5a15542a284a9094d22a613e84fd0a5a12dc46785450892146c643815d076e0d2c0828cd0894f0fa425347c1985e1cf2253c6350bd6187430783ff0f8222a407084d3099e129c2b281a3197d30be2578321185e166c1428291190630c45ba8744985f21dc11984af04fa13f429685550a8a12dc196832f00e2004416382c9036213e41378501050a0fa41ff8564961731841da4877903621dc1968ca5065d233e2798b0a90ef12dc648881b17f201a40388331058e0b240ae8cc508920c3c1c7459b8a1608cc13e88ce8ad330bc2cd42418ab218745aa856904820714020887699ab17fc2dc829c99a710cc23d844c919f09c413780ed01de233a668c4f309ee0b1c30b832f199f12dc2274c9590360a2c64a4ccd876a057405983b919712c2e1da84b709ea10dc1648b4b066202840378363198a03ca3e8c3b502ba02cc1dc87d1095232e23e8c44f0892059423d87d095333014585862509aa2a62505c4d114152b5e56b8ae505da26623e8c7d10a2d332e1ff8cac919f2d4c4674cc98a1a10ec27c4cc787fe1cfa340c3e907de1a02660c4f309d23302662c34b020a0ed25a5cb43169609c2661ca71032225b265dc4d7197533060c28478997f0a141394cbd860e0c0417a8acc99772d5465bccb7048132e63ee8be78ab213445f34447993e111a65bc0b30769222e4458242992708cc148826e96af00c41da464987fe17bc32487c10ffb2d5c07087fc96eb13046498b75108932d627d852d0466142c27c4bf997f206c2657c4ad195d32ce0b58836915b17ec4564cb1846609da657cc9316ea32b2654c0b918ed2fe621b8bf891bf16b465446058a5a237a2ddc6050b7519363268cad8982141c2a44cab872a20320b4c169161532a6268823c994f02e461d4ca580e200440d84b3782da2cda651c08500b11f6e0d187da994308cc40d828b0a1609845a98256993f22241214c9d8c2e113a64dc5bf184d32661428564992f20741214c9596a62ee261ccc3904811aae34c86ab095a325246bc2c711ad2d165a28530992b18743078c928d3f12ac34f4c93886213042504c9184f208cc14582708d3f12bc256869e991f0eec61dc5e9187532360b5881699170d8c1954c89852609ba59bc42f09562cdc2214c8786c605741cc83308fd714b43f54c85856a00e407e4c7f86c60e3a63dc50908f131e6035833098ef1f4428a4c7395ee0572638c0bd00252d865b0851698df0cc41b1834a98d7003c19840cb84fe032a634cb2308a13196006800f036e01c41984c61816608fa62fc38500e5317627d854f0a89158e05c85628fb712ac3ed4c5b84c620da3aec2c9066116be1438c050b5e1d7262acbfb18a72d8460243e78be20f9a628c16102a6112a5adcb5b0a95312e12c8125824a029c0794c4782ca113a61dc51517a318942f0c5a50bc22f4261cc4d7075930ce049838e9863122c2198c3096d3122c5b44c318a1211ba617cb55048530ae26087348fa311dc31245df872a22a21d5c3950fa2177c1d54c238102155a074c48301d1303600581789813087c0f540cb89f6032a5ffc06d02890e461c8851697fb0a1c36d4bf982a6113a5f8c38307a210a2325c60f0c96152a5f7c171089d2fb634380bb0e6d2f9e5aa823e97c304740394bdd82ca090a5edc5ff17b318946024bd7840608a25e8c3ad09ae08fa5e7c5030fb92e8660485168f17044c3c54b27811600fa171c11905c50ff603f83fc80930dc45d0402180420122421c2f9164d1d6e03d875a8fef081c42147c187d21fda3dfc7c10f7d) (ReplayFast.packedGroup 6 0x2852134c28704d10e9e06a8978841b2984481895a825b04b412a41ef8a1607ba051c0a3014a13e20f7c23704ad06b6090829482c30584530819512b505b64428c0482c3064c0ce8948827317940b083b9035a010424084a3027207bc106413982c20ee40d6816d0d8608cc09c41ef8a06120c223416d8dd21d1c10c84a302c20ee4020854f0a16166c291816d050a11ec14c85bb10fd06b60b081ad03de05a62818168835b05841d386b70466010413e84fb0a9e142c2cd869905261ab42f881ac874f1d1c2518161077201042a7850b0b36148c142847b0a0205b41d38b368a0310bc0b684430c1618dc373420d87921a520f7c3c30d4907161e18726835b0f0434a4161808204ec0d68161094610bc0e241ad82c206b410684a303de0edc0598503197231dc0b683ed0d4107be0b081ad041a01040f78481870605741db8399090214ec083834a890310a40838b33068908360d680410796128c1068160888f05b454c420d885e07bc106816d0d6907be2408702838b05ac1064161835a05840e282630e2e08cc13e861702d629020b0c233038a06b409cc175008209f42968c5d097a166c149854f0a16149c12384ff02720584207836d088e153c27981ef18f622e20b0c04104fa10a438b837f02c107be1c183b718360c620e2c501035a1bdc13e8041038a06b41e685f703de09c2280c23304fa01040d683cd038a09c405e81ef81da034c1378b5304c609520e2c2330082109413e81ad03de07145a1810107690716148828500820f3425584ff04fa14b40d1826d03621c3c6648501038a089e260875283df14b40d684ff04fa151425e8041035a0f3427484f30e9603b413682910bee034c09c8bd5083a040c113834500e60d34327833302d605d45128a031452271c51f8a43147228ec0f7807b05ce04642ab464f8522320c19082850956091c23c864e8e9717dc020827d16862d4c09980d304c6096a394c4e902b91c5e08083b68dff2894523849f1479128621784a08def13dc1da464f96ea1d4a2f2c13b008106b60d684a30e4e0fac5e743ab8a1a11c21c3c3ed0e2106b6119838682c309c45a58b43048e05840d643878bca0e1c13e873707561c5a2f2c7470bca192e1f587268a97193c2a545e58a1609f402084a30e4e13ec34c80ed0c961794381464b8a9e17c61c18bf1081e040c1b483448bd7123c291438784fa010429684bd18b904161c3837f00e5010602081050e810106119804087cb12842f883e48acb282c22140418082153625580e9885e03a2268c43916ed0106020864a81d3140c07443e3819a319a020c041078e0f8a267c24301660eda1f1c04109560fa45e74395872a189431185ed15fa1ff41f14447876604043874169885e12ac0b4420d888e110a020c3e909a20104255827d0ab218d42f583ff099e068c10680e10d6e2c140b68393197508362ff864704fa09c4142854d041a1ada0b4c48302d1134602081050ea201043a680410d6e08cc37b84ab07e218d42f588070dee12ac1f8827d1686068c138828507fe1594106c4d104191bde020873686eb305c1ba469f81020dda223c6071699069e0f781a6874f0e941d384468c9701043a642d385a60b4437b404180821cf22fbc27d001a31c22b4c3eb0e590106650810500821a7c13e8c30899f0ffc1f4826f16860a140708565099e2c12020c1050082128e25784ab0d7909062fb84168083010407083e90c6a17ac1ff8b05099e32642cd420d82da0902020c233020a010437f8ca5016609f413882850ad1010613e8b4b168605840208cb4838b192c25140418956041413e8ca516960044006839d075e0834274872901662d0c0d188b90a761f4402081c50d691ca613e8b4b168605845a988e30e51128e21784a28e5331d423c420d91c608322b4c3ff07d22f9c2b2420d84fa2d2c008827116860a4c10641c582da15a40e2470f8a5a21645a546ff895e1af211fc81d047d1aae1b588d70661183e1be8c5e841b0cc4106804d070a0d122f2c2d119550eae19282d310aa0eac2f280e10c1e1f6c5a146998a5a2d2c5a1800d00220e740af4515960214522f9c3c50dfd177e049814500de0e3228dcc9b0a61129e1b4832c818f0024063423986e61bf2082c2390d321cf42ef86ab0d360414386863b0be617fc323827d0a36038425383ff10d20c94656870e8d57333425b823919a11a662ef850908662da429d85250b36091c23a464d96a61906123826e8b3310cc218c4b7089108e608282390e1a177c245873d04fa08cc394869b0c7617cc58384310d560c9434c42398bbe12dc245873d020a09f4666864101c2193427a82390b31190666686408c9b1d2c2978cd7095e21a41ff86c10be619323a5c8250e952c1e1f88868904b0fc431d85f310d11d2e1f486ad086318d42ee84310e691ca6070827d198a177c082827d04662d2c65a800d00220e7228dc2330a162d2c008851a8e3b32b43a5464184fa12dc6628641089d1a8e2618a368c8701ac206432b86d20caa2efcbf90c8604143868729072a1c74351863b0be61c5c19285de8e3b1c746638b108e530414394469d8786329a321cbf919b6190c082870d0d392086219844c8d3b1a6c11983bb072a18ec2f385f3075a02cc34e880781c221a234ec27d1049190e11981050e1a1a7431d85f3072a09f43898325160e))) (q (ReplayFast.packedGroup 6 0x60231bc0a90c6d314665089ac963f023403949bf83f22eca473c351137121be4d9824b13590dde09389a8866b052c4e2821308ce06240048b288297052c19a89b0829726dc1af8659137e239c2e98b79018626ac0a582050be9052e4d681ff08b6052c0c04335811600e404589b706be002c32c803f137e0b9418988e7137a2eb404085db06ee0dec1998335082621ba2facc1909130ad44d944558336066448a89b113661154104808b163d11564db82c11966271464c8455104626c42e980c30bea3144244850f186a26ca659c2e7136d32ae12589b294cf0da45334ca1848e26ca599c18b13560644608891484930bb44db4129849226ca088c08106a22ccc16f8bad0bb60dec208812902212cce15f8b32822326a40898111136a09444d34c99833a066448a8b31982226aa437c32b13811196232886e93fb27f4598898293fb0b9c17689968e570f0c1e3872a867302d405c8654866b0cd44fe833913790cd619e83351375323e1608822869f13f41a74c7b87ae22fa62fc4fb18bd316e27d82630f61305e27d8c5a8b270d7c205845b0b25286660b8376928f13ec1318772926f155c5228a77031a25ca2abc557032a063c49b45579436066c4a4416182c2155a49ac7a1120d24ce0c781951289241e4838947143224cc4838947143224d24a3c9070332066c0c789469267064c4994c7785e60b9c4c34c7585fa2b8a572c08d007d26664cc82f915c931c62638b9e98df0f2c1db41bf837e06f44ef4b1589762c52275c4eb09ea11ba11fc22f047d2e0623d82f9170128660ca819d03362862633c43316ed2eae2758baa98a326ac22089b697df0f3c1db4b6f96de333a5f6c52f01d1198e1f983fb0cc5241625c8bee908f07a4043805a8f4710dc0b78cce8a970a1c2a5829a8ebf0fd42ff44d389fa134a35cc7910d722412399c4fb09fe02e439b4725811600ea35cc2f311ed168603f807d114515b646c847089ab05ac0b386b889a7075c0ba423d89aa08f2139c4fd09f6126205bc4d3016e0f0c1e382730ada1684628808b007e15c427d813b18ce098c46187b1062617c645d8b931169168627e84ff02d61caa2b6c08b007e1e8c2b6427389a602dc1e183c701b613ec27f877304c6314409d8724816f036c06b84fd09f613fc5f68c6f017217c4399816b016e31c4139877b0adb304441f4273852e13fc27d84fd0e6605ac2a087a30ee61d8c15382b50eee15b40818c370ebe09cc3b5456d8ede07cc27e84ff09f61ccc0b5876302ea06e407d875500f201142d0856c8f4715c460887a310a20c4c4238b93108131c627d82630ff62dd43b94c6f89fa13ec27f813b18ce098c1d487730e6630446594c6789f604ec62fc2631165314627f8bed0786313605a867297db13ec27f8bec89a713ec3a384fd094b120c3a043e78a1a097a1f2c3e5064a129426983e687cb12b419283ed07c92d8627f8b1494cf0b1c19840a38146004a4a1c0b3128528d627f8a2184ae096c095864f01a5250e5fd83b916c1093e27c824f08f109d60d58274920f28844838942944328840c8818d14692886510819714cd30ee0a887c4888f140c2598446986312dc228450189d21402614c2b500311b5e10781b684e7068c070826504e61b5a604c09308512ffe1fc85fe97fb153c1e6852297f32ff43744bf197e211fc241874e97e31d4423e8752849b0624126815a8af3028c06040f581ea15e25f3c06700de0e2a5e5c3cd16bd2e6e5fd868c8b9317242b747a1811e1e825bec02b02f205cc5bbc4b908912dd6045811f02892da60478313071e009c1c4836306912d6e0468c12969b047c40a4b1d8116051254cc209180e2c722b2cb9b10ba113a266ca99099a1592588c0bb07f230ea583c50509821522353c3c707861a9a582c3ef0bfd2c062a783d10a452bce08e8c2895d70d744734a9586ae0b0c16e42ad814e2f2a151c2ad054615121f8c3f1191d2a261768ad8948708bc26c4a3f9292116c4b54a3d897228ee5b7844e944f143423c4a25841e057c47a4a1580ae1eaa250c4ab094127de25d8bee804301e401049c78972271a16dc18d13ed009601282f5058211041d482da9417087c10e807294070fb42ac49fb81762fea449c22f016a224a11fc23f053527462568722939f07ac0f4821d036d012e0258c088ac308bc14385608deb10d4224446d88da13e2378c6f107e20fdc37a49c98a1a11d24e3c43702de112a481cc51036d21fe0348bfe90d3047407c436f880a0dba42cc01301de327242ac28716b62fda3edc5970fb61622135c22f04d51bde0b386f6904b0e641da480787d20fb4365429582420a540a247fd8ffa2a244e881bf14611ff63fe81bb0382273a3fec9c9037a289a135c28704d51f6e5be86b5037a16423adc0230eb51f3e00687ce8e970cc400e472f876a13a427b839b15ee054438bcc4d04b515862b0823c8e1f25bc549819114e51c1e108818885370a1c14d46f7997e20745fb43a7874e27ea352c50d0b3613e2106c20d126e240c50d4699878e31ba34ac16717ed193e12d8637815613e214ac06900ce0a5230bcaeb14c62bca2fbc2f1061625aa2cdc2350bed08362cd820c8bef08dc009409981320b8a28ac5030a2917ce1ff87248be31c1c2f9872e8b37065c0c589488aaf25cc54a819114ed0d1e02b83468a0313dc12b43a7874e) (q (ReplayFast.packedGroup 6 0x26921f3c93312a6066c511438b9922206c14580a710ca097a1bbc433091a11321b6c88908890d1e5a983e6866b32c45a4826e85c7003c00580c085bf02e46264289816a1a1a12ec53b0a860af2124c383069508560f283b4841728444fa80d512d907de1ff873c815b08cc05641e589d213dc12c41d9933a26842a3897883ab27f417f898c8397142c093825882b312ec1c5414b8972113a097c12f081905260448058825309f42968b66822312ec1a3409d89ea139c12b409786a6046c2e04087842a20f2031c0870396187a000c063012226c400081f3136a07c462840018002239c0884001812e26b465089b5012e26b400089a7022e018c03a8069029624545d98bad022202744d889b7032e26ac48789b908a607fa088c82d00c502760488062812f018c0a589150122025a031c14900c605240ac814b122a02740f68213041608444e289af136a04a44de835513720bcc0ea84530a8e127c4e089bb022217544db41d5829624540a48c99138607544d9825d03b107564dc89b71366027410989c505ca04a44de83550582092c4d38b8703ed04a60a4814b122a04a40ce89c313660c3c0f24129829204a464c89c28253052c48a814913660a240f2409d829205640a58915013a07544de8b99137626e41ab82c3032e04a44d589b3138a243c123824b03ea114c4da89a7022e2ecc5d6824905bd07560a4814b122a07540ce89c283ab05240a58915013a26e40ea845308ce27140fa89b3048e092c4da89a70a8e045c4e083fd13760da403941d58292052c48a890f032e26aa0a4c9b109120b8c0a4814b122a02743cd8799031a088c0ea89aa85c7304c4d64149937226f41a8814905c6027446c89ad09120db44d782290032081c4e289b506ee0cd21b6c09d02ed0cd64df8bdf08150b8e03885f482b7056c0c442e184062cc2129c50d08dd07fe1a882e70c7907de0a48211042626d44e2811711d907960ec80628253160c4d88367013a052c0498915032226b410980728233024c1b38c288003000441840cf85f2208a054c0950ec1000600789b900020d345124001800227140ff89ad023227040a587b308d9025e0c889b08003000408c89c1012e26c405489a703fe26b409481f71372116c265409783fe018e59989ac800307fc4d689b90152269c0fb806304a6271422d8001136a081c0f2406383fe26b44dc80a9134e025c03181591362082410180cf138a26bc2c0845b0441094e05489a703ee025c10a89b5022e231a0ffc1ff040a26c40ac80a9134e08444da811708a907fe12989b90152269c04b814b122a0bcc0ff845305c2174459c88d10669094e08c89c10f3e26f2094c09d00ea052403983651379046609489ad001a04640ac89b1040a31641714119812e02a44d3811906d904a659989b11372094c4e2845b025202a44d3811908c904a605489a7012e080c4d7812917d1132e00089b513660a9460c4253966626c405489a7023207dc04b820904a6231a232c1f7012e231c171c9b90152269c04b809d00ea052403989bd06ca0d8c4e082e31375115604b836d83ee231a0c7c39b076904a62bf88d4815302a409489c5042626b40038069041226c40c88454825302a409489b1040626bc038800f093e23d2094cb3310dd02a60548129136902a605389a9031e02a41b6836b0fee2702054c18f195626b405580a90f361e64265846511de270a512c35711eb0cc44dd48ef813a064c0ca89b1163e2452265c4cb031d1fde1ef89ba88db26c40c8891484a7027403a814900e60d9c4de418f813a27141298075029201cc4de8365031d094e4e28cbb137232ac4d6845b014e26a40fb811318022de4142800d11aa23d44d74251836e23bc0d841ff801a06220fbc1f703fe33144e241ff812e07fc1b3836d06d626f44dc89c1137632cc12889a717d22cec54a425183ee1e6c3cc80a70156094c12889b5144a2ec20ffc1f703da00340ff81b7135e07e419a41ff83da07dc0078007001a1e6c3cc823b03fe0624207c46b08d907fe007809d015e0cc44d489bb07be103c4e041f7935a07f40f889b513621fdc4d681f7135e07b400681b703fe27141b589bb06da27040fb89af03fa26d413683df13512f0611a8cc119912ec60fc89ae91db0d541008bb286ef26d408b89a702260dda418c09d01a51d861048bea83cb2ccc4d841d9849620c20eac1d903aa0792314c45305c117561738bb08b0723b44d9457b811e00fa110cb7911a9052603f8148813b26e404e8cb883030b9c3b0409d844226f41a8809d135a060408e8121122a26a44da807f0c5108860a48221138601bc0338c29197d088604e8195135906ee0af81b682b301f40a4c14b12290276655809d18da271204ec9a700da052c48a89b3023a048c09089a9013a27044da8be90af6160c5e085d519a205240a88159135626bc5e681b9037608844d84cd18312114c23389b913860d7417c82e0998b080419a4cbf823e20c265dc35f137132e608f89a698db04844da8123031d30a61878c6c9663072411244558072245219acca11369052e4d989b9030232844da814b1386022c60889ab033211544d889bd040a30a43cf89c5031f151c4e04181935a052c4e181811362030c0c789aa8303052c0c989c2829726e419a89ad02962714598818b136623b44d84001822e2ecc4638bdf0002) (ReplayFast.packedGroup 6 0x5c44d74a3b8a8628ea33ec3ef0cf930262878496980312dc591cb2318612fae28b8be9993618ba5f1c2190d6927964dc89c513c92f5e1878498817b02fc05e87ec8d2712bc3494bcd85da25ca13bc581190109461288276976f0e0c446853d0f92299c5dd4bb1895a194a238c20508e10dee040837a875710ec1d549a78a6e269a5d7c4350861072e13081ca84830fa4120495183ea2542244c4b709110f961f683e4889712dc2254ba980162d225cfc6d708e52e660298032971f0fbc3394acd959a004a115c53b0a7a078a0ebc1d704552e1e1fd868297030f1c3a44b7d895a1c525bbc3eb0e220fec33a4b1380620eda4c5c0c1135d03c613d800f000e321c64e81a901e201ca2eec3ff0e7505562ee815492fb12ec5b3467187de0fb433848439702210c4be82fd131517de2fb896d05f22aca47fcab505f225ba384c8650e111a6642c82428ac712b439044a5817a02fc205448782ce1ab223fc55316250e361198154855311ec1c682a908fe1a6463783cb18360c7223fc4a505520e345bb84b908f611fc637882117c623fa23fc4870e050aa623f82a90e6a140c2b142a98e4e0aa40b283c38786140c6544b7796fa129247fc50d11fd2dc660d83b49227244c226438d871a11fc3a245c9886226dc095c4e709ea13b427984fd0b92027c069806d02562dc2384c189040a078a34cc48708fe1c221c6c4a508f610cc2268c11071a1a6423d831a8d331294219847b16ee143c1ed84a50866143423d869919a611d45f183b68d331294219847b055205942248431170e1a6425487dc8553334c252429f853e0aa25c3c4870de12de6219850d08ea061c638438d88f612945c38b791152024c1c64b8786ce2e7a5bec43308f611225bcc47b0b320e225b8c437031202720f2c72508a1056e0f2815a868f08cc1458041068d190e0338642937f2eb44df43479922206c0928346969f13fc57b86a488d711ac18d4b4d85220a4c0394b4980aa1f4259dc4f30ec20eca59cc39902b92cce0f1825703cd17ee28183e907fe17ea598c1a50d592cbe119828b1896324258fc3c70e79010e25a8042961304f403944718a1a081c104847095e72fdc40ec81d18492ba6093825e95c706144e44acd817a26ba28ac2870a290a3e14780728e030ffc380488f8786223a54ac3f717b52a260f3815704ad057e0af81b48a3712cc28d4a87845e2d02541c46708c228d2512c06b00de04fa434c8690219279614189e4822b04540f14a23824e2d3250ec4f308f104e630e813893fb015c56e8a1515e60432065c4bb0195279625d805703d1276601683b4939f0474080813e814b041c06080c5014a05724e2c09117ad0eae0c283aa9387025446c46378c6e034a447c0b9111d27060c58766937b13f425c88c09257279448d818d13bd24a6495818b125126ee25c8b6093730a0c02b84bb03d5264614184b918b920f60cb894e809301244cd8a8915cd0126024883d13211b2636483730da126de25b8b708fff12441e787ff0a45185627483cf169d128630a84a0936b0bac63a433595b62ba41738af0815b02b419a80f8936709ec13749b184321b0a4d7caf7076926b616089a893570ffc33f49a986be2eba058c4f30161269e29a8c1f03cd11ae015803900d2243c0a889a708ce11ac5be49a7805600e4034890f02a225e40bc499d895a19c21bdc35506f52636015817891131e0c038873e8853048c2144257805e05e20d7caf90e8d05ee0d7817b04ad0fd6444867107ea1c6a4bcc48d173d254e033806f071d1116216816b088922164428510814700a4051495186aa308a0dfc1bf00011cfe04a838e8e0b1a6438283c50e7d24ce02b84bb0fa124561cd80c0888b11f422248f582ba13cc66748ef891a2542476c4ad0e21239e5208a93031629ca468c4330295232e217836c918f247c06c89d8913f12b4368488b823e1636604813e81ff0fe42c680fe816302c426846cb8d960fd432f488987e60fec33f484595fa2112071c4f50b9101e603c80e290df1e841a548598daa213e05d8666871709fc13141fd836e07820fcc1fd03f2297a11bc237071520f61788c768d3f0d5434f404b8502012a418c4b7069504e621f813889030f2c240482d8322213a0c0c35103011f6e5ca87da88db041c23644838202120a411c2e7171d1fde13e88588c9f08dc327479f84fe273a3cdc2351991083e10787de8f3313a45d441c7838e27f417b8b2e838f071c3cc830305f6262a3cccacd061225f20e3c1c7159d1dc65418ab28ec302fc05e84d08dfb0c4c56e4391878e0e445b246f98082181625d86048cd310fc249463d891e227a2ddcbb70b76309a30fc18502c502ae069809f01560eca30ec4bb0fd5075627e8a1c838f075457140ff81760fe407f404380860fec58481c68beb10ec0db42b187920f0c37c410982120ac40a145d5812205122e4c25904b608440ad452b879a14aa221c16b04790b5e01182d70b92011a11ec61d0a62181c2d6823d088511c604e847085a70b4c37e82cf0e21174618783888b0702d405c86688b0301a43b8405f810a017a2bfc5531195157e018802f0219132e075864504dd122622484350fa1120e050811d01e511b6042805b805a016a232c16b0906222a120c3ff04810db60b5836d04851156647835f0abd102e3f6844c87cf0f9c5438a5d031a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c61681e2854b01c45b540c19426253449e405f80be0ddc060413d830a097a060c0c1027a21cc060813b00820aa428782a50d6e19b436c42a58182140c09d82a9043e14443118afd0e3207dc58340bd89e602f41da42a18b4a010435d8695100d04f6060813d05422be4060813d036a0a8625c84fd08fe13b40a541b585521c340da8ba0827b030409d813c843f1a6c5d0413d85520104281813d0da619b4353413d8d361c343f240c180be0ddc10f828b051a13f415782a50542030425c814b08a2159427984ed09ea139c0dd88468183087c14580c1055204f2157c21f05160304154813d097209fc48081e281c713cc27680e2843f030402f833906ee120c1dc89130762087c30f801b98ae006a10fc3b100be0ce424183b906ee030415482af094a04f425c814b043e13cc21b83b300b61e7a09ec13d17b112961198c910c821bc21d8c2a907622f62241c2a900be0ddc06085170c4a0ec41fa8483094a12e430f8450894b224c25244838552145c31283b1055e0adc241814b09da0752241c2a90182145c31283b1055e0fd462b84a504663244365800d01e50ec602f833906ee194c13c84830761194e19c80c1055213f409e84b904fe07ac0f1814b09e613b427381bb00d2016c51e413d827a198c336865289070ddc119827919221904093825f09d2120c1da46f1824a1ca412f461f8972187c0a546619036324443286f08673030457c8338876308cc40d8865133d06d665388ec827b1a6c2ff40c180be030444684f302961a6c2748c6f01660ddc154813d0a06302c54386608183071402f84fd06720f2c63783b1111a0ddc27484f309ee0e6c0da80c100121c1c1538a20836b017c19c888d09e6052c0da883918ae2c2410282b50a0106d602f8339111a13cc0a5839b09d20f2c637846d06ee0aa409e80c1001206d43fe48478e2e001c423433991b212e402f88ef055224942828563067124965bb89250fc924060a58437174d236634d82a9067104f66488237026a03ca02fca7f0a1e04f4287890113c627bc46c805e93ff001c05f886891b30ad462b8839026e0aac46c8501195d27be287813d0d360aa44f1870d1741278e09d8900924b1a744764893846609e4145881b16a6267a252cba10a061292378c12504a9187e2b2809c894b12bc378433996ee2e8202fc05f0866052c252805f067204ec020850f086613f4634853502be08d41ed83dd876e02fc6394339894a143c09d83890d360aa41ee8137007e071c19c44a580be10cc0a58892846b08d430f415f8a1a2d4c5868a1d02bd11364f189ef032e249202fc9010a1e017c24b844d09e612941da49018a1e04f4449c69b055219c45d047fd8a061ff43298c0b0de32ec44498a648817140c1ecc6711815017e287805f092e240202fc05f0552143c1ee83890d36125c17883398de22e8209ec4b918d1017e09d850f159e031409e84b90a6a0aa427e8497089a13cc273815f07b227fc02f87fd067104f625c805f027a125c226803f09ce00cc11b840a959f3024228466d82ce05b21e4c3c90cd91bce1e486f2957f266c5ed4873829602f451e46bb8d361aec43986a0951f02ec2f48bd10a2129fe1e487028f832904539818d12dd060e43281830229145628a86e68c832194320444d892e1132365c7c1054a09ba331c6630d952996257868c8e93183c1a5416389f2058c57b46b78e921ada437c5430ae221ba061c5710186079a4a6ca13129a062c4b049b193621bba2afcb4b13322bea02ec55f00b9075e01781d68db30f1c36c40b189ea02c2531c0b30111277625887108ebb12c43684749878e1aba33ec3e90cf912ce259874882931d24258871a80b31f44016814900b20d0c035875c936b06fc4ee499f94ca09c228acc2b0a2a1b52369c6d307761b624cdc6d107ee1b522b4c3e90ad1266603681b11911265e6078b9e930307143a347138e261b0a259c4b30d7510a6214813e927f0c4c1a5491998fe0d2219ac06900d61322185c9990616298c4c742f185e232f448c8ad905de2b4a178c335136a2b541788ace92330bec1748ae6908f211c0f1473f8a9e149a389c4b30ea10c1e1e38712860b20e439f4301927e0c141868301060e260248bc9170316246249fc305127e0c0c17d899a927f261c1848ad8825710cc0954305927e0c1417e82ff133d0c164cb830515e129f655f8ac494cb049c12a498993122522518caff10ba0af250fc0cb0931283653980d91411209e59a882692972534174894a931329b41798a70930b26145c1898e927f2b6c56a830b130520f641e8a0d127e0644518483d94ca20f450f494f9312253a4caca8f151a0bb44ad498994fa0bb453f497f80d201b40a04959988a0502250c4a11649210e4ac89a1093e2652024c8430091255e4ab8989093e25fa3dbc3b906060bdc3db819714952afe58c89729503172c2ce82e70b6517de2fb8abe8ee31dc45408aef12d930a625b8b66984b0e240e34abf92e62b041798ab8904f209c5564a8589762e321b9c3730e452a065408a84945f28bc55f482792de0bb455a47a3967e30ca1c3c3eb070d19be1f7866e811302245b7471987da0fa438c4089896e20943e8802f135e1e8c02c806b01120cc45a8466187de1982329c3ed07de194a32fc3ed07de197a352c82709a21a92609cc131479308e5b787a31827) (ReplayFast.packedGroup 6 0x6e40278c0f054605bc0e481cf174e1b5c1a5880306e219442d9859d01ea165c2c4862106be008c1918078809f13b44fb8537007a12e4027806103d1013e29b84ed09ca00f425c8111009e079c3d5834b0d8e0d8c04a86510c4216cc03989c301ea1644103858f08f215dc22d826501c9013e01e804f16f6194458d80f50b6a0f7c30c404f809e00f45e184b909da27dc0dc8343028e0b1c01c80f50b22165c2e585b3173a163c3108351029e0dac043857704ca044c0d34147807a2f0c25f8171028e30442ce80f50b22165c2bb8a810b662e7408981fa82e3013c01e8bc309da27dc1998039097e139427684790a5a03d42cb85b30b1e05c422d8bbe858f1f54608862083f713040fd4171950225442e5411180de044400781210e95044627689f7007a20840888bc3057e048400e8b7b024604843f08b290b6603d42cb86191502172c5ce8b88822301b429b84b903ce0d2c3288b2101f900f602b8283097213f40888171001e002c56e8a15084e108c163852d007a21a20b8c11100ae0a0c25c84fd15ba0dfc2138b970e95044607c88e3142a0cc407c8a1500ae12e4007800b175e0b1c56e8b630c3e0514252806d007a0e1a07cc057050604442018171142a2b741b18137027604c45058073114a06a407c810d1266003c163803d094a30ca201c9b9097213f43c382a389de139427684f1089d044625c845109fa12e460882a3114a08743c382bb056a044427284ed0aea1884292846f11a10a8e02b8baf02e2271c25c81c9054601c41988a14854713f4201890305461fda227c4fd089e14d427c4335866a00fa46cc3d107060c7a0dfc1bf13691e06004878091a30aa411347ed8fda10c2463c1750d7e2142449c28b04f208cc4cf488f817e2bda35fc16b02ce1afa446cc0100bd21ee2848bc4908b333c02f481f8a62237c605470182ca30021d9c4c109560eca378cc970539070e40f81c28897112c02f46598de21baa09ec4f709d204f222cc845091e0e6c1db83cd187a148432c88e30e7e101c3b8870108b1211e52c8941033a28ca422c4e917fa238c27987f188ea1fc4237482182e205bc00946698a16098a0fdc1fb1359171e173856b0b8e2eb416081ff05b2114c33448178a760d2a348c16b02ce1a420bbc53d0a76088c60e817703d11aa60b386a8902b01040d9480d8ec20ed2404c6ab08f11ffe2a9857280bb077402e42db81b60b6c06c89d68ffb1ab410c86e68fb71f6c5248a9b032e25ea3edc7db12ba066c51547e597c61ba23edc199033a24e20acc2230f0602540ac47298f6e1ca4174895e8f8301c4603479f91ae322a1d3c3a7118e036c06b892e8d0f1a1c08645d5983a17520acc07102b11cfe4718c3281e726640798b4a8e7728940324729929a28b238cc50b0e7d1c5e1b0835f156d1c3651789708e1714f4086811d16391c2605f8b988e0f0c540ae460389d2180a37fca6d06ba29d2379c2a916051bc610c86bc835f04ec0d740438432010a36cc4370d2a2232369c1ab04691b4626186208d970f3c5af46bb90ca1c1c13746a78d4e2b5a35bc49111351a9e4c282f305fe2b4221bc4b9086e05bc227469589e6241457b467f8cfe2022343c11d0ba919fe5ae887a8cdb223424b4617805e328a185c30b0c2d19865b286868a0b141439d4653851619842868b2e8c831c5c57f890f04b201b4069461f92320e220adc50b09f6056c12a41bf800206fc0e089e88c2b18c4511443d8c6e10f406941cb84660a2c0e58c9085c70b8c412460389e613dc51043738e9a0dcc38540f1969a03c2300c22709862bd22fac5f5181e27222bec02700761596047834a8a2f01444ff451582ba24541db45138a7a2052288c07705ad03e663580f88223318c0548c83022112961878adc89070044606445582ea03a2206c383177622346378a6716da0d121fdc3e907de19fa1dfc3e907de195a1d9c817108a1802068c2a901a10e561548bda870f0a0c4fe4235887608d219cc6150ffd007e58d801d003e1f6c5fa857c855f0fac1ca421f85d61152052c02d014904be1df8a8e81d30aa460286250c0603a402f874081d305ac59240d180be2e8c074871f170e140c5d18c0a80bf034446880d106ee034402f821f0552143c131869b055e0ee4097815d09de13dc19c412f8772143c131850d086614b411986fb146a061457b8503076e02fc09742af81a2087c287805f04c610cc15485170c4a1694157844f0a6a0ce427b822d16150ce628684330df628d41cd8187035a30f412c42af81a2143410f850f00be098c219852d046628d437d8399065e2d4c4108a830d6a059c37f421f81a20ddc15482b1070d06d61fb83bf059a0ce2068c3b3043e21cc15780d10369087e0688b1f043d0a860b38a28843f03441d982a90a2e189431382a1043d0abe57c80d181a20ecc43982a90a06144c31382ae876308cc5748270855f1a6c501871481a307141d9805f09fa143c1fd840d09720a0c0a584f509ce10dc0c182630762027438b80d1055d060e0c18708881b0fec02f82a90a2a140c447869b157d0fee1d9805f055213f4287827d070e12e43f5814b09ce10dc1318709076204ac093810d084a15c43e043878d360e1c5d043c987da1b421d9c2a90a062df41ec43b184c6038a097c6f307920fec605412d881a04bc09643398bfe18944068510855f)) (q (ReplayFast.packedGroup 6 0x71658f83b9038a09dc13281650552301431285a514fe2ef463742778e8212ac1ca82770c960ee4297842f076e02cc23242778c960b0c13b82c5090229fa162c64b07720aa41628265076e05940598c5304850b161f6871e84ef2fb41dc82c507de19e41f682770cdd0b161f58b8e85870fec28787050ad20fa41dc82a907da0c1c59c83b7126602cc02086af0dba111c1178b81168222a428242ad907a0acc16d82ad01ae24a2159c92b122e065c0c889da855b0b6c49642a3831624ea09fcbf70db9040e09f810314490a8628485ea84ef022447a826d80621452132c8f500bd087e13f804f1851083e25883f3088508262488c3118222362101c113076904fe08e813e83f70a0c28b40e389ce038a0fcc4ff118107b621d8ae283bb16642e441db89ee157a071c4df01c5008e21b8c12802f008c00b41d7859a1c0a0e7cbf7148605942158844825f15a4097872c839b19341d841c98d02335437741c1870610345b68816837b108c39f41a78f821d920c0c0270aca00fa0b0c2630255053e4ad852112c903963c888f705da23a203dc07b01c901260248702829b1dc4381413f820609da09ac27b0719048e091835906c22b82091cadf06b62bb2089c4e909ee0e6c320411180621842087ca97148e065c4ba410b84c61dc207cc6bf148903de1fc8a8e81eb09ec0f5822b00aa06ac00940cf817a10c2056ca07032e283a054c0e1050a23ca053c97503222a5a04dca3f12e9025e24d8095850e1bca041c17501061af413180948107025c041816b0946133204bc2a90105025611186590541020e11189b102ea1afc1318a2880cf27844f581971239017602e8067134a065c52e4067833a06644a2405d954e259c0cd8a36808f01a4104856c804b09b45d3402186061c0a00bc351067a0b9c04a4007804a25240538021139a00944a48077000e29c40338423002e050419b810f024229a402382e5061e29dc53686ff14d60b0416e8bad176607cc0fc8a6105c2155a023c067000e29c4211801712a6050200bc00714e2108c01089cd004a252400b807700ce218407d805d0e7e0e3c1c4807106c60d9c1998a6d14de29e402382c30ad62eb40678a771142205407c8a1e80bb001c5388a6b14da0c3c53b842300422734012894900ee019c4168a610aae17543b682e1026229a40fc80a914f2087c08d80f4804b001c53887a1000e29c402e841f14ea29cc5358111062629dc5368aeb0b9a171460d8c1113ce009450d405d80ba306c4f3405d816629cc06b8a091656019c08f89110042049c0864021800e29c4041833f14de008402e8103142e10141ef8a74810700840038a710712017408389e70106252406d8a73000e29c4187809703ae24da04bc00714e2017408389e70106252406d8a73061e0582041c02100ba041c4f3800714e2019c013831106260edc53980d71412047c04b402180ba041c4f3800714e2108c53980db004101760038a7100ce15c44a4805d0282108c5398a0d01b602b44f3405d8ae225240038a71023a048c08f8a1714ea282406a89e708da0cfc04d40218ae22522003c06700ba03dc0108007027d00860108571023e282402e83711292262450680d513ce03141e58702800f03dc02e802100ce217c4308135010625240858b6d1946279c00380d501a62822085c86110be019c010805d01ee04d4041855303ba2e340ed820c8107020c5428be481ef00842b88a6d00ce01740a0811f14120484534810f167e050c4bf835100420dc44308949131201fc06a89e708da1e4c1998a6112a207cc53c8bb309922eb4314405d8042217c430810713ce01742028a75020e180c1da80b90be503d62028a7480bb00840818a17020e279c07a894901b629cc20e8a75084a017404dc3df14dd0176430802110be042c2a280f5129201fc08389e70206285c04d80fb14da0d441a08bc700ba297c106878b0eda29a207ac571004102b60168b46804300845354037806e1c0a053ca73141a036c61f89e6812f051457c86b30e8d025603d8a19008d0086033802105ca0bfc01f8948804327340a68021029e252419e876d012e06e43d2856f0b6e0b1420885d505660aec0dc87a50ace29a40a7885f10c202540fc81cd0a890256534807b0b82045c0898094812f1db4534814f00f6019c04b80fb0eb6159c1128c5703da080c2e081170226282450b80a70159025e3b68a69029e252419e807b00ce03d42eb822503da170404b8117022629d450482ad142d03d6162841112b100860a6894914c227340c0833d0ad6176c07b80210d3e06e40de8a1b01ea29e20c0cbad030229b20a6c9cd029a00ac50d81a714ee1104536833d00460b0416c85c3171606020d3c067007e0c545398b9314d905c62c280de829f0d541a98a790f6629d20a6c06700710446033803e81cb0cf41ba875a80cf022c4a4811114e6019c50680db01c90446088806b0299051e18d87028223019c034806b012629c453a8c81139a051c033806900d632044e6809114c2053c033806900d6024c5388c81139a022c4a48353022201d450c80f6829f06e40e081bd14361f7c52f4147867a29aa088c09314e229b41738a6a81eb083c52f40e58c62279a04aca17024e2822043c7e90fce151203ccb730f9e0e72039c521154101861f38a99120d013e27684b9089214b401e83330972) (q (ReplayFast.packedGroup 6 0x3943c8830f0f1213f427f80b704da1d62072c70304e60392023c01909fa13ec4488773008e230c24c830f117e06bc0c88006835f150429c853f028a036c16c40478032067444840198032011a072c0e5035e2dfc3bf41af85d60be43bd4019803209ca0a2c031069d024627e84fb09fe05ac39587428033150429c84ff0a7e0064062807b056a0b7c16c407b81221e3a00cc047040a06bc07d809109f630741318947028a0064462807b0f62134c60b818d182a001a03dc4fb04c601ec15588be80f71044172830f083a1c5c45d807b11650aae2a085390a7e036406d87fb187e0b62102c4fb09fe0ad415541af89f613fc5c283130ae2081415a81af117d081627d826318be316c2f888be808f13ec61a8205008d0aae09d81af18f5081615488c2808f13ec04884fd008e1afc102822909f6136c27185410a7213fc29f82b505561cdc05c82d9043b30fc12c404789f6024427e85410a7213fc29f8047040a08a415a88370e6e2ed421d420589f6081410e8263085d011e0488046844b11d45f8404789fa137c26d84fb18ae20e4112842b008e2fc2220c4fb0e4503a63a480e8887720ac05c82d8885f136c2718c4e885713f427d88c688531afc3e54425905621a2203c2870c7105561198154871b14b41c64085810a14aa067c497019d0da61b48406881b0714588412f867e04bc3124403894617fa1f9c2a905b62e821bbcbf7113d03e60ba80f886cf233c1dd8cd68563135409f42af86ce0192148c569168909c6493891f0a8e248a0e6c491160104be2b485fe80f32d6426b85e280470bdc3814013802614b427e84330a1a08cc27c807900460416097869480470ddc009850d004604141388433108a0aa428782630e0607343928ac5084617da138c291002610cc4228165055209c402083f480f301e407b829186ee16642868013020a143c13181cc80f303dc28680130a5a13f4219823309f201e402f42718d36207a0e6c50f07e504160e68c9481ef1434219801309fa08cc13d84b9004614b427c8377056200f407b814b04e20a4c1488afb020a2d0c61b834a84e309ec1198271081a26ca097c16f0da503de01e823304f60cfc1548703025e03dc33983ff055d03de07b8726825f04bc33b42b186ee1c0c00984fd00be0ddc25c850f05621c942bf84028563017c00984fd0a5a0ddc25c827b0a1e304420182630561100e1e98c24878723b407b899c85631dc4210882680470ee4219833f0c4a1694011884502ca133a011c3770561004e0d084b708660cfc31285a50026311c5fb40138342008c01e868d02ce004c1e186d483430cfc31285a500be05945fb86da8047004c19f86250b4a068402f81650045013e02789bc845b0b7c5fd41a1896e10cc6238013067e18942d2802397ee1a62009c433067e18942d2884502ca004c01182430166022419f86250b4a05945fb82a914ca1092011c433108a05bc0098165067e18942d28695045a013c19f86250b4a2fdc32f889f0552207a009c013086621140b7833f0c4a16940b2850d0c5616541548695045a000c01182170341008e14184b90866008c5ca81e7134e007463e8478804700f42368022845b10cc27e850d045a13e2009c377067e18942d28433108a0594287842916e61f3c1168ccd00262ef40c284b70a1a2dcc3e8804d086613f41da84ef10122d446608367071e11fc2014429838a0cfc31285a5086621140b28bf714ca0f243ee422d89ee08b465b44258cbe207a0e6c233051609e40e6440d986e0d22201c08904c6333439743fb8d921b7212ec25d18ae1eea1bbc377091a25e41fd836716f10fee219848d08d627221f9c70307f6126444683f287f7143464a8c110ee206f441343f38e061b0c2868c951362088c0b38a29182226521f3c50d0fe10f7e5578bcd15710f062b9849480e701cc551439d848614bc2d4860706b1053e0a78962871b09f462e438b80be33346178844870f02e42f042ef85de1c0a1bac2e90e050d8613a898c86bf333c24941c7838e0c64381435b8fc61d6406c87c686b311f4646435588ae1d4a1a9c2450c990d0606284ff0af10cfe1548c0484e314b427c827111ae02be057839c85cf0b9c381428f8a5a09e43ff428d851a0a3a19bcc4313710c8e54481e2860f12ec5d44275988207aa11dc013047609d2180cb5702f10b862988b590b5a08bc12181670d1d0b6e34e8cd685b31f5c3ec854484af054412b42cd86021c0a104c209096e0602163c3c10e0509de0b58276858b15c431f81ea85872c9c2e7426d976a20aa0fec16b193d042e4a7894b06060bdc53d405b84fe14f42a1853716c2050c0fe83cd00b60f2c3928423021508562fb8702821709fc085870283fb0edc29e85370a862d84136805b8a7a150c29b8b6104f609fc0a1805b042a07f41e583cd0e060b0c048803f02150b0e0a183cd079616040f081b700122cf408541fd842a016c29e85430a6e2d8413f8581028609ec2148515012200240fe421580b614f42a1853716c209fc2c0814304f6108c20f85150b1a00240db8c1d03c102163348bfc80b714f42a1853716c209fc2c08a2502860214640855b02420b0c1c5805b176e0b8c02a83310589016e042805b04290b1613f853d0a8614dc5b08343037a1452161c27f0a7a150c29b8b6102860f341db8515175211b213bc1670d61) (ReplayFast.packedGroup 6 0x22dc1e7850b09de13dc35583430a760a8426140a3802e01f40b4818b01460ed427484ef09e613dc3558b51068a124c0ba8467068e2c3463187a902c6014c0a040a3802e062c0b4807d098622a42868461068e2c340ba8235031a057459c831909de028a0c6c18b00fa05a426188a902ea0d1c251839f06660b9418a8b6d068a1ea4202836b0eea0cc415f82e301f6063419f8cc70d7e293c4a089cb10920b5a0c6c6250c4e16943bc82b08317130c454808282d305a418d80290f5200e20b4c017076a13a427784f70d560d142b8831a82c30e546638b0e828f1a045f6867c828b0cfc31284b30bfe19f40b483be823713dc4ec859a822f1c243b08b4e81e718c40c780d281d332a438840e594fa23fc17a830d12d503562858524819b0f4438c40c3873e02e414840b7878a1c0a05ac1670432070c58b40a58082201a048c2d10e05022e248850b1601021e154826512862dba040c1530f9e03ca03fc0170c3901f60e08c6e80330ed40b0852d04661bec218866d0aa9005e00b84fd0a8214fc00c802b02ea1ef40a980c28033006403f87328033005c60d853f0032150403e81eb00fe13f427d842880ff005c045801909fa150429f808700fe0aa4162857108aa0d2c1898311121901fe593801680fb15c400b404785f61c0a00bc09100fa005c023807f014a02d43c287670ed607c404084fd02ea06e42298947052e23545ef859f043502d600c84fd176a114c27d84ff0b420644438800710ae09b413187cd01aa1fcc1538c4910ce21ac431887506a207fc08d89be814b024400c801700fa011c451887d10b622642298019113a07fc11085d28123005c023801909fa13ec048817502a630dc0dc87bd002a0294451885b0f5a226406687a5067a22ac2e3889c814b02440a987bd002a13f40ba81b9186e005c02384fb014a06740c888710f4e219c43c87a5067a171c43540a5808e024461b81530f7a005427e81750372005c27d87850ece1d543bd80cd0f4a0cf43c885c70efd024600b807f80fe024405b87628123065c4e0407f80321dbc052883480fb005c00c84fd09f6124c5f882050f21005e00c84fd09f6005c2498bf110ca1e444558195003213f42a0853f02a20be200bc4fd002e05d403e82770ec501f627d84fd002e020c14b817500fe01f42298047016a119c24c80e505ca024447840e58032011c2d0845309fa137c26d84fb08de12641728319077203940cb885281cb07d40cb8841107e07fc4d685d3175a15742ed821b0d3e0dec25a80e4802f01fc03e8453008e13f427d80170f22119c24c87950f0a07d4172877f01021dec18c81ff135a0ee45d685db0d3e0dec25680e586761004414401780fe01f402384fd09f6005c47888f708ce126447c82e5032e22d44208257048e092c46d87b9119a201419e811712a1005e03e8047002e119c05ac6b9028d005e0dc807f08a6011c27e84df09b613ec237849905ca024400b88eb03fe17345e487a5032e1f0c12b8852802f006402385a100fe114c27e85410a7214fc0cb80b5106e22cc12b81450f62005c16c40b5837213f4123824b01ca1fbc4008257028a1e743e38017816a005a072c4fd01ca20ec464825710461ed2072c1f5022e151c4a889a9135a0ff44728333057e0cac46e40918032168448488e103ea26b445d82470496234c08b880a80ff01f42298047003222ac451876f08ce01fc44e88af05e62244123824b112a1fe41008117135a226203ec047003213f429f80911146039412b8899069601f43d640e5803202443b7819b106902460ce80470f0a13f429f81990ec6095c1a587550ef601f619e82a9088101de1d483a510d9011e03b804704262fca023c04708f613f426f84db09f611bc5f84077808e11ec27e84df09b613ec112404780fa01dc1878791008e00640d7407780fa011c27d807706ca0e0407281c5198e024442640e5808e039203bc04700ee0396175884a80ef0394023801900ee03a40cb80a481d3006405b8834814b063442d4077808e01f403b80e50316084400c85410a7e078c05284fd09f614fc0908c8101d21afa0c5c09311610396023876300321dbc4e08077048e1dca03ec4fd09f6062c03e407780ee03943c8830f04e5039603b801901ca0aac187819711550aae03b818b89f613fc21183d281cb01dc02384fd09f62f5c4284077808e01dc3b180a5109502de0c8882e814b006441a8191105e036441b824b0fdd01de072801905d601dc3b787910eee062c3b384670f2a02942a3878c814b107c0484077803201dc0cb889c80ef039415582eb00320c7403b8197113101de17284530032065c44a818d1122216c23388af060601dc05280b70fa50c0e1008019135a045c12587f885d700643c48197114d0aae27e84fb00fb01f424c890c80fb1c0c596870306060bdc46d4077803201f403b87ac81cb011c00c80e50f2206be4558195832e2142072c4fd09f6124a066c019032a064c3b74047808e039423d831d09f613fc21183d6810f13ec27f8980808f011c2a085390a7e06bc06682ab010e0354409824b05d50be6599817485d70064102c20511550aae00c88ab09fa30ec102c19110f1033607284fd09fe0c3c5da82051056033406a835a840b13f427f826d008e08143e380190fa6092c0c887cc840b13f45da80e5061e30f406d880e835f)))) (q (q (ReplayFast.packedGroup 6 0x39625c827b0a5a15545b340c18a5a0ce436c80c10aaa26ec0a140c18db20ce4005810504f6206c64881a301c201860fb80610e46089c1f2406183ee08cc19f86230c4e2bf40308cad064a1c82030c1f70c921c7200cc10504f6006440d828b10ca052c27383b0809b1c0c07285f7009a0f6a00cc4b9020a051c13d82330d7600640f580610ae2098c106406186721c0c013820d120e14840604019897204540d4827b0a5a1e0c3d7801906721c0c0ea854f080a07dc386851d0615006625c8105022a06a43d782170466051c13d86bb0d2a14b403080191851018602f89d100c21b6443981c880c3125c1138060822b09ec6498114828f12e413d823302de06ac630881b030505160ae852d04f630a46118cb50a3e04aa082c2330a5a041437d40358e0605ac16780350af624ea01ac16b0e0612141678a51006a05ac38182cf087e077c51c410b88c611a400d40358e0600d40b582cf021505060d38b5f0931042e085893a80d301a400481b08217292c17b8a4c800b00142e640c1821620f406087290f6e0ba4151409f873210e404f40cf8026033a09ec00b019d005e00b83228273005c3cf4131802e10f208dc01702bd044e00b863681f3005c09c40f3802e06ea078c0170df102fe00b8604817b005c2bf40ab802e2f02051c017081d027e00b824e8107005c58a407d802e193a035c0170f35015600b87ea809b005c2104039802e1df2019c01702ad00be00b8426805b005c2a2401b802e13e2007ccad0cc9002e00d800f00160e0c0a1401b8016006c19c826300a9006e026800f00160e0c1c2837101062fbc1e780bf007230fc251801b09aa0ffc1f48418803710140ba81f71282295c06c8a0480170134007838306e21b2c017800b076e006c0208c1b02ea101401686bf198e250452b80d9187e2812016c33f0c4a169415883c70bf5006e059817500360aa401684d5098a0ffc1c8402d880a07dc0e28a568037051c38986bf1689002e365802f009a003c1c1837d06e20ee40058147003608cc1a382790996128c5f88ba10065006e01687130bf612ca005c00b001e0c3c017804d07060df400d402d805a0fa45e783e9198e18ca016c2b10b5a18bc19f874c8037010436584a30036130c019833f005a18942d282b0806710140ba86bf198e089c52d402d87d20e5200dc1ed07ce1d844d7400b809a00bc0ba800f0f421c2418786cb07060df4005802d076a13cc1f38bf10315002e026802f02ea003c3d087090d960e0c0a3830f07720dc4019801b00162fc407c814503ee22b2005c04d001e1e8401781750066006c1c2837d051a002c187806b175609743e8406b8a1a087200dc3af016601340178175001e1e8438486cb0706051c00d834709460e541704059848a2eaa00dc04d005e05d400787a10e120e0c1c2837d051a002c3a5830f00d6006c02c406b802e25fc126405982ea24d2017c00f00d601640178b13061e1222035c8f5061e30c202cc00f070a0df4146804d02e61f3c0a887ed061e0574565811f01550156454800f03ba0c3c0ae811311e9013625d800f07060e7c19982e5009a01543d083cf061e098c0ee8059028603ec02b806b17e225cc5578ab913aa0b04288406b83da01ac4cb88a480d711c43c14059802e15543f5405580b22ce4499404d897609fc02a804d02ba13bc4be806b00ae0f7415d827480d701540268059860e145202ac4bb001e0df41c28c9101e2206c0d481ab0c1e03b41718b491315013600787a100b20e0c02681f700ae09fc25d840503f60cdc00b86190f0d0136007838303ee005c00783830d9601641dc830f04fe12ec1c2837d051a0b8c3a5897d00fa1014026878703d501360358781001e0e0c365805907720c3c13f838506fa0a34171874b12fa01f402a811b1316027c0518bf10a1a0132035c00f07061b2c02c83b9061e09fc25d838506fa0a34171874b12fa01f41b883b5028e10141c9839b017a331c0358321069201544c581ed17e2180205ec40505520cfc31685fd03ee296420a873880fb186c1da8405072613a4279807d055207dc051c2b9159101f620281470976331c03583210692095c23a84c306a901660078437043e1a540ae830f05720772007c00f09760d2c02a84dd15ba0b8c02c406b87c217bc2f686270bf20cfc330874c80b314541e58b3f0661014e1da8cc1135d013613f828d12fa096412f82b7181e08aa007c017001e050402688a9096e20c45a8833100e201bc0798053121e2db41da84ef0c062b2c14f826280a712dc6678b6f017a0162026c00f00d6050403e804d06620c6c038847b0926020c0ba8347031606cc3848235159901360a080a300fa0d140b1816908f605841b7839b0106062c0268053051a2bdc09e813101a5062e2518147072a1afc11e875082d3058c1a287c900d60504051831f02c20ee41d584a300fa2bdc029814703b615641ca863b16aa331c2fe84170561058e035814109260c6a0b0cb6d0769003e4128b6d002e0e64005800f00d60504051834b10620d1429a82c906520c6c249850d08f2093c352824504ba020a035c14100fa15c41a58831068a12a42a1832100d615c41a2833118362092035c57100e201ac01c8009005206c41da808310360e4c4ff814702c105065f788b7073205040148571007231e41a24141879e0c62051c0170146) (q (ReplayFast.packedGroup 6 0x25bc5568097156901b603685a6813f0a04016405381a2122c247850916be15445e58521164e03dc2e880cb02ea0c142e889530f46046404989110e120af404f80530156045a07bc48f164e2d7c07ac5210299034624780d101d32c9c07e40d189de14840ae40cf9666054411540c181822acc040896a81830bbc011896c817b2aac4b680971565003e09d82df179604ec007408597960212052c2e505b9025e1768702812b0bfc3814089890a1c0a043c2fd0e050206184870280c314b40304067862e0bc4381405f8dba1354443403380660c02007c00f0511013e0078746808313043a7401b8a5a08cc00d4039804e1a241b040138d820864376400f8296004c0a58039001e0e2c0b2804f0082143c09e833f0c4a169409f862706ee1de2020c039001e0e7c027854d009a0102007c03900ce013c0a5850f001e206c02f81ab0d2a02240ae800b07b5003e007833f0c4a169401c804f02960aa40a28165027e055c05e8a630485003e19f862315fa013c007808700be0cfc31285a50c4e12bc3bc8167027d017e033814b0466206c13c8c910516194c326812504be139c0408844801f140c19f862315fa00e41cf804f02960aa42a68145038a26ac0b28885009a003a01cc14b0026019c04a881b04f214b402f814b0a1e219406282df112602940688097096e139c21a82371862125c2b9803901ea0acc5f2893e814b0b7c19f86250b4a2f7204bc50f028e034204ac095067e189402f85a5045a1b5204ac04f0ad21a7202fc14b009e15a40e283f300be010401e80f701130cfc3118afd0c4a184c5be81350e89017e19f86250b4a15a401e805f02ca0ddc2ff40878cae332c32d40678a1e013c0a585550112021c04a809700ce0e5204bc4b900be059419f8625110617fc02a8662812b12e42878555067e18942d28627007a017c0b2812f02521de409f408781120cfc31285a5009e052c0528095095a1b143728087007a025c37340a581120cfc31285a5009e052c04a80a5007a02f602f816506ed029619f862f0b7e025c14d814b009e022404a8104812f052c0278089012a025c42783f10db902562878555067e188c57e854d04f603dc0268095095a143c2968555014a15cc38d40a5873e0aa41dd85730785025625680f10ac6332c38d4089809e0294349808906ce335c588809514ca0104257865c812b0aa404a849b0b5d022605280890d3502960a582a9009e2f6c05e833f0c4618942d28503018215a41da839307ea073c05240c182960aa45ed80bd00be059419f86250b4a2ef205ec04f0ad20226091814a80cf048c2b4404f8552140c060804f00ce1a6c1ec4067809e052c06084b700ce022430b82488113052c044811480cf052c2878c01009e03040a580d1096e09245f288ef108a05140338089809e03041548c050c4a16940a58089048605940b380d1051e2e6a044c0cf0182052c05982df011202f2067c04f0182052c1548bdb0d360b6c0a28111011102f629782a90815013e0a584b9019e02f40a580cf009e017c0b280c10552301431285a506ee017c0b28671103d033e06080cf01d2043c36d80978552301431285b10b4a27ec11780970cd5043e0a582a9180a18bc2df86250b4a043c0a58105913e048c36a40e98296030406782a9180a18942d280e9160a0412087c08705361b9a082c667010e19d2074c5030552302c60286250b622ffc335866718aa09ac04a85af0746127413340cf82960064060840d0cf503060a580c1019e03a43818105003203dc5be82a9180a188c57e86250c2606d409a8720820b06840a540f7820a03da074c0cf02961b64060805f02ca140c15481c502da2df4074810f152a0062087c99b179d033e08780c1829600f425b82a9018209241c1813b0ae20c641dc86e917d61ad2060c14b007a033c25b82a9180a058409580bd02c603045f486e681830aa4602862f0b7e0304613869282c700f435a41618552052c287870102d904ae53280c10da9043e0a582a9180a189c02f869b02ca05b40878a030d41043e34d82a9180a189c2818c0b14062fa41e485e50dc9019e0a584c30a1e088c131812b021e019c05c8c2a82bf18441da4157980a1d7c312414b8a9a1d0204bc09704d10516287814501a1021e5fb8165010d051e1af844a828b12dc0058b228247002c08ac4b70a1e31a42be87030552004c24b826307bd033e287800b019d021e043805e81cb203400d40e184621362060c3eb072902866678b6f02ba148409540578f2e0d5c091404b80ae14d4140804b03d615c402b85350502012c0f18c1f064e165a025c53500ae012c140852d014230840048c84814315c41bc4057982203f4140829701420a9c2bb801d056a015c38180c116f62a02060c2b50502007429a852d04ea079c63287c510d1015e0dc859703e62f4c02b832d094e0d342ec8ba480af14b40058057114a319421240a182ca00f405080c1054e0072060c2e50a6a14b4196832f06d616cc0388897057e18845c8890f0b22164c2c740a18a5a04ec1c485cb07f62fdc2d6862f04c20cfc1b9406189e205ec440404d8e82006639384b904f614b408280190182013440d81cb192207e40d1849701c21bd441080a1136e0182026c105097209ec29680e518ba098c3928497009903963818105028e1a5420281f701ca05141c487250d4d) (ReplayFast.packedGroup 6 0x20643a240298202104c39686dd00720ea403b8081029200a437e80c880732aa401c8ab0811b00cc0b7408193f200e44f9406d8066018c096403b826e036c01081010056036429e85330a76018c32280eb0a02005a010c13701b200cc01d802080c7020403181b50382039a031c08100c604dc06c853d0a76036c019806d019d018e09b80db0066219403181190041020609b803301b2036c011853b0a7a02044328119004206d40e0818313860302040c1e903ce30440da81c1138621740068119010101b60808020808f001c053809b08b623f201cc45b0e8900ae08c81468043008c0108389001a0bbc0238aa880430084011802b004e0bbc1ba800d151a023c1c781bb06c61eaa015c02100462aa4023857b001900860108023805604d40a380d9023214ec0368023001a2da40654023826a036429e853b028e04640d980231526009c01c8a4103d605ac0e5406d8056051c08c813501b200ee0e081af001a02540468689004e05da015c1f31586190c0368123012e2b1c0158a8b06d2127c55d402b95262194003803b0e1e239c0c9802b02a62b14080817883e707cc2ee403b8e1e00ec47341f389861304563410b826e036a04bc06d102102560408023955a02544b74021804625ac0108aa880470dd4011896880e7042c0f98073029d020604082ef12d501ce04b807280bf12cc02f41f386ea00844b0410b92be2a740118a9e81a3091408540018002160a027c0d1009d004e000801281ab035402741cd839a013a042c085009d07c61c6804e829f053c02741ef80020a920f6c0010ed1078e000840880e701cc02741df800221fa0eec0010d0d06f600081bc820700040814177800205da0edc04f000211620e7c0010cd1072e00086588393000414a41c58002177a0e1c0010e7d05660008158838300043e041bb80021f920dac001183906ce43d804e8363000438541af800222220d6c0010c2906ae00089e48353000451141a7800228920d2c001139d068e00081ac834300044e2419b8672013a0cac991009d0646000858c831f0004445418d800216020c5c0010d21060e0008b5a82f7000454c417397fa013a0b8c00117f105be0008b7482db000458e41699602013a0b2c1ef009d058e0008ca482c300043fa415f98ba013a0adc00117a9055e00088e282a300043c1414b8eae013a0a3c6e1009d05161e8804e8287148c027413f8a3a013a09ec54f009d04ee28c804e826f142c02741358a12013a097c3cf009d04ae00086e6824f0004371412580021baa091c00104510486245804e8233123c02741178002088a080c491009d03a6290804e81b714a402740d98a4e013a066c51f009d031e1e6804e817b000460c40b78002175203dc00100f502860018672813f0004374408b8002040201cc03902e9018616380b70e59003600680610179003602780010116047c030896d024e30fc06989f501b62af41e8814310fe1754548804f000201844b689f501b62af41e8800d0a260352006c04f001a018404f408b8002013c030896d1422082c06c8abd07a20f3c43f85d5018e2a44045809f891e0624661408b809e0004030896d1422036455e83d10baa2a440ce8ac080c3013c45e8b27019a00040278b27183615c40a1887f163a2dd4385812101aa123c0ad40338e32013a018c001009e142401983af08b100660ae804f00020f340a14003809e00041f786e700c21cb42a780c505be08fc36a80190e62000c28d89dd00fe1ab200cc04f00021b9c11f86d50a9e022c00c803700610186208800e80a708fc36a404380021ff2018c20900fe1ff4111891a8033000437380190e221ab40b38042801f00040a1400382d60b7c5a24001809e098407480b9009e003c35b804f001e00c400180c516be014c0dc827f11360c3c18a89f5123a27cc4f88823000201844f0816b0e810186027800300620314030855114622f0c003819113d5014e0018031018a05d413b89e0801f013c0188003018a2d7c1ea800f00a61e8405089f080c3013c018800305be031431e8b2700a700dc48e404b8a0e1d12001c04f039600c409d8569022e1b54001804f006204ec2b48117113611ec025871100a6083c3984053809e226c09b8b5f0d6e23ec029404b809e226c23d850b006204ec2b482810aa2012c3568b37034a1cc40308572800704ec36e813b009e00c4396856916be0ee42a880b9022a2fec001809f16aa12a42ac4117809e2d7c1dc85510172045403c8003022d014e01b804f00a600c409d856916be0ee44b681150e5a08e438840e980621c9a029c04f16be014c187889a814327cc17389f480a7013c0188b5f02760f52025c04f0aa2012c0414031809e2d7c1e78b27009e04645af8521079e05340278b5f0232148401880530406013c5af81190a420f3c07e8bcb0062014c2a88495071228ec6144031809e2d7c08c8521079e05340278b5f075e046402980e9079e2f2c2a884950712028410f803102bd03a602780e91135021e2ba859d010e172a07ac0f1071103a6027828116be0f3c5e585510a42014c07480f507820e2207ac04f16be0f3c59380f481d3013c5af83cf01d1046644d804e822f12a404f411581720e1c0b841018202050a088c04f06720e2207bc05b01ed043e0b586de820b22e402740f7809e153c5e583cd02ba071c270873a8197))) (q (ReplayFast.packedGroup 6 0x12c01a816b0e9d00d6260810f02d6152c0924031805e066c008814b001604bc1db80b3174600c444386df0eba2d12018c52f07da090c2d4860700621b3c1ac86cc806300c41ac871e806308fc093402f826e001c0b9802c800f00540ae8015007200440008b1b012600b400381ed031a063c565818900121452003c4ef005a000400a8011000e06540824007802a00e408b847b0af606ec003402d838600e2008c01f027a14ec008802d001606040e182cc805b00b43a0801f027a14ec008819b03ca0444166402d82d6004438a84b1076e02cc1f68b44800f01cc003401f827e001a00bc13b000d0056074800680230334003400d80061952000c0070002003408c8b2701d2071a000c007000200340748015009e0464593813f08f6005c04188330021005e0038001001a04640e180e9164e11ec03d807301ee06ea00ac007001a0464000804f01d21a5c09f8389055e2f9c0c880ab1676289c068888f076d0006003800d0242046400a847b01d22c9c0a08073002e01941b18389003e0abc000802d00860a0c01787310e2200dc01a81d112ad00b6003811901d200dc1638982802f0b4c38f81d70e610056003800d0232070c1bf8001002a20cc5938007023203a400b401f800e046407485cf0b3a0dd42d94015800e003408c8b27024204fc04181ab003e120c1984001800e003408c81c30d2e2c9c09f80e9031e0314000400d801a0054211802d025e070a016c007006200fc0068015084615a406681e3005a03c40ef8371077202dc20d85f50bf222942014031800e003400a84230ad203340f1802d01e2077c01f85f5016e229402f402d801a005421181c4802b001c023825309e600fc00a803b0062003c09a84a300b214dc0728569005a027a023c007001a00ec0ef8157002a00c40238059007e003c13e81090a6e028c0ed8569008a21bc34d8049005a062c0614047826a242a018c03b001e00c4022c31b004100c62b88c1b02da0474086402d8376335200ac007001a033401d800f006214b41418233002a022c60d802d11e62d0c05b824703a2241a00ac007001a00ec00780310466011c14180cd017e14b407d815703be00b40b181dd098e04745f080ef02da01d4202832d000e08cc0dc845307ce11cc26882470496005413781d100ae01743ed804500a2151c42381991345011610087bf0b82159c2a3804513a501460ce8197089a02b452a8a590132294a023c1070206058a018c00d0076003c141815703be00fc023812f164e021c05b84c700620eac0db81e1020e040c02881a901620f9a023c03b001e2b7401f8047009304ac3a086d502d61582023c00d007600fc1dc8569174602e403c403b826a00ea01fc03f02ae2de201fc007007e10cc006813502d22c9c633804704fa0d4c4e44047826a02140b48c67013e045c1dc8037008e335c019859719aa046c2cc89551662266a023c0370172037c2c285870b4a16f46138b9a807f003409a800f03c600ee0b48039964e0082019c2190d5900360198135028604f4007800d063900ce09b8143027a070c033402b800e09f41a94001800e04640008117002f11ec008c1bb00e500060038119027e000400881a700ca0082000c017010612ec007818d02be01fc0d1805b074e009400080371241000642c82870001009616380a0802f173c601858a8023001c01583b70506046409b80110072005c296823303e20344035825f004204e4019803b004a074c086403b806e210a019c2c70e4d005e0158119007200441418137002e00cc51384f504be00840f780648073046415780208067001c0908187030a034405e85351665005e0998283026e06840b08c0f04be13c40af81d105590046141802b00660434277815f076e046409080af004200442418159055e2c6c0f08025006e09c40ec801701ae0dd4498403380560a0c277815f09ee046408181d31686008403281ef02e20e9a015c11903860082014c1cb07f208fc36f80290c7202a407f4029827a12a402a402780f6009c0628003031a0fe414e85bf0a6204f42548055034605c44f64027818a009a011c007018a073c0dc82df013e003c08b82190046009e0ba827713bd008e0dc81cd006e246c0138b3d007e1c9403481be8043001c0e380e90091006e00381c701d20c6a003c01b000e0514593801b000e0514010401b801e001c00d8022804306f40a6401b8036046406a853d0042047c0d640218052006c08c8021026e13ac12c4021805600a401080fd00362fcc6318187006500ae01481370056027412a802101fa318c089402b80360084233802a806704dc12a809d022500ae18d82148053008400d802902320c6c0e480070526056a014c007004706f40a680218036003c5938119001a035200dc73d0e8a130402580070772090200bc99312ee151c4c7400d8ae2306c0d840078042042c080800702ea045c13b81bb1451001e003806f026e036c0108101005603642998063001a07bc119813104b5003609b80d9000e070403880db0042040429e85330a76018c5dc850101e6005a003c00d036a018c00381c702a2081c12a816501a5003603180210056001c00d80470e89001e00d806d004204dc06d8313000e003200dc021005605ec01d4007804204dc06d802b01b214cc019802300c6001c04680e30f3201f400d87070052) (q (ReplayFast.packedGroup 5 0x1bf4310400f9746003c1f580070e61003e20385ff0c6a1b7c32381548013001c004800d002e114c1638061164e003c0ca8c2b0da1003e003801700490026003800b002a003400b8037001e2c9c2e78195018a248405c8008801f003400780170016005401e8b270712071a001c0fb001e001c00280fb018a006c00180bb0052009a00dc00701f6000c05d801a80230b1c008401b802e002c00a845309820b1c2618a00801b001c00680230d69004601b801a801b0034260845300220074005801708f600545f182c7005d0076008800d000a072c05c82770de10046008800d0982002c00a847b002e114c1638037037600aa008c005024900360038011001a1b5400f800702561304002845310ee05d4354811700661a8a008c00702560a1c37b86ac801b003400e8011000e336200ec007090d0046003812b0982141c42a86d50d5a09f41198010801b001c3884005800e0014006847d02d61c4425883ed0479003600f8005098211f40b5800d0012020c1d984a1050a0c8400e400d803e001c002812b0982141c0b58855006203e40064031800e04ac2dd868a800b02e4002401f803e002a002c03908fa05ac23b842d006200d40fe844505960b541d082430b46141c0708004807305ac1ce4035806211f40b58477085a00d422282cb05aa17a412185ab0bce0eb41cb80058c8e1834260854908ba117c1ae817f000a029201ac6090c16179c2d68c38806311f4216809106d900be01b802b805605ec57289a080572a9419a814e8043125400540198232002a00bc1010017001c00580b90e4d00461f680b48017027c008800b0e790046008813702d20b1c01b801b003200ac00b86db17f606ec40e4017822e04f409b81690042005a015c00700461972010cb2710ee00ac0ba8906802f1a6c00b4019802204dc0b482c7006e04f400c852d00fe09ec0af81d5095201e41fb871f164e0224048898680370fe408a4019847e1b6a00bc3eb00f10046003800b0e5a04f409b816902860ee401b801100a6001c09e807f009a0b4c04488ca8023001c09b80430d5a059c1218af30b5216ac2d286d50b2a161c2dc8233033e037414c817d07c5003600380230019002e00583bd0cfd002e003872680130284003c02f002200240058007018e04bc07a8020800f001c0ae400b800e0062004cb71000f001c017801109d213dc0b98143025e0ebc007816301ea03b40b68044800f001c00a83b71836006c00a800702ba0e641cd84f3076e005c005819b005e14b40088093034a00c4004823b097a04a41a04031802a0edc04981a502ba13dc017888f03da0634128402f805e066c008814b0062) (ReplayFast.packedGroup 2 0x200640018744800300b4000800b0242005423d8003006e001416380110d0a0b0c59381950026045c0a74005800e1cd2000c0010041000e002800300120492001c00900060034002868308a60a0c005802109860104007801f0106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21845 : (runProg 6 (evenMask 217) (s21845,get4 s21845 0) p21845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u12 := (R (R (R (R (R Z4873 u43 43) u56 56) u76 76) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5793 u43 43) u56 56) u107 107) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21845 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6202 u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1149 7),Z7169,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u63 Z2411 63),Z3775⟩,⟨⟨(R u7 Z344 7),(R Z6456 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),(R Z7615 u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2680,Z5040⟩,⟨⟨(R u80 Z679 80),Z6672,(R u80 Z679 80),(R u80 Z679 80)⟩,Z1832,Z3018,(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z6858 u98 98),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z2061,Z3428,(R Z6004 u99 99)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6260,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1229 u84 84),Z7499,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2497,Z3854⟩,⟨⟨(R u65 Z418 65),Z6512,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1634,(R Z7714 u99 99),Z1634,Z1634⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6744,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1871,Z3117,(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6880,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,Z2138,Z3550,Z6040⟩⟩,⟨⟨⟨Z247,(R Z6374 u99 99),Z247,Z247⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7527 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2576,Z3879⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6560 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z7761 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 (R u53 Z2836 53) 63),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6803,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,Z1960,(R u126 Z3206 126),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1088,Z6898,Z1088,Z1088⟩,(R u12 Z2257 12),Z3620,Z6092⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6412 u28 28),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1427 91),(R Z7578 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2640,(R (R Z4970 u43 43) u107 107)⟩,⟨⟨Z599,(R Z6610 u98 98),Z599,Z599⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7822 u99 99),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u121 Z2952 121),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z6832 u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1997 7),Z3333,Z5968⟩,⟨⟨Z1123,(R Z7085 u28 28),Z1123,Z1123⟩,(R (R u45 Z2316 45) u61 61),Z3708,Z6152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),(R Z7217 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3782⟩,⟨⟨(R u71 Z364 71),Z6472,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1574 u27 27),Z7639,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2687 u56 56),Z5224⟩,⟨⟨(R u80 Z690 80),Z6686,(R u80 Z690 80),(R u80 Z690 80)⟩,Z1836,(R u121 Z3046 121),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6862 u98 98),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2077 u120 120),Z3443,Z6014⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7512 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2501 u110 110),Z3861⟩,⟨⟨(R u65 Z427 65),Z6524,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1639,(R (R (R Z7741 u28 28) u98 98) u99 99),Z1639,Z1639⟩,Z2772,Z5271⟩,⟨⟨(R u71 Z746 71),Z6750,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1898,Z3121,(R (R Z5759 u43 43) u107 107)⟩,⟨⟨Z1051,Z6885,Z1051,Z1051⟩,Z2151,Z3568,Z6052⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6384,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u91 Z1373 91),Z7537,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2607 u98 98),Z3883⟩,⟨⟨(R Z491 u90 90),(R Z6570 u98 98),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1704 65),(R Z7766 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5529 u56 56) u120 120)⟩,⟨⟨Z811,(R Z6808 u28 28),Z811,Z811⟩,(R (R Z1975 u98 98) u110 110),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨Z1103,Z6955,Z1103,Z1103⟩,(R u12 Z2262 12),Z3641,Z6104⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6420 u98 98),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7588 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2648,Z4981⟩,⟨⟨(R u45 Z618 45),(R Z6622 u98 98),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1820,(R Z7828 u99 99),Z1820,Z1820⟩,(R u121 Z2956 121),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z877 20),(R (R Z6840 u28 28) u98 98),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u71 Z2018 71),Z3373,Z5980⟩,⟨⟨Z1127,Z7107,Z1127,Z1127⟩,(R u62 (R u45 Z2351 45) 62),Z3715,Z6164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R Z7252 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2454,Z3801⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6494 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1590 91),(R Z7692 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2706,Z5241⟩,⟨⟨(R u7 Z716 7),Z6708,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1862,(R (R Z3092 u58 58) u64 64),(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R Z6867 u99 99),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2082 u120 120),Z3503,Z6022⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7518,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨Z436,Z6532,Z436,Z436⟩,⟨(R u80 Z1644 80),(R (R Z7747 u28 28) u98 98),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u62 Z2789 62),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u80 Z787 80),(R Z6756 u98 98),(R u80 Z787 80),(R u80 Z787 80)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6890,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R Z2183 u98 98) u110 110),Z3591,(R Z6062 u28 28)⟩⟩,⟨⟨⟨Z290,Z6394,Z290,Z290⟩,⟨(R u91 Z1384 91),(R Z7544 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2612 u98 98),Z4923⟩,⟨⟨(R u91 Z531 91),Z6580,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1726,(R (R Z7800 u98 98) u99 99),Z1726,Z1726⟩,(R u57 Z2941 57),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),Z6816,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1984 7),(R u126 Z3303 126),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨Z1109,Z6988,Z1109,Z1109⟩,Z2285,Z3647,Z6124⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6430,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1496,(R Z7592 u28 28),Z1496,Z1496⟩,Z2661,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z637,(R Z6634 u99 99),Z637,Z637⟩,⟨Z1824,Z7844,Z1824,Z1824⟩,(R u121 Z2960 121),Z5653⟩,⟨⟨Z909,(R Z6845 u28 28),Z909,Z909⟩,Z2030,Z3382,Z5988⟩,⟨⟨(R u7 Z1135 7),(R (R Z7129 u28 28) u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2360 62),Z3738,Z6180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1193 20),Z7490,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2478 u16 16) u64 64),Z3823⟩,⟨⟨(R u1 Z389 1),(R Z6502 u98 98),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7702,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2718 u84 84) u120 120),Z5258⟩,⟨⟨(R u7 Z723 7),Z6735,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1866 u98 98) u99 99),Z3106,Z5733⟩,⟨⟨(R u20 Z983 20),Z6875,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 Z2117 121),Z3524,Z6030⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6364 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),(R (R Z7523 u28 28) u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z6548 u28 28),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u80 Z1651 80),(R (R Z7752 u28 28) u99 99),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u126 Z2816 126),Z5292⟩,⟨⟨(R u80 Z799 80),Z6797,(R u80 Z799 80),(R u80 Z799 80)⟩,Z1931,(R u126 Z3200 126),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨Z1076,(R Z6894 u99 99),Z1076,Z1076⟩,Z2242,Z3615,(R Z6074 u99 99)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6404,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1390 91),Z7564,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2623,Z4931⟩,⟨⟨(R u12 Z555 12),Z6600,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1735,(R Z7810 u98 98),Z1735,Z1735⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6825,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1992 7),Z3319,Z5958⟩,⟨⟨Z1115,Z7044,Z1115,Z1115⟩,(R (R Z2292 u76 76) u107 107),Z3690,(R Z6132 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6442,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),(R Z7596 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2665 u99 99),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z6650 u99 99),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1828,(R u121 Z2964 121),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6852,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2054 u56 56),Z3390,Z5996⟩,⟨⟨(R u7 Z1143 7),(R Z7136 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2367 62),Z3759,Z6190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6204 u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1158 71),(R Z7205 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 (R u45 Z2415 45) 63),Z3776⟩,⟨⟨(R u71 Z361 71),Z6460,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z7630,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u20 Z2681 20),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u80 Z680 80),Z6680,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1833,(R u63 (R u57 Z3019 57) 63),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u91 Z954 91),(R Z6859 u98 98),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2067,Z3430,Z6008⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6264 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7500,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u80 Z2498 80),Z3858⟩,⟨⟨(R u65 Z421 65),Z6514,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1635 80),(R Z7716 u99 99),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R (R u53 Z2741 53) u61 61),Z5266⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6745,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u45 Z1876 45),Z3118,(R (R Z5750 u56 56) u120 120)⟩,⟨⟨Z1023,Z6881,Z1023,Z1023⟩,Z2143,Z3563,Z6046⟩⟩,⟨⟨⟨Z267,(R Z6376 u99 99),Z267,Z267⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7528 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2582 u58 58),Z3880⟩,⟨⟨(R Z488 u76 76),(R Z6562 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1672 1),(R Z7763 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z6804,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,(R (R Z1971 u98 98) u110 110),(R u126 Z3208 126),(R (R Z5805 u43 43) u107 107)⟩,⟨⟨(R Z1098 u30 30),Z6899,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u12 Z2258 12),Z3632,Z6098⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6414,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7581 u99 99),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2643,Z4972⟩,⟨⟨(R u45 Z606 45),(R Z6616 u98 98),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7823 u99 99),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u121 Z2953 121),Z5603⟩,⟨⟨Z859,Z6835,Z859,Z859⟩,(R u71 Z2007 71),Z3337,Z5974⟩,⟨⟨Z1124,Z7093,Z1124,Z1124⟩,(R (R u45 Z2318 45) u61 61),Z3710,Z6154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6214,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),Z7239,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2451 u109 109) u127 127),Z3783⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6476,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1580 91),(R Z7648 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2694,Z5225⟩,⟨⟨(R u80 Z692 80),Z6688,(R u80 Z692 80),(R u80 Z692 80)⟩,Z1837,(R u121 (R u91 Z3048 91) 121),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z6864 u99 99),(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2079 u120 120),Z3447,Z6016⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7513,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2507,Z3862⟩,⟨⟨(R u65 Z428 65),Z6526,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1640 80),(R (R Z7743 u28 28) u98 98),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u62 (R u53 Z2777 53) 62),Z5272⟩,⟨⟨(R u71 Z748 71),Z6751,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1920 u69 69) u117 117),Z3123,Z5768⟩,⟨⟨Z1054,Z6887,Z1054,Z1054⟩,(R Z2157 u58 58),Z3569,Z6056⟩⟩,⟨⟨⟨Z287,Z6386,Z287,Z287⟩,⟨(R u91 Z1375 91),(R (R Z7539 u98 98) u99 99),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2608,Z3884⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6572 u98 98),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1720,(R Z7767 u28 28),Z1720,Z1720⟩,(R (R Z2877 u117 117) u127 127),Z5535⟩,⟨⟨(R u1 Z814 1),(R Z6810 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1976 u98 98) u110 110),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨Z1105,Z6956,Z1105,Z1105⟩,Z2279,Z3642,Z6114⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6422 u99 99),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7589 u28 28) u98 98),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2652,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R Z620 u5 5),(R Z6626 u98 98),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1821,(R Z7830 u99 99),Z1821,Z1821⟩,(R u121 Z2957 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z6841 u28 28) u99 99),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u71 Z2019 71),Z3375,Z5982⟩,⟨⟨Z1128,(R Z7118 u28 28),Z1128,Z1128⟩,(R u62 (R u45 Z2354 45) 62),Z3733,Z6168⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6226,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1174 71),(R Z7254 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2459,Z3803⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z6496 u28 28),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1591 91),(R Z7693 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),Z6712,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1863,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5718 u43 43) u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z6868 u99 99),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2083,Z3505,Z6024⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6356,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7519,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u121 Z2535 121),Z3868⟩,⟨⟨Z440,(R (R Z6538 u28 28) u98 98),Z440,Z440⟩,⟨(R u80 Z1646 80),(R (R Z7749 u28 28) u99 99),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u62 Z2790 62),(R (R Z5280 u43 43) u107 107)⟩,⟨⟨(R u80 Z788 80),Z6793,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1924,(R u126 Z3195 126),Z5777⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6891 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2186 u98 98),Z3608,(R Z6064 u28 28)⟩⟩,⟨⟨⟨Z291,Z6398,Z291,Z291⟩,⟨(R u91 Z1387 91),(R Z7550 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2613,Z4926⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6582,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1729,(R (R Z7801 u98 98) u99 99),Z1729,Z1729⟩,(R u57 Z2945 57),(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6817,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1986 7),(R u126 Z3306 126),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z1112,Z6989,Z1112,Z1112⟩,(R Z2289 u107 107),Z3649,Z6126⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6432,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1497,(R Z7593 u28 28),Z1497,Z1497⟩,(R Z2662 u99 99),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6636 u99 99),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1825,Z7846,Z1825,Z1825⟩,(R u121 Z2961 121),(R (R Z5654 u43 43) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6846 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2041,Z3384,(R Z5990 u28 28)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7130 u28 28) u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2362 62),Z3739,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1206 u56 56),(R Z7491 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2480 u16 16) u64 64),Z3830⟩,⟨⟨(R u1 Z392 1),(R Z6504 u98 98),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7703,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u53 Z2723 53),(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R u7 Z725 7),Z6737,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1867 u98 98) u99 99),Z3114,(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z6876,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 Z2119 121),Z3530,Z6032⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6366,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z7524 u28 28) u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨(R u26 Z459 26),(R Z6550 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u80 Z1652 80),(R Z7755 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u126 Z2818 126),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u80 Z800 80),(R Z6798 u98 98),(R u80 Z800 80),(R u80 Z800 80)⟩,Z1935,(R u126 Z3201 126),(R (R Z5797 u43 43) u107 107)⟩,⟨⟨Z1077,Z6895,Z1077,Z1077⟩,Z2254,Z3616,(R Z6076 u99 99)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6406,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1391 91),Z7565,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2632,Z4932⟩,⟨⟨(R u12 Z561 12),(R (R Z6602 u98 98) u99 99),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1736,(R Z7813 u98 98),Z1736,Z1736⟩,(R u121 Z2949 121),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z6829 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1993 7),Z3322,Z5960⟩,⟨⟨Z1118,Z7082,Z1118,Z1118⟩,(R (R Z2293 u76 76) u107 107),Z3691,Z6136⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6448,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),(R (R Z7605 u98 98) u99 99),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2666,(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z652,(R Z6652 u99 99),Z652,Z652⟩,Z1829,(R u126 (R u121 Z2992 121) 126),Z5665⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6854,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2055 u56 56),Z3424,(R Z5998 u98 98)⟩,⟨⟨(R u7 Z1145 7),Z7141,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2368 62),Z3760,(R Z6194 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6206 u99 99),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1161 71),Z7212,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3778⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6464 u98 98),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1553,Z7631,Z1553,Z1553⟩,(R u20 Z2682 20),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z683,Z6682,Z683,Z683⟩,Z1834,(R u57 Z3020 57),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R u91 Z958 91),(R Z6860 u98 98),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2069,Z3433,Z6010⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6268 u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7502 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u80 Z2499 80),Z3859⟩,⟨⟨(R u65 Z422 65),Z6516,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z7729,Z1637,Z1637⟩,(R (R u53 Z2743 53) u61 61),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),Z6746,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u53 (R u45 Z1879 45) 53),Z3119,(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R u53 Z1032 53),Z6883,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2147,Z3564,Z6048⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6380,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u91 Z1369 91),(R Z7529 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2584 u58 58),Z3881⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6566 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1674 1),(R Z7764 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6805,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,(R (R Z1972 u98 98) u110 110),(R u126 (R Z3210 u110 110) 126),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z1101 u30 30),Z6900,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u12 Z2260 12),Z3633,Z6100⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6416,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1461,Z7584,Z1461,Z1461⟩,Z2644,Z4974⟩,⟨⟨(R u45 Z609 45),(R Z6618 u98 98),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1818,(R Z7824 u99 99),Z1818,Z1818⟩,(R u121 Z2954 121),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨Z864,Z6837,Z864,Z864⟩,(R u71 Z2012 71),Z3341,Z5976⟩,⟨⟨Z1125,Z7096,Z1125,Z1125⟩,(R (R u45 Z2319 45) u61 61),Z3712,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),Z7245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2452 u107 107) u127 127),Z3786⟩,⟨⟨(R u71 Z366 71),Z6484,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1584 91),(R (R Z7689 u28 28) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2695,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R Z703 u110 110),Z6694,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1838,(R u121 (R u91 Z3059 91) 121),Z5710⟩,⟨⟨(R u20 Z973 20),(R Z6865 u99 99),(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2080 u120 120),Z3456,Z6018⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6292,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z7515 u99 99),Z1235,Z1235⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨(R u65 Z430 65),Z6528,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1642 80),(R (R Z7744 u28 28) u98 98),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u62 (R u53 Z2780 53) 62),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u71 Z749 71),Z6753,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u126 (R u121 Z3157 121) 126),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨Z1060,Z6888,Z1060,Z1060⟩,(R Z2159 u58 58),Z3570,Z6058⟩⟩,⟨⟨⟨Z288,Z6390,Z288,Z288⟩,⟨(R u91 Z1376 91),(R Z7542 u98 98),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R Z2610 u98 98),Z3885⟩,⟨⟨Z493,(R Z6574 u99 99),Z493,Z493⟩,⟨Z1723,(R (R Z7798 u98 98) u99 99),Z1723,Z1723⟩,(R u57 Z2939 57),Z5536⟩,⟨⟨(R u1 Z817 1),(R Z6811 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1977,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5850 u56 56) u120 120)⟩,⟨⟨Z1106,(R Z6961 u28 28),Z1106,Z1106⟩,Z2280,Z3644,Z6118⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6424 u99 99),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,(R (R Z7590 u28 28) u99 99),Z1487,Z1487⟩,Z2657,(R (R Z4993 u43 43) u107 107)⟩,⟨⟨Z628,(R Z6628 u98 98),Z628,Z628⟩,⟨Z1822,(R Z7831 u99 99),Z1822,Z1822⟩,(R u121 Z2958 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),(R Z6843 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2023 71),Z3378,Z5984⟩,⟨⟨Z1129,Z7119,Z1129,Z1129⟩,(R u62 (R u45 Z2356 45) 62),Z3735,Z6172⟩⟩⟩,⟨⟨⟨⟨Z35,Z6232,Z35,Z35⟩,⟨(R u71 Z1175 71),Z7261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2475 u64 64),Z3805⟩,⟨⟨(R u71 Z370 71),Z6498,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1603 u127 127),(R Z7695 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),Z6713,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1864,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z980 20),Z6870,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u57 (R u45 Z2089 45) 57),Z3512,Z6026⟩⟩,⟨⟨⟨Z141,Z6358,Z141,Z141⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7520,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z6542 u28 28) u99 99),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u80 Z1649 80),(R (R Z7750 u28 28) u99 99),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u62 Z2792 62),(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 Z794 80),Z6795,(R u80 Z794 80),(R u80 Z794 80)⟩,Z1925,(R u126 Z3197 126),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6892,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R Z2187 u98 98) u110 110),Z3611,Z6066⟩⟩,⟨⟨⟨Z292,Z6400,Z292,Z292⟩,⟨(R u91 Z1388 91),Z7555,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2619,Z4927⟩,⟨⟨(R u12 Z548 12),Z6584,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1732,(R Z7808 u98 98),Z1732,Z1732⟩,(R u57 Z2946 57),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),Z6818,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1987 7),(R (R Z3315 u120 120) u127 127),Z5954⟩,⟨⟨Z1113,(R Z6999 u28 28),Z1113,Z1113⟩,(R (R Z2290 u76 76) u107 107),Z3651,Z6128⟩⟩,⟨⟨⟨Z334,Z6438,Z334,Z334⟩,⟨Z1498,(R Z7594 u28 28),Z1498,Z1498⟩,(R Z2663 u99 99),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z6644 u99 99),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1826,Z7852,Z1826,Z1826⟩,(R u121 Z2962 121),Z5656⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6847 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2052,Z3385,(R Z5992 u28 28)⟩,⟨⟨(R u7 Z1139 7),(R Z7132 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2364 62),Z3756,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1210,(R Z7494 u99 99),Z1210,Z1210⟩,(R u80 Z2487 80),Z3833⟩,⟨⟨(R u1 Z398 1),(R Z6506 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z7705 u98 98) u99 99),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u53 Z2732 53),Z5261⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6738 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R (R Z1868 u98 98) u99 99),Z3115,Z5736⟩,⟨⟨(R u20 Z989 20),Z6878,(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R Z2131 u107 107) u109 109),Z3531,Z6034⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6368,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7525 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2556 u117 117),Z3877⟩,⟨⟨Z473,(R Z6552 u28 28),Z473,Z473⟩,⟨Z1654,(R Z7759 u28 28),Z1654,Z1654⟩,(R (R Z2821 u117 117) u120 120),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u80 Z804 80),(R Z6799 u99 99),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1937,(R u126 Z3203 126),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1079,Z6896,Z1079,Z1079⟩,(R u12 Z2255 12),Z3618,Z6080⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6408,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1392 91),Z7566,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2634,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z6606 u98 98),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7818 u99 99),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u121 Z2950 121),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),Z6830,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1995 7),Z3326,Z5964⟩,⟨⟨Z1119,Z7083,Z1119,Z1119⟩,(R Z2294 u76 76),Z3696,(R Z6144 u99 99)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6450,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1536 126),(R Z7608 u98 98),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u20 Z2670 20),Z5036⟩,⟨⟨Z657,Z6656,Z657,Z657⟩,Z1830,(R u126 (R u121 Z2996 121) 126),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨Z917,(R (R Z6856 u98 98) u99 99),Z917,Z917⟩,Z2057,Z3425,(R Z6000 u98 98)⟩,⟨⟨(R u7 Z1146 7),Z7158,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2401,Z3762,(R Z6196 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6208 u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),Z7213,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2449 u107 107) u109 109),Z3780⟩,⟨⟨(R u71 Z363 71),(R Z6468 u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1557 63),Z7632,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u20 Z2686 20),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u80 Z689 80),Z6684,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1835,(R u63 (R u57 Z3029 57) 63),Z5691⟩,⟨⟨(R u91 Z961 91),(R Z6861 u98 98),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2071,Z3437,Z6012⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6272,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1232 u120 120),Z7508,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u80 Z2500 80),Z3860⟩,⟨⟨(R u65 Z424 65),Z6518,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1638 80),Z7732,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R u53 Z2744 53) u61 61),Z5270⟩,⟨⟨(R u71 Z745 71),Z6747,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u53 (R u45 Z1885 45) 53),Z3120,(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z1044 u5 5),Z6884,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2149,Z3566,Z6050⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6382,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u91 Z1372 91),(R Z7530 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2585 u58 58),Z3882⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6568 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z7765 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z5527⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z6807,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,(R Z1974 u110 110),(R u63 Z3231 63),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z1102 u30 30),(R Z6949 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u12 Z2261 12),Z3635,Z6102⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6418 u98 98),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1464,Z7586,Z1464,Z1464⟩,Z2646,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u45 Z615 45),(R Z6620 u98 98),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1819,(R Z7825 u99 99),Z1819,Z1819⟩,(R u121 Z2955 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6838,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u71 Z2013 71),Z3372,Z5978⟩,⟨⟨Z1126,(R Z7097 u28 28),Z1126,Z1126⟩,(R (R u45 Z2320 45) u61 61),Z3713,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6218,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z7246,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3799⟩,⟨⟨(R u71 Z367 71),Z6492,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1585 91),(R (R Z7690 u28 28) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z5233⟩,⟨⟨Z705,Z6700,Z705,Z705⟩,Z1861,Z3071,Z5712⟩,⟨⟨(R u20 Z974 20),(R Z6866 u99 99),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2081 u120 120),Z3501,Z6020⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7517,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u57 (R u53 Z2512 53) 57),Z3864⟩,⟨⟨(R u65 Z431 65),Z6530,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1643,(R (R Z7746 u28 28) u98 98),Z1643,Z1643⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),Z6755,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u62 Z3191 62),Z5772⟩,⟨⟨(R Z1070 u69 69),Z6889,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2166,Z3589,Z6060⟩⟩,⟨⟨⟨Z289,Z6392,Z289,Z289⟩,⟨(R u91 Z1378 91),(R Z7543 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2611 u98 98),Z3886⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z6576 u99 99),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z1724,(R (R Z7799 u98 98) u99 99),Z1724,Z1724⟩,(R u57 Z2940 57),Z5537⟩,⟨⟨(R u1 Z823 1),Z6814,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1981 7),(R u126 Z3302 126),(R (R Z5854 u56 56) u120 120)⟩,⟨⟨Z1108,Z6978,Z1108,Z1108⟩,Z2282,Z3645,Z6120⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6428,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1495,(R Z7591 u28 28),Z1495,Z1495⟩,(R Z2660 u99 99),(R (R Z5003 u43 43) u107 107)⟩,⟨⟨Z631,(R Z6632 u99 99),Z631,Z631⟩,⟨Z1823,Z7834,Z1823,Z1823⟩,(R u121 Z2959 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨Z897,(R Z6844 u28 28),Z897,Z897⟩,(R Z2024 u99 99),Z3380,Z5986⟩,⟨⟨(R u7 Z1132 7),Z7126,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u45 Z2358 45) 62),Z3737,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R Z7322 u28 28),Z1182,Z1182⟩,(R (R Z2477 u16 16) u64 64),Z3806⟩,⟨⟨Z387,Z6500,Z387,Z387⟩,⟨Z1606,(R Z7696 u28 28),Z1606,Z1606⟩,(R (R Z2717 u84 84) u120 120),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6734,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1865 u98 98) u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5723 u43 43) u107 107)⟩,⟨⟨(R u20 Z982 20),Z6874,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u57 Z2093 57),Z3519,Z6028⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z6362 u28 28),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7521,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R Z6544 u28 28) u99 99),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1650,(R (R Z7751 u28 28) u99 99),Z1650,Z1650⟩,(R u126 Z2815 126),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u80 Z798 80),(R Z6796 u28 28),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1928,(R u126 Z3199 126),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z6893 u98 98),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R (R Z2188 u98 98) u110 110),Z3613,Z6068⟩⟩,⟨⟨⟨Z293,Z6402,Z293,Z293⟩,⟨(R u91 Z1389 91),Z7561,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2620,Z4930⟩,⟨⟨(R u12 Z550 12),Z6592,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1734,(R Z7809 u98 98),Z1734,Z1734⟩,(R u57 Z2947 57),Z5549⟩,⟨⟨(R u65 Z847 65),(R Z6821 u98 98),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1990 7),Z3318,Z5956⟩,⟨⟨Z1114,Z7040,Z1114,Z1114⟩,(R (R Z2291 u76 76) u107 107),Z3689,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6440,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1499,(R Z7595 u28 28),Z1499,Z1499⟩,(R Z2664 u99 99),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z6646 u99 99),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1827,(R u121 Z2963 121),(R (R Z5660 u56 56) u120 120)⟩,⟨⟨(R Z913 u84 84),(R Z6849 u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2053 u56 56),Z3388,Z5994⟩,⟨⟨(R u7 Z1141 7),(R Z7134 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2365 62),Z3758,Z6188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6256 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,Z7497,Z1222,Z1222⟩,(R u80 Z2489 80),Z3835⟩,⟨⟨(R u65 Z415 65),(R Z6508 u99 99),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1633,(R Z7708 u98 98),Z1633,Z1633⟩,(R u53 Z2735 53),Z5262⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6739,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R Z1870 u98 98),Z3116,(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z991 20) u28 28),Z6879,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,Z2136,Z3547,Z6036⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z6370 u98 98),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7526 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2560,Z3878⟩,⟨⟨Z484,(R Z6554 u28 28),Z484,Z484⟩,⟨Z1659,(R Z7760 u28 28),Z1659,Z1659⟩,Z2825,Z5301⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z6802,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,Z1954,(R u126 Z3204 126),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨Z1082,Z6897,Z1082,Z1082⟩,Z2256,Z3619,Z6084⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6410 u28 28),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1393 91),(R Z7568 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2635,Z4968⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z6608 u98 98),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R Z1788 u3 3),(R Z7820 u99 99),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u121 Z2951 121),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z6831 u98 98),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1996 7),Z3328,Z5966⟩,⟨⟨Z1121,Z7084,Z1121,Z1121⟩,(R u45 Z2310 45),Z3707,Z6148⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6452,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R Z7614 u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u20 Z2675 20),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z6664,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,Z1831,(R u126 (R u121 Z2997 121) 126),Z5670⟩,⟨⟨(R u20 Z921 20),(R Z6857 u98 98),(R u20 Z921 20),(R u20 Z921 20)⟩,Z2058,Z3427,(R Z6002 u99 99)⟩,⟨⟨(R u7 Z1148 7),Z7168,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u63 (R u45 Z2404 45) 63),Z3763,Z6200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21845 ok21845)
