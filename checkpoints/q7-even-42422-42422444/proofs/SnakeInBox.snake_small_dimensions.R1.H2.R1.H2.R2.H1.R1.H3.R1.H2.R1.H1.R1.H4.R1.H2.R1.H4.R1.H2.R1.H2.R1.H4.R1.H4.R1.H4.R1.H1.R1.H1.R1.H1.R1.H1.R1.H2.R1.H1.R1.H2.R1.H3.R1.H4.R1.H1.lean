import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s36093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (node (lf 121506840682645) (lf 918817892505059352) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926222913568) (lf 1044909888595886088) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 6494001593950499291158) (lf 6913024067) (lf 6913024067))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 8265006124671624773776) (lf 9372062967922403770396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638077637) (lf 8191029983444245594120) (lf 15638077637) (lf 15638077637)) (node (lf 7449944145) (lf 6494001601647080685604) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879456909) (lf 102258474123275) (lf 11879456909) (lf 11879456909)) (node (lf 59926672416781) (lf 112155958018100) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 972888581998198832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349911) (lf 1117004865827602443) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824083) (lf 864793388808405050) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 8560199054298754662412) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195163))) (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 101166210834470) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777095) (lf 8560226081394077073430) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 702645113813434392) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557138469) (lf 119858310889516) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 7674584199774221926408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 828755801064947750) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 12886040640) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580123788) (lf 1144034160575987764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502292496) (lf 8781325796003048243212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153061708849987774) (lf 999906881764573252) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7969714099905612644488) (lf 139646433148939) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11585104751532957843482) (lf 918839882737614912) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909938767) (lf 6493974571253223391252) (lf 52232909938767) (lf 52232909938767)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 102265050841116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 945866985711370435) (lf 999913474338046032) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8121032807) (lf 7010555466210603302938) (lf 8121032807) (lf 8121032807))) (node (node (lf 385035) (lf 1116976279532273688) (lf 385035) (lf 385035)) (node (lf 7046750245) (lf 1116987273641623596) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710789) (lf 8560081958509419560968) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523800679) (lf 7305766428382346068006) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321931657363) (lf 17046757502) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (node (lf 119860928987282) (lf 828753600296828940) (lf 119860928987282) (lf 119860928987282)) (node (lf 3449251) (lf 1071984267011932264) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 702645110525100056) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 1144026463994544204) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621381278) (lf 828755799856988180) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 106113677910169) (lf 864776896133988380) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736550504854511622) (lf 5534689829625983565832) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8523735143) (lf 828753601639006240) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695903) (lf 1116978478555529244) (lf 1695903) (lf 1695903)) (node (lf 10994520702000933650442) (lf 864793387331960884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 7674755336560062316552) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835801273) (lf 936849888971980842) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 711652314142883974) (lf 918839882200645639) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 401453) (lf 17046683732) (lf 401453) (lf 401453)) (node (lf 12765696389844703002698) (lf 882806691430170636) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211535) (lf 1044953874765250640) (lf 3211535) (lf 3211535))) (node (node (lf 10477894764999764770828) (lf 102264782405656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200686117051) (lf 1035947767908483158) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490641) (lf 8560199058696801173524) (lf 141302345490641) (lf 141302345490641)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 121506572181645) (lf 9371864807339775852568) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 720657312494387220) (lf 106115691389089) (lf 106115691389089)) (node (lf 1900708) (lf 8560036930209727168534) (lf 1900708) (lf 1900708))) (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 15637979273) (lf 6051252706886319079432) (lf 15637979273) (lf 15637979273)) (node (lf 7315529777) (lf 8560036937906308562980) (lf 7315529777) (lf 7315529777))) (node (node (lf 14026940553) (lf 5637570571) (lf 14026940553) (lf 14026940553)) (node (lf 11068532859376786292748) (lf 1144026463994478644) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040730831) (lf 7674512144379207122956) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544365527102) (lf 1044953872617766960) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119309428007063) (lf 123154362794068) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363716796102272647188) (lf 8486421110491804434490) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 1044953870201847820) (lf 15101305037) (lf 15101305037)) (lf 3326235))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 6375596055) (lf 774704903586414620) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 999895882152001584) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608413863) (lf 6272613645666841002010) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 10201653272) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185285) (lf 139649520484396) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 6494001586253917896712) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 972874287675736102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 688139) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 112162668904506) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 7010456379322219577356) (lf 15101206733) (lf 15101206733)) (node (lf 17249067233) (lf 1044943977549987910) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269787) (lf 1117012563684425818) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 981890277923520576) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658228184424664121374) (lf 8560009907512451268628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 53328528777241) (lf 10469687324) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868503918561476612) (lf 1071978764957499486) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016103) (lf 118759605092378) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 85765396856839) (lf 1187979) (lf 1187979)) (node (lf 3288637449) (lf 9150593961442522431532) (lf 3288637449) (lf 3288637449)) (node (lf 59928820162573) (lf 909828288926007304) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712130791) (lf 972886382303821862) (lf 16712130791) (lf 16712130791))) (node (node (lf 85772108734610) (lf 864793392365174842) (lf 85772108734610) (lf 85772108734610)) (node (lf 16040452267) (lf 13690896460) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685190164) (lf 8560036924712169029644) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3178761) (lf 8560199081786545356862) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 774702702281457688) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8265123241897275113548) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 8560081965106489327636) (lf 193520556818512) (lf 193520556818512)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 106113677893785) (lf 9150503880653881835548) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035941177349128326) (lf 6493920521460625080328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 8560036935707285307424) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 11543085067) (lf 1140957193) (lf 1140957193)) (node (lf 11611234467) (lf 1035930175722176564) (lf 11611234467) (lf 11611234467)) (node (lf 990904631520952460) (lf 1044953869933412360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1121531562716496056) (lf 1044953872215113770) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1253401) (lf 105558888153099) (lf 1253401) (lf 1253401)) (node (lf 401425) (lf 16643981398) (lf 401425) (lf 401425)) (node (lf 104576584825607806998102042) (lf 118759604977676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 1071984269159415912) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 10201251864) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551866527) (lf 1144040757645852758) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961569) (lf 8560289130689348747284) (lf 123709890961569) (lf 123709890961569)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 8117414157133615939724) (lf 981868287690981400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744801) (lf 936831193717538838) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 855785094336987158) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 3422904355) (lf 1035922479140732972) (lf 3422904355) (lf 3422904355)) (node (lf 15638143113) (lf 7305631303900850290696) (lf 15638143113) (lf 15638143113)) (node (lf 1657385143260282928) (lf 8781442902787499622436) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7674638256168252833928) (lf 136348502523956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 136347495596084) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 8781316788803793485836) (lf 14966972615) (lf 14966972615)) (node (lf 141304358887615) (lf 891817192172601406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101715094446217) (lf 136348770959444) (lf 101715094446217) (lf 101715094446217)) (node (lf 16644571321) (lf 1035930175722389562) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 828744804740546580) (lf 1826911) (lf 1826911)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 12819112095) (lf 837755296490618908) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 14497022075) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365787996358) (lf 828753601236353050) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7527046286980976582794) (lf 918817895927611416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10847144907794593103878) (lf 864785692227010604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698520779) (lf 972868788104249352) (lf 14698520779) (lf 14698520779)) (node (lf 16510501042) (lf 882806693175001126) (lf 16510501042) (lf 16510501042))) (node (node (lf 46732801122323) (lf 14630469643) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 972862191302819852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248821441) (lf 999913478834339920) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 1116998268757917760) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862863) (lf 828752501322055700) (lf 140202833862863) (lf 140202833862863)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3260783) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293649) (lf 136349911810076) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758931139) (lf 6051162634893771505672) (lf 13758931139) (lf 13758931139)) (node (lf 1949866) (lf 7674755346455666966554) (lf 1949866) (lf 1949866))) (node (node (lf 1695889) (lf 10469212171) (lf 1695889) (lf 1695889)) (node (lf 1333122667527847972) (lf 13690830900) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082885) (lf 1044936277747367944) (lf 114912724082885) (lf 114912724082885)) (node (lf 1693419988264583272) (lf 8191291208715307974694) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 102260219002891) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 126457528238156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672278) (lf 7453250294686092181516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326217) (lf 8781695118660283990078) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539944263818) (lf 8264916047727113371672) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956079) (lf 9372062994310682837068) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 936849887495585812) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506491))) (node (node (node (lf 1677795333) (lf 3449251) (lf 1677795333) (lf 1677795333)) (node (lf 123708011454621) (lf 1116978477548601372) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277897) (lf 8559955857719852957704) (lf 13356277897) (lf 13356277897)) (node (lf 17114718415) (lf 118759605141536) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731785) (lf 94563637493771) (lf 2214731785) (lf 2214731785)) (node (lf 12550758563) (lf 105558753935412) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (node (lf 1007675) (lf 118759605272624) (lf 1007675) (lf 1007675))) (node (node (lf 18143619751945) (lf 1116998268757737483) (lf 18143619751945) (lf 18143619751945)) (node (lf 105564995961004) (lf 136354072559706) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510733373595) (lf 7453340366678639755276) (lf 121510733373595) (lf 121510733373595)) (lf 3211543)) (node (node (lf 121506840682651) (lf 136349643374616) (lf 121506840682651) (lf 121506840682651)) (node (lf 9371810785588751483038) (lf 9371981937213971415130) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345441441) (lf 6125039690877872898070) (lf 141302345441441) (lf 141302345441441)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 8486511163792654336024) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 999887086058979360) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 1044936278686892054) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 85770966892555) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874094915720) (lf 6125057697579801018376) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 958547) (lf 1044936279626416164) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 136347495612468) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 828744804203675660) (lf 5436465229) (lf 5436465229)) (node (lf 140204310257855) (lf 1044939579503476798) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119307817394313) (lf 119852807929867) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 8486484160886587736122) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 828747003763834900) (lf 53332690034719) (lf 53332690034719)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 981870486713958428) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 936857581996605510) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 7453250302382673575962) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 83571944112152) (lf 385041) (lf 385041)) (node (lf 126455515504774) (lf 9150503889449974857772) (lf 126455515504774) (lf 126455515504774)) (node (lf 8043708269824413548682) (lf 828759097586614280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 118759605190694) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 112163071557696) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 828750301761896460) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 127557845844072) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 1144050653250650123) (lf 87421711769747) (lf 87421711769747)) (node (lf 855786745484361882) (lf 9150593972437638709312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621479630) (lf 972868788909555732) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 87046201075363972919787536) (lf 837755298369716252) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 6125057710773940551712) (lf 893005) (lf 893005))) (node (node (lf 1302663) (lf 85767544340491) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 15033172020) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7674737322161552801800) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956299993) (lf 1044953871946678310) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 84023517438318590189256710) (lf 981886979388424203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362477615) (lf 14630469716) (lf 4362477615) (lf 4362477615)) (node (lf 16711884953) (lf 7453277316283856453644) (lf 16711884953) (lf 16711884953)) (node (lf 3260685) (lf 1044953874094161990) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 837753097467363352) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 1117012562409111636) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212065) (lf 972886381095862292) (lf 123710025212065) (lf 123710025212065)) (lf 3277119))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 123708011454609) (lf 9150566931048665137180) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638143175) (lf 6493929528659879837704) (lf 15638143175) (lf 15638143175)) (node (lf 1144045712428351662) (lf 8191246169420499304480) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436088337) (lf 1144008871808172043) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1035933474257109044) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 7453340386469849055280) (lf 2105533) (lf 2105533))) (node (node (lf 84122774184073) (lf 112155958018059) (lf 84122774184073) (lf 84122774184073)) (node (lf 105564995944592) (lf 139653010145376) (lf 105564995944592) (lf 105564995944592)) (node (lf 120410684874907) (lf 8191246158425383026700) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 103914386186381) (lf 864774697110732824) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 9372063005305799114848) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191840) (lf 8560009908611962896406) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 103914654638221) (lf 918817892639277080) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421881) (lf 936825696159399948) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 828753600967917590) (lf 6913024035) (lf 6913024035))) (node (node (lf 614411) (lf 3441021) (lf 614411) (lf 614411)) (node (lf 8265006124671624741008) (lf 11543150636) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027366537) (lf 8559964864919107715080) (lf 14027366537) (lf 14027366537)) (node (lf 7449944113) (lf 828753601907441700) (lf 7449944113) (lf 7449944113))) (node (node (lf 14026940557) (lf 105557411659787) (lf 14026940557) (lf 14026940557)) (node (lf 59926403915789) (lf 981896874993221684) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 7231790286609372577804) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529118) (lf 972891880533131312) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307817394327) (lf 1144026463994478603) (lf 119307817394327) (lf 119307817394327)) (node (lf 102266595197074) (lf 9150449853951027707962) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101305051) (lf 8781559983183671934988) (lf 15101305051) (lf 15101305051)) (lf 3244315))) (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 4228112411) (lf 7084324429206577840156) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 118758396878886) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777063) (lf 999917874599149590) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 702645106632753163) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072901) (lf 123156845821996) (lf 3557072901) (lf 3557072901)) (node (lf 12175202411205714526218) (lf 972867688592605192) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007667) (lf 828759099599880230) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 846771849111306380) (lf 1117015860944044084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448525) (lf 6125012663782550487052) (lf 14027448525) (lf 14027448525)) (node (lf 1153061708313116862) (lf 936857586492899398) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7969822186296669536392) (lf 1008926169741606923) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104749883086422042) (lf 918839882871832640) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 828750302298767380) (lf 69825364451415) (lf 69825364451415)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 105563585773596) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1071971068376105040) (lf 1613893) (lf 1613893)) (node (lf 991337) (lf 7453277323980437848090) (lf 991337) (lf 991337))) (node (node (lf 385055) (lf 1143997877296545816) (lf 385055) (lf 385055)) (node (lf 3288653833) (lf 1144008871808499756) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 8781442887394336833544) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 8560145025396877279270) (lf 8523800663) (lf 8523800663))) (node (node (lf 86321931657349) (lf 17046683659) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304900) (lf 7453232280287582666764) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3482023) (lf 972886383914434622) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 8486204919017992585240) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 981896874993303628) (lf 12953559197) (lf 12953559197)) (node (lf 1144036915530023070) (lf 828759098391920660) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473717))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 123705863954585) (lf 8043645193033766928412) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821735768159698950) (lf 5903624711100845686792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 7305658338692754096160) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 918836583665713204) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769924) (lf 972888579313844232) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153058410315186392) (lf 118759605223466) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 83573018345606) (lf 918839882200645643) (lf 83573018345606) (lf 83573018345606)) (node (lf 35737416605713) (lf 14630469718) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765696389844703002650) (lf 891813890684928012) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244303) (lf 1071975472529522768) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635348) (lf 105563317338136) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200686117039) (lf 1117012562409111638) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025113761) (lf 8560226080294565445652) (lf 123710025113761) (lf 123710025113761)) (lf 3440961)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 6936696433977169445004) (lf 1035911484024717336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744825) (lf 936830094205911060) (lf 141300197744825) (lf 141300197744825)) (node (lf 15570862244) (lf 6494019608349008805910) (lf 15570862244) (lf 15570862244))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 2886000675) (lf 94563637559340) (lf 2886000675) (lf 2886000675)) (node (lf 15638143185) (lf 6125039683181291503624) (lf 15638143185) (lf 15638143185)) (node (lf 7047094321) (lf 828759099465662500) (lf 7047094321) (lf 7047094321))) (node (node (lf 11879587985) (lf 9060401204) (lf 11879587985) (lf 11879587985)) (node (lf 11068532857727317475340) (lf 5772050484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 972858892767887372) (lf 13893198023) (lf 13893198023)) (node (lf 141304358953199) (lf 1071975470382039088) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88520954912905) (lf 126452897726548) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387172460461588500) (lf 9150503897146556252218) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101304989) (lf 8781650055176219508748) (lf 15101304989) (lf 15101304989)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 1044931878425788464) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 972865490777276442) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 837753102634795032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569074278532) (lf 7527109346167288709164) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 828753600028393480) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 8560081975002093977638) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1106006) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 12482936890) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 7305604284502109274124) (lf 14027432081) (lf 14027432081)) (node (lf 17249067201) (lf 1071965575314260038) (lf 17249067201) (lf 17249067201))) (node (node (lf 50031738724379) (lf 1144034161180262490) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 1116998268757901376) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 6125057704176870785044) (lf 123710025195727) (lf 123710025195727)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777233) (lf 119857237147676) (lf 53328528777233) (lf 53328528777233)) (node (lf 1459208065340948484) (lf 5460866824533992112136) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 2040041) (lf 999900282681540634) (lf 2040041) (lf 2040041))) (node (node (lf 1187975) (lf 85770967089180) (lf 1187975) (lf 1187975)) (node (lf 7046832165) (lf 9372062976718496792620) (lf 7046832165) (lf 7046832165)) (node (lf 12249124497688531386436) (lf 936849886690279432) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114783975) (lf 8191246172719034187814) (lf 17114783975) (lf 17114783975))) (node (node (lf 83572884127876) (lf 918836583665713163) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819226791) (lf 13690912844) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 828755799320117260) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 999917877283504190) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 94568200896536) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 9150566957436944203852) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 855785094202769428) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 123705863938201) (lf 85767679016988) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027382981) (lf 828743704423596040) (lf 14027382981) (lf 14027382981)) (node (lf 17114718439) (lf 828759099197227040) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 837764092583575563) (lf 2214731789) (lf 2214731789)) (node (lf 12550774955) (lf 1116994970222805044) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989720716) (lf 8560289124092278980616) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153058409375531192) (lf 855785096081817648) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 18143619768341) (lf 981890277923356683) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 17046683734) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610379350219) (lf 999900281742016524) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 8781695136252470034526) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 119856968712216) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 1144050653250650198) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890896033) (lf 8781695095570539806740) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 8117414155484147122316) (lf 1143997876692238360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 936833392740794394) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 936849887629803542) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532131) (lf 1116987273641361452) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766020804) (lf 972865489569316872) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1657385142991847472) (lf 882806693040783396) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1204243) (lf 136347495333899) (lf 1204243) (lf 1204243)) (node (lf 103915460059301) (lf 139646433132596) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 6051207673089068548108) (lf 16040714439) (lf 16040714439)) (node (lf 141304358756543) (lf 936853188446388286) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 119307280490633) (lf 139647037456468) (lf 119307280490633) (lf 119307280490633)) (node (lf 136352328261784) (lf 1116994970223018042) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690034775) (lf 972859992816402452) (lf 53332690034775) (lf 53332690034775)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 14966595743) (lf 918820090991247388) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 122058139721822) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996326) (lf 7453232287984164061210) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7527046286980775231620) (lf 918817891967762443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95668720124038) (lf 8486367059599694495788) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198019) (lf 8191102041038283653128) (lf 13893198019) (lf 13893198019)) (node (lf 991349) (lf 891813892429758502) (lf 991349) (lf 991349))) (node (node (lf 29139004497941) (lf 15033491552) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 126456320278586) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8191048000041778364428) (lf 1728595) (lf 1728595)) (node (lf 1157564758855778496) (lf 1044949475108126800) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 85232590831888008332066826) (lf 1144037459715145824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 1144019866924793920) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 8560027921910960783380) (lf 140202833862815) (lf 140202833862815)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 87045020344130017658339344) (lf 139648446742556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1679557) (lf 6124949611188743929864) (lf 1679557) (lf 1679557)) (node (lf 15973564586) (lf 8560226083593100328986) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302667) (lf 837755296490422283) (lf 1302667) (lf 1302667)) (node (lf 1333122666856742920) (lf 688180) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 121510062301387) (lf 972881982243979272) (lf 121510062301387) (lf 121510062301387)) (node (lf 1693419988264583272) (lf 8560226090190170095654) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47830433718291) (lf 102263641784378) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 8191120057635816423436) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 8486276976612030644248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956063) (lf 123151745466452) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556703776) (lf 118759605043220) (lf 193520556703776) (lf 193520556703776)) (lf 3522875))) (node (node (node (lf 1677860873) (lf 3473785) (lf 1677860873) (lf 1677860873)) (node (lf 106113677861009) (lf 1144000075715477532) (lf 106113677861009) (lf 106113677861009)) (node (lf 14564335815) (lf 5903633718300100444168) (lf 14564335815) (lf 14564335815)) (node (lf 17114718383) (lf 999900283084193824) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 105558888153140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (node (lf 1007725) (lf 999900284157935664) (lf 1007725) (lf 1007725))) (node (node (lf 1261021641035644936) (lf 1144019867529101376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97318457409680) (lf 139652607492186) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 8191210129628363997196) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 86322065875085) (lf 139648178307096) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287591070) (lf 9372063002007264231514) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345375905) (lf 828750302432985110) (lf 141302345375905) (lf 141302345375905)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 9150593950447406153752) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 936838890701586468) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798918) (lf 1071957876451164182) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136398098442) (lf 1105931) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020744) (lf 6272631650169745866760) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1007735) (lf 8560226089090658467876) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 12482723851) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 139646433148980) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 7010438364923710062604) (lf 6510223439) (lf 6510223439)) (node (lf 140203773386943) (lf 909834889216999492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119309428072601) (lf 123151745466379) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576050203) (lf 9150566947541339553850) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 972862191839690772) (lf 53332690001999) (lf 53332690001999)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 1035913683047710748) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 999907976779907142) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 7674611231267590848538) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 83568655269899) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 94563772039212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 7305703361494888349704) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 999900283486847014) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 16643981319) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449600047) (lf 12885590080) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 972865489837752332) (lf 5839151123) (lf 5839151123)) (node (lf 3260675) (lf 130856380727406) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559227) (lf 9372062987713613070400) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 8191102047635353419796) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 88521357631641) (lf 8043618171436002656284) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687883331) (lf 7453115184498247565320) (lf 56630687883331) (lf 56630687883331)) (node (lf 892973) (lf 6493992592248802672672) (lf 892973) (lf 892973))) (node (node (lf 1433735) (lf 85770967367708) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 15435874356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 972886380290555912) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905775456473) (lf 8560289140584953397286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777031044682629126) (lf 1116994970222805003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 401455) (lf 15033172052) (lf 401455) (lf 401455)) (node (lf 136354476007576) (lf 7674638245168773726220) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293453) (lf 8560289158177139441734) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 1035911484024455192) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070832476190) (lf 1117015860944044116) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025179345) (lf 8191246162823429537812) (lf 123710025179345) (lf 123710025179345)) (lf 3309887))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 7084274890716363292816) (lf 8486511165991677591580) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14564253833) (lf 828744803935240200) (lf 14564253833) (lf 14564253833)) (node (lf 7449976937) (lf 8560226086891635212320) (lf 7449976937) (lf 7449976937))) (node (node (lf 5436219409) (lf 1105972) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 8191210149419573297200) (lf 1810621) (lf 1810621))) (node (node (lf 101715094462613) (lf 981896874993221643) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 8781541968785162420236) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408153)) (node (node (lf 121506572230797) (lf 8043645190834743672856) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 936823497538797576) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 6272631657866327261206) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 8043699234030272217112) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 936825696562053132) (lf 106115691421857) (lf 106115691421857)) (node (lf 15637979301) (lf 972868789043773462) (lf 15637979301) (lf 15637979301))) (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 8265006124671490523280) (lf 837764092583641132) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15638143173) (lf 5903651732698609958920) (lf 15638143173) (lf 15638143173)) (node (lf 7449747505) (lf 7674593222366639472676) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805715081) (lf 112155286732811) (lf 10805715081) (lf 10805715081)) (node (lf 11068262641749675245580) (lf 1035940071326974004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 7305577262904345001996) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529086) (lf 8560226095687728234544) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462601) (lf 9060401236) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387172460461703204) (lf 918836584202731578) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 8560226075896518934540) (lf 14832853197) (lf 14832853197)) (lf 3277083))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 6375596059) (lf 7527046286976412385308) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 1044926381270302758) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805324288199) (lf 1044953870872936470) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479093893) (lf 774702701744422923) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140078338053) (lf 126455380754476) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175256455500821782538) (lf 8560027915313891016712) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 811059) (lf 7305703377987562766374) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 13690830859) (lf 12013723795) (lf 12013723795)) (node (lf 846773498580074636) (lf 1144050653250650164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085573325) (lf 6272586616372495335436) (lf 123709085573325) (lf 123709085573325)) (node (lf 1148553160883421374) (lf 118760544862278) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7969822190145161576584) (lf 1117012563415990362) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105016045559979) (lf 9150503900445091135552) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451407) (lf 7305631310497920057364) (lf 69825364451407) (lf 69825364451407)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 53328528793629) (lf 112160655638556) (lf 53328528793629) (lf 53328528793629)) (node (lf 46734412128323) (lf 122060287156318) (lf 46734412128323) (lf 46734412128323)) (node (lf 16712016103) (lf 7674638252865355120666) (lf 16712016103) (lf 16712016103))) (node (node (lf 647215) (lf 774704906874748956) (lf 647215) (lf 647215)) (node (lf 7046832167) (lf 1116987273641639980) (lf 7046832167) (lf 7046832167)) (node (lf 59928820162629) (lf 855785093397463048) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798679) (lf 8781505954281794551846) (lf 7986798679) (lf 7986798679))) (node (node (lf 702645114753925252) (lf 17046790270) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304852) (lf 7674593209172499939340) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3514795) (lf 8560181067388035842110) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 9150287705672744402968) (lf 102815008776339) (lf 102815008776339)) (node (lf 12684992669) (lf 1117004865827684428) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 7010555462912068419604) (lf 1843297) (lf 1843297)) (lf 3506485))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165251) (lf 6051198663690790535176) (lf 13893165251) (lf 13893165251)) (node (lf 8523735119) (lf 7674593220167616217120) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574581133446) (lf 1144000076319801372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745468587) (lf 102260219002932) (lf 11745468587) (lf 11745468587)) (node (lf 936861435992506508) (lf 8560226073697495678984) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315186360) (lf 999900283755282474) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86871620378758) (lf 105558753935371) (lf 86871620378758) (lf 86871620378758)) (node (lf 4362477613) (lf 15033172054) (lf 4362477613) (lf 4362477613)) (node (lf 12765696389844702937114) (lf 909828289194442764) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260687) (lf 8781695128555888640080) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 112160387203096) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117023) (lf 1035951066443415638) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345490593) (lf 999917874464931860) (lf 141302345490593) (lf 141302345490593)) (lf 3473729)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 8117288054694580748428) (lf 1116976278525345816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 936830094608564244) (lf 106115691323553) (lf 106115691323553)) (node (lf 1605796) (lf 972874286601994262) (lf 1605796) (lf 1605796))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 3422871587) (lf 94563771777068) (lf 3422871587) (lf 3422871587)) (node (lf 14564335753) (lf 6493974564656153624584) (lf 14564335753) (lf 14564335753)) (node (lf 1657385143260479568) (lf 972874287541518372) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14027071633) (lf 5771788299) (lf 14027071633) (lf 14027071633)) (node (lf 11068532859376786243596) (lf 119852807913524) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 8191020978444014092300) (lf 14966972619) (lf 14966972619)) (node (lf 141304358953183) (lf 8781695110963702595632) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 101715631349909) (lf 136348502523988) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 102260353433658) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832738461) (lf 6124994653782087483412) (lf 14832738461) (lf 14832738461)) (lf 3391773))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 10805829787) (lf 9371720694350722990108) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1044931878828441648) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7453223280784909303834) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 837753097467133963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6912532515) (lf 9150422824656682041388) (lf 6912532515) (lf 6912532515)) (node (lf 120410282221763) (lf 7305658325498614562824) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 8781442903887011250214) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 704523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 12482953274) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 7453178237092054122508) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 936859785516154954) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1144034160575987723) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 981890277923536960) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862875) (lf 6272631656766815633428) (lf 140202833862875) (lf 140202833862875)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931139) (lf 5682227753418909384712) (lf 13758931139) (lf 13758931139)) (node (lf 16040681643) (lf 7674701303260138422298) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 85765396856843) (lf 1302673) (lf 1302673)) (node (lf 7046733833) (lf 12482723892) (lf 7046733833) (lf 7046733833)) (node (lf 12249124497688531386380) (lf 118759604944904) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139654621749478) (lf 8560181054193896308774) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 85771907383428) (lf 918836587893719098) (lf 85771907383428) (lf 85771907383428)) (node (lf 16040452263) (lf 119860458373196) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 7010528436916257636364) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 1044953873557291070) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 7527046284777389129752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244511) (lf 9371927886321861476428) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818464) (lf 891813891221798932) (lf 193520556818464) (lf 193520556818464)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 106113677893777) (lf 981870486714220572) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564253893) (lf 7305577260705321746440) (lf 14564253893) (lf 14564253893)) (node (lf 16040911055) (lf 8560081971703559094304) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 864785690750451723) (lf 3288473613) (lf 3288473613)) (node (lf 11745452195) (lf 1144016568389681204) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 8781650052977196253192) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 891813893100847152) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 1008911876090232843) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766673) (lf 123159932829786) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 1044936278015803404) (lf 122610379350171) (lf 122610379350171)) (lf 3227925)) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287689390) (lf 8486511200076538052698) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 141302345441489) (lf 6125012669280108625942) (lf 141302345441489) (lf 141302345441489)) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 8117414157133615890572) (lf 8265123213309972791320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 101165808181280) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616103) (lf 118759605059606) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11476967587) (lf 1144008871808237612) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 8191075019440519381000) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1657384043480219696) (lf 936849888569327652) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1543675923) (lf 139647037456436) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 119852807929908) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 6272568601973985820684) (lf 16040845519) (lf 16040845519)) (node (lf 140204310388959) (lf 118760007991358) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119309428007061) (lf 139646433132555) (lf 119309428007061) (lf 119309428007061)) (node (lf 16644513944) (lf 1144016568389894202) (lf 16644513944) (lf 16644513944)) (node (lf 53332690034767) (lf 8559964871516177481748) (lf 53332690034767) (lf 53332690034767)) (lf 3522845))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 85767544537116) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 127555697860712) (lf 13356277955) (lf 13356277955)) (node (lf 1071984270166769830) (lf 6494019610548032061466) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 139275) (lf 83571944095768) (lf 139275) (lf 139275)) (node (lf 1035923583015338118) (lf 9150449846254446313516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 8560036922513145774088) (lf 14698537163) (lf 14698537163)) (node (lf 958549) (lf 909828290939273254) (lf 958549) (lf 958549))) (node (node (lf 46731190542357) (lf 15033171979) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8559982881516640485388) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 1071971072872398928) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 1144037459110920203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844155546) (lf 9150566950839874437184) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612367) (lf 6494001592850987663380) (lf 140202699612367) (lf 140202699612367)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 87046200935750735069642768) (lf 7527109337371195686940) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613957) (lf 6272523563778688778248) (lf 1613957) (lf 1613957)) (node (lf 1654954) (lf 8781587012478017601562) (lf 1654954) (lf 1654954))) (node (node (lf 1433739) (lf 864776894657298443) (lf 1433739) (lf 1433739)) (node (lf 1333122667527847944) (lf 704564) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 114912724082829) (lf 7453367386077380771848) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161204) (lf 8781587019075087368230) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47830836387863) (lf 102260353220619) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719405) (lf 139651667968076) (lf 3288719405) (lf 3288719405)) (node (lf 15101272217) (lf 8781415867995595816972) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 9371720692151699734552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705567) (lf 136347495612500) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025212121) (lf 999900282278887444) (lf 123710025212121) (lf 123710025212121)) (lf 3162431))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 123705863905425) (lf 1116978477548617756) (lf 123705863905425) (lf 123705863905425)) (node (lf 15638077639) (lf 6051207670890045292552) (lf 15638077639) (lf 15638077639)) (node (lf 140203773452495) (lf 1044936279357980704) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 1008900880973791243) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 981890277923356724) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (node (lf 208915397509228) (lf 1044936280431722544) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1261025489527668744) (lf 1144019866924613643) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 864788446912544912) (lf 126458870415456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 8191237151226128269324) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 103914386186389) (lf 837753099212242968) (lf 103914386186389) (lf 103914386186389)) (node (lf 1144019321196232862) (lf 9150621011627589025888) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9445746397716005191888) (lf 972865490508840982) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 9371954879332323426328) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 118758262661156) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 972881983183503382) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293082253) (lf 102263641554955) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 1044953874766004360) (lf 6493992579054663139336) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 974931) (lf 999917875538673700) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580123812) (lf 1035947767908483124) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510223437) (lf 7453160222693544607756) (lf 6510223437) (lf 6510223437)) (node (lf 1153061708850118878) (lf 936856486981271620) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 119309428007049) (lf 136348502523990) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104751532957909034) (lf 9150593969139103825978) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 8559982885914686996500) (lf 69825498701911) (lf 69825498701911)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 1116978477548339228) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 936859781019861066) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 8191120065332397817882) (lf 8121032807) (lf 8121032807))) (node (node (lf 90119) (lf 1008889888475185176) (lf 90119) (lf 90119)) (node (lf 3288653861) (lf 981879282807242796) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 972874285662470152) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 1044936279760633894) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 16644104312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 12885606464) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 828752500785184780) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 1044957171689521246) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 85772107743256) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 981896874993287244) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479582) (lf 8560036929110215540756) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 106113677910173) (lf 9150422815860589019164) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027664488512300269574) (lf 7674476113383164837896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315497005) (lf 828752502127362080) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 85767678558219) (lf 1695879) (lf 1695879)) (node (lf 10994466657705893576714) (lf 16643981364) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724033677) (lf 8191246156226359771144) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775325369) (lf 8781650069469870669862) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421443301523) (lf 1144016568994218042) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362477615) (lf 15435874388) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 8560081960708442816524) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 8781650087062056714310) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1116976278525083672) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 1144050653250650196) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490649) (lf 8560181044298291658772) (lf 141302345490649) (lf 141302345490649)) (lf 3350935))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 8264866511433774596240) (lf 9150593952646429409308) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15637995657) (lf 7305586267904576503816) (lf 15637995657) (lf 15637995657)) (node (lf 7449976913) (lf 999917875270238240) (lf 7449976913) (lf 7449976913))) (node (node (lf 9731940489) (lf 425995) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 1144019866924613684) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (node (lf 17181671612) (lf 972886382974910512) (lf 17181671612) (lf 17181671612))) (node (node (lf 119307280507029) (lf 1008918473160097803) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 139653412798566) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253867162) (lf 972888579582279692) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522841)) (node (node (lf 88521223348365) (lf 8486367048604578218008) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 118756383612936) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397715736690848) (lf 6493992586751244533782) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 286725) (lf 286725)) (node (lf 103914386137229) (lf 8265060162915189489688) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 999876090942701580) (lf 106115691389105) (lf 106115691389105)) (node (lf 1900740) (lf 8191102048734865047574) (lf 1900740) (lf 1900740))) (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 828747002958528520) (lf 14564237449) (lf 14564237449)) (node (lf 7315726417) (lf 972868789983297572) (lf 7315726417) (lf 7315726417))) (node (node (lf 11879456905) (lf 9060384820) (lf 11879456905) (lf 11879456905)) (node (lf 11068532859376786292772) (lf 1117004865827602484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966989007) (lf 7453151215494289850380) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902398014) (lf 999917876343980080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307280507017) (lf 5772050443) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387172460461703188) (lf 8043699252721969889338) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853149) (lf 999917873928060940) (lf 14832853149) (lf 14832853149)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 4228112407) (lf 774704903452196892) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 118759067967536) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805324288167) (lf 6125039693076896153626) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552835717) (lf 83571943833624) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185315) (lf 136350985551916) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 8781388844198808289288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 7674638259462424887334) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1106004) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 6493947545257412608012) (lf 15101206735) (lf 15101206735)) (node (lf 17249067257) (lf 999907981276201030) (lf 17249067257) (lf 17249067257))) (node (node (lf 7969822190145161560200) (lf 1117012562409111563) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399648923) (lf 105558888316992) (lf 103916399648923) (lf 103916399648923)) (node (lf 105784551419033653416149022) (lf 972865490374623252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 35736342732825) (lf 10469670940) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412128261) (lf 127557845344360) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908967) (lf 936849887898239002) (lf 1908967) (lf 1908967))) (node (node (lf 81605370723245044590002182) (lf 774704900767711243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046750217) (lf 1144008871808516140) (lf 7046750217) (lf 7046750217)) (node (lf 44535388872717) (lf 891813890416492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 7674737338654227218470) (lf 17114800375) (lf 17114800375))) (node (node (lf 702645114753925252) (lf 864793387331960843) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 8191102043237306908684) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3383707) (lf 8781541996272953114686) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 9371648634557661675544) (lf 120407194820755) (lf 120407194820755)) (node (lf 864795044787617948) (lf 1144026463994560588) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332689952801) (lf 972874286467776532) (lf 53332689952801) (lf 53332689952801)) (lf 3522869))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 88521223381137) (lf 9150449837458353291292) (lf 88521223381137) (lf 88521223381137)) (node (lf 15503777987) (lf 6124985639985762959368) (lf 15503777987) (lf 15503777987)) (node (lf 8523735087) (lf 8191102054232423186464) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 94561490010123) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 981886979388424244) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769868) (lf 999917873659625480) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153058410315055288) (lf 1044936280029069354) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86871553228934) (lf 105562176667712) (lf 86871553228934) (lf 86871553228934)) (node (lf 532529) (lf 15435874390) (lf 532529) (lf 532529)) (node (lf 12765696388194831515674) (lf 936849886958714892) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 1044957173837004894) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 10201235480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 1117015860944044118) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961617) (lf 1044953870738718740) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 8117414157133615939732) (lf 1143997876692221976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744817) (lf 118757188919316) (lf 141300197744817) (lf 141300197744817)) (node (lf 15570862244) (lf 8560081966206000955414) (lf 15570862244) (lf 15570862244))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 6644097059) (lf 981879282806980652) (lf 6644097059) (lf 6644097059)) (node (lf 15638077577) (lf 828750301493461000) (lf 15638077577) (lf 15638077577)) (node (lf 1657385143260479536) (lf 8560081973902582349860) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14027202705) (lf 123154362794036) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 126450682986548) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 8559955859918876213260) (lf 16040714443) (lf 16040714443)) (node (lf 141304358887647) (lf 882809992917844030) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 119307817394325) (lf 136347495596043) (lf 119307817394325) (lf 119307817394325)) (node (lf 12886417560) (lf 981886979388637242) (lf 12886417560) (lf 12886417560)) (node (lf 1008927827197264028) (lf 6493929535256949604372) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 10805829783) (lf 10469408796) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 114361558278224) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7674584209669826576410) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 864774695634010123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6912598055) (lf 864785692092792876) (lf 6912598055) (lf 6912598055)) (node (lf 13758980291) (lf 7674593206973476683784) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 119859250413626) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 7674539165976971395084) (lf 15101206673) (lf 15101206673)) (node (lf 17249018049) (lf 118761215950928) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 1117015860944044039) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 1008911876090413120) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 6493992585651732906004) (lf 123710025195679) (lf 123710025195679)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293657) (lf 126454307012636) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 5903588682303826657288) (lf 1614019) (lf 1614019)) (node (lf 1949898) (lf 8560145018799807512602) (lf 1949898) (lf 1949898))) (node (node (lf 1433745) (lf 10470088732) (lf 1433745) (lf 1433745)) (node (lf 7046832137) (lf 12885426228) (lf 7046832137) (lf 7046832137)) (node (lf 12249124497688531337228) (lf 999900281473581064) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2039929) (lf 972888581327110182) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734596) (lf 102263641767994) (lf 85772108734596) (lf 85772108734596)) (node (lf 16040583343) (lf 123158993305676) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 7305676342096147333132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260681) (lf 8560289153779092930622) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 774702704428941336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 9150593979034708475980) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 909828289731313684) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473723))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 123705863938193) (lf 1035913683047972892) (lf 123705863938193) (lf 123705863938193)) (node (lf 15637995717) (lf 972858892499451912) (lf 15637995717) (lf 15637995717)) (node (lf 16040911023) (lf 936849888300892192) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 5435957261) (lf 5435957261)) (node (lf 12550791339) (lf 918839882200645684) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 8781695088973470040072) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 936849889374634032) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 18143619768329) (lf 18143619768329)) (node (lf 864788446912544912) (lf 126458467762266) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510733439179) (lf 7305766414088694906892) (lf 121510733439179) (lf 121510733439179)) (lf 3162391)) (node (node (lf 103914654638235) (lf 126454038577176) (lf 103914654638235) (lf 103914654638235)) (node (lf 1144019871287689374) (lf 9150593986731289870426) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123709622460577) (lf 828747003898052630) (lf 123709622460577) (lf 123709622460577)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 8486484142194890063896) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 936836691275677728) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273252903) (lf 999900282413105174) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476048404616) (lf 8560009900915381501960) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 974965) (lf 118759605174308) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 139646432870411) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511141) (lf 126450683002932) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 6493929530858903093260) (lf 1712209) (lf 1712209)) (node (lf 140204310388927) (lf 999903583229689918) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349897) (lf 119855827861590) (lf 101715631349897) (lf 101715631349897)) (node (lf 136352328261784) (lf 1116994970223034426) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701915) (lf 6493947549655459119124) (lf 69825498701915) (lf 69825498701915)) (lf 3178785))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 85767678754844) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1044939575007182910) (lf 13624713411) (lf 13624713411)) (node (lf 1108013067185733798) (lf 7010528444612839030810) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 253969) (lf 83568521052171) (lf 253969) (lf 253969)) (node (lf 126455045701766) (lf 918828887621337132) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698504387) (lf 6494019600652427411464) (lf 14698504387) (lf 14698504387)) (node (lf 958517) (lf 936849888703545382) (lf 958517) (lf 958517))) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8781343810401557757964) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 122060287705182) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 1144050653854679160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 8486511185782886891584) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699612319) (lf 828753600833699860) (lf 140202699612319) (lf 140202699612319)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 87046201075363972919820304) (lf 837755298235498524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931077) (lf 6493884492663606050824) (lf 13758931077) (lf 13758931077)) (node (lf 15973564586) (lf 1044953871141371930) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695883) (lf 85770967351324) (lf 1695883) (lf 1695883)) (node (lf 1333122667527831560) (lf 14630469684) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 121509793849541) (lf 7674728314962298044424) (lf 121509793849541) (lf 121509793849541)) (node (lf 206716307144808) (lf 999917875672891430) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10256524826167014998022) (lf 981886979388424199) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416622125) (lf 704596) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930329) (lf 828759097855049740) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 999917877820375110) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 10200973336) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 139646433149012) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212113) (lf 1044936278552674324) (lf 123710025212113) (lf 123710025212113)) (lf 3244351))) (node (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (node (lf 123708011454617) (lf 8265123215508996046876) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027382921) (lf 6124994647185017716744) (lf 14027382921) (lf 14027382921)) (node (lf 140203773452463) (lf 972886381901168672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 1008911876090232884) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 1071957878195994672) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929301) (lf 112155823800331) (lf 88520954929301) (lf 88520954929301)) (node (lf 105564995960976) (lf 136354475212896) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 7453376395475658784780) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 121506572230805) (lf 8486340027006813945880) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 9371981940512506298464) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 8191075027137100775446) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 6375612447) (lf 774704901304713244) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 101166210785318) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726957799) (lf 8191246163922941165590) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479126669) (lf 136348502523915) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557072931) (lf 11543429164) (lf 3557072931) (lf 3557072931)) (node (lf 1663051) (lf 828752500516749320) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 8781695104366632828964) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 12885426187) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 1117012562409111604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223377) (lf 8191029985643268849676) (lf 6510223377) (lf 6510223377)) (node (lf 1153061708850118846) (lf 118760410644548) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6789122479188201341064) (lf 139647037456470) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104751532957909018) (lf 9372062984415078187066) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001951) (lf 6125039689778361270292) (lf 53332690001951) (lf 53332690001951)) (lf 3326241))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 1144000075715215388) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 999910175803162698) (lf 14161633475) (lf 14161633475)) (node (lf 860263) (lf 828759098794573850) (lf 860263) (lf 860263))) (node (node (lf 253963) (lf 1035911486239457304) (lf 253963) (lf 253963)) (node (lf 2617548809) (lf 1035922479140995116) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921869) (lf 8191147077034557440008) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 1071957877524906022) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 16643981323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 6494001588452941152268) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 1071978769453793374) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 6862891440528599253016) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 1117004865827668044) (lf 12685107357) (lf 12685107357)) (node (lf 9371954918371161129118) (lf 6494019607249497178132) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (node (lf 123705863954589) (lf 9371783744745506291740) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 8559919828922833928200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 6494001599448057430048) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 1116978477548142599) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833034) (lf 17046683700) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121510062301325) (lf 8560181037701221892104) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956185273) (lf 828759099868315690) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 711652314142883974) (lf 1144016568389681163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362477613) (lf 16643981396) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 855785093665898508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 1044953874362597450) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 1143997876691959832) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405471) (lf 1008926169741606998) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 7674755343157132083220) (lf 123710025179297) (lf 123710025179297)) (lf 3375425))) (node (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 8265006124671624773784) (lf 9150620974244193681436) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14564335813) (lf 972859992011096072) (lf 14564335813) (lf 14564335813)) (node (lf 7449976881) (lf 1044953871544025120) (lf 7449976881) (lf 7449976881))) (node (node (lf 10805715085) (lf 102263641554996) (lf 10805715085) (lf 10805715085)) (node (lf 59926672416805) (lf 112155823800372) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 8560181059691454447664) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929289) (lf 1117004866834595916) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824099) (lf 139654620758136) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253801626) (lf 8191264172823892541452) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162395)) (node (node (lf 103914654638229) (lf 9150449835259330035736) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187619047604256) (lf 999873891919446024) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746396616225063072) (lf 828752501456273430) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p36093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc3a450fd80be020c39f90e4a1f710cc25350f9821e43d287bc7f5100321ec40050f581120cf407250f3821609f2827c0c7209e0562878c06b067e0392875c22300fe43aa877c0d121db038c1b950eb823241ba15cc06b057143a601c8098a1cf03441bb50e589de017c219845ea1c7017c22f47698ed2031a870c05f02de056286fc0cd21bb037c1b950db8e9a204a86cc0df01b20aca3afc75f018d219644088650d51435e02f803f00e9435606f80d920511f6642987d8a06f031c81b8258a1a70bd41b750d1868241e2867c7730f0540f600b80c7207a1cda3d8c83d0f61433608d90cb80d208f40b04ae5826a04cc57250c3844601fc86147f190d21fc2864c2950641431e08d815e82c701a40b147fd8fba1ff2862c11b0295430e1eb81b10fb620f43c3505da0ba031a860c053062a42fe14a82aa8ec31d84063503f8736031c81f81b08ed700ec02f80f103b201d43b5813ca17b426420050bb82020dba85cc05f01d2025403a90b78e9a1d5a16dc39b05b542d629c85930ac54236035908ca1670d041f850b181be4292857c08105b542b63d48872a1131acc84450ab86be1002854c3cf07f5429e44787cb91021f2a852c0cd06ed425e0809096a147042c1bb50a1902e1f743ae509f80ae052a3adc7b1107a1d6a84ec10106320dba84dc33f06ed418e04281010632418a84cc86f0fc5425e18c8372a12b0cfc15946d38da6424e37a886d110221fa3d4c85d0f514246034811b02c5423e0bd817708491d163a28820a11b0cfc814508b9fca1732844c6bb0da5421e18c8214a10b223c416c8811059420e1b383fa90df21c443747678ece031a840c8291092225240dc88110351f7e35b837d070d1f263ef87c88e0f1b0c2ce8706a0ff0df41c2488b911a222c80d476b8ed621ec3a5507d820a05fc03c507b8a12039283cc23707e9416e07e905aa0db1adc836415f80d208ec0af506d86fa41b283bc2dd0f5b031c81e87ac8f5721e43d5507581c2038c1fa50738516186415847a390d21e8a838c79b0e9b21a43a6506f80c2031c827815aa0db0e14803839ea0d722343e45069821a17bc14150678d6e0e1480c86d28eab21ec3aa4f878d521bd47c38862a0cb1d1c383506380a602aa830c87b0f59417e10c81db018e025c82ec75f10f21d4a82dc085009202aa82cc0490096084a39fc7fd018e1cfc3b447638ec6031a82bc0c708be1d8c3fbc8690fed118e219854d08c5415608c904ca0a7022c828c50301c9413682680c68ee721a43b9504f8ee621a43b1504d8eca3f1c0ab504b80a60aaa3b7c8790edd40be063902f0e9141261a5904780d60aca3c2c8530f0941163f98796a08708840ab504180ce01e23c0c87b0f011fce43c87f2a07f1e0481ec87b0ec140ee3cb8254a07303dc12980c7206f40bc3cb41d1810e07423d2c11b02bd1dd63ba88530f4940d63b788790e911e9e43d876a8e7b1cf43d3503381f2094a818c7a7018e1cf43b341d5810e048c0ea502f90f21d7a816c0cd019e0fd2815c06b069640a614982b290b71a3c3a1c74310b5409e35d8705204b3dec3685023804200d415550218e0a1d1e445874710fb21f437a43ef810e07521f6c3ef01be0fb2803d0070f911d163a28874a03f09242e6501d813e13aa0f1c1ab03c5406e35d87c0a03321b43dfc8810f7d405e35a85350a89405607185c0a0131bd42e7900910fd404e7df80368fbf1d1c3ef50118b9a1ad429a8845103a1512807c24f07f940362e4900b9036402644088428f831bb438347418f820ff43a087e2a00f22343de5005870e3f0637a8fc10f811b5635986d4a007161437e481d90e22072415c82b111a1e2a800c6c70e3d3ffe086842a9ffb20cc42487d09ff720647fcc88d10553fde415888d10d53fd613885fe90cf1aa4417887110cd209644688249fe71e3c7f8c8710f813fbe1e186fc9fdb0d1c1794feb8b0a12c427148578dda1c0c346888b111a215a7f4c6d11fcf17247f2c86f10e221127f1c7270dc93f8635a85350a853f7e14b8295076d3f7614a831305e53f6e1f083b29fb3019c08380789faf047c0a245f3887617ca7eac72d0dd53f4e1de83b69fa3033406885ba8fab21e43ea4fcf8e563f361e086fc9f970344070827c9f931fe47e3c8530ee9189631286b09f8b08f40b34fc381ae037401b4fc190e2220a7dfc2970d613ef636385b89f7701b437186c908d13ee628a80e49f6f16242734fb58a0e3ece11985ba9f631cbc3754faf8d921ba27d6cac5077a2e5a7d5c10500ce065c03c483790f220da7d4c1770236051a7d3c58909d50a1606580d9050109fe14280cd04fd3e962a986ea9f471b1c3734fa186ee3e7e06f82809f3b042c7cdc41906ed3e6629087f310f2203a7cbc3430cf117ce045850b097117ae2f985eb0df917862f085d70df916f6119827b04fa1cc42ec86fc89a3022c21b84d08b7316f407085b889a3134428184b89f2b1bd41fd887f11021f827c9c58d1f230f1437e4f8f87863e362c686fc9f1715847c4c6f510563e1e446887c9f0b0a641794f83860e3e0637a87b710ba22127bfc5890df93df6293852f01c93dee4358f79911a222a7bbc6b30d7e1b527bac12b039d3dce35986d50d3e0e127b8c65b06ca1a5215dc299068a0aea7b7c6ef0b2614e42b044cb8cb2132a7b6c3650cb60c1a368c6b30da1) (ReplayFast.packedGroup 6 0x7415551e58df6138a8f1c5850b0145f6129917d0129478602a80aca3bf0e6c1ed51dd8eaa1fd27e4c233021a41f2231c0610a9a118c7e4815aa3b7010403080eb23b621ec3b78752a3b7077c04a51d9865a0fe43b3842907ad475e07684c3008a41728eac58b0429474e01f845f23a343fc03a51cf809202b28e6c5751ee917f62aa85f78bfa1bdc2fb51cb844e055a8e4c11d045a07ac0e651c781de01142638098a38b07340e8812b0af5470e028814aa383043c1b951bf8aba16ea8dec5070b8146ee2ea86fc8c5718ac358420384061bf28dcc5f10df90dd61a08374a36f1cb437e51b58aa60e5a8d9c43d0d6140fe0408333207d1d96040833307361d928d8c341080e46aa8d7c41f082e1bf28d6c5370ac146ae0878376a35313cc3af51a78bc60a0a884c0572212214a8d2c4130df9468e01c84c700ea468685b8096a33f19c438e519d820e455a0afc18502be466e00e9040a3330f1410951578096455a8cbc1851fb146561a1836ea3270d0c1b9510f80d2443a8c8c40d231f0d04851518d866a1d8a8c5c39b06661dfc3d5918900220b828c4c39b044606c28c3c40706820dda8c2c3df01c9460e11f8fb8a30310bc22e5131847601a4898517f84aa025c8bec7550f3145de28a9176a2f714442344fb9869e3ee28bcd07104a945de38d915ca2eb00c40a550fd807203a487e516981ee077c0209168a2e70df41ce5171a0fe401c1ce516f898e025a8b6c0cf019a0faa8b5cd770c2e36028b4c2f921f9459e3108468a2cb1dd415840179f8e005a8b1c31b0df9102e20586fca2c341ac43e515f8a9a056a81dc75f207545761a78678a2b73f7c155515983ae05328abc1912081452e8a583eaa2ab10d42345153804e0aaa8a8c61108d1453e1cc81b0a29b0134820514b869e1c728a4c617228f10bc22f51458a0a11a28a1c80f0a41450602980ff0636080c055513f8e360d3c1f9513d88a6181a89dc7bd1ff2158289cc3f70721445e11d8164a21300c40a650fd812a1d6c16e50fb8dea1fa41fe50eb88721ac2874c2250ebd438e1a7871107e53e8e3938fa28e8f1d1c381418b820a062c870c04b208142e64419073908e1722836c80d1105419608d8160a0bf05bc821505d80fa4172813c6ed20c93f16075905e9f4313dc87e42db81020b6a446c0f50a41222604190fa910f0cdc875488580ca41ca231c4f908c51dae08b876a910301f485c487f82163e8243dc21b222d21e6036910890e3086c870486989e2438a42ec07d21d12156378906c90a7015c155484f8dda409a424c0691f8901d602f80748ad31bbc2b445658dde15922b0c6ef0ac106c603f81b0813301f404c42dd81020b720d9c07f036506de03f81b688bf019422f409580fa0252251c08309451176032845c88c3019423041b580fe06d2158c0630561056e030815a82b301840ac415780c2055a250c0830941129604184a4812f01f404b409b80fa026a265c51d09950e2635b8388870f1adc1c3438b8d6e0e2a2a4c6b50a91151e35a85468a8b1ad42a243858d6e0e12170c08105c1129e04184a68e071bb4381439d8de20e722b3c6ef0acd158e377856287471bc41d143a18de20e821cfc6f1073d1b5e35986d68a871ad42a147058dda1c12384c6ed0e110b7e04082de80f301a403c482790e2209a404c88110fd1ffe44088088f6722043d9478d91021e3239cc8690e711db6434876c8ebf21e43af473590f21cd23f5c8790ffd1fa63f587e88fa71fac3e947c78fd61f1a3ddc7eb0f751e563f587948efb1fac3be48479092211a419c849106520a6424882890432124410480d909220323c9c8490f25213642e884e9017217440546a9911a1aa241fc88d10991f763ee883e902f1f7440b483d907a215241dc85310751e76429879c8e6f21ec39b47ef90f61fba37ac8890de9220e44386f490ff21fc37a4863910a1bd239dc8830de91aa643186a8802f1cec00b47398e72005a39bc737002d1cd639a8016a26f0e6c111833307ad410e08c8061208544b610c912ca26b03f40249040a12b01ac84a507f8d6e41fa85ac6ef21691c1e37687069fdb02247f64fd780ae3f5a7eec0891fb912e604584b88167021405940af810a02ba15bc06b056d0ad603582b485e702241794f8581123e120b3c06902cd02b604280ac8157021405540b1810a02c20b0c06902c13dd60438f74839f021c0e741cd810e07320e9c08703a50aee03582baa2671ca437e5131869e41ea897c79b04a505ee0bd90908f4b05a48484177845e01a40bb87a4a25b01fc08b81d903610d463398350a2571f0c3dbc85d0f6d44a6117816580d20592106c7311efd082e10686fb041505e6034822f02fe05e2893c73107823dfa7dac5e31f6944960fe8051029d448e11985df04f944862ef827e88d301b4234511f8bbe447611985c08fb73f2c2e04429907a1f6a210c4290df21082402c7dd10093f660268fd880f3012c03c511b8ea61dfe43c877ea23340c415842b380d600c41595117822a05ac0ab511582020dda889c0870472441a814c06b20514446149834d208d443e11780e48f5b033406885c28ecb1eb417040c78eca031a886c04d1f55442e2aa85fea213043c28280e4a20f043c83ec50701c9417682e809882f3058400e907c80f305e403c510586860dda881c3f904a54406040906ea1ff)) (q (ReplayFast.packedGroup 6 0x36140a58e7b23b6378a66cc6c7270201b403580671d3633646578617126d3a6e65080dd01b60364065806b059e0b1c7688ea70b760ddc1b9830f1f9e15ac32a4ca180d6019c74d8f231d0a0b1c6504f2380d6019c16082cd195d3a6e035806719ca3b4c15f8e9a9dc3156439386c701ba036c06c80cb00da01ac033805d1fc6121424593851e3a3cc47918eb7199616ec16182bf007e3bbc74a837306320c3c9c18d671dc21bf403e83310b0e15ac2b6827d1e5a391c73784c309ee3f129c1c417270622a29c3c2c3057e3a2a9c2c067199601ac75b80db01960ddc1618eeea70701a40338e13199605bc737460f853a183a9c0c06d00d618da9bfc72f01ba036c065837325920f04801537d826e405a9bdd041003e411a9bcc74f0ff211740048074a6ef04a408f820ea6db0ef41d9511b81de08940ee855f22de446c9b653758b0e08529b9c7f1100539b631492ce9cd339b41618e68a6e313649b7c43709714db608b81dd03651d6e19780ed0ec515d62ba83ee800f0e6c17c800703620014008875a800f1e1c3c287b10eb20b6c0038094a6d70efc7c653698abe06da3adc3290eb54d9e110811902b54d9603082290ecd4d8e06580c9086e016401b53618aee17ca9afc33105614d760938166a4cb07cc932535b878a08448ea811d07dd4d6645088b50272229a465d359119604dc46b5359826a04cc48353578d961c729aac6bd0da14d4e3988fcca28b12648a2849ca6a31a7434f92fea69f08c494a534d8422083c02880aea4bf195492f864ea69712c4274534985ca19429a3c65d0126218c40584cea68b1bdc25584e6a687165c2b0506da0da132a9a0c3c501520c8299fc44f08aa00da99ec05501654cee14e93398d6e3f0299ac6b726694cde364872f0dc94cd639d8ff107094cce4128550a66304d480b532f8c8e181a996c3c90e3d4cae198875ea65300b4823532787061ac2992d2970b994c8e2c8865f0e454c862c684e6a63f16ec39153158b064c5298ec08501120c82987c3c3010a021c9875253a4a61bd27e0cfc120fd4c6e43687bf20fd4c6683f93178f8e21dc36a53158116021c2d6857ea6271bc4988c6b323f54c3e2c5827104214c3631d8608a61704dc1c392fb260d4c2609b93078a6e1512982c7c510421512981c139070e4c063e28821202d4bfe2a292fd870e4bee3e38822a5f30214015801b010e052c10552f784d20e5297ac08501120c8a979c01b005a0aaa978c8470b9d4bbe43187430d19216e42d8862a5db25141e78920a5d70c8406a80c906ed4ba643187430d214b9e3788808a11f1bec37b908ea5cb196444152d78f8e4b5a971c08b01121952970c37d20094b7e2cb8562a16f00e403a90b710b91d163a28544a5bb1d0c4315227a44e1cea96dd24b0a854b6637d842aa5af21dc3684d3b83ba34ea96ac055015d0c0e35b87bf10120c0c1c552d385361ac2968c08106521d9a967c29305694b362e092cb819a14c287bd0f7094d4b260878530a58f0b3c75e52c5866e08ac3b152c382020c4405752c1846e0eb40e652bf8d821c1295ec10b257708c407252b982164ade11980e4a56b0cf418792b3852a0bca958c231068210341f552af820a45327b9c86f1ee5222e445886aa55b14dc2b152aba52a039404383b6a55312fc25e8d02a54f0d947ca52a58d1e4a8e3a18872a3a3474422e5085a10a158a950c10d01fe342294fc039097e025a867c55f09411d6e17c875aa15f05b4867475b812a1d6c857529d8c5e0ad294dc221023206c294cc34107d54a5e4238882a52b02241a380e4a527045408c8cf2a52304a41f7504f80c2413a867c11503ba08840d890cf02b14a3e02d8036a51b1ca438e528b86da0f040508320a5130ca414482f705b94a1e27f861308bd4a1611a92838246059a940c237075a0d1c1f5527f875a3fb293ec3c905b20ec21bcc101015d0dc61bc80cf06e11f8e7f887e2a4f7109493cc2010df949de2c680a9042949d62aa85f8a4e7198431f868ea4e3147442b526b8a6a49aa937c5cd24db211c44a526b8e0e151440e8890a4d3155c2c585f8a4cf1cbc37e5265823a07320a4c14f003a0522931c4430a8549861a383f2a4bf0d247ee525d8d6a218a92dc5150cf149660818530a4af1cbc92ac38d0dcd494e3ca81e6a4a31adc431524f90c61d0c34a524d820602ba925c821110549262cb85cc8ad3168c2b452478a6a206c2a1524588863faa921c3cf0741490632c873aa3f319648fc523f8cbe1c0a91ec7310be948ee3e68ff10fbd48e61758fd2a46f09c421252138b0a484a919c587246548d642185c8a467070c2be52318d021c0a917c5970ac948b641088750da948ae03f808323d614dc914c82f244f20742a243a38d4e0e8a912c6bb0da9488e22984eaa4430d1c1f8521f8a3a487632c84cca43701f40408361061148661de86fc84bf09bc12f80e4a42f0d9418452158272079a909c4b10af548461e483fca41f41ac3c5520d85d61942905c8330acd48260ca820ea40f1bd434d86d4a40b21f41be906b0745480e1dd86fca4030bac1d851ff901620c28fec37d074547e6041807d23f147ee84986d4a3f3147426651f78e320eca8fac07f00fa47ce12681e4a3df42d48f7882ea3e3110c30351ef90de1b528f6c7310df947ae29b8566a0f30d1c1d69078a3d3021407f80e4a3cf) (q (ReplayFast.packedGroup 6 0x218a9e8c6ed0dde26b29e7c6ad076148b635f922d26f90c267c08308a79b0f8438f53cb867e0ae29e4c41905014f1e14982b6a78b12e432a53c38d2a4a8c36b5035a06a01d29e0c515047e1c6c2df535f85164d7a715c7290e4134ee02b814c9a6334c469d8e2aa77f043c08585f6a77b041c1bb4575825615d27dcc06701fa3ee28e7c0fd239d409635d90250e054eee21884bd09414ee61fa83f307760eda9dbc12b0af20fba9dac23725054ece28685770b7d4ec6257864ea75f0bac18e53ad80aa02aa0aac42f09e2131c02291c720ba1d5c0aa87f708b94eae2c68214a7531fac25153a783da02b29d2c5370a854e8e40d88430ba53dee3818f7b0da945fe020917ea7430d9c12c5297a52e174a9cfc5db237d3f762bb81ce874b0e947ee539d843603dc827517d81d645f29cdc5410d6134c60ef81d91a614e6609c8984a72f211c3f35395882a1bf28a9c2290a9a0562766c2c31d9917b62f49352862f0c5c8a945e78bce17b28a9c01922a54e2e0ef938aa71f0c54055538b81d6025a88dc047223545fe0ef917ea70b01f419580ed0ed117b62f686fca6ff0bf404c5359a5461a4a8edc3bf0df946963fa909d9002128a843ccf9058633f280cc9070837106c8d24fe38cc2186a7e2c7c707153b763689019070d389e1618ef09c1f32f41628ce89c133b641618f089b3f1b1c3714ce1857a32c262ecce109863172660d3170fbd1aa634f8386851f0a3c14686a8996b330465a4d9580fe3f126c6c8010f41358e3df838a990b086c7134c83812e358a640c6bb0e0531de258864e98eb02a42754c61877e0fc2627c433094131360a6819e919721b445ec7bf070922c64588c4f03ba3212458c1df03b2313224bc0d9019605a41418c6c82a74e2c9bf938b092e1b840a980d90196009400c81690506052c6364497917a125c458816d02de03640a980cb02d20a0c0b480250032052c6cf48bd916203640a980cb092e05a4141806b00d222f46fc82c71be122f60b4806b00d2009400c8171029636541638d8c916303640a980cb092e05a414180dd01b601ac0348067004a00644588c83190231dc2dd814b18c20b1416088cb18f231d42c3836f062e427410a48b181b2054c065849702d20a0c458806701b6032c1bb938d191922c60a980cb092e05a406d806b00ce009400c816b029631c463382c506ee31a22e5c6c71fc5125e9c585590b9622f403680670a2e125c229851d116138066558ddd807e01d465fc44b0fde1d2a0a9d38b0ab2054c4544c6d80d2019c9ac41538c9605a4397938b0b96037406c806b00d2009400c91db0dba052c6368edd0b7632fc6ee82cf02a638226eec06b00d237746c68e0102e210646f84ddd80d605bc0b68d9f083236d265fc06b00ce00940b480190296319c4658c9587863a6a636d38b0e5e172c8ed86dd1bba383c16282c1004a05a400c814b00da019c64a8c6d0c2e4e0449b4c95a10e037406c80670032009c0b588cb192a32fc9c28c9c992b037406c80670032009c20c8c9519124e162e085bb0556161c7e75087804a05a400c814b01ba03640348067004e31846408c7918ea232c2dd841308320aac2c390869c1f01a403381531905377601281690032052c03482c70586054c7078d95083205c46fc4153804a05a400c814b00da019c9c281531bba05b466f538580d6019c6de816d1969054e9c084f102d2009400c814b00ce017449588fb02aa054c44d8927126e04dc15782ad08b631c407a80712079476e37286c9270a476c76e89370c2e3cf29c5d38b270a4e3a8e9c7e11d4f0d9c2004e85885e474a657c06b00ce32bc74282c91d4d4e361b3891c8b974e349c285cb271f4e4c393938ea7230af415f8cbc9d0f32c49c88e86a727037406c85c0a7230b24754538581ba03649c2538f8c961b8a9c6c5cb271701ac9c48ed7058e192c7b3538980ce339a9c2c6c70b814d667b5935918d601a4033938382d631ea9acc0691ed6019c6474f6b9ed605bc0b88d909ed7368c0b68df29ebb0ac43ba815a9eb7009400c814a99d705bc7394cbf80ce33ac1628cbe9db7333c70b816d1ba9172e06c85cb01ba17049c18edb26b224da76ec16900d601a40338025003232cc703816d029636ea76dc0dd01b601b403586110cf23b2e7ad8edb1d96184c76e4f5b9ed63d6c30a8f5c9ed7185c30c8f6aa7071b842458f30a6ff1564454535980da01ac93bc6c90c6d476e0368f26a0e73c143e04f238cc21c0a782d07311293b861fd87e9112d330615e8cc09da30f1493b4ca1849e24722e5cee10dc21564650847f0b95262664582c51919241e06d80cb06ed22ae16382cf1cbd172e65087270d8e037406c80cb071e22ac48385cb07c20eec39084270b7609f42c39202920f24cc3938243120e253e1f0890f8776109a483c60f0b92210c3df88fb20fe246247fc8cb26b122ae39386c701ba03649bf84070b761c822e5c38f004a00640a588ff1156172c48389890c1e41fc97887c491ff1c9c36380dd01b2032c6cf8409082a09f43908e9b0b75172e45585cb121e04dc45e45cb8b96210c3df88fb0c1e41fa455c94f11fe04dc4554e9b8b0e1bf26cfc06b00ce36a46cf82c718c536166e48c69058e36d266cd2fb0fbd328665080db019601ac0348067004a006466c8ce51da638841618f0506ee0dcc18c841905ea) (ReplayFast.packedGroup 6 0x192c6cf47e58e861f928f7c6bf23dd4c7e0718349263d54e628a85baa63f1cac98f5537824e058aa9ac6cb0e3d4a8e9518694aa67405c2a8953182d61732a97c3610d1d54b63218361278554ae1b2885aa5d30d9497455299ff2158a806d00d27493ec62ac838d1f61549e2ce8f2290bf211c42f55258792420aa91c559071d548602a8212aa3f4cfc303551d86f651d2930c3b724c20ecaa8dc031006a1502a44c137291148260cd9208a9b700d4a6d436386c60d5c063551986be1a3aa8bc0d10b8140f6098903caa2b1cd4a89c7ed089554462c88720a55b093c200481f9016207a7f3cfe70da93e267c492aca40f083c10980ff015d47ee90387c7070a1a8c34f91faa5bf14dc96f550f88a21832a86c65b0da5542e35e8b5ca80716340529402860f0d84183550986be0fea011c087004653d2a83cf611cfe171c7b354db80621504a6d5505a9de0ec2a81c10d2039389e75c8e271999540635d94aea46b42d42c99234a9ff14342879486a9fb1afc56a54fb8a1a1702a7ccb030b262c02a7bc51d29b1424e3599092a9eb0ecc1da808929dd53ce0438089076953c628a8fb2a9df0dfc1c08036a9db021c0428212a9d7099c10a80fd034153a635f8b3ca00b1adc80254e7a8e65372a72c3e10849538e107821301fe0a0a903c877240d53861b38b44a9bf0d2438f54dd8e560f8439054db86fe1ac2a6cc593246a3dba82ac06120a91ba632286e8a9af16747828c80a9ab09b421354d386f60e12a68cee10e09533e2d18c80a99b4a9484454cb85420e12a64c6610c7a1a32a63c5a30e055316a3a860ca9873efc15554c18352159aa2fc53928bd52fe2ac8faea93b1bbca4e54bd8dda52ee40494b78fc210020f4c24d296e07a2a5cc59d203d524e17e838aa90f1c9ca4353f187764fc439594929ac7358c36b54b78d6e1e3c3ca8ff10dea52d63518386a96714e42b054b18b46165c5f354778d7651daa57c6bd0d7e2fa2369c6b30da542661269098a95b422c36a54ab8a722aeaa54cfe72111529e29c8bd4a03b163480e54a583f60c8aa32d4650da1528e09b8544a94304dca31549b8f8e526aa4fc6b51f11527629b92daa9371a7c1c25499826e50daa4bc0ff0155277e09a89dea92b1534686537b820e4deaa49c3e1279d152697e8548a9231674381548f83920fa42be86ab0e4120fe41f886aa7eb0a7422193f4a91b15e435852db8d6a4b6aa45c6b5110620849be5489a5fa4df2a43c6c70e39521602980b2a7bf161c1df93dea90710fc3584fc59f8a1bd2a40c3bb24cd51fe2998546a8fb1aac2be547b827250daa3cc053015950de9a89436a8ef1afc5d95475853a0e12a39c6ad1fb551c63e287c710421bd43508546a0231674808546f8b3a4c929e7d3cf0e4151b61168231076951ae7e983b1046e073aa34c391033d519e0538320a8cb21b44168f6ea8c7358c36a54618cfa1722a2fc5a30ac151761249296a8b703841f954598782499aa2bc72727dd515611b83f0a72f4e5c2005235905a48d2a29c1a923f9514601980210295513e29580e4a17b42f436a544d8f7e1a9c1c2544b84b60392a24c72b0e39401e8039172a5c31bc435b92e0a88f3e248f554458d9618e2a21c4370c0d510614a8608a81318f4791940911214d5631e9354a87f114c997543d8cc218f4427543b846a048c0e75439853a1832a1bc6d5286b21b43df881b27d550ce3538544a8630a74a17c4430c19232e46586d6a7e30f849f846a990121cec4368ff10d521b42a11c645284550b612681e8a8574fcc2a2542982720e2aa13c6450c0d509692585469e471b0479154238d9218c2a10cff10715507e7778e6b0b8e3bca4e3c139026e271a857c54d215d358e6b1886ca83b14dc9a14ff78a6e4d0c35d8ff69ff714dc8f58ffb0a85506e2d18be4a133100484c86d09fef3fdc3685419845a109aa0bc36d06494fc639593f0a82b037c1414fe59fca1b5aa09d1fd200e41fa445c88b0da9504609c824d27474e8c80b540f8a52154c2fa540d88a61832a05c45705521832a04c86f2111501e35986b516214afe33092bea80b08b4072540388ae13aaa00c61720494ffe376880910da42229fec19f114d4fee37686bb26214fe61b3924ea7ef0cf41bb53f58a924fce97d838aa7e3193439153ef8d8e1c829f6c22d05014fae2a286a7070d48163789204a4a71ad409c9252a127424c36b53798b3a40929adc58b26b5001e1968006a07f088c81f476584461d928bfc0eb22fd3f8e3608fe29cd303d49bc48ab915639a23adc07d0eb54b1603192c4a59b141c96644638452118a8efc33323bd45a619491689f4303d47d053c982164f227dcc0851f714dfe021937ea70b018c9c2537b867e4dea9b4c22526d14d2e2c2934aa4d309ac934516f81de45ba95ec341257915a629c8568a34703bc8d142db86660b6a9f4c4f71111221619a88848ed705c43b54881807222029f0c58727c14eee27793baa76708e49d953e784723f729c5c041271531d62c68c74a7cb0d0c7ce513f847e44fa0afc10702bd21ee030887a90bb03a442e4fdb87763f6a7d2c72d1f4915d611c8574874b0d1c1d24d9f8e4e367a8e6c2392399400639390009f0b0d147c253e383063f2a9f0c1c30afd4f7e0e193dd8afa1abc1db53db80fe02048fe53d98a2a4f5e1a480e4a7ab14742e453d38dda)))) (q (q (ReplayFast.packedGroup 6 0x2caa2b4c3910ad2232c1b38af715fa2bd47fb8af0909f195416f8b1b1642213a6b6c6590de92fce29f857c97df19643694bcd8da24224a574b2181524d04258834306ee0334137935a96370f14191831d013a4412427c2df07da0f142c586fd236e195428781d7053a0a9c1548391109e181c21b84b917922c6c590866f208e2f345f786b70c862eec5e9cb7f16a62f4c59a4bbb8d6e2e945dd8b830cb21bb47e04befa80e190c5758afb160e2c945e9c6f1079e19647ca4bcd85ea3af47738f191dea0a2c19b8319277a35b487e8cd09793143c04586ab0a7e00dc06d93810cf12c861e283530642027432a850f05be162c8db86fd054e0aa44278607086e12e41c8808b163619bc8238b2116472c8c5e1c2c5059e32aa591cebd05863342590c0670906410412f80e50b5e17f2427c50f0116213c25b8b210a7e00dc06d9084964312dc2c5850f01162c6c337861f0d620e0c9bb802504bd2c6e2c5850f011619e406d8037038215f42f286cd26ee1ac2427c50f097200cc21f83830d62187c36645699dbe3bac71f839b1599103e32c931085bf0f141758651081e0b7c0e1858727ba44fc1da42df85be0bac32886550a1e213c25c843f086e181c30680290ad2022c24f83c516362f4c9c980cd013a0dec190810b16421bdc325837b053a2dc45e1820b025e529c59183890f8a20842a28b5e96472c1c58c94f716452f0e1d585bb279d2c8614e86fd0422085439381a9025e2dc459083890f7a3fe4a53856696432c1c58c923516452c6e17586510caa143c42784b9086e181c014808b1636191c1e2867922ba033c5e183b496370b7c20782eb0ca21954287884f097210dc30383c50dfa192c39942df85d6194432a850f109e12e421b8607078a162c37e872905be191c7cb42df881e213c2b482eb0caa194428784b9086e181c1e2858b236e1bf4394842d005200d42f9808b05ea0c8404e82df0bce17c42ee8b710dde0e4431d865f163653847358eed1dbe3bbc779821f00ca020427880f90b4611743fb8763064e0cc48238ea296372f745e88bbb0d6a196442dc36710b50b7e1c882de91970d9c57d484f881e0bac32a808b0ca20f14054858d28164d04257832306860a9c1bb80cb021600dc0df82108ad3103c17586510caa143c045849f0cbe0f1425c8029086e1834303829d0c762f342c586fd0e522c841bd884f06a60c641a1825f23aa084409781a90dae21b43df882d07122fbc465856915a9232e58d85390acd213e1758651081e195428784b9086e181c1e28bcd0b161bf4590837b0e5218343678391053a00cc014808b093e0bd4190809d179217c41e288cb109d2c861e28fd3076206ec87148cb8b16232c2aa91c2919718ec36b886d105a06a48f588cb0ad22d5a465c8cb1625213e31d865f05d60f145f980e503763f4c1da837b0792213c5904bf38c760d3c1d8837b17e619649fd8b2191962c825e4c72905bf17145e483b50376039419383991de23b8c8c282df0f561e5a8c2c1d7076a3c540f68e7107f203dc10e8256979b0bac32a86510a1e12e421b860d0c0e18ec14e843f0052197c1e28bcd013a0c841a991850dae21b443987bf0e864e4c1bd868f0cb255de1c28ad0a7270ec4938c7170d61461606790858c8e19e25f7cbef0cb22fce4658b0297df1acca6691fb16412f3620782eb0ca21954287808b078a2f345e9c67301ca0fa4abb4bcd8d9e0f14399921917860ed45e4c64722b92f0e1e281bb03f60394266c3430641103e17586510caa022caba9393081e55d417586550ca2143cab983c50116127c32f84cd097200a421b957907ba181c1da863b035206ec072836b064202340fd94591786529c2b388311066202c44a8bc9179a487c5fc4bcdaad252c43814bc9978a42145e84bc397de2f8c5e58bf30b3a1b0c32c9270881f0bac32a86510a1e55cc20786ad01161634a059341095e3f3ca778f970c8e4e02266c2eb0caa1944287808b093e12e401484370c0e0bac1e295732af20f741da81bb01ca19bca80863b06d60c84368886d105a02340d495750cbe13342b391eb0a722f4c9178bd6899b5404368886d0ffe2f0c32c84cd0a3a2db25e1cbc9179a4de45e143dd87ba46129c9d573078a070c2c393dd076a3f3c9c99182aaf319cc1f080e52aef06ec1da55758b164d4a207c08b078a3f4c1d881bb03860f74072802909724dac2079340aae70f1404e836d064155c6288849aaadf070c2c0556d9de23cbc3428f3aaad7033c06683f2975b14dc29a8bacaa5354a443e50818d86420438155698d862da2ab3c6c90e5a154c32486e2a10b1b0c2d18539210a1c0a92ac72d0aae4952810c6c3204155961df83e903760eca885c529221552ae29b94aaaac7155c1c754a78a6e529aa6fc3e729be0ec2296c52d0a4a0392ab0c8190a8942068408550aa6721b4435887510362094423953291171aec4455333a66621aaaafc6bf16c555768508520aab74bec2a35559aa521ef2aabc0a5275555561c785caaaa706a4107526fa4de1f0294bc51d252d50ce09b873b200a2074a19555182da3832aa7c6c3153d55363618ad4aa97171c7895175803e45d2aa4c50d0b75513e291944eaa8f147492755459ff23dbaaa1c5930b9955068d98468a46b147491a52fd826e4bf28e1c20f23860842a9fc60700b60aaaa9ec5592a77) (ReplayFast.packedGroup 6 0x1b3c36a886d0f7e0e4c3568025003231b4097814511f626ac3ef87191232070c822c3bf0765406e44e80cb01b20a0c36780dd0b760e4c4d5c06900ce385c6678e7302de22a2472c7cb073d2276472889d1356250436786cd00da01ac7bd865f2add248e29a886d10d621d4a99881b1ef2209442390171fc2406c640854f0b92173409c842f043a13fc07c8253208a117a472c89d135624cc06e80d90e5623942dd95d10d721aac49184b123c5248e36a8875108e248c2e455d18ada5742472c9ab11f62394af54ced835642d266ec06d00ce337430c8cecabd71ae436a886d10361efc48c907f053a50bc4958fe1124d2396395889d13561ae449983bb07c24f3c39183e107761cac06586d510ea211c2e68243084e0bac8c9489d91f624cc4d588e5113a24aaaf2c29d2bc957a63658936913b1ae436a886d0b261cac44e8926abcf4fc42bd489d9036405c09c95e6913322649ed92331139579e4978c95119d0e7e1be839e91cb24ac499859d135623ec7bb886d0f7e206c472895d20fe0a744c995e5a85e3f82472c9ab12663ddc436881b0b3a265c2c888fb0d5648cc47295e5202e264aaf2c1391325578e7bb886d10364df44c955e180d2019c2ad8993202e04bc09c819f04d22392491c51d1245577e29a854eabbb197c7bd54018c325002aedc0f104a641c68388074abb3110c28b8494aba724ccae980dd01b217044c68025003223040a5855b026e37924d5c93d126657540a94997926626ac2ce8597132d575e461859d1171575636395ceaba726dc2ce899caba3036401292030dfa0f0c0e655cf925616744a047458e8a1b42ae6c54d10e1572e923886ca4030ef49004bc980da01ac5e455c98c860d8432d94ccaadf191c31a54e5853a5032a07c589281d39a62788e68a3bf088c8ef54b78e565392590c0a916414fbe2c3956e9f7308fc7dc53af877a4eba9bfc0ed26fd49a63969268a4f71c9c9f74bf38b0e2fca0aac06102a94136030904ca3b30f0c93d51d1843a4762438c16f1cd23f1c4388013000a4742a49d49306071bcc1808303296d524e404873b0fc23fc4a498400ab8f0db41b580e4ab6f1ca42c195b6a5fb4df41be92fcab8b1f8484153ef8d8e1c741a793ee8cef1b2c33b871ea5474a8c36a55c38cb22022ae0c1390fbd56fe0f18ff30fbd537e38f834929be0ed409481ceab7b09e4adc4bef8c7a2fbaaddc343257156e61f283e301c956de2d685faa9cb0eeca7255b5849a1732a0bcdd3199a05b470a50af813a505a724cf251c2a35a46668e491ba642bc79b55b38ca23e1431c55b1ab0a0dcaad7c085011613a2096c6ab0d5a04b2011c3bf01a603541f98022ab5b03f4057400781da001a63cc17102d631e2ad5c7810e9556a61e1827123a9569e29b8546ab4b0f3c4f055a3847e0fc2ad0d221046208dc108559f854e1822acec0cf2829566e11683eeab330854108811d213d565e118820aa70700dc0df94f49ed7167485c4c8f9ed6323c9c18c6aab2b0df4ac442a3854641faac9c2ab1365564616c9172ab1f1be410a53ff81164ffaac6c23f0765562e1e78a96ab130f3c1cf51bda37a15fa5f9c1c117e5561e2e0857eab0b0cf41a18650a95f1824a57958380b6181a8b7c04522dd54fe14b953eab0308d48f3c12302c13c0611b83ee9d9f00c48f34ce39d9e338c1618f00a7ff10dc01b4d938d664ffa637cc931b4e31bc0b78d92aaff04540ac4c93992631fc0b88df4992705ac0b68c92aafb10fc25c47418e820e12a03c6b7280d55ee1a582b49c133824674554b879e0ff2a0fd41f07f2552aabccf151e6e1c0479d5569837a15f28c2d18516892e765ce859d172d548e32e830ca70f0a84a0949b39366327c9c38e8297572eac1e78b92a9ef049c35854e1819e03341f854af8caa32e685f8608936726cc65c45698ad21942a25cf691e9a1c047b353dd869a0ad27bdc6bb1ef54e4e75c8e97057e3332853c3cf0f82429c1d04bdf8a864e9429a8bdea7033aec77982c3199d26ce16482bd195526ae4d989ab0b26267a9bbccd11dea0b0c75e535b842a084c12d83eea40b1adc9025277879e2cb291ac3cf073932e675193871971488e1c190eaa38701640a55185879e2cd287ec3cf073a429c3845085971a168c5c750118b1646da7fbc65917093f0608f81210d613bb637295230dc53b9e35d95689cd704dc8084e3f81a203841414bd382561ac25e4c64524ed2f0e2c6922284cf099ca254bbb97863a8c1638cb8964316342744b1b99d222046c44afd8b0e15ea427d31b211115a62b48609054e181c02d8655086e213c287808b078a2c6c2c38bc90dfa1ccc57e85870d9219bc9c086b1006e047c9bb8129042615f411991e895fb213c32a85690c0e182402d82a71636161c21b8bc90a1e022c33c80db01be00dc0e08afc963710dc287808b078a12e49b8858d26820d0c1bb80cb021600dc768811d042115a658d884f0caa143c3028569284e187c16f83c50e661bf42c686550b0e12e401982a7087e4c9a2b4c6550a1e19e415482a7109e1954287808b01b6037c1a1834f0ad2161c25b8037038214fc57ec5c10af915a69a08655093e0b7c25c8033087e15a257bc28b0ec9232e1e792be8ad30fbc153863b07061ac435c864b26820a742b486b711962eec1b38bd291971b4443687bf20fe2cc45978b371fee)) (q (ReplayFast.packedGroup 6 0x385280dc0390129056608c81589fe73f040a24f7b823206ca7abc66f05da194277ec3c304213b8696982f29d3b14342bb936e9cfb08dc1d691c49cf3157473bc50d26dd39ce10d816f2bb5399e9698fec9cc70cb481b4e23886613dc22f4e1f807201d2706c239039931e611e81649137226c63c8c689c0f020403f8d249bf300d401992229beb120c2ff4a7b878a4042532ca7b1386093c5324df3820a08bc1414ddb8e5a17fa6ddc299068a411a6d2c1072135363ea71822f041d361e025814a99d704141414cdd8a1610ec2344cc1a57e32ce1b38ee099430d0c8738f969927140427a85c8992314043344c738b0616b42be4c45869a0ae20f1cff303c530ce8f88fe0936f143425c49ab896e15ea4cfc05b27fd265e26a92589327210c44792310b91207e265881f1fc12636ae592249317157c71849738c321854794496f845a021c086905092cf08b40e64203840a080a4aec03b022e076407881b32b5601d24a9c469006a0ada491c10900ce08fc83e491989ee10cc22e4915822e08640d948e582464f9a202c411080a1bf2450c22922bd2276081850309aa02b401084b8913705c40b78d8e8ba3147480443d391ca1f8202ec05d1255094698087de82a70f24a88405d80ba16440a988fb115224f47bb886d10364df4493405d802e04c4454805d29ba23ec48c92fd124d017645489331942017406580d9050622a40368067004a00642e8805d0196036414183d3002e22a4128806900ce37cc63982c7072e1b846fc488ba8ae156a2e8c54d192205b40a58da487a701b403580691be21534731425187a6094447d43d382620f4ca6e891887a70364065806900ce009400c8283029631ba128c933113a04c406c80cb00da01a4033953b04a20a0c64983d312de093c6fa854d1ced0f4e35f8cc084a301a4033872b0e4224f420486bf1926330202ec8a9002e04c406c80cb00d2017479b93891c4605bc73e8283083a1024390405d82a6156a00bc8fb0262005c128892b00ba24cc2e889411eee1b3c2ce8f7b0cbe44e41e945d18262005c128892b0d9e156c02e80dd01b217044998169032a066c4a0859d2bba01ac03480670b3a3dec4458e071cce32cc2e88dba911701b4034861919ba39e470f8ddb0ba303c443d803b20690f4e2ce86bf124601b403586391315017602e89331eee21b440d86cf01ba03642e095e100da01ac2ce8f7b1e4e3aec32f94010c7224da02ec9331eee21ac35f86b301ba03642e0806d00d601a402e95cf1136250448e8c331ef6222c70b8f271d76174419d84ff07a6152ca00828f22310946128892a913f0f0c93342519266094448889150b3a054a128c25102d22574ae9425184a224f42ac801684a324cc46095d702a5005e45080dd01b21704499806d00d601a412886ed002e1acc35d922510d63de444f859d0e0e4e247ab8ed71c46379419b854b28020454113816d02ae0a3c8b2489f802e0944912886d10361aec49988a101ba03642e080cb00d2019c485889f132e26144b388b918de04dc13e8cc10a8a075c299895292cf261491288770fd221d4423886d103601b403480670342090c2e994370a2e4e6424a88db088609a42a189670a66552c4a9489f80da01ac03480671eae3b5c7118ce71bca3dec445940109fe118408a822702da1fe47e38158802f094445080dd01b21704495893300da01ac034806700ba16740a993891eae3b5c7118de5188a227c01d816d022a23040d08243131a152c361859d0dda1734421884110363de41478fe10e0e10bc00b91ca84a3228409880db019601b40348067122a267c4d581a1048609444db815324ae25cc1bb83671c1a153477e4251933e24cc03680671eee21b443a881b108e09444c949ab933e230c4ae95e3136d257649995cf02a524be32c906c914322844cf8915025e04c40128019132605340a59017104620843e38875133e037406c85c101b61f7c4ae83bf1eee26dc0a99257132e0fcc91981c3116b1abc1d948a181ba03642e0893300d6009400c8027029a052c0eb8169125616749c48ed705860afc7838e9d05560bd418c88811b0d226635686ab038648cc1df91f6826304c40a988a0826304c449988992baa267244cc899114304c449e489d80da01a4792854d1c292266499859d0d8e25022cdcf250c2e3ae2098c89d123a26ac49981310b2624aa142d42f274904c6098892e84a33f84aec85d2826323ec367889d00d2019c01280190262161c0a6828504a205a42ad8c6e84a3009400c814d0d9e01a4033825128f651a445a4251804a00640a6806900ce51a44504131926623ec4d585910d5615f40d48e73043e094412689330d56164435c86d510da1e343e588990f7e1acc02e892b0b361674467901b246624644938ceb0de20df41cf907f079647f429a813102761d8c14488650c021ce24a9c8db2466254a80dd5e9128139ce35c8c6d8daa21dc3f48ea6913347d444c45d190ee1fa443a884704a2174407d84008a77045429d8550935724cc35c892b113a26ac36a8875108e33ac09786cf00d2019c6364ceb8daa21b440d9017124d31b62e6824328d126ae44e88a913561bfc06580d905061b3c06e806900ce17041c98e1719d6333a4d5d01b113a032c06c82830d9e24cc06e8393135625cc2e088c3049e39ca4d5c89d0196036414188a90d72) (q (ReplayFast.packedGroup 6 0x17c8148dbb057233dc67d86290c46341468884ff2c561d348285639819a037c311919306ee0aec1e08322a1b343646255495861e0dca86cd0d9059a0a4c67b429999e201bca4a82990ca152561498cf7005a009cb1c862f2c7a52546825639853233ec1498cf7006a00b40138d3f1a0a15346868d0b0a2a460c38d823f2c72447cb148110ac9708ec0b3564982d2055c685821b033633d2b23c50d1a195916823803102c5590e8468cf6a21f042c887564189de10c4251561f8016055a9bdccff25a258746878197221a33dc165937b19f958463408d08a5a333e4b0e8d0f25a23444b0f8cfd2c223f641608cf6ac3f5874ad252d199f24b44b0f8cfca5a30d0c082961b06ed3d763088f5d1a120d1467d833f19fa0d346888061064e4b4441e866901c6037c37f87011a1a1704b1fc5db1a153d7619f8cfd069a5862008c22700c200343b1906f0f460044158400d801600347ae536785621dd49b3563d8c46343c06880cd019e0324b1e8c4b021258c4b09d6131a1158f631182cd1a1d53de09294f6ac771a046875639821e3424b1c810718960afc67c80cf2c7a3414b1d82b4ac7b042c67a8107189605bc10d808100be043c68480e710e215348288d0d0e921d343af962b066a34048bb8d10ac7700d40688468ac7313bc27896379a0e3374682563582d205bc0b08cf0ac670b3c68755fb847e1c6c32695fb0b8558c6033810701c958be1878370ac5b0874196875eac5702041998762a1f30cac1988cfd21f233eab14c5090e36176c2e0528fa1d64a3ab13c68b1a1d47561df91d4ac4b46fc9dd5623880e33fab10ccf7059633f2a4ad1832929248e27e89231a19587e67f910d057a33dab0ec4911a15586e20c8cfeac331a146885617885e340ab0ac6851a11584e3458cfcac23065c67f560599f64a0467955a58d06343aac5c2c50586343c6258685091e3422ac3cd0b033a33fa491c4f709e2341c684808b124555a60bc8cfeaac70b2467b51cb8312342a0bcc179030233d410c928519e505e610b816482bf057c68782c119ee465c67f415f88fa34142448d0301020ce4031861909fe10bc0bc8cf519fe057c680848f08be472c6845509830a33fa9bbd23b073d461630f86b09bfb0f1404e82149a2f54243f194ca9a272d0c1e78b3298a72a64ac58aa8931326244f94a1fa30a2dfa507c3bd18a5273e4e782fb05ee345a4e7cd1305f237f24e4c9c7141d26ee4dd89c9144e04dc50f49c9826604d454549bb939e26ec09c89c8a50f161cab452298b1a138a6efd2291bbe130c6845229898e12f468350b7885e4a1a84ec11520993f4e07490b69d3301440a64d5da13a20426a4c059029934fe28984688027004c22e4c9798be3a6475e82bf19a1317e62f82c70582327a62fce83059a32aa62bc6e32ac61b92629cfd3046e0ec2537c2630bf1270e4e18a6f026e28ea5ddcbbb18be315c1628c5298bf0b1c1678d3e977735746a48c5e93bf2eec9bb4989ab4a278a455c8ab1312325a4e3c9c713be28fa6dec6b1075219526c2c53724521582654c3cf166116fe2df958701c932766c28c9d18e20b0c6de4ca58252073264ed605058a319a64ccca51952315464c8ca51952315464e4ca9994a0b2c16682c1195132661628c98861719741855397849e4e5c2e6560f89ae15ac73b50c580b24312b06c46b0c0d582e14e8fc4ac1314742e94d9b82724012698cd311b35581e2c59132ab0f035c069808b010e561ab02c2c7059e36d2b01d0170d6a492ab00c2fb05f236baaffcffd0acd4a9e04580890cad3a0632d92a6899f024c2674dcb82da372a62ac2c7059e0b347404c5198aa57fc62882f718ad57fe17c82fb193957f68148608abf717042c18580abf31e24afbc805094d57d60ed8254a3971ff48e54cb78112021c64dc3bb0769315662a8c9b05fa32daa99c6cb2a6557ce01a8033070557c6019853d23c638342bd41cb80660bac1c0920d0caa3f4c28781cb097157be17583bd275e0c8c08080acabdb3f6421555eb869e1942af4c50f22b9578e4eb89e7027226f2af0c4ab0c9d57762bb8fb2a1ff43fc48c55d98fe61fb2ae7c4990936573c26e91e0abaf042c19255d581ea435aae9ca7d02722f6aae8ca71026e28f2ae7c10301fa126aae5c2750bfd56ee21483d8ab5b08b487954e7846608b4a7355ab8cd61942ac6c6f11f2945c61be91708c7336ec31c556f87c2108a996c3fb0cbe4cb2173c2e71fa554ce3358630aa231bbc39d54e3820a09f2a46c5152b754f8633594869d5712c49f04e8f8a2a14343274e898472563265ac6cb0cd618ca652ce89196a3292744ce8905860afc7474e899d120b247554df7844208641128df698fb017c63e4ead866a0cc41948eac98fb01840328c7ca8d3171c12b542f80be03cc19480c6a80300d40168027003e0efca824c818b2e32027f4c6bf0b263fa29ccc6fb06414e2621884a326e74dcc2255329809256b2969d48d076d496617583b5076204a49f38654a4af1354028924ca4630474090857ca44719843608856a3ef077c0ec8d22a397087407c87689d173a2c74c8ef5057a3af2745ce8b05960b047514e8b9d160b1474151658e5656e4390515f8bea04342fc4d9b9a16366c0ed8da6a27300cc0b35119809a530a83ec65b249d41b699480e49a930b0c6a45051807a01d281acccd02de) (ReplayFast.packedGroup 6 0x12943b4880511123444ac58cfd2c460dda444c4ed0a2614542878d051a1a222468340bb856633e4031812319e601fc25282230176140457b84ed0a26145428787691a0a343468388051113157c4444af781760acc67c8127024a00ac57b91851a1e324623082c5058e33f4b188c4a95ef02ec280812319e60acc67c8127024a00cc648936915ee341a9b4c03301764da469f8d050a02048c679807f094a088c1598cf900c604940938c910ed220142198461094e157435887150b854da605d8501024633cc03f84a504460acc67c8063006604940938c910ed2201468693e31a0e157c253843326d14f8e6798af780c6193457b8cfa9923324468684fd26d334fc68251cb99fa3a3e1618c4a992319e4428c7150d611406012802b08c2039c96880e50a12342205dc12319e6088c1598cf9094a044c012802b08c2344428080e725a2039468485050a0e341468686190e02342c05d8851192102ee9688d090a0e34342818d070abe02ec3c2883b036616a40eb85c504964f8c67a45019a2214040918cf300fe129411182b319f2018c27d8769100a1d9c41e8e8f1a1a472c30c86151a0a343c66e84751a0e11bc684855f2776340a8e5c701094a3242747ccff239631e227dc4ff09f658da280cd11056633e40318123004a00ac23094f70d96059474784ed0a0213d46868d091efa1702747c6111a2233cc111807f094a1d9c063883d0f0a1e7433487011a1a3a3c0b4822302260094015846101ca170c2e0855d0b8a09d40db8cf5079e096287cc1250d6112961938031208e12923c4c2bf19ed129667c833119f60cdc680965b075a57e419c8d1108c21294686871b2bf614fc2e144a599f20cc467d83391a22193468383371a02596c1d68cf30732009487c8d09018a044c2af93690f12201425384a508664aa4682846d1a15596e67c832b19fa118401583272bf20cdc680802501ca0cc467d80311fda0db41f555f999f20cdc680832708c2596c1fa83391a22143c68385131a0a10cc28a8d0d066233ec19b8d01018a044c1cc83ad19e6157cafc9368acb70ce43388d10a1f30ce468884610a1243e29b3c3390a9a18649b3487989ea13fc27d8d091a0a341c0458878acb34b4403a565789ea0cec3b1565580c633ec04087490ebe33fcb0fcd01044e33c41118cf30246087467a8461030205828c7c62119b941ee1a1907aa0d3562c67e47d7830641a219ac3350456087c6808cf52c46463a19ac4ff066a0204b2a961f0c321f5ab0fc081066a13fc03292d10ed21ff43af874908c2587ab2ac06525a21da43fe875f0e921184308961f90d258f40048cf100ea05a40b253e5866a0b723b2c6110eca1f5e9e58cf88ecb5874625861109e24b4403284610c32344428a83431f2e45dc37f8d010fae43d40728cfb010e0a2c3b28cf28faf0cdc0348cf1044e33fc9f2890719ea0fdc0b783d90fae1f643b9961f018d43662308327065e58c467e4f9b8e7a4d7a230cf9b189611848ef8d049f37436467c8f9b08c25916682958788f2342a968c0f501f2561a8efc47b1a1535766ae85209f370b1c6874461ac8a342486c8cf900c6085c07080df09e21184678823b046a08f41178d0119e6343467a833700fe171c07c8763018e1d7c3fb87d9101e4b4462585211a163e6c68896550c22185c33c8d0f0dfe12146818ddf0c9a477ab2ac45f058e10bc68784851a053e6eb228d0925a2312c86c8cf900c61184678822f19ea03e4278823519e601fc10b823b1a020cdc3b1874d0fee3e6c30c80750012117a968d6451a1213c42308cf1046a33cc03f821721b233e4031822f19ea03e411d8d01066e4a4e3b191498fee45246854461ac8a342427890d919f2018c10b8d0b25a233d407c84610a9a343411f82391a0233cc949833700fe1d8c82687f702de594e62591498922121c68791491a051186b228d0925a233d407c84f121b233e403182172caa340411b8cf300fe594cb2b87630fee1182b2bd6532c8a34249688cf52caa340411f8d0d0b8e13c407c88711896342c86c8cf906720cc46888cfb090e118468187f7102614843268ddeaca7591468492d119ea13c407c88711896342c86c965319f15956b228d0925a233d427880f910e2312c68590d919f20cdc00896538c2e124468752d1ac8a342427890d919f24b4411682330462312c6798d0d1a0203d42a68886aca30b1467c5645ac8a312c2468d0aac9f0b0c67c5645ac8a5936687848b1a15591686c82c719f1585e326863281e703dc079958799ea4dec6255509aa12410286cc0cd01be411c00f829321b205a48208c4b1f36585c68850d981be411c00f80cd21b2561c820563989fe344286ccc4b019a037c823829319ee0b2467e8377189633fc1648cfd0832101c86c8cf4ac2f33dc16682c91a1e58e467e4f9da08e33e27cdcd0b1f363e7467a4f9b82d2037c0b78cf11f36591467c4f9bac9a3e6c687816f19e211e468280f1042e017c11d8d01067608d4679807f0ec61fdcb2784852c2e117ab27c61908f234127cecf9b1a1e3e7467f564dac9a342a7cdc16901be0b1c67c8f9b2c8a33c2b26c4ff09ea34142398d089f3705bc67a8cff1f36342ab1ec54d08c13e6e7cd8f9d1a1d477e8ef8cfa9f3b037c7ce8cfd0d0a122c6844f9b819a037c3418f9b19f9436686c8d0f189603c4680821701be))))) (q (q (q (ReplayFast.packedGroup 6 0xcf42dd8d1119f618649af8d8d07b100560938d0500e633c468582b319f2003468680bb19e6044c012802b002a086c1138cf51a024dec2ef83b918960b6c6888d070c3210cc0388fc91a120b0c4348cfd0ff24ae42068fc71c7e592467f40718bbe033c071911f1f660f8c0e093ec802b049c682807319e2342c03084a50226140468881b70ec61d8482687f7002a116c1598cf9024e34140398cf100c2044c156873700e2594a00ac07319e2129403087630f461fdc1598cf9024e005468245018a020acc67c81271a0a01cc6788061094a186431287630fee1e8c00a4625824e34141598cf90c32197c0068d0d017633cc012802b08c2020c49c8d070a1a15dc07294450f5914061598cf9001a343405d8cf3024e341423080e30a0202040418cfb1a0e0d242bb8d110b861864a2289388a03140467e80cf056633e40398cf1094a044c00e904d02d20b0c8208c4a8a030acc67c81271a0a01cc6788061094a0d0c19e8d1119f61864231c08120624d7a159c2b30c620cfc67e80f300e633c41a58d01044e3d721ecc0bb19e6049c682855d0aee4fa468343b98a2a1c6c88f42db8a1a57720afc0250056118407392d101ca141c684400d8062003467c90491a02003467c815f19fa03cc0398cf1045200c415b8f5d208d003616d8cfd024e34141ec8d110c320ee40398cf104521534252811308c6003483743b9824e34140398cf102260cf467d83b9114110a60088d0119fe101c85143d985b633f40398cf10452049c682854d094a044c1a18501036e41ba16dc07319e208a40938d0500c2129407982c31896562c6889293036f0204041862519f502ee0938d0500e633c403084a500fe08843d08cfd05b603cc30880bb1a1a13f43b487fd2c7902ee1ec8d0100561e8467e80bb004a11843348d110352049c6828033003a1c6c0db84f70852341a0dbc6691a220f64680871b00561e8467e80bb004a1184079878701ca01cc678822100fe018425281130ec21e041fa8399036e15743d643d98f420f6467e47a18cd234440398cf1044201fc0938d05094a044c012802b08c20d0c280878701ca58c4085810f189633d4684816f09e241323c3c6691a2201cc678822100fe049c6828061094a13b428785150ed2341c68687fd0866153422e46258c9a341a214c64d07ea53bc9dc42db99fa02ec16d8cf9024e34141ec8d010852248c747442999fa0f6468080f30cd234440398cf1044201fc0938d05094a044c837854d22ee34321ecc0bb01e619a468882db19f201cc678822100fe049c6828061094a009401584610f0e1d843b388870c4a2004214854d19f63434685888901ca19346838433094e15743d685bb0dfe177c1ec83f919e91e1e0938d05004a00ac23084ed09e2039468481091d1d02ee07986691a220b6c67c807319e208840938d0502261184071834f0692340467d839b017618940db84fd0aba343433985c28cd31e1c67e80f30cd11e1e3c380e3024e341416d8cf900e633c4110811308c20cf41a08cfb1a020a2c1cd9367110a19a46868d0b0f424b443c08d09273e06da3c3c1271a0a0b6c67c861908c619a23bad0e51a0d19a60938d0509fe01cc6788221094a01fc03087690ffa1d9c39e82db19f2186400ac2b1002a117a231c1271a0a01cc6788113004a00ac23080e725a2039468485070a0634342318d0685b70b6c318c031056d189e38d87ac85b70b6c687862309f518960938d0500e633c403f8221022612948378d0b0a9a3434826816900c21d9c21487610f0246241cd913703ae47441fb912119e913ee6dd865085b701cc09381a90c760b6c1a682b285b704b43184127824e14142898d091a22342c23c963a824f477c62584fb19f2049c67e8d0b08f258ca093c03108c2049c19f82da89f7477c62582c705c3561c687412780e633c403084a500660b8419f8341067a33e46808cfb044e0204093876325a234242398d0a87731dd49af42e180e633c42528113004a00ac23080e52c62039c0858c4b19ea05bc10d8157209a3f1c001874f00e90b6e43c929d1a21057e19f82b2824f1e8c8a8935e81771e1c21487b105160b6c1af913680e7007405d80cf00e634441a18cfd069a33e41619509189501ce33480bb024633cc03f8127024a12943138cfd067a0cfc67d8cf905c201cc0af8c4b19fe0b1c68783b90c4a34121dcccf900c6118427f876125a203c46848cf508321f5c685407385c202ec3138cfd067e33e4031812319e60d04680833d19f60e6c09283b90cd201fc25284fb0ec220f4682861902be33fc62580f100e633d40c089f6907b02ec071803308d10b860918cf30176189c67e83411a020cf467d839b067e33e414584a520c20b82313d58b19f220f46258031024a049c1678d0f056e189c358483d8176033c00e95088cd302ec071812319e600940158219044633d4680937b257a0d2c8438c4a817700ac57b82b319f232446879645005600942308af701ca039c05d8d01056633e4031812319e601fc25293691a221864ac584ff19fa4af467a821919fe1d9c203883d2ad61bfc334536980560acc67c8af71922343c05d8d01024e04948c28679024a049c93851b1886657dc3b44af795ee02ec68082b319f24b442808d091a22562c67e91b119fd2bdeab484ed01a202ec68082b319f2018c0918cf300fe) (ReplayFast.packedGroup 6 0xab61448cfd1a0200f60ad8c4b211a33dc01e8015001a33c40858cf502de043c684822701ce017c6dd8cfb2c561d34b2c428982b6312c16482c3051233dc1498cf885130054067815b18960b0c7ce415f8bbe0b6a079c293251d002e005875f209a1d240028074801700540068cf101ce056c625800b02ae18147e38d030e9e435a006c00d08c2059a00ac15f002a33e40ad8e8e80e715b40e7401582be00541a68d112c2a00541a68d1102be569418b815b189601cc0af93c72ac501ce00a834d1a220d1467d808106963404193815f0902340c217861109fe03cc0ad8c4b00be00342308cff08be342c3fb80730ec6089c678401582be056c00a8c4a836f060c0b041798976128a0afccfd036e343c0af817919f218a49e54179855a342467e815f00da11840bc828909ea13bc6888d070686022c072428999fa0a241708cfb06620ab468492d102b6312c02f846319fe33f48c3961e82f30b8467d828b0662056c6258cff055a34249688cfd02be017c07184ed0a22144c6868d11056205e41148cf0856302043b387b105610b860ad8c4b057e10a2156ccfd036e343c23a815f836e59341568d050512118468482e11a0e0ce467d808921ea43c467c847700d233c40ad8c4b02be3e8419b833482bf086c113815e867334141448d090a02189419c8cf88c4b0ab4230806b067e41b2280c2e11a0e34146848501213633e2280c28902b6312c87287f520c20a2c1988fa1220a33fc688961f27ca0d0486942e19a0a3424278815b18964b44156805f08c2022c8788cf905c211dc67d8377220a33fc1a08d111a02587cb1587a3110911de230890721e90b861568461011643c467c8d0505120b8468883390c9a33ea19cc4f102b6312c968805f19fe101c680961f2c561e8c9af42e189e2056c62592d10512017c006846106720afc67b8cff0832101c67a8d01043a0f6467d96552c561fdc22f80092c6a01d2156cd0501c60b841bb90ed09da0a240db815b189611dc67c961b19ea03c4b268d09055a344428a850f0a02343468387f701064b1419ad6231a010ab60ad8c4b06720afc67b8cff061e101c67d961f066a3e84156450182b6312cb26850f0eea342223bd0ed0df636ec846832285c3038c1bb841b19fd057e0af8d0085130a2467c8477220a0b8223bc28919f211dc8c982e19a22186468281b705c111de0db8d0f2c8a06dc1448cf92c9a342417a8d0f02b6312c278876508ee33ec187878888ef3434968815b1896017c04083310516588c680822b20ed10362878654862f11d468242898c224f2a0dbc15b18960b1c166964319f1057e2068cf482b70a24308847702be056c67e415f88ee057c688961d1a1e4b8c0338461062e342428481b6862f5874b134289ac3a343c14491df1a0a5874687831719f2185c0ad82c519f9056e8ef8d0502be3444971937b19ea019c23080710686056c1bb8d0901ca341c1fb92d109e214542198d0d08be087c2e387f90fee1e7440982590a4205a495484a5809e410223bd61d1a1e0a2608381092c2506de072834d2ca1057eb0e8d0f02be184c68284772c21057e0db8d0902be341427f84831a0610bc22f87fb0e7a0a2467c81092c3a343c9af82c5058233ec214ccfd19ee0f6619e949485130a2418bd61d1a1e4f2c9e396208513057c68284ff2c3a06dc68484831a0610bc22f87f700ca197c9bd8cf5001a118431a828902ce33c48468dbb2056086c67e8cfb1a0203ccb1542898cbe58740af86351b760a22159c32f0ec50a26b0e8d0f036e34242418cf702be341427f8d03085e117c3fa9061021233ecb108289067e0ac61b982f527c90ab6b238d0682bf057c2828d09036f5874b1d415fac3a343c9718067001a057c67e82c5059633e467b804d052600dc21a860682bf4b8c86c937b19ea019c230810721ea58c48788cfb068233e4040828b1a02018c10e84771a120ac496887a32cad056e28783432c61049e278914681774f2c2888cfd08d200d49ee961880e706240b04071821e41ea008cc4b002201c467e806d1a0a13dc683806b19f233fc06584ed057e33dc18b90190bc2134c2984011a5c611840088343220d01c6035964e8023312c67e82c319f2312c0088015a052558a008c34d2c9d00360938d05017633cc094812b001a13fc27e84f709e234446868d071a121ac438a963f2765003605d8cf300e633c42528113004a00ac230800d1a1a005400880711a2206dc28a80e502b634249509113021233d467e8c4b02de4e720adc0711a220acc67c800d1a1a0094015815b19ea4deca4691ca82b700440388d11036e0034686815f002a0acc67c81271a0a01cc6788061094a086c43887632292312a038c00d1a1a00440af8015017633cc0938d0500e633c42528113003a0094015846100e233f48898d0902b633d410d8871189658c4083850d2082341c0b48083209d056e008800d1a1a01c467e801500e633c41598cf902be12940938d050c3210a2038c2b32b1633e2008c015056633e40938d0500e633c4252815b00e2344430c80111a020d04834415b802a0acc67c81271a0a01cc6788113016e03cc67e8343067a056c6888cfb0eee18647cd4071802a01cc67884a502260d3c1a48d0119f6089c8804015856633e40068d0d024e34142308d0b002a4b44079815f1a1233f407185db0686)) (q (ReplayFast.packedGroup 6 0x11d4b065259835655643ef4da9959a290409c8b2a95db2bb452f8139172927664ec8a4095cb05340d1400783ba001a4eccda9148526fe57289bf13b148de25f84ef20b933668af827b0bf1078e3ef824703c5283666c930693bb2774ae8813502662c424eeca0d138a04e44ee5233879e2b32913c3cf0dda21f4813906b0d3e56226d4c3cf14a5368633087d698c736a463182cf1b412bc635a86b715e127d624684ea937f27d452b8137137d27d609c813313e947ee306846f0c110cde19b83331d41477e0ec954aa3b74bec1c451d1824a592a773c6bb16d52dfe7738b7ea19f086486751cb8cb6546272fc10d1cbd257610c895ca35308fcb1451a789fa58f28c9c6c3292112b625695f0a3130ef492c5187878653528b3c081285d454611991a6a15f0f0c857510581be4412003c223000d452e16192c6989f13dc6275149897a59023c4c52f0f11322e0338c8a9be713c48c041b7845e06da4cbc0e91c3d05fe0bf8df2922b140c4cb402f83b22452011c02f0045451e396940e8ceb1ca433a4e0780fa381a0eac23503a944de121941ea25f0f9ca6f5121877e4e0a889c6b723f5442e32d92e8a20f1ad4a38510587c64c7a880c65b2a59008e00d8022a1e3162488550ed8b6e523a872c58723b5436632786550a264f5a869c0ff274d19a62bb8668a027015c80950cf81d657d20acc22102b1406e17c901a83ef08dc94a4073847204740fb8072a16f162429490ad88a6138a84dc34b0571130629b8883293a20cc2608560a11b17242b08517093e48a25f7c6bd17dd422e1ae86630d1d41ce2ce9072a10f0d9c9cb507b8c06545283bc42706a63e72837c66125dd41b6136842a99ab1cac66a5069875e519ca77504fa1163dda824c6c9206b508c31b876da222182229dc5350d7e1b54a56886d10d621d440d8825108e405c7f085510a761724023821b02d604f407c876d225d127624e9155093539ee32493369cdf39ec3708e6e8fb708cc3ed47d78cb21f5a818c24f0b9940a699986d09feb16248994fa1835654a27ced2a50da13e6e2c58ff49f1304bcaa94f5da6b21b52747c443265d39b632d873a9cbf14241584e5b8c9252fa183c65b060d39662ff84830341382e2c284ad08a213a26fdcd8d01ca16dc8b24d8d8b6a19c4a244d1181263e041864d0f8cd6193a686c3bf0b0e070c9034d0b8caa193c684c3490cf1276e0409076939f276c4e78d149a0f042c1414d05abe646ca681c3670fc242a2680c37d071133fe7308e0302de32aa67ecea107363aba67dc6b5244d33e60ec932499ab33543904cf787c23354a6e4cf58e560eecab74cf38d6e50ca39fc0650e7d335e1e7870698c30d3c11f871b19ae318438d823f069e14542e181c307e921c6278887099e3086c12a4c6184223bf46304cd78b0e162c9e0495d82e2257218bc3350c1a4d2c0298315062d188e3118c448ceb1b2c2d886750e39335639584250846523438f4c91839a074c11c857a9417335c25f8cd493b702344e78dfb05fa382a4e1c9c3141604d409c89da9417282c0998b0e991b1cc49014c8b820a4d3a644d14b0e41312e2f984950a0612e2260c4bd098242e25f6c4f9219d2f8607092ca95ef0844028820e93ef015c0298212924703240698280920f0ef417581cb05be51aa450c11d039d222602880ac910f49dc59e48858caa0c8c287937090f316bc943483d907a21e464682bf1cbd21e616482bd191520f672d8c890586396239fd0b709fe1cfa3fdc3ad0ae91fd617583bd06451f5e28e868c8f471adc7ca42d38c861b5485682d28f430f14107478984ea17f23c3c6bf0d7a2f823c0cac90a3a2ae23bbc08b0a1a4ada3bac5291f4d1d967098dd102da332a39ecbe10b3a2fb239bc6fb084919a611c95488c631cc41e192368c4b0f0c1dd81cc81e701ac079456da06a39c2280c305094744ac1c244778cbe1942231c49f0cbe193a1a6c3bf06991186178951e88530504768440d8c8e18221a6d23327de3a24a7d434584ba07c40b2812c86730bac32a43358962195218bc0ab02063faa170c10301550b6e37786b51f110ace279822b0ebd0ac61a792ba855b05a40a48c8e853303dc15942898786109a0adc6f72b1d031611b9596817703e48d4403d80aa4ffa00ac40d0cf1004607895cc801b136496a400b875a4b0493f83ef0b0e37f2002c00502b6312c0058cf906560cdc19882bf19fa340467d8cf719fe101cb17400b800a03140058d01065a00f467e400b800a03140064005802233f40ad8c4b058633e40088cfd000a056c625800b2ac5004600280111a0a005406880cf0192118408788791a12344427780bb1a0e33e421d8c9122ce343a05dc0111a0a13cc27a8d0d1a2218bc05d401182b613c427f84fd1a1234440088d0c80170a4c00a80cf02b6312c15a800b19fa0b3c6878e6d0c4658e4682400b802a033c230810f10f2342468884f10c5e3412002c00b000a33e4006c00d19e2005407380cf02b6312c82382b9205633dc16482cd19fa343c087810b0c52342467a8d05053221c2002c00b001a33c400a80e702b6312c02f82c319fa33fc085840719ea05bc10d82ad0ebe1d24144800520990ab6040807f2c090a2600a80e702b601d4625400b801a33c400a80e702b6312c02f8d01044e0a2467e810b19ea05bc1568cf9058e0afc687800b19ed) (q (ReplayFast.packedGroup 6 0x154401d8e72918b04f439583f701b201ac03380250b22537439081cd080e226c41e8c990076171c10f848b2bb632bc0ec82bf1c5d229e460891d114e0172458c8c1123a01a40338025003205340cf805c81b7230409e8937133a2444460890b0ab6247457281952032226c37e813d01b603640658067004a006401383c10c4a0eec05582f3116231444624ae592222304485855b123a01a40338025003231324cec8c31182261609e89378e56005a488c8c11216156c0cd813d00d6019c00b872b118646bc4d9490b9182247409e80dd01b201b4034806718fe336c485854d19ce17043958911114e230c5728ca3279224da485c99d130a236ca3d890a914f01a403380250032229a6e3cfc71cd136d60ef81d923ee0b0c6934dab802e319e39586fc9187006401388c3055524de49b8cbc923b04f446080170e563fba488c8c100b9226e03580671136244463382bd18d1244615f82c91b69230e7e6813c91832304467836f0279230649e88fb28f6249a44dc06b00ce36ac63282c31b5d0e5e38d864e86df162c1e191ec83db55446e3413d83da230409e864b072d07b6013801903da01ac03380cb01b60dbc48844979156077c5dd41ed80d6019c06d80cb06ee07b4460813d123a01a41b38397092e22ac7ad889a892f230406c80cb050629ec13d41ed91820174460813d1d8a07b4461953b072d07b648e88c11d8a0d9c06d80cb06ee125c5e481ed117d3b1609e88c12369338608c8ce09bdf13c422e4d198aba12e2670c55d036526962a68e0492ff3d4476286171e8d24de03580670592338245ec69f117924ae1e2892a91834e34460492b81520c92488c2ab1931230609e80db01960ddc1c8855900d6019c65e8ea9058e192c78440b7816e01d245cc7292a69229e0a681a0892f0e4409e41ed81ba036c37f86610cf23c2a09ec927126e22e448888b9092e229c09e89330aaa4f0209ec13d1172242a09ec8b9092e01a40338f770a6a21b440d8545025e04f412193fc827b14d47bb886d103615147f08047088604bc43a88470b8a22e424b893701b2032c036806900ce42f42e988c10a2e575424a874b0ab61e9c0cf828103ae468c09e8115022e34640f68dee9173125c49b891d00d2019c9ec812f117201740cf824312fe24ac636497f923a24dc24b93d91172019c034812f126601740cf8243273a26742c989a51d4e1f9c42385d32c12145c4bf87e1103649147f0539d927a42f649594ac917304ec09c812f117215544544c7b843e0952460c06d00d2019c63d854d198d22e62e2939d118222e403480670d7e385466690bd043603c48388254a17b01ac03390bd06a6389a9e0c06900ce4f029ecc93727b14f069e081a4a7b350dc49e4497926e01b40348067004a00640b489270296505c64784970bbe4f64488899d026e36446e6854d1ba94f66a4c88faa78309ac5724937926e3e8c4a0c5590aa6017249bc9412782192406d80dd0cf2032c1bb89370cc24e3477b53d78c964f067d285cb002d41ee2a9953a9e8719aca2246018c0241ea70ecf431c394ee617883b6a7670164a9053ad85d60ed411f86fd21c64832770c6b1075e3b8267bc3bb07c253cc67b492b8d7e24aa9d3d5b919a94e7e139842aa73b019c03481a2a72f193c32a83491dc14e0e88383870d461a9ca124f298c96182a73ac2930c1138668c187770c9d334625f885c80233cf479484fd1e5239d47998e19002233429bdc6810d163c2a9bac1ab24094da6043940481db03b46b380fb1aad03b607680ef1ddd4d9e1f5944907e94d7e2638045085e049caec844a9a5b01f40418d2ca0ab01fc82a50a18d62415e2b9850d2af91dc63b887ef08953b9e35f8ee69e9713bc25f8521214202627a1cf4b0a9a3d0a27fc06509fe415a5d4c53917514cce99985baa6b31ca433b534b8d624cee29f853d006d4cce2e187290e3d4c7e3418eeea223444427d531b8cb21474348865f290e16449ea52fb8c9644f2947c5ff046617d272fd28f1a1535263948e2b0bf2397c2fa4c239a7635243064c1d8672143c9064bfd98462ff415f8c1c9be31bb43788b9e9bdb06540a442dd85160cc416e4c85990a08641108df0990b32146f652e985d219426e5cdcb19894b461de82eb06414b2e35b81391f8947766f991dd238d4b1e04493d8a1d301fc87452c5846e0eac65252bba6361b4295bc3e121170eec1d8503d8282082a4b9cf4112e63af27b1d60100093c0e7b186831e05353e6a7820a9f0f082c10a85871e01353e9ba81d494ff0204194876289cf020403e8d4e879b139c9d684e285470f1451e82a314d2114c1de8a5d14ea1bec37c860d053a458c92f831720fe1dd424f8a790f7a551453e42a3878a29d45388535147a0ef452e837d0de21adc46f88e30782299c95b8a7f0d8a196437a88631f0e1fa43e387430c02180c1b38ea70c7e0a8c34787a30d2a401407c908b09ea0f3481e52b78cb20ef41e28a5d0de228f499d840ca553196443e43d383520f4a573c6ef0de22b9a952c23903a13ff67fe922ea543147434a46a98d661aa2807c8430fc2093c80781530b9948de077923687a70f4c1fe529d8a1e12e2539c231191127261a783f0938f271c4e48a7302662c4a949ccc1161d2bb6576838a95cb0064012806715c933662fc8181045e3362947c66f0c9d4a1eacf951ea4ef) (ReplayFast.packedGroup 6 0x44da1d3c3a720d1002e11b800a98af1cb462b548f8a2a57ea897c0df225d05560778154a0931914824446181121182a46c0f72c5902ee10f80baa8d3087ca3453398de24ce287ad4f321e951c629685faa65b05b47124e7d90ee1fa4439874306ca4cb48e54ba987d20f9c73e4ba797522e9a539ca731c5551ae1628ef0a6f74abcaf64f03a6f63c0aa33c2710b1656a408e8efca89f1be418e437986320de20d3c165222e08bc21241a5834a069cb2554458e6209dc878542f8a4e14bc85d89330b664d646574f7d8a6a4eb20d3c1a702360692744c23721c508ee11e823b0e410b8e0e482e30afe1abc74442e3839216020e2c3bd0066007487a8f7d05c607140724d139a262df2a0dc6bd285d1cf639e85972835482690483948b5f09942d7533f87764cfaa19d225176550be35f8b66a7af4f5c18e542381fe0c828e2c239238924dea118936a84b052400254238d42150a58bc6bf0d7a2c5aa0fcd3f22f61c72a07c4510c0d501632886550ce212e29ffc4531fea0c6c3ba53fda17a09e41e08426a7ef014c02b8214a7e7099c10a5199815246629f7c12123854fb621293e982160dca205c0cf01c614c2201c40308153ffe9648fff0a6116be2d785faa7cb034424e53e3a5c618ec7ad8606a7bb0ad49ee93488c6f11c48888636a7b333742724a1994ca091c1268a18939308dc4e453d7a8f20c829e4d53f0c114f062c98bf6850303440708280a75b04e467d53a78b061bf29cec01d015d4e3657b80af1df94da60669516a48f491c447517f8b8208e42c04a5994b2168c52d4e139c2605bc6654f9fa2fe0c32688c65d1a2129be2aa872914de32bc7cf485f8b06217a3f1d07f0fc642a29adc6592a214d5e2d584b50af519ee2ce86b30cf5264e19682b28cf7264c40486870cf6535a9a7c5350272476e8ed8544a69704740a353478a3a4d1a99fc3dd21e925062c68940a6770bac1da52c78a6e556c3ef52bd8b1217fa95cc4b70c9d4aae054858d04214a5e3988271051124762c6891ca52b19b433780e494df16cc5374f9fab96039278ec0cf1f3d3c6e06880e104f5359e0dd90bc9ac3044485d4c5d9ace317425f84bd1ac1317678d84c71ac9006600c8c5d097a131c62d4d679ace3cb42618f1ca51b4b8c85d406b80d6084a943c72129e21c7a922c395085547de1f78efca3db1f8c8554d498d8e3524a4351e9878a02a49ad490b878a242a8eecc89018a1c826c7d5811b1d47361f0872b29ba54e438f51c5a39a073c1c086b0871316b41c44e19820202c200bc0171c3146de00b92c6a36b005c9b4519f802e4d2a8c1c017267533de00b8cf69a93005c6a45013802e404a86cc01721b1459600b928683ef005c0fb4dfb802e37ea66ac01719a941a600b906888c3005c2304777802e1dda829c01720a500f600b803c933f005c4cf4071802e01c2158c017056116fe00b85bea243005c8b250f5802e541285ec0172b8d42ee00b95b8a0db005cade496f802e25ba80cc01729193fbe00b912084cf005c13343dd802e0f72296c0170a593f2600b944e9f17005ca774f7d802e53d27adc017267d3d4600b934e9e8f005c87a4f0b802e4ae2762c017252939f600b92aa9c5f005c95e4dd9802e47a212fc01704bd36d600b8fc89b57005c8c140e5802e0392657c0171ef900de00b803698ab09347534c4da7e64df25e4c593209d2b9632c9296941716b490949ab827209424cec51d0cb242e24c2d1c50afd250600b80a91da231d4590896f042524f61fd82d906a64d0249bd2db0d3a4c42499c0170d9619d48b249278aae09ac6ed491d878a02a45908213093e5302488c3c30b1a499a485c0a9064523fe00b8cd507ca4e9cae3906c91f754cc470c5f31a1d236e0d5809303cd235e355957d20ae467a467c3c108552316338948691870ef49d648c1a27e1942059c0b3267a014c30648bfab0a42ea458c583236d22a628a85c0914f161425883351cfa15fa44dc017267626ac01b41458702051242fc0170b5a4c546a486e6907b19ac90646e78b5a4a32224c3e70ce61c7a209c2d908ed0e26a6e86ab0b06579a09ec66b26ad04c609c901710461f1c150838881b7217c3eb406d8b5a1ca42fc406bab360852034c6ef1f15019e1d681d080bb15348ee402782164fda012d4f702c100665058c58802f04f400b8449071a22a400c813d002e11241c68025029601ac02e802700d2019c63780db04e223fc44d406b9282005a02ec13d002e1cbc2098130804f04f400b8449071a01740138019027a005c22482ab17920e34035806714f63d6c47f806d117e250432580db193901b609e801708920e340138019055629ec47f8f5b00da01ac4a0864b1bb236e430b8de688934f5c00b4131826225043734413802e04f41c6805c81bb10bc22440db827a01a4033941701b3106463740cb8d361a843a24029a7aa1f5c2c8865f2891005e06580170b0e24f449388fb28f6233a00bc13d1182005c09880dd01b200a401280270b761504a6e9326819723044c280cb0dfa04f403580670032009c1e08415082e564a065c0db11822474499813d01b2032c0358067004a006445888a70ab606540b48131002e1cac46188c511b60f0431284130156226c41e8c551b6a235a46dc8c11b5604f246bc13d07ee238446b88db0d7e1b5c29a90bd10da21ac40d8825202e)))) (q (q (ReplayFast.packedGroup 6 0x1aa4304840d090a1224a84941b0da22ff4436881b16924e945a64ca38dde1bc45974c1b88aa113c7f7498dac463d0a354c6cf27261aa460d85870c1a110c32183c30dfa1cac77386d11946364c2658b5b131a2d926c9cb49131a2d2a651cb7916aa132c36b4c1b8d521b3c65186a90d9e306a651c58b26a64e4a60dc36f07221824a84961c899721cc3a1886d0ffe132a5fdc13926a250d4368493784ee17f2354c6090c1a121432384890902542432189370d522feca3d8a4d148a147432c903919452feea858b4916b6196428e90932546306c1648bfa8d5324dc30486470c1a120422196290c864c4c6c983c12bde4e9c3548139149e291435e96348d531aa432c8b4d258e2ca26c9d4992c8a364c3548139149e26f452986bd04ee4c44adb86ef14951aa635491072969591632d865915354c4e3598b5d2a162d249aa865910de4d6c6c9931316b22d841c48b2a926f1834304864708862b4c5688adb0cb24d54436881b126d58d632c86d110de1acc369935b2c69590e32c92a0ac7f191c305563d8cb2196c5444e979d2e33341648ef0ac7704e4529563984c209ccb0c5637ac32193ab1ac6f114b558ce2588c770b0a0ce4685851501c22612442c3bd05d62212428c4b118ee0cd417480372306478c909812910a158be37d8324abdf57bc02a87f4a72718249c9860c97fb190c32c8bfd212558b611c80e4879b12c463b8d0b2a2e14241e656298c1218343679393ac4e12241c895092725589e30684850c11132e26584630fad588e31085f30c9d588694a92b8a74f1cc49d3561fa2ee193ab0ec6090c1a12241b889b2ac37160c2be4aab8cb619645554ea9858e3aa2814c6bf205147967e484ea93eb121c4fa4bad975a4792b0cd2e32c0127d637d913513e93eae89a8fd9064137d620591aa809f013c7d58df4ac2b14242838722ac27580439155fb86ce57ea1a8c3e705de0d42b08c4ab01c957d6365866b2be9583632d8f9c984b17540d04c01984a30b41618c00ac0b127c40f56018ce619c40724bf58c7e2fd21bcc05306f12ade32d8659156d19de39583e30ced57ee1b08ab4abf30b64afbc49f0ca950be365866b285e343aaecc72b0d9619ac687813d0e3e14341f285baa85f57647e74933a62a50bc2d695b704f224caafac6510c9e191c6dd9616abe312c42c2857f0e1e31daaf6c6591691579e5b486c516f539d615b95091ce9577625c864e941701b4505885ea4bf12c492f4f9d86c23e72aecc56b289135863958d61084d574632d86591571573632d86591399036e06d9608ab97441495955938e5219ac328813d11720b94ac955c78c761b92a95c65b2a5514b62968fb6ab7b520c2744bdb97aa2f646768bdaab73115c306437586ea1c8aab8d571093956c6287871cab4b195432786732565566ea0284370ca9565e5608bbf012629c2ac9c5b307d555a637d86f92ad217eaac7c70b0c9d562e4db871cab0f0bcc7f680df01c619cc9998724aadf3c041f782390e4555a624585f8aac7445c63c8720aab7074411b82390e41556625995538ce2193a6d6cf631b594e6e875939a9cef1c544db864e97e312e473b8bf0aaa3156c79c52b98ca2022495c8036aa970d1c32851c98a2a342a505c6ab239231ca453c5ad1416229ca4a551f96f232a45a049ffaa3e27fc1278a7c93ff27fca8f8a66aa8b114401b4c518cbe31da062c0af018921e643c80e487e70ec41f98a1b876208dc1db49cf939e05b462849c594362712a9ccb29079e2ce2a9ac1c30b0e14f425b8580a8b7038ca2d4ec18c2a184c7605517819e034433c4887910e2daa3a3c6ed0e8d1cf639e9516aa5b196c561446588761194685552996c2548e59d83cf1655548632a8e8d0c9d547e1248247177154662e185f69437286c12689fe93fb28644fe4bf18ce21c8a5f4c6ef0de22e6a39ec73d17e2164c5f455178e7a2fda708d5010da9372e6e58e10a65b12bc32a50959bce4cb46744f4d8126548a003cf091cae3ba47a68de7000e362224bc49719393e1e0ad8f87084d3b5e16782c71e0e425476b5169851645a2a84cdbb0c461942795d5090c2a185c79555099d66184c75f5391821656c2746c34905e53a1e00a86509c0b39fc674816f1c49328e743939119460b0c7464db98e2e1b320f6cdb9058607b26dccdb902da3812a82c4e50b1d34e607480f11a71423eb25908ea06f03ac81b42fb9d06350417d8ea0a9f7506c36941a5834a1092797c0cf01be09f202ece151e6e35a47928f2f00ba3c7a86ed0dd04f953de01d8039000953d607882589ec31c642134f039e063da478486851ec153ce2a68f2aa9e33f2ca77c10d0a6120fe41f86d0a9bf097c57b53c38d7e1b4a8efd59523be1f7a975d07f165d40e61a993c29927022404292ea80db160c03646958a3a19643eb960927aa1a54649832f043e40e2a6bc31509c942de2aa943f08a642dc294877519ba416c24a4e7d9cfa2a2a5d6ccdd09292e9e5d68ba6a9ab3d6c306508d8b264232a60c361156152fe4958027121552563558e2aa9270b0c77541c5813a0392015c02b038916be2c185aea03703a480d546981f251a2438c0f110e13e6e3988f9a80cf08dc03349278b16249a256c5850959454608691509a5b01fc6965491831e08040a451378d6e524a7d0c6f11f4122164428650868b08041a250698b22) (ReplayFast.packedGroup 6 0x5a245284f63960e0a8455c4d498aa63522782c59d1e0a464a6d6c577136d273e4e78f631b593ee6040918c98c33ee463056998aba16e2b4bd65d15255a5613680e4ad2747242bd5691a7ee0aaaa0cd0df283147a666e91e9295d18e6328864f0be618e2950c6590c864a82907d20f24295a3e1e1872b1f1959ce11f8ec48dd31b24374552f8cb654baaf7d0c1042554cea878feea9371bd4a4d86d2a00f401c3ef54b7a8160ef4175920d06724cb487a8f8b2bd254cca5b488585be0bac3068885066a57ba735c24f1cd559a6393953187c20eeca98560d877a54c2807c137201e4e3e3df881b271d57c609982492b7d54c616f93bea9ef0f0c808538f870e1a9ca5153638c7e59a2973c6b725cd49f6740927d1f05477e321960c9dff15347124ecd83fe0f1a752c7e90f8e1f4c8ef4cdf85520a9c01b4cbba9ee01d2656ccbb1d4a337c1628cac9d4b0b3c7664cbb9dfe32ec1638ea4a61b1ac47df8129133d48e607f9478976f019404184f70ec52996217844a85131cbc1444a1982d2299450c8249176d333e0b28163019a466a31bc637265d3326ac395aa990f3324667855f190d359e1de872b07c2359c9df4eab8962119c7558a5108a64206af884b1164259ca755c1d708a60c5a1e6c5852c660f3243dd66908263e0a3f1c2d90ca91dc61b387e285c70efc2c384b11d560b8c2f093628a9f3dc49868f6c8a470a8499c446788a61834a1f8d0b0caa193c068852308ce1394029938e88b714d4360859d2326491c840888f1122225440d8827108e405c2a785cd008e21ec22d87709eeb167429a91932102223c44a881b108e54c480b4a0f85be0fce1de9593241a0baca05932d21ea3e2c1a79239141e0fcc7ba9270ad1b0a7499c568b8cb63e0ca95930d853a4c32b44c13916bd3f1635b8fc49f33131c7cc8126a68721b4435882d1ef24d0ab43c4ef097a22321d5c3ab25214cae040932a80271dbc3f9854d09fa004c8a94e65807e01d4aea80f11cc9546ea8d8fbead0b134c37e541f846208cca2b54159c7e545ca0a8678a36746cca0f52998a9a339a852d29906824292b0dc2e50645259e2ef89672c3559f61b38a22a9830d9ca6050e781c6439a84ac2152cfa084a65ecd0701be428a0f6d09503da32c41628cbc99d7520c25c4cc780be0194663415b8df21bdc0ad8213045a33aab41c5090cf15a063458f34a5b31bdc96c54a99d6613f475d540f80c60a2a859d22121660c828f4c64719ba1194198cd3f0c9d0a2e145833113b5382e01980a91c1647a2214d40f085252a2b3fc5bb0e390c6e37d831b09d1596eb2d8424a953567c01b82a90c11508e153860ca787508c9eb53798dda4f0c9bc867d295159eeb3d9248acfb08b4683567ba0164c1ab3cd40b10a159de3938f92aceb1bbc2c9899cace7183425895a4ace3196c549566f8ae616eab36d0630841525e0299496acd7127ca5956678cb618fc3309666acd3196cb33d2dd2a5d49b62ce85c924da3c8ab32c50b21b1598e32d89baacc30c54274565f896e472444d565d958204e4515565ba1e6108ab2cd017201652e2b2bc0a102213d8e0028f6305fa36fa6c7c6ed28dd12be8328d8e873f06ac1cf444188ca12bc2205655895e2c827b5c6ed1ed5491e9239192a0df1bb483742e180a60b8239bc6f70e6d594e0ec90b4aca34a543194feb89623fac2918d0aac9f4a54328564d85d2226ab25c6431e715926174890aa6c73edc3278655013e46da8e4d1c90c9d4c862578036a35702a41e2858d297e242c4958ed104220b9417491ab023a0ddc990936309d522a6af883bf115157c62c683bf0dfa070caf8489b8b0e2fcc44d56478a564072b1ac4ab08ce193a58ad307162958a60df8141041d119e2558509245111962338464ab631ddcad856238a22144c3915611823a470a6b3cd6725a14116242848b18e93e26084901c9e8b194432782ef2c2122a62c684b118ee3aac17188a89d871f7c7c4839e9b6721d442388730e8621b43ff91f90d29364eb118fee975356040b083812089286e6d98d9307dd1fd6b0095e08ca73d1430c8ec2814f0ef417587f5014e028499680851f1643d450d8ba92c0212ac32943f385d60fcab11c2f121e9587639883bb1efd4d0e64084632685564e2588338aa670bac9008c1d25160f7296fd30725be076492454b785d6483433783f2a96b00cc0e75499a85e5762a3ec3c92b1951ce2ae85f2a8cf20f4ac953fd8dda1cea499c4b50c9d2386a99893311c1313609b8c4c92830f144a045af8e6216ba33dc6c30cf523fe1e088fea7e703249fe51f7a9da4fca8f4c58d23d10d1613483448c6f122431b4a1987ee2862460c3a91181226e8fb889aa0ab088482a4e5f81c6397a839c6c320e526fe0eb89be874f021c1d35435a8fa51229dfc2eb23124f3a9abc3611a2122e633588b8a61f1afc3779310a15f4ebc3fa90af010a359c60e83dc90f34c3c2c5935710f14e7636b8875108e58226b3c2eb0672326c906850f1acd4e4e35187bf29954e361b092a0a5ef0f0c14492f708454c4eaf99482a3ef021c045857e8f5b1eb49df5107878a3a6a81cc86f26b53bd63428ef49e9703bc7a54f438c1a12243044d93a73a364a6d9c2710b160f0c9c64c239f82308a638cdb31b920b246384d9384e2162ca3391f697fb52dc67b81f128e51aa6321860d0886)) (q (ReplayFast.packedGroup 6 0x380c0b491e71c612fb694494bf1d0505de0bb8e029073198c03e80652b1e3adc27980e7043e20e405d87630ec2203c6ae90610a4232ac25f84c7020e3ad47588ea30d16593475e48398cc6563c75b84f3107232ac0838ea3065a0ca47578ea12042204c40887f71002193475a8433097e24645f684a10a9a38c42ae8e03075a0752810d58f1d6e039c29084bf1f33193475a4839843e198c32f958f1d6e13cc07380d1183e30846ae88131072148425d84bf0992131c75a8eb126de19342ae83370b5240842d34d5d80de090c0668f988cc7563c75b84f301ce198c75a8433097e3572331cebf20ca3a8c083810b00ca198c8c74f998e9a4aaa331d0651d46042c730821f020e32acac78eb709e6039c06886630cce3e647589045102620e429085a90976469e2ae936ea08b03343fb874d234e265c70181692089463e730807d2b1e3adc06680bb0e925512832d58f0d0a3ada007c0c31d663aec0079064a2731a1475f50659d6a03f4655958f1d6e44e48328eb0a2735a1c40888012291419632a810101fa26cc18a8605295d20ee342906488df193475f400f81fe398410f81011d460194ac78eb709e6039c237868b0d0a3af475f864d1d420ca453f800f0fee20ea007c1011d460194073800f085e1d8475890612c9920eeac78eb702023a8c3428ebf09e6039c29084bb01fe398410f80fd19560344066845d10d215343088e030c9a545c75086ff22ce20ec2d4855d227212e2237c0ff1cc203f465580652b1e3adc27980e7101e5aac08095f881873aecb59846f1d6a030c6a08101231e3a8a061cebb2d6611bc75a80c31956041cafccea3065e0ca4832d5f91d7d030e2378eb50186039c8c78ea3021639848328db702e2077c8bcd179132d4196ac78eb709e6039c7058751102e5a9a705c06f019a41944cb446fab1e3adc27980cd2d62204c408874d10021d542378ea30202042c0838d411cc232ac25f938b1c16265a832c16920ca33fa237d58f1d6e0cb41948eaf1d425ad46a096b71d6211bc8a596b988e232aab5bd3bb22de15742af81d700ce38c2b5ac35301fa277cac78eb708de452475856b1ab1e3adc0738521097e12f46a08eb102025ac475156b3ab1e3adc75d910f1a8203f408080ff19563a8cb59868b231e3af475a846f2d0e3ac2b59ccab00be3984ac78eb709e6039c40796aba58243a40b48cff2d53560471852c180be204c407874d0176000c03a518fab1e3adc342868b1d7e463c75e510fab1e3adc75d84f301ce01f48878e0300c208a43af96a8a21f01f4ac78eb71d7613cc07380d1019e0324b558e61020a443c6558ea300be5acc87482b31c624b0475756b18d1611bc75e52c1824632ac01c8ea32b1e3adc073914b2d6a265c3a587552d624b02b5ac1692b015aceac78eb701ce203c290914b2d63131cb57c46f1d615ab6655803900be3a8c03e958f1d6e13cc07380cf097e3d2c29082f505f2203c4d98ea121d20acc9598e31075a3abab55c07d2b1e3adc75d84f32d5602ec02f8cab00ee333ab55d58f1d6e039cb54c80f2d4f14842638eb12d4b11b475c56a380c2380ab50cdb71fba3ad2b2ac1871c0559363268ea10c0a4a247414fdd83ae076c718811d1fb9592617c95f98c9a3a82aebc21f043a3aec8d48eaea19b05a467f8171219a36daaccc4731d71563e0848cab021e3a8c75c82cf09163af2aa2ccab1cc24aae4cb816925554b0604c809705f2075c9608ea09c1705a47058cfea97f18148a554539c624f7e9428e02a68b4e2c6db53339cc232ac955ccff208b05c4705d0651b6d2c86393936a9433408c767854093fb197ca97494184260b64a2948c383860bac461492b8d861aec56240a3878a0c9418e80a32c991f961fd87e50d2110a636486e2829728644fe41419d8a46dc999406b878a01ac76892ab023a052a035c4290b1a0f1437e806b02963f040a085690e1619420a0c06b029610a40a0892b255e0c3c1c784530c0e50fc82293c71c4d052e0a5940b25c6337cb24803682971144b2a406b92820b7c0358e0b029501ae1e2858d0152084c11692e31282502c37e82df08524bec399885100d64a44018812b0d621b2c385958f056e4d24255826702b6341c2ad83931c4d2506971858d078a1bf421480a92c0e17ac2b4934505ca097a495c429297d052e214803300421144a81828301be052c4a044298b1a3f3c05483c50dfa4b8c4958609085250fcacc91af04da09749a082e501ca12ac9a296830c9d24aea0592e3078a24ac76892ab023a2c84485860d05d25512590d2e30c0a595466f492b8b1a46bc136825d12564d0430282e51642414c63a442984d210a29c1d5c10f7a3fe483591eb2bf247f2954d58527ad4a2e35086a325fd230e46193dea1f70efcb034ec38d6e1bc432c92a921f61bd483582431d8537f61e487210e3e164432f900907f21a4249ec6f7078a0274aeb8dfc87a70f4c09787df0f7a1efc83587e1127a45ca1e9c58d01520f14768821304860f4a291c65b0a4531466288704a3131ad49c14ec38f8e3b0a1d3c3c124020bac906833923124cb435683b52516143c8908f97074d5a7e1e082eb241a0ce48c493f10a1e545c7cb93d6ad3b0bac743541d8b2e50742318746a9e70b64afb85669cb70e3472d4f3f81e240ea70dcf3f29e6386ab4dd2e325295a26811860ca31b) (q (ReplayFast.packedGroup 6 0x36dc007811f004a3a62129c00b1d62563c0aa814d077232ac73287490fd600940078eb7019a04a40e793e717d9030e0058eb12b1e05540a683b9195639943a487eb004a39840078eb7019a076c0618e311d6a04a40e7855d2775053601281551cc2003c07e8d4104a6076c0ef8e311b6e04a4025814c84a7002c758958f1d6e03f46a081071d46009400781551cc2198c8b787530efe1a1475f825323a24b143138e0319c238c2129c1071d4600940aa8e611d5e10841fc8a42804b002c75881551cc2563c75b80251c62094c08380fd1d46350402284c7203a1a1475f8c611d5e10841fc832d12c2365427884ef9d72095e23d8eb284a7009471881d700163ac400781551cc2198cac78eb701ce32ac1dc8e65007e468c3a4874f2bb635043bf879d0202095475185c507f23f44757855d23a206cc08c8e02804b075c0058eb1001e055473086630d5a1abcac78eb701ce033c0128cab0772017c73291a30e9a35040808839013a027c7518ee126c23a8475a84ef14fd00960eb800b1d62003c0aa8e610cc61ab4ac78eb701ce033408380fd1d46350402284c722de20ec3ac879d0d0a3afc6308eaf07f20cb412b825302d2146c01296a320b9002e0058ddd99561eae2438eb88cc7087410d8eaf0c434744701400b80163ae2061c1df018506d64ae8e308017055473086211c06086c03783b900be003cac78eb701ce11b475984f1036a040475186630e9a29fc750829b0016020c03f8eb51c6204a401e400b801e01bc0aa8e6108da3acc0da81011d46017c3108e030436563c75b84f101ce0ee4331874d14fe3a8414d86af019a1eac75782991d7e0ea4a47812924ca002a331c06f0cc51eae03781551cc211b475981b502023a8cac78eb709e20ee402f948d0e92198e4d986050f61188600780cd024a059a1dcc155001e1ab40668169004a33fa0aac0d102aa3ac41dc81691d72447c2ef855b090a172a1dcc1551d62032406880cf1e163a8c0668dd91a820414655800f0d5a1abcac78eb7132e1d243d58663097612fc75a84371b5a38c41dc888103ba36dc08f8059006e404c14d8e8325123a821dcc00f019e032417a82fd05f23a0c750829700b63e2c1794155819203440678f0b1d4603346ec8d41020a32ac00786ad0d5e563c75b80e7098e382c718815523463f4c0ee82fd1b6e3a0c08f9013085a37720aace0b1c62033406780d11bb23504ac78eb7020a32ac0648f0b1d46003c35686af02d200947018eb902da08842ef8db70d0a3f4408f8ebf07723abc196815505ea0bf417c8e831d420a5c8098fd72a6a0bca0aad58f1d6e017c3428ebf001e1ab40668169004a380c01c8155246e3acc75a8cdd0c42452a705c0cd019e03446ec8d412b1e3adc26380c91e163a8c0828cab107621743a98eb90fd6177c7e8866917db15745f6483b801e1ab435780cf05ea0be441d4beda7763ad241dcee11d411ec665589971a8204044ef46639fa60bf474186050cc512862778eb481873f746db400f801e3ae200ac8a11c61003e00781071d46563c75b868b09223af2007c83b1a82030c759800f01a2033c0648cab036a39847858ea3002a198c4d984a11cc200e421787b1132e05a45f68cbf8eae1fc42254bed819203440678f0b1d46177c01c80e710ba025c17a82f903ae3a8413f92b319ea447a3d8c039197d0056007883b0192034406780c31d6606d47308f0b1d4612ec41d8d412b1e3adc00784bf1d6a415c067868b0d0a3af475f864d230a1ac438a8014836b350465580392b1e3adc27880e71842090c6ae81110f621d5c3c1879b1006204c1a989970e92037475881b50a42433c25d84bf0fdf38c474e8eb4836b01f4ac78eb709e201940738c1f0b8a3f442ae87ef097e132475a85771c62076c10c8253036a1d7c1e5958c8fdf039c066938b012e313cb5040dd932e1d2c3f787490fe600e426391c71be64e2c06e865b2c0520ee061800f01fa040407f8cab1d461ec441c8eb113660b3c3028ebc907303fc73081011d4603f4655958f1d6e3acc278806501ce00fc74280750c221d243a687eb0d0a3afc8bb8eaf043a58ac8a48f991d411ec673090cd1955030eac78eb708f23af40618d41020218ae3458ea28187034400784791d7a11b4758958f1d6e131c3d88ea30216041c65588390d023afc06195410e2a3e5a061ceb12b1e3adc263808d1d7a003c073862b01863ad427284ef0a4217149b485cb0c862d4a41cce61102620443a687551c164d12061c57320ae3e9c7e8400fab1e3adc75d800f0b8e398475c810b1d46030c75987b188f2198eac78eb70d163af2061d58f1d6e3aec28e80c31d6a033406780d12b1e3adc2e38e611bb235040858ea30cc60be441d4663819a033c068958f1d6e171c7308dd91a820414655803900be042c75184f301ce21743ab87f7229626cc1ad905d0b3e37cc250c6051d61030eac78eb70b8e39840858ea3019a033c0688dd91a82041465584f3086612fc1b08cd10eae1d4c3fb87eb1232164c250400fab1e3adc75d80c31d66003c6a088391cc204140858cab1d4600e43318eb52d5a0d547a54663820a32ac0858ea30cc6563c75b84f301ce1ec429088110eaa592442e47b182163a8c0828cab00fa0194ac78eb709e6039c06684c70c9a3ac4750832917da1ebc83087b10e9a1d849b28997044a) (ReplayFast.packedGroup 6 0x8c475780bb01a6003c03080ef02d205240eb825d207e009c7504095812a3ac40b48001094905d675c80951d6202ec0b58e03001639840b48001090e32ac0b68db702ea09ec68381ff040246e20bac1690016398404a8eb1017605ac7018487195605b46db919100b205d4318814e82eb02ec0058e61083e05ac701800102d202547588487195605b46db919123b209f20b8c6811d7d05ae0058e6102d244a20a2d1291c0502ee0008169012a3ac42528ea30d163af430289b28133560470140959a82131c22185170016398404a8099028a03548c880bb214505160058e61001e32ac02f84c702d246440a282f5238e1d7440b888d0b8a32f420f841702d643cc1178e031d7205b46db94910df905ae0058e61082e107c17a91c70ea63abc007825d217a05ac19d8ebf0dfa476480c850f03e236dc75d8eb5223638c20b5ceaf01de01f40b4816a828b05a40058e6123223abc0078cab00be03bc03e8001028a075c8b7875306e60c9c0b5c75f044e053611196a91c0505160b4800b1cc24644757800f1956017c26380ef00fa00040a28811101e20041b983270ebe0acc11382231d7645247018e3111ca3ad20a2c88d0b8a437205dceaf010e02240458cb71c623a84272839b1299026604a8cab1a823a8c05d87f1012a02646a040bb898e1d5c401885d0d0a0be475f8ea10c9a590475a40999d4632ac26380452296299475984791d7102566a080950036007402680991d7a3a2c05d84ee818711ec75c40bb898e01140058e6108b210bc9af844b1d723cac3f690190fe63aec6f9854d013706dc701409989223ae204ac1690029010e3bd8174801f13d42798ebf20323aea005c1690002002c655800f1c0605ac8708db6802b0004820400f82d256040058cab02d2000400780151d7100960008015a336121c7588e311b6e07648658ebb091a11ec75b94a901f2171c0aa91351a81003e0058cab000201e2005c06f048605c46db87a519fd000606680950002350407e80c30002350407e8cab02023a8c0058ebb012a3984ac78eb701ce0054750800f062a26ca00ac21f0b8e13cc8b3879d2741003e0008d4101fa32ac02f81011d46002c75d80951cc2087cac78eb70b8e13cc00786ad0d5e039c067829b05e63b841d48e311d5e01fc1fc8e628003002c75d80951cc2087cac78eb70b8e13cc073807d01321484408880f102a1d543ce801528d2095404b81690002010c01c80bb1d0632ac7ec8ea306ae026a00ac1451b6e02547308025019a075c0ed80148133563c75b84c701323ac20a2d58f1d6e002c75d80951cc2171c27980e70082077c0aa8eb10132557404b4099804a563c75b80d1097612fc9b78eb4812b002c75d800f01a203340678dd90216350475180951b6e05143c1809905ea0be441d8ea11c62089414d82f303ba045c8a74099828a1d5c06680cf01a237646a08105195600e4012958f1d6e039c8e38cd101323ac475a84bb26dd051604a8db7019a033c0688dd91a820414655800f0e9a265c0b68e0307723ae204ac0cd019e03446ec8d41020a32ac01c810b001e1ab4357958f1d6e032408f8095028a0a5c809842d13be0aac30282f51d62131c65f91c6828b041408589b2812b042c0828252804b157401280951c6205146a081db03ba39846db810502160534129c05713650536007855d004a025471881451a8207746db811f22b10516007855d012a38c401281d701fe39840ec8db7023e3a6204ac02503ae563c75b800b1d7613cc00780cd02524b140e68eaf075e08ac75080951a8203f408080ff19563a8c73091670b8e0fe43ce94f5018705a49994095801e00940eb92c51d5e04a406681cd075e3a840058ebb0456563c75b84f301ce0254751810b020e3984655805f1aba58aa04ac00f004a075c09480cd039a0ebc75092c51d5e0cdc0058ebb0456563c75b80e706a60be404a8cab020a39842e380c307f2077c12c8db702d2012c0a24095ab1e3adc0058ebb09e6003c35686af01ce01bc02f8039246e41744d98eb5098e4c347584025ab1e3adc0058ebb09e6003c07380251a8201f40a68e61020a042c6558ea300be00e475c82530772380c1aa8f7b1c6220ec2d380951d5e264c3a943558072017c03e87850eb2031c1aa80948b4f042c75181051956003c962883b03d622040b68db6877304940db425380163aec112822928a505360128d412b1e3adc0058ebb09e6003c07382430b8e087c0a68eaf23a2380c0aa8eb104a6169c3ee879f04aa1eac67f425380163aec2a68161ad4a3aca0aac4c72aba45ba0a6c00b1d76087cac78eb70b8e090c0128d41001e039c06680c304aa51a40b483f91d46041c67f812502c1030e0058ebb043e563c75b85c700fa13cc07387970f3e20dc40b85a90a421c0425f8ebf1d6a193419b910f0ebe01947594025ab1e3adc0058ebb09e6003c07380fd020203fc6558ea31cc2017c2e3802523a23abc21083f9065a51a43cb82b321d225b471885fd2b010096ac78eb700163aec07f8e610b8e03f465580e71c0633fc678879b0f2e1d340098e650f625abc759400b801e563c75b80e702aa3984331800b1d62053465583b91cca00fc3a4874b0e9e1dfc3aa879d04a638c4012916f2bb609546a085c502023f44751855d07f206cc75781190c4100960618d4102aa39841298e3103b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e205dc0791a82081c001817700f235040fe8e6103e638c410c807f03ae000c2e2800b1d6e03e412a879b0f3e1d3440b80bb1d660194278903b0f5632ac828809506b63a0c1bc8ea281775ae403c8d4103fa39840f98e310432000c2e2800b03ae3adc07c82550f3e205c3cd874d00de4144741809506f218144ef409589761364250852080f3000c0eb85c500f23ac405d8cab02aa398404a8eb7007303a4005899700721d3c75d879d18f5025604a8e3103ea05e600181778bce3ae20b5cea120363a8a04ac1551cc202ec65580030b8a002c04a90ce82ab02ec0f58e3102ee051c655800b0e92265a0a3c00b0ede410a05dc0790f563ac203cc07901d203ac0f88caa80f3075c00185c51d7201e470180bb091a11ec75b8eb309e2055205dc1d70b8a002c65591a31d6e17bc730809519e101e675c800303ae17140058001023605f48658ebb00f232ac8d18eb70bde398410f9178812b1e6c01fc74d132d000e005800303163ac401f809503ae02ec25d84d51a8201140ba8145932e03a48d040bb800605ac01f4095807e000c000809509aa222204ac095195602ec00140959a82000c01f8503012a002c001803f0a06000429884bb1fa60bd488440959a82002c4cb874b0eaa0004741853109763f4c9bf82f505f63a8c86f8f46807f000c0008095023601e475c848b02fa00fc0a28146807f062c7588001012a01e4655803f1d6a002c0eb81791a82265c07484c3234105e604a8eb91d6a000c2398eb309ee122c75e800100f232ac0c58eb1001607f473080f10c7e3a1204ac003012a122c75c40959c063ad404a8eb8828b015c64b40958006002c246847319563acc0bc8095123235043fc89df192e3f1c0a2906282f3000c2398eb309ee12346558ebd0106062c758854d1d76141c0bc81d704a639840c7911d0b96156a129c507007e3acc971806100160004078821b1ce6435c74287491e561dfc3af91a9064e3abc07283cb04724a6c71841798006141c2398eb309ee062c758848d086200040ff87490fd605e429841ff9956002c4cb89df192e418c6a0418b800605b623f8eb8828b07cc0a2400380063ae206ec51501c900e607c800b0072265c3a5874f0eaa1e7404b929f219e12ec3f74073843e03e40058813102a4b043a6879d132e4144a7a8d4106b23a0c8318ea280073adc0058003031e064c0be8e611956380c0398eb308da3ac4aea87490fd6062c75d816d01ba38c20c5c00b2baa1d4440b874f0f3a03e42e384f319e222340eb81fe82db144433482392c4a3ad206ec00b2baa1d243b7905e80e7000c0c78e6102fa380c10d81931956017c75b80f9183e13c4438854d0a963aec039848525c60374718807f00121d5c3c1876303163a8c0b68d410072076c04b84c91ef64a7c034418b80020a641968ebf1b563aba0b6c003032632ac02f818f1cc205f4701821b1d6e03e4438854d1d7601cc24280dd1c6201fc27880090ec60c9c12940099d7a1164655800b0fee1d344cb80751a8200244ef8c9710d23cac1a1909681bb3af4655800b0cd208e475a80dd0e9a265c6a089df192e07cc83140dda5c600045db832701ca14540b84073800605f4701818f1cc23adc0c98cab10e2153475d800b0002308475895d50e921d2c3b7875501ba350482f8e3103e601cc33484e31111000e75b8001031605b4001814883ff000425d84c711123502001c00b00063ac40378e6103ae468c6a081f31c6201fc10c81fe8007398413e8003218a380a001c46d1d6613c42438cc71956121407c800b043621c42a6855b1d76172c14b874f132e01d46a0800313be325c0638327212d0a5e2dc855d0436075c3c28f7b2c2238c213ec46d1d6613c42438cc71956121402c8e6101f200040a3934b0226048408d8e31190a380c03f88710a9a156c75d85cb0b72157413e87850366076c6a091e109b2478a13eccab00161d3c0638327132e35044ef8253a12e325a0c5ceb7001600040c58eb100b2121c2368cab1d66094c89181471f523aec0898e030a9a371c8a942539d6e32ac07a8eb30016075c0fe81eb1a8238c401c89970e921d2c3bf8755012e4a7c25d8eb5238643140898e030442004c0d98e791d75062e129818b1955094e0a4800b03ae07f4129427b8fd64522129d1a31a8107fe07c800b000232ac02f803f2baa576c3a4874f07ee1e7412a851b0ebe0c9c1ae83771d4505b68708caa82d700042818530829b141c298414582b238c204ad0ff132d002e75c816b1a82051465580e900be01f404a8eb7001639840b480010bde053413e9123042e08c41178ebb1d5e380c245847308fe3af475994a91d621534217845d0fee1d8c19683371d460f6462f414d812a3adc23f8eb108e63acc217848b1d7a4b8c0058e610bde05ac6a08145195603a403e81690002452c7518c5f197a46440ff83d904ba3abc718833700e207ac75f8db70e7e05b40a641ffa5c63acc0b58d41028a32ac074807d012a3adc0058e6102d232f48c8825d1d5e01c41118ebf1e560cec27f41f1831639820b5c0951d6e05ac0bac0bb1955051604a8eb70177123475c4095812a05a489a8095001639840a280bb1b6d05160b4800b1cc20514655416b801639840b480bb1b6e05160b68144817705a489240959a82002c7308175045a38c404a816b1c0632ac0b68db70232) (ReplayFast.packedGroup 6 0x50ec7014015801e398401e8eb1000636dc005800101363adc07c801501c213b4285850d0a1e3acc75d81231d7e087c2e3825503ae07648e780ad1c6232ac00e95d51d0a073c3a4855d106e19842d44015802a003c7308eb9000636dc0248eb30be64d842ae847b1c6225746554049802a3ae405d8cab239e4ca41e280490bba46ea024c0bb19564ca48e781d70092026c75b84f100ca00540078e6101f2000c6db86691c621e8408b85870b7608fc757903f1d42193496181b48177026c75b84f1007a3ac42178065002a16440078e6101f2000c6db8047093e002c60f8c212baa3a143a487f30efe37cc36280bb0b8a19a4718807f022e08640ec876b036644b439a94b30a720df430188668177002c04d8eb7007a3ac4aea874f0f3a13c40328015001e398407c8eb90116000c6db800102ee039419380bb1c6219a42bb8dad0bba170c01980212c0255bc90680ae817701fc10c81d91e7d00560078e6101363adc07c803d1d62000c6db800b00023aec279821f0b8e048c12a825903ae07641fb91cf015a38c465580212baa12e43a4855d106e16a437f801503e63aca00aceb7007a3ac475c8015017608dc0e4951f1d5d048e01e8eb11d72002c3cd874d2baa32ac12b8797001600f4758879b0e9a575465587f71d76003c7308eb9000637cc04c8179002600960128e028137003c7308eb908e60562007ceb90002048c6a0800f0a0613540be400f807a3ac4045800b00023adc0af8cab00be03d4aea874901363acc285800f01ca1ddc8da82311d7638c475784f321d2014619d846f066d003e005808b1d723adc0af809b1d66142c23c80511c0600f47588cab2baa1d3406f8eb7195603d402f800102d63abc1138171001e3d1cb158ea082e33af43158eb682d73af475b834f02e1026e75c816b09e23ae404d800b007a3ac40af8cab2baa1d243b7874d01ea017c00091531d76177c33487771c620c9c03f82210ec5026e0018db70226045404d415f8246350475c81992269048e0018eb9007a36dc0918e3103ba00bc2468cab1d62011c0058145097607c2091c03d1d623ae40018db70016048c701811502be3aec0db95991d6652a40c941b79d72048c701815f1d7608a40018db7022a018403e803d1d62002c0008eb7005e03bc0eb81b709e63acc28591b508f611e4193902f03fd06de2788193a2a615343bc87fd230100f675c80031b6e002c01e8d4108da3acc0b68eb7005e03bc0ef81dd1cc238c42438cab19761d240918e030026057c75d4123824606da01ec05500021364056819326e2161c01e41939d72121423f8eb71d7a143c0b8403d9d72121400084d925aa567c01e800b000636dc3d58cab007611fc75b80f500ea1d2402a80ad26e22fcc0e08192836b44e4751419383ae38c4045800300021e843bb82e51d42462c7578dab0ca104fe2f1853080f3144421d85f30976022c0018db7000245ec03c8177047208cc11f87990f2e1e7c7188e611d5e1d5440b81d90326462c75b8ea10c9a148427a8ebe80f303942dd85c32c9e3b149ac4039800636dc1178235036a3982017c0031b6e00bc08a8e03022e01e2017ceb91d6e000c6db804100160a64655802f1d6a12fc0a2402f853232ac14b8eb701de000c6db8041011a002c2368eb3197605143a4874b0ede1dfc3d3813f005e398428e80391d76454c0b5ce0300a3060c89440398006002c077808d08da3acc65d8751102e13c421b808b0bbe0144334816a805f3adc00580031b6e01040a284c9052e110c0fe80391d761714334949d005e38c214cc487052f3adc758800b234632ac0018db700823ae412b916f04fb1d5c3f884c714c905ae2ae816b1c6107f60018db703be171c01c416b800636dc0ee81170e921d2c3bf875502d606ca0f8c0031b6e38c40ee8cab0016000475891a31d6e3ae4281817d8bde14c20b5c0031b6e0774000822504463aec757850d1ea238bc0b5415982b21234655415982b23acc0018db7001603c40be87490e9e1e740f881d703be350444e85771d7607ce00993de83e3140c0008531001617142ed8255043e3aea0bec0f1000636dc01d800b00e905660018db700161234655803b01e241c4759848d195603c40018db7007638c410c81d90a2e127c005825508fe01d44ae8eb10e921d34a6c87f30ede05f40ac91811c0608f4a544193800636dc25d84d5271635020bec00120a6140c0018db70f0644b40be8ea31e8e0d0467e417d843200048298193001605f4aa58eae8327002c1a1834f1d4605f4757418b8aba13420bec0f7220502662a6809902f31534b2a8eb8802b5a9400a4177800636dc005823d046608e47018e611c62076467840158b8a3adc0018db700163ac475c8177042e11ec65595d501ea1d3c3ce8479002a13cc75d85df0472398471881d904a9005675e800b1d6e32acaea8751102e17140aa8eb5111a1a2c25d8ea3002a17ca0bbceb91d62171475b80bb08f632aa05dc00b0002055475a808b19ba11e405d8ebc82ab575486d968681d3144466e857708f232d42e140bb8d024a5475f4079a50a38c2028c50d136e4dc425d8d4101de148200ac5af2161000e75c8003002a15540a440158006171400581d700f2350402881fd03e63984718821901763ac40748eb701f209543cd874d2baa32ac75c8193002903a603c8d41040e)) (q (ReplayFast.packedGroup 6 0x515c18084210e52160c93a8394860356dc17d8343238104feadb85ad0e520c0494b8e2b0e460d0c087813e860356dc0a2852f2519051617d85ad07121ca42c180e301a2038418095b70a061494b0a8509028a2612180c0e10b5a0e242c18271096a261217dc7290b063f32179c9d7053341fc4f042978c96172a13dc47f0c0d0966395894e84af3a3c7f042558c8a10a2129c6f5249e1fa428b84010486376a11ac6ef101108c62c49218845f561488a42219b7640ac18e41ffa252445c213402d95262b04b4b9188803700b400d931d055507f66d4838a83e704e48c441f1827227020efc72123a21ac20dbd5830c1106d609c8dc28367463456e4193a04642fc9e2417d862642fa0bcc1ab270505de1ef890e82eb408c25c4171a92633120b6caad15960f3c55a416b9e5625ca0b0c27904ca19dc33a80e482bf1cac5fe920282b33aac5b84157ac12402c9be40f98d86167429a86ed0d6a51bcb018f6b11061d1c813821d01f220a427a833b213a15420aac29d269d05364ee9424828f04d40998ad2828b4d9c50d813f8d5621e2091c1ab2b6a09348f991eb0b2a16641fe840107960c048eb40b98cd619dc36580b8822b503435440f586720a9c15481cb096e00da074d081062d030e29b93428177168c29c94cf08c6158203cc0790c0d02e6ad595b3256647ea05bc3850f8e21dc056c6430dad026e2c683c50152250448540998d7a20fc30e4095a84e01e6236904880eb136c32a40738cb61adc150887a80ab161c4614051ab0231e4a9b857c80931624354403f84be00f62d686e7069e38aa01ccdff193e05bc72e402f9a7e57ccaa0402b8e564f32012c025005633bc1648e9e80570b3c1658ca6804b3c3466182cd1d21004e105858e801f144c284849280173b4c7b286191ea5002676a86171ea9000e7078cb080033ae40018cab0002003c75a800b08e611b475b80391d61000e75c847b000300247308001045e3ae40c1816480033acc0048e610002380c00180130a9a3aec75c81992246075c89a8d41091a00ba009c00f1d6a3acc0098919001e3ad421984f72349000e7018eb3001e3ad40018db7001632ac01d802500562462012c03d1956004c7018eb30a9a3aec75c80031b6e00ec0078eb51d6610cc27b800b004a3adc07a804900e9009675980091cc2003c75a800b1f6a00942ae84dd189e350401f8802807b000c6db8cab0076004c7018115001e3ad4759843309ee0024730800b1d62064c75d803d1d6e3ed42ae9373189d00f60078eb5001600e6aea827b0e9100960048e610bbe00040a64013800636dc7018115001e3ad475984f70012398400580010976004c75b80251d62064c75d8507027d00ae3fc87fd1f8e1d4405b957e804b380c009816d1d6d004e25d800f1d6a002473084bf097a3504758805521a638c400980f51bb9004e0018db700163ae42438cab007601d40a38748801300ac0098eb70b8e003c75a800b00123acc0128eb102aa030c655402582c200260128eb100123ae2012c00f1d6a10cc01580131d6e171c07c84f9001612f40aa85211956204c01287f71bdd0026009803d1a8200ac75b85c701f2087c0058001090e1214004879b1026014412a40138056087c0078eb5000636dc005816d1d62011c0098eb9091a11cc6558eb301e201d43a68bb68027004c0ba40258056000c04c854d02f2009475c40138172000c6db816d1d62011c0078eb5005613e400580750e9256647598e8500263ae4701848b00e600e475e8ea325c601c47954039801e3ad411a898b007101ce000832d06520cbc7578ea11d7e0224898405183ae02548f0402b9d7200ac75d403d800636dc0ef802e805700f40078eb500563acc21984f700ca000c6db800b000211fc24384851d6e32ac75e80f9007601d497180090e921fcc3b7845f1e5636ac757821d2c563a848db8239047a38c4701811702ad00f60078eb500563acc27b80650106000c6db800b00023ac401e8507091a122c6558ebd01e23a1486b92e31e561d24aeb875f064e039411c823d1c62380c0ec8252807b00ac01e4049a7521d2201eceb11d66003c75a8eb7097a000c6db804709ee4e22015c00f1d6a002c2368eb1086211cc75b80f9097a11ec7004015a2fe16e2007c0031b6e3ae40078e61002a35040ef802f08e600546a0800f1cc2000c6db81df005e00f475880471d72002c0ac84bb091a05146554015801e39840248ebb043e005426a8eb7009201440eb801509aa3adc0078e6100923aec2e384f300563acc07c84bb1d72148423d8073195501260158eb3001e398400a84d51d6e03e475c80031b6e012423d847919ba38c4655895d0aba01e42e28cb50b7101460078e6101f2002c75d81230b8e0952024c23901d100ae0018db7001e39840158e31043201fc04d8049002a135475b84bb007a3ac40458001015a0c9c072823f00a23aba056c4f1085e019407c80470ebe544a015c09b002a136c75c802b03f21bf42ee866880570124000808b013608e4072857727ce4a9400e80ab00560f9c2e1409b802a135475b803d1d6213c40078e6101f212ec0018db700163aec091821f0b8e095429081d703b2204c0398e310fee32ac04c8df28093005426a8eb709e2003c73080f90976000c6db800b0a1a12a475d8123043e171c12a852103ae07644078e310026) (q (ReplayFast.packedGroup 6 0x941a6826d221a0512104c6ed2ccd00961ff838d001e1844012844d0412106473a8c98804b0ffc1c689e91b3e18441448419225207b462282bb278e00944e78661158d0a26105928518dd08261a683ff071a003c308844d0512367c308800f21de3e5c1048b6a8513326484d8288889b3b3c84f434d87fe0e3439786e30d5a1aac6cf8611089a455c8ce80d102120a247cd902d26d60d34a2884b91a1511366cf861107fe0e34105844d020e545c14490790ca111368a68145894a182a007c61107860ffc1c68145226a192c6cf84d516d613742268419020e3f6410a820b094a133c104800f1a1111361c683c30e5e461c22644dd878610242038215041641e49cc44d59b3e0ffc3089157233a0424a8b8f02828b192c0a242098c7e19847b441458e5e1b8c6cf83c307fe32548088fbd028a1064203836b16d618fc5b286112a0e5a0ca2541458e5e1b8c1e1926705ea075c1ff838d03fe4c741049165068a18fc0a2420983f608240969164889b44d48a683248883113422044a78cb22d2a22dc3c108460c3c8454433a1364f2c21143ff8e5e192c37543d58cb604fa125c6b3101221b4368833b29f909163ef8b3083b71bc457241d9a0fe2cc2047c59d0dda0ffc4ce83ff0976196428e81d90cce19942e286ff03b616e4966855d011e0924125824507aa170411c823d1826415460843d58a1a144461e8c39010601948d8408f8dfe17140ed85b90aba0ffc25d92cd0d32196428e81d90cce1994361859d03ae173c60b8843108a210488e87db0f1a1ffc4138f790a1a14440b491f90f8230f461c83d500ca10cc2538803100a1dcc3b4808f208615420edc3ff0976196428e81d90cce199433085c50b3a31040ed8c190b9e53bc42185050a0620b461d8c3f19da10cc87b8e2283b71714124824b048a076c2828503187630fc219808309fd076e29892c90212040c6148bff180e017c4cb874d0eb507662ce86c30dfe17148c9874710ae224c44a8743108e1a442e781d918923104284853102120b3c5ff41d983ae4b349b48c430a2a170411c8c1303b2076c605888918050ffe1ff92fb07fe50fc22984d50dfe17145bd86612a4e223c416845b1fd62f6a1ffc3ff16a213942ce86c31692137412b808100fe210c85394b912c6396c45944e589aa26041ff8b7b177e13762ce86c304ae210c44794b90b921c0c33e80f884af206c12b44d58b3a1bb433d937887ff1bb43309527112221bc26a845b177e1984a93888f112a211c22d94b9112e1fa41cc859d0dfe1bb426e8ba1079e093432585cf07fe0fb4344868b186e202226ec30114011366364863889ab1b0c33d86d089a3194474395172551133e1e294a489934cb49b590f51d121942263c5530e5a192c1c786ea897f594caa144a98d661474aa3869b254507961b39642811f023c12581e4894352dc249c459141d11ce7f88f7288df1adc3d193390dea0d4c14e87d32b220c7222fc58b1f21117632c911288b31caca9841eba5c607aa225c6230ed9061e0c38cce885b18dc206442980c64caa1abc6bf28c90bfe1df96288237046c1ab40418e620bfa01dc03b0081047e08f8d3a85c70b8c454441fa836579a1d5c2370755105e33695e087fb471495243e780fa40da1dcd5af23c90e9e1e18f8687271cac47f43898cb24e321bac98d19690d7632e84ce86b3196c90b4357a11e424217fc0cd27e5054e09c8537035649640a9937685fb0bf417f81e886ab194416c8f6c86771acca4d4337877e0ec2197c6b70e7646247f884430c1e0e2a194d25518ad0c9e35b8e6d05425082129c36704a50c7e971833905be267c1f981ca8603192c7d842fb874e5a7a17cc1ab2bfe490a179d53d0c96555203cc6e100f10a4631e828b8da221b443987b30e8609ee7b68413239502e633586cb005602e213ac4ad10a1098e37786f50fa6489cac492430b4a0a444ed42298d6e196c44141eb81ea22120c7c2c319d105167028b1a827f5224351948a821b14d4a15406d826e2d6a028cc4d16b500fe330863d299900f62d68729027a00f4adb806d091600f4adb827b00d900f698a85ad0e52160c028810d04de07ac639857f0d5600f4ad8803e821b160c2d68051246204fc394810d14e6282c3558966821b160c2d693150e5243b40a286ab0af631cc08685f522be25bc1f39612821b0434028414580a2217c086c18f02910106020804718b1014609f85ad0e52160c028810b021a1bf41de92b10e460d0c0a28f911e36098a086d19506e9014609f85ad0e52160c028857f0af61aac39092810ca9014609f85ad0e52014437387230d5631cc940865080a34c542d687290b06143c326867304be12dc234814504c6457c086810501fe154c2c1805118fa16b407388a70cbe04fc98a86ff0b8a15741c9827528361aa414e92cf000208a417d82f501ea45b44e1935510da1efc17987651db6372c279822b0b520a2c3ee8d4b270a3b7a114cd911baa08a417c42fbacc6270c4dd863d1f390be60028dd11b82370c6ea84f305f20a2a13ac13f072609d44ee95fb1b8509d618f93c7000227746e182c318d5098e98a85ad236a0ac4a4a8c72828b09d41319618827f4c542d68729028a04fc132906d04f203943398722827f0bec2d683890e52160c09f8301286a1c8c1f281cd006249fc3284301ab6e14bc2d68145251a) (ReplayFast.packedGroup 6 0x2fe3258606817b14848fc40b5a7b6245a051c0a905ea02d405e80bf018201fc04180810146081c16f825f12da25f44d18b310cb2490c13187d10d32482a12fc07f010601f4040833d100e487c1d18962840f26d412f89828147081c0548587126a1394054807f0102015423a85050b5238ec726831506220d1cad180a28b5301fc040851d1306252c92187d3112e335c4bc45058152141428e857793060f3c4a54505878a01fc04180811ca238ec188864d1d36391472a86831c8e1b7c72944e5922a2f848de447580fe02044b189470cb2481448143a3929625ec7fe9242867b01fc040906b067a25ac4d6924312b10cf68358ff900fe020c040922f0ace0e8c4af425f80fe020c03e89ad1342487c8ff90b4840f081c393834d062a15a2103c1fb1f2107be53d81ee83eb351c6c586191af107be0f084e52ace154c2c5872d20220efc2d4852703de17e410381f504724a0c19e848f1b3e170c2bb8d0a840f162c39685530bf20efcab3825f040e4ca4926801d10920cf60d08c6f0a0a275a12fc93900fe01f40408d251a5a3e143268d231a6e186430a8d2b08ea34d20f7c52700f6162c808872d00fe01f404085e3040607bc12f8d491a6634946968347067a19346948d271a6e1c0447c836512e916a680883bf1272162c396807f00fa02046ed85f5251e09bc10181ef1a4a34b48db8f851a6e348c30c8cdd1a5513962d4872d0aa61394137858b0a524a3c49391472ace24e403f807d010240449b5820303de3b342828fb71a4a001428691b71d8a04dc8008d370cc226522d4c72d1206239c9b5890112121bc435a859580fa02041ac865b1f01141603e8081115e229445693db0f9e079e3db835883c307842828929001e155c0f394f711a1079e0f3878f1fe220742ca85a782724faa2cac9d7266224320f3c07f00fa48540f3813513ad141628289128aa3527c8f545058aa2238c03f807d0b2a0eec4ad93db0fa21e4c28245958aa2238c0f0807f010601f49d389a7131e47ac41592148aab4854489455186de078227cd1eb131d07860f0893509f224fa298d3db122513e61808931125223f4041807f23d620d43e98831101620bc40e922b0e5e01f4984813927b622b4451936b243e22ca27bd23b27b5078649f81e1001e1cbc27b8c9509f113de007853109ee003c03f807d027248543c7881d202e156445d4531801e15644eb41e18e5e24a464a893511a201fc03e8249026a0784297c78f103a405c4964525810601f48b58d428a4320349724511ab2607aa282d215131d13fe3958e9a89f3156445144f78ab222da277c58d245213ac05283fe89cb14a495e44df8b0a3f3a26ec6b728b9135667a8b348937275c3ef89e0848b091456c449994d22e941268bce892f43d4a5a83b488d74324192444d806a0ba41f342e7806e3e2c17343ff81164c821f3c651253a19521eec9ff13890cc637a90050f8e0df41c582a1155907fe37b86f913ed07b602d804d0929037610292d8803708cc06e400f8e5e0954a9d83ff071a003c00d810709a9006e1ff838d001e135400781092a2e192c781400f8c961cbc00d92fb001e07b415c840b0935003e97d801b001e07fc6cf8c9920464bcc76791451eb60a54198840b1d0d0cc68f4849a83ff43bc1ee400f9b3e006c97d800f07821824acf8607278e07fc198846b259a0f9c24b844d1dfe3d9a24bd29918fd113616389a51dad0f9e7ac8ec9058e336a198c607089e126c66e833083ff006c97d83ff071a1cbc0b281ff01c20f76964849c83db137436486290dc5006e00d834c82ef0f741d9401b80360ffc0bb838d0b0644348a680cd01a214bc83d9518803754ec1a683ff02ee0e342c581492ace4f1c00d84190c9602ae0a38c9c80371cbc0bb844d0df6006c21385830f5a559c2fb852707b23e5c328401b87fe559c9e3829d02ee0e342c581490df617141fb83c9080e445c00d8c6f13ae11342fb85270a5e02ac1ee915d13c241fc42a837d0f7a37dc835839d05b23ab49cc90230c9611a44558cad177607b463e84fd07cd1136ab385d70c9655c20bbc72f09be17fc29783ff071a05dc027914d1e5105de39784df26a6192c0bb85ff0a5e0ffc1c6844d2ace4bec8a292d5069a3b3c84f93c718de56a420d8497137905de0bb872f09be17fc29783ff071a0084820864b089e12620bbc72f09be17fc235817726a6408c79444df8e5e4e541ff4177aace1cbc0bb84690a4e48f226ec2b901c6254a26ad14d094a3ca2226d12918f217e21a6c64b0c110a2623a93d883db3b2c4e18de482ef14448bd86491f75036679782b8801f003c3978254801f192c30483ff071a54ec144800f009a453485f95170ca1003e1ff838d051227a47678163278e003c0a4864b25f605dc06c8149193a2eec0f689bb1382024c501428987fe0e344f483ff278e003c1c681490c960a2420c9129221a07b2144c72f0c961b8c97d83c107fe003c1c681492a760a24637816503fe03341ec84d085130f046678fab1fb20224213916520f204b20bbc00f07fe0e3489a864b2b9e44f4304927727ca51e2081c9bf146102ae081805328f202ac26f9458828f578c0a38a47026e28ba012d0df02ed003e007872f0c961b8c3648b66801f192c0078ad51b3e009454f808d054218fc1b0865b16d60c3433087bb10c254ba012c3ff071a)))) (q (q (ReplayFast.packedGroup 6 0x245a05ac0a3016902f605180bd00b201fc04091f50f1641ac9ed83a10792245c060d1f50f2a212ca2b85912b6902f602a81e100fe01f406088d4814701540f081430146235405e9593128e023c4b440bd814607840a186ed12c647e432c880b017906f690793da837307ac4a5414380b201540f0807f00fa028c46a896d0e5a160c90c89470183240c9ed87d10f2648544b240a38a2201540f080c111a6255448086c301461bb403f807d0286252c32c925312a1050e03f807d12a248543c58f7918a1030603f808124861f2c68140bda4a2240a02cc0bd03c225c402a88e300fa020402c88f70cb60d643dc87b70f2647d44d8803d1372263c376925c80b302f40f0897100aa01ec06080590a2219644ad89810a6212b4b3c87cb1a0626e202cc0bd010601f402c87910f161e54405906b0dea14c4376895b1372564c01e8981243e26c202cc05511c601fc03e805881831adc48940bd934e263c02a88e300fe01f42aa807f01061e2c7fc84f880b315544c74055927e07840f780bd126201640608b2100aa01fc04186ef03721adc4748925028624a20dcc6ef00fe020c4738905121219742a840c1926a015405e893127a203020a1c65d288d030603f8083128623a40a188fc817b01641df80c100b20154171891f126a06e447c88e711de1bb435b80bc8373020c03e80810372196c1ac87b9101a487c4c189050d6e4f4a0dcc07d0102079a0a1c229106648ba02cc91b00b2250c48f807f0102490c3e98897126a335c49640a981021ecc1ac40a3923e0f3c48d405980aa01ec03f808100b253fc05180a928ae521c3268e3d22da0ac47148e0700fe020448a88bf1c7638d42e3896d06ca23d2054c0a300b2015439380a90286020403f8e371c0e080c45f8e291c6a0fe44768947270e240a0a1c05900aa02a408ec71b0ca102a6a7f86c70c9a400411f966f1ccd028e02c866928ae49ec11b83ea80b31c9c02a80590146020c03f80811c7201540548fed052a38b47c28e3300b222fc08e40a980aa016403f8083010240040548e391f0a3a347198295117e38b408ec2bd1c8502a602a80590e4e028e0fc81fb0df901663638d2d00b2515c2ba939680b31c9c363807d010602046a88d2d1fda399c14d87fb1afe4f848d993b51aee0dc468e854d2982356202ac0a300aa0b7c02c80a91a5a0474a2b94871e020eac0959270823b047405180a91a5a01f404180811aa20b7c0a18d7129c207da0a1c083015201f405181431b06015416f8059037a35fa0a1c0a300fa020c05482df1a5a27246b8811d00aa075468e80591afe081c2a68d771afa11b4a13807d010602046848d50823b015416f80a301520164462807d0106038c69681d51a3a35fca2a8d71023a144c0e08d76823b020c03e8d7f037a360a054c05905be0154051807d0152038c07094ff0a1e142c1f881b90286075494893b70d621b2410a89390576098c0fa40a980b20b7c02a80a30152381c0dc811d0d8e59dca2b83ab19d504761e28e07099a01f404089c91a9a097c9a090b10239097e040807d1c0e075468a8d530be6139c0e0c54d040d04761f78033023a428c76884b88373016416f948707da01f405180811aaa0164a438d5305be01540de8d4c8153016416f8055014601f4326948701521b241f6893919ba0aec0a181f503aa0702054c05905be01543269487015248840a19291276e1ac20a1c059290e0b7c02a80a300fe01f46998d37037a34a2054c05905be1934a4380a3078a01fc03e80a90b1a56840dc8d331a6e084c6948701025e050a0dcc3c527624ba4051807b045a06e49d5803700ae46aa0e0c263042902a602c948705be0154051807d0be64dbc25c8033038207547808215040e098c6038d1f1af235d42a5825f015225b212fc083067a21042e4825f130626b4262806884c7081c03e81bd1af61534690421580fa35cc6b78d1b0a9a266c4d085971331070602c948705be0154051807f00fa34cc69b81bd07da34a20dec701040e26d42c989ac80b30154051807f00fa020402c8239047e34b4692864d200216e202cc05505be028caa48fbd1a5a4a442ba86b080ab015402c414392be13dc48b405980d60f1402c80c18e4e3a6a02cc58701460f1403f807d010211d4060805904223494ad08d290aee34b403f807d0a3a12d4a778d2e818301fc040897d136a2cc45ad86590dda490c35a9160815332a44da405981824da406880cf0b0e0704051807b037a2bf425b80a902860ba401b821500ae01643064215896e01ec2c38f9119be24f20a1c3c506460c8484f909481532bf425b8587078a47dc0a1889b08d60ba49748f9701520c8a0dec3c5014606f4859858700f6020c03e80810af235446b88d7f0c9e342c1749183040e0854257814323ed0856041807d1a3a15346bb8d7d08f218bc23d8d811a860b1c62d420792d226841e789548183028c0de85871f2201ec103801f018215e486c864f2d3624e415b807d0106098c29240c180f6028c2c38207037a0f140608143042a194432782e5096a47da131c6df1ac90856b4d9693096a19347cb8320840f07040de83c5040e00dc23582e925d25614b4d8e86840f07040de80352c42597a060c1c1037a161c05183c50506085484f83252c360dda054c6c92025028e1e280a30e4e3a6c05180a901820c541a640c1ab36) (ReplayFast.packedGroup 6 0xf04397819908560a6c7d88fd90c11066699b872f0782066421989df056206660078199255e182215ec2bd2d023bda15ec681263d0a6e14d82b186d60db41e0872f266e10cc2e58c9707b23a1a14dc3c10e5e4cdc21989de850745741a7969d20e909f61f2836d25c6580432841e7839e18940f342638c0a12520f7c1ef0d8e2a9c3638a5116ee0d841508ff516a63d343da82619fe2081a0f7c6c714a21b1c0f38b6916e207bc0d58ced105e20d47f887d320fe47f414e82d90c1a5034acd41ef8d8e079c0f78b710d5a2a9c32d82158dde1adc4418833216a06a41d98b3483df1b2c97182fb0d8e294436385c5042a2e4c5ed882f03de3fc414e8206842b098409c8b97141a2f8a0f3c6cb25c61cac01e821509be07e427f82fb0d8e501c3658b7b03ce2b64583826315d5079e36394070d962dec12f81e704fa29f41318a5c83cf501c5ad863f17261bc40f3427d8d8e04e413e8be72602091213ec6cb0d8e2dec1308b9704c71bc431f81e684c304e41288b3484bf29a45e28bbf13562e2a0fcc03d042a137c354829d18ce161c35c86d510da1efc0fd825f10e61d0c40d86c7072a1cac1139639084e0d4c0fc41d983b22b6212fc6ad2401085610a86c703f60e54321872b044e400c35c8241ac8a1cac32f963920ed08deb229092842b1cac10a865f044f1c8c327856b0df9085636586c716f62b74553863f2a5e08549c98858842b1adc9b1420783660e2a0fdc0450e56109421186fd007a0d4c121872b0d8e1ae435685850b0e4e440fa86a9053a116c36a886d10e61efc40d874303f307e46d4907f15b24a8456841f9848a4a845a59017169107d65bb8b6916a606cc5af851d27450116395804508464b8c212826502164e449a985d92c25068e13882770bda05240a38dd2808b1cac36584250846042c97186c7008a1644391815f034607d45ba935510da1efc22c96392c02091412e814683ef0a7408a41f583461b2c3958433008a164439184250846042c97181f504c258020fac6c70002057c32185910d8e1ae43688875108e554408a830f06321814445912905ea090c70a85d31e3e35a478a8ee3044e13cc8e380ef08521d4a0d1c72b008a108c2c8872306864fb20afcb7116ee164c5b440458d961b1c395843302be10941218423008a1ae40d18add154e0a8456e8b5f021a06cc09b826913e1057e395842504861ae4a56872b084a090c21186cb0866011435c86c7034607d43208ad915460a8456c86b916b62fec95d8a4d02be2cc20fac6c70d962dec5ba8bc916dd068e5b494ad16c9011602281a304861b2c35c81f5295a2f920fac72b0d721ab40fa863b0da20454436829d08b61efc56a907f1659068e02282430346413c5b641a3848601145e48ad90e561ab408a829d08b60c3c598907f0f7a3fe4b358654808b1cac363804504d209748ec855b13e20594a0b92af1e85011636386cb0e562dec0fa8fcf06d60bd408581a303de0c3c8318605008a46d47d98f171dca392c1cd8b34808b1cacb0a9623008a1ddca8240459e4235ac7938f31238e011413e41f580021b2c30381f72c4605ac38a81f483ef3ecc8aa81f59e7a185c79341ef9f9e50342c741a38e561ab49b6845b29ce4a1445095ad0c1a182424496270345079e28e865921724c8c97741e196b614745de41c18a0e58b20dec4432b4d06e635b960a81830df437886b70cb21cec7f89475017b147432c860d0c12110c31d892f08c64bba054c3e107861cac6b382eb279e483404e83b504725802051c37b066d026e6cd86a72759020e097809a81030d8443d407f960e28f40498a9280fb1b34b008db904810166031805f05a9015602c886d0382015203dc1eb120d01663e5807b017a016403e8977037a12844a8407d817a020c03f882d23d601643e5807d120a25ec9ed81b880fb01ac03d84a101450166060829d00b202a40f040598f66016403e808111e20d7c18241e191de239c041807f105a47ac47987cb0f1a01f49ed921511d60b8c46340c1905a1f2c3c6805500fe020c03e86a9018202a603e80a900b102f602a84bb017a1aa43d9829d03c223a205ec7cb0f1a23f49ed80bd05be246a0f0c07d01020c2a02cc05500b2070636a80550d7e24b20ded3db121102f603f807d11a24854494405980b2247a051c0a311f9016647e80bd10da1ffc3e593db037a0b7c02c41bd90da028c3df807b0942221407a829d29a6241a051c7cb27b61e3403f807d0145050e17584a109a102f605e88e88183239c47893db242a47ac47588c705c623ca05ec65b10da1ecc90d40a391a648544a8405980d60dbc4a591f91661015602a81e1123d015602c805511d1016602c80a3053a0d32051c8fd0d6e0d9403e8081014502d63e490a881471404351859480ab01fc04180550f163fe405e80a31261015602a80b511a102f68f585670a72261a05ac92900fe01f490a88fc8147028c05a8917016a016402a81e1007a23344818ad923ea09343c987e72422030205ac0a3028607844ba80bd016a26d48fa878f132a207409c9017134102d605a80a312be0ef44588058828700f449a80bd03c2247c49491f5027214ba05ec05511a102d602a80b5119a23649ed87cd103a015403f80812826579446e40b5817a01fc03e80b5007a2b640de8b5a816b028c03f807d132a02d43e88793242a)) (q (ReplayFast.packedGroup 6 0x4abc2edc55b1c4d05ee08185c30d960454ae5865121be173c0669023280a190c38a87170b723b3c0e992e30d9e108403e8395031205ec0c286cb022a569424f8ecf03a60a7435c86ff08a608cc5d6851705c21b44698886d0f7e20b40ec8f6f220228a22e7c7170d9e1cac0fd84272c720e522e1c5b90d5a1cac1dd83e11fb60454767941903cd16e6321968f020616de37f82330dde08da2dad01728c62c522d6c72b2c021fd4b3f45719fca173227fc41903f5137e39085150e3d090673b8722844f1134aac803680ef01dc1ca41f9a1d656f20c7d0bd06da16cc890411f87861cac9224103831e047c0f5811f0e560f841dd8103031e089c31d8647283607e4120871e844f047c1f0818f0d523b3c23083f0823f047c0c786a9053a00f432186d710da21cc3df874303b2077484986f106762a141c48ae2823f190c39583c1023e040c97182270336137c0fc84270e4236342db90bc89bf040c08f92e3007a3f3c1138189032a063c36b886d0d520a743df81d910ea211c439874305520a9c8c184df0d620dec014957689bf1c5c32792b90ae204b2113c72b0782040c11383e307ca137c38b8933217a4e7c85d44df87821cac6c68dfb217a4e7a113c1f919a90776b1e907f1555063e22980e8823f045401e872b192a047c14e860501d218ec081816907ee1b5c0c7887310ea1d0c42381dd15b223242668a3283bb1b5c439874310da1efc83f872b08ba29541dd83e108b2089c4fe8a24831f047c31d803d0e56325414e860501d21b5c439874310da1efc43786b3031e2b640ee92412c864e7437883530486096456641dd823e18140748ad0831f2fec83f833b156e19640f584fe823f190c623811f031e0cd411b418f836e32e208fc60902061cac17a83c11f9e137cacf942f03d64f1c0c7830f062a0b9408f82272c72109a08fc1b725c6460c3958c9507ca047c72b8571194a49c4327411f836e4b8c8c186090e56325408f9271126642ec03b8e08823f36240b486ad023e37ec6f3807703ba2c6a0c7d42f0c121cac9e38ed909be32542d6827d07823c2419091cf031d16b61e0872b03f21c8497185b50b6e42f49e1842682071cac64a803d0d9e156c0a486cf02060e546e94103822a0a742d685b9020650bc0f589c30d7a18f45f785c3257613fa2e1c9d7146604d457f41038de61bc488981eb020516e605c89c32cc61af431e86d30d9e0e5461845afa622518cb1e45ad822a1cac2c290032406497a2d4d07f165116567cf8fc48a5f14bc4bf4577a6722e02004c0090c2a184c763412399461efc0ec882d10361e343598809024629045958bfb1599048e83f8ad3145e2b5c09193a48aeb41fc5764555a00e2cd220fc6cf083e1b4443687bf20fe2cbc7f48b2c8aa32b542c98ad68a974b2c59d45418a7210a2298c1cb22c914be76086528a4b0efc6c945218d5e4982289c6450d92315a288c4fb0c650c66393831885ab40143538cfa80070b54001405780ae530a283c65b152d14161df81c31a1a161c4fb4501877a0bac60e833909424b4c67544ff970a2fec52a44f99512079454344f795c6079457044f38552502c354433b86761a6c351906689cf1ac49cd96890a81015602a909c89cb0154a8a40f980aa03e2266c0550d29131602a903a8973015430042b380aa0aca1b1c05506c512be02a904c895b01543b440c780aa031a254c0550ec1128e02a876688eb015439c419f991e067c4f8445b95b245c459841418b620502214d06b1ff206aca7991fc811b2b1432d86b70dea1fa4855824310c61edc1b284290c7644f43048bc5053a34441aa93391f8a0c3453a8be7172e04bc04691d488530d9403943558a3a196c8858863017a197c3db829d06a90d2e28a911c867f0d2c19f842087f31d0cb2143f1877654fc1d843ef97a22f145df926b179d0fae37b86ea87570d8483e433d8b2e168c5b24025a50e009218cc6c71dd90bee43687bf03b108ce5b9833d04660c6417d83ab0c862d345b68b3f0cb20d9c25443ab86220ef418c8c9309410c4656b83ab00d60c421d5cad70d520a741d5931725d50eae1d587868623190c1888787287e0eae32388fa8623045414e831085f70c6456b87290756117c08a829d2abe0bea188c6d110da1efc83f8a5b06222e3a1d5d55f0e52486402482a7077a581c7fa93bf241a241c0e583e9227e58641bd93e30f12051c76e43198756116456b83eb1662045414e831928f62e3a18cc64312ae0fdc52d806b171e2e1c36b83191b661ae4a5043eb95ae045414e907f0f8e21dcaaf86d48757116456b955f06de045414e82fba632296c5c78643062108ce5b9823316e102a61f080a9107a0bea1d1c64711c10e861b2968a86b3128c7b64343885e186a19ecb7315ae08cc5b88aa10542196c88943378c7e54ba18cc875108e21cc3a1802884672b5c39386c704660fdc18c423384660cdc007855913d50cde119953d13f508ce83d8b6d16c62d6439386c726fa4bf440d884305e62cbca6e91cd07c20eec2c882390466109c80f8c9b004a0c3c8578a4a8633192c776431182720e2caaf92d686170efc8084305a62612e2171c137271d0b5616a82c3059e3b6216acea91e110ac620d83708537156c6e9414583320f040a2937b1fb2444439880010ab651acaa84145a26a05141e08324828b0db47ec81448333) (q (ReplayFast.packedGroup 6 0x1b54436887310ea20b43a18847005200bc56a8a2f15ae33b4566402f82060fdc0eb968f16022bfca7c853a8027001c009802f06da045402ec3d904f900be0038fcf078200bc354832509c21832017c00707824c7400983e500763f3c081802f00ba163c2d6852b2cad018695d8da880bb1cac003968f0d9e0f04017842b072a0a9c14e801304424c741f283c90076009408186ff06ea011485d809d2ae6358416c851708b608cc02e83830d624f8c1d385331fd2107c097941b0e8a2c2a02ed03d25222f4a022c6712ab2562caa9402f800e0f0498e801307ca0f8c01d872b081200bc13683932b6258da017c6430076009400984090486001c154829d07824c741f283e300ba3f2c7f980451bb200ec3958103004a556c00983e50d9e5764a0d95630da216ec43694490f7e00bc0ec855120fe156c724405d87c61cac1399639002e1c72009c03b000e1cac1e0810300264a1c21340458ae20bec36b401380761cac39084df000e3f3c08186cf250e16ec022873704720e540ca805d08a61aa41bc801280bb1834003872b0076040c1b6802507b20c4432186d710da20b439085910caa127ca5991ad16ad0116003803b0e561c8426f80251f9e040c36792870b761cdc069823d072a06840228df900ba1aa4b478c2280bb3f0466f40458076040c39592870d9e001c7e78737072a1c8426f85bb047a06840699423000e0db401d8025022a13cc7e083d9006e4c4c32a403b800e009401d807d02061b2c0888607022a0dac84b836d07b23f3c1e0804500ba075408d820b0b1e0a24030919704fa07ea030c00707821cac0c1849480bb1cac00386cb25c600ec1b6811507b2044402286430782017420386d710e61ea4030811f0e4605ec24a807117c2060eb42865482f7337432a411f8e2a1942030c643022a0d4c14e806f05ad01763958007004a4b8c01d836d022a0f641b590970222181c03e804500c20f0417a81fb034a1c64247847d00b90186003872b022a0f0436783951f56069c7718e1503f63334738856d1ad2018410d87172176265c69c8f3b09da1d347dc4045800e009401d807d0d9e01142ad407d87824ac427f4045800e1b3c36581030dfe08cc321803b06da04541ec92e30782194413e86550e2a011424f86d7031221b403e882d0352159c8f5853916ad0446003811500760db41ec8103089e114ca0240759ebe3d9c2af8e568077001c1e0803b06421cac08a8fcf0d9e044497b842700ea48e2088c03b0e2e194201dc0070e56045414e86b9004a0f0408186ff05b2173c327849f007618ec1198111035219a439183c908b61b441ab886d0f7e20b48f58ad520fe2e32088c1030dfe1b3c3958007004a1b2c08a803b0466181431d83c10b9e193c66e849f062a0b6414e92e309e605ecb4792f70222089c1e490bb04da10ac08f820b0322065422d849506ae145c20f8ad482f7040c00381150782173c32782a709e63f3c0bd83ff0b1d05ee00386cb022a00ec30286cf02060f042e7864f19ba0c549718fcf0b1e12ac269817b1ac21254a48855b030604b20bdc0071f9e0f04367817b03f6322c96c417b872a06140c8812c8077001c08a81030782173c3278315054e3f3c303899f09ae00ec2c78111800e3f3c3678345207a047a01dc007004a1cac08a81030782173c32794430c0e3f3c26b8bf10792110c24f82d9053a1bfc0d4823308b647bc7fd8b56804b11640034011a8f62caa003c03b002258741f0800702061cac01291cc807700ec08a41098d7a542c58b8bfb149d004600381030e561aa400895a511ae4c4c7df9587280900ee0038103003b3b3ca8d8a19264d004639580070d52004400e84490d9e0f84a6e810325ee3f441b9401d8d52004439581030b1e480a008c0070e560f8426f94dd19ee32dc1dd81030d9e0dbc2d9912f07fa03947ed8fdf04f21abc1c088532232059c6468c250729001e39586ad00221aa4003810907760f847ed803b283200740f341098022040c088802102125012088c0110d52040c81190bf07cd001e1b780068213004435481030e564acc14a8e8d07c6090201dd0bf256d0046003968f0022114c30694970ee9004600392e32d1e1b3c00884530c1a51143ba83952cd900462c4872b07c60f9438c9470800f170c97186cb0d72040c359872b0dfe04548118ecf053a5694ae5849f19ba501432884bb0956197c339864302f6059c00386fd0b9e136c26b963118fa1b44119886d10e61bbc3df881b105a21340ec8f6f16ce2d5c2da8537274a47ac01d81170972219430e861b051a10bc27240078d960454767817b02ce040c2e195cb0ca2586481194050c861c5c38a95a519ba16e40e986cf0df6176c0889109000e06841ca8010800f416c083810909d6181400341118bb6040c2e181152b9619440bd96190e2e408ca02811113ea041c0ce842082231b2c08a829d0b86040cae586510e2e408ca0286430d721b4443687bf03b221cc426882d1036176c37d8ecf02f6059cb0c87150ce6197cad284bb19ba127c97186ff18fa00441588fc90222014c01b828704663dbc5b38b570b6a4e948f58117008e12e41a184e480231084087810109d6181400845db8d9604540bd81030b86572c32893c70b721b3cb1c90f329c610542ed417b8d96040c08a85c32b9619449e386cf21be173c0bd9639082a) (ReplayFast.packedGroup 6 0x4424528839106e257ec0da409d893e004cb0380170d8e16448d68261105d020614e8729007a02043288313074a408c12040818df64b8c36386710ce629bc4f88c4d16d101260098ff5227a114ca0687752282430408f9568802f1b1c5af80490d520a74003801716761ae4321806e8093005c0038b3b0d7202ac368886d10e61ecc3a181f7009101be368886d10e61ecc3a18049809209ec54540498676009632d8a9c802f004c01e86b9004a00ec08a829d0c864ffc368886d0f7e005c37792eb15cd005e36886d310da1efc32c85a915fd004e00b806f0102004c354829d2bda444a009c01700261b1c03786b916762d6ca0386ff00920274055c63b2279027636a8875108e21cc3a1886d105a21bc04e8fe70ba63dc412680ab0b262af40358a6c815729ac0358aba813b08cc37795112a1a1a2484c8a4700d62aeca5584532119020600b801300de1ae436a8875108e21b44168b3b16b61b2c5858b0f0c7a01f457f8049161a164c7b78fe92b6a127c28b8a350b1a42b203ec8730e860792037c6b90d8e005c36a886d105a206c03794070d520a7403e93a5260e011c32180ab010240e404e8b4e81571ae436a886f26b62b4203ec6b90d8e005c00986d510e61d0c436806f280e1ab403e8ad915a2196440486f10c86590c1b084f700f613e203ec06f002e1aa414e86b90daa21b440d807d0a8a04e403886b90daa21b43df845d148a22642d44081894e444a03ec6a9053a5134436406f8d72005c36a886d1036012437f806f08864e94119406f80de005c009804909761ae4321860d0da20a74436881b105a01f404090171fc2011c038809d9fd23dbc28d93888103190c368886d103616d40978b630c861b44439874310da20b43d9853701024aec59e92e304f62cb42508a9e810328dc579891d04f62a3203ec875108e21b4416881b28f616d403884bf15a901c637f823280df005c02486b915b21b5443687bf10362f7c221864317f61ab4971860d053a0764526936b2aca591c3858f4480bb04e4ab0405780160962024c6ab18ee1c5490940458dde164c16d8cf92c05005e363801715b900ee35692010e2e4832017c4a100f5005e363801716ed00a6378933928624b6a00bc0250d8e005c014802f16d2574429a93ad14a200ec59a92db08865744a1c933880771b1cae88b690d5a0e6444c83bf16e2164c01d83912bf60dc410a87191de500ee1cc86c72ba22da435683e1042900be0148017004a1b1c356802f00f6097c32c918d05a900be0148017004a1b1ca0381d705ea1b1c3658b7b0d5600bc883870d15fa127c31f8b530cb214745b48ae5133a4b94aa3881f027e167c4068367088e45f490e402f8d8e2d4c36386ff16d259d41194029804a1bbc37886a30d8e2da45b88b3511324c0c52840178d8e005c3778158802f1b1c3658b7b280e503414e802900d6005c5b44029954e18fc32d8080804b1b1c5af401796be06cc086400b8e56005c365866b0e3e102473d80170d961cac335871f08120f84953813d0cee36d40b085910486001c0058ad9160e2bac28e86590de230bc804400b96a6090c0058b76803719642e8400b8d6e076c59a40098012002a00bc017019e0414139826d0216006c3288e7505b200941ca8029136633d49594029800e0e5456e872b0782116421183c9005100968008409052d006e00b80ff021609b41398105019a0094395801b07821164235832127ba0b64017965b072a192c0078ded015500be00383c908120a5c56e8029800e27742aa401b802e042c1368273020a0344012800700360f84202909b08121c5c14b89f115ba294409989b32b4a00a402b829a80531abc2b78cea8037006c32594570d8e4f2485094ae8037005c07f826d04e6009400395d1029a27742ad81492b2e01fc60782d4802f00949718243000e1cac00b86710ce65864b1c90bb236a006ca0f94e70e420e5435581fb0df60f045bb8add0afa574435b8be902be4c9200bc02525c600bc0149001290e0f8c00b402f8c9e4b8c39583c11f9e11649a487770e3a1c8c03e90bb096a55642c78205068a337c1924029800e0094121872b005232540fa40298c9e1944003872b220a1ddc39193f107ca10142048fed2b9600c4a20860d1e86059c2c78485040209a4a0b89f0804b090c00386ff007a0dbc13b907b046627c41ca8add14a2068c09993912b7e1352003c0071f9e004c02482a90e56117c89383c102061b3c9718459005217ac2f4826504f209dc91c802503a20e540a481a703f604b411390ba805300a401780070026449c1d192e30e560f04367803b072a506c3c485fd0a2e149c85d84270e460d4c32f86431eb900ee0038fcf0026012439583c1084a10ac1b6805c805f4b8c0038fcf002601241e0872b0b6216cc2f085d9217a35842138315023900a69718013000e3f3c024872b08be449c1e091cf005200ec01785b10b66175485e8f61004900ee24784830c0d00be36785f70bfa12441ca8144805309dc9574025a5c6004c0038459224e0f04081872b008a063c18283210c9e0d240128e2b084e010400d4025a0da1c6c2fb401383ee00a4321801300de009408186d710da21cc3df881b0f5241fc5988b2d16562cbc35f922d179247bc7f485390b2640a42da82d7043203dc08b851b06b612ba014c64329fa2b6401d80250206))))) (q (q (q (ReplayFast.packedGroup 6 0x2760828b3f021602745cd810b163e29e408887df0f8a2f8c410901717b102765258ad7024604742ab825504662dbc04e8b2e823b27ac096811d026904b609e812d2abe28e41238c6c827b04145318af5026604d6096955f022a0a74a31412d82462dc40b48105098d048e525810515ae2cfc5b68c550fc21efc40d85a716b1047e1718842823b04cc09b8a6c8237004c67b4105820a042c5b8411182722f62085cad70c86292c5fd8b58821319645a64105801e0c042a98233028e2d645b18109020a29da084c5350a8a206c42188191ef21bb42ce919328c2580a082ca15018a2db2081c00f2cd2025405640ff8dda103a002cc23000903d61b895fb0722355a074c5030a12193a065c7fd0959031609a9658817b093c17191d2816f534432f8510815b0b7c055d2e3077a050a039c36100e502961bd94ca813b232c752889680df518c09b8db2809354bc209830680531adc32c968d0179009e30494af0c9a0fc2008c0072bea00740148115053a004400b80270092190c04e4017802e2b3a008cacd00222902013c115053a009c024c37d016d009e37884f3000e009c00e95f5005239d436783910002018c08a829d25c62c5c32186d7081e21b443a8877108e1fa45688275024500a601482f1000e4b8c009837f0a021b3ca6d83350d520e440568643186a08da014c00700264b8cafa80290caa029430481b70c0e510c14e8443063e3e2ca0d86b1233e14cca0286d510da206c0248543015601ba052c63b00521944971801d004e001c08a8605014a13cc1f980f5077a163c37e8711092e033485893d6814b001c14e95f528361b4443687bf00263b3c052809c805357d4a0d82eb25c6004c37f80c5036e181c89e846108860e04358919f0a6600a411940c5822a02b614e80072bea004c31d86051d9e1b5c436809d0f7e0296033838501d20dec273409d962e2b3c1458a8280fb163404f95030421014e1bf93b880531acc36a886d10de206c2a18ab72a2100962c681bb010e0efc02d93f72a0658047a2401f8b1a06fc04383bf09920bc41d781f9006d007600e82df077e001c009837125c6007ca848351004a4dac01481bb00a6132417883ad217e54ca029c58d08ae02941dc4029877e00a40ff95b88053456c08a4025803a0b7c97183bf0d52408c76780250b0e070c7ef89f7006d0096003801d05be004c00f863b0b6d007e1df86070c1206dc9e494af217e19441db92d30ce213249b7401d803a009c0098025003e12c4ad2940c803f00740098027004a1aa4ad284b5053a001c97185871d9e00a400f8fbf052a0a4c2b985790ca256ac339941b00a604bc84f826700fa084437c800700ce1b542d786430196027203ec12f28361b3c1c88371265202bc92b916d2702019c2d78ad9159e41a460a4053a40e1be46448721019a0312014cecf10a60aac1c180530d6215cc2bc81ff23b900969718587078a441c03584f30d520a9c44d919f0e1e0e0c328864f0cd23f04af7401d803a01ac354829d004a02b4082886d0f7e21bc35985a926b64baa012c01d00d6113407f904706ea001c01386a9053a00945ad8b3b2a16444c36a864300fa2bfa012cca326221a7435e8b1700522cca00ec6430dae21bc35986ff003a08cc0129510803b1b5c37f823310da206c9d284430c1a004c00e40ff802619cc9a4865105da561a07bcad922e62cc2040c2af018d009e01380810e52117a040c07102061bbc04080252621020608186ef2622196432d80810c7644f454d40818206001c07f803d00261b44436881b274a110c306829d2a36332407b8080820703fc00386b30d7e53a4a0d8a9f165a22e432d836528f903fe87d8026813b004c73e8b3a80e300f40384027800e009c394809d1efe0f1c01e8013022a114c3ba94db20950276354829d000e009c01e809d2c7a190c12586ef0d362bd41458a8e813b009c04e404996762e9c2a14027800e519c3218027162e1b44436811500924ffc0824049807a1acc11a8ad6804f001ca338115053a009c3e388770c86042436a4027a5c641fc1c583851b520dec01740179676290c5a181390d7a518a009c6c7280e004c01e8017009203fc013803b0206041632c8ad082072b9c404886d1eee2b52013c0ff000e004c01e801700921b2c35c86a92c7a0a74081863d0da61bbc0138af482072d9c9878b1c81ff1b1c00b8adc8103020457c8af5150e18f4377950c81030a7401386ef2622018632d8a82804f2c741488a8e802f004c394803d0d961ae4013808100c2005c9b594e50c8603de65194fb2576141a00bc013002e009c0408061286e42dc0a34061802602049718027002e1ca435c845f09420454321829d00c250da040c02700261ca4040845f013b1aa414e80668103009c35c86ad0d520a74033807b0c860184a314067ac8a444a013c6cb1cea012400986c7007a019c30686091e86113cacd8485090239dc2fb800b0722009c4d94067802600f437f82330d8e012400b87290d5a0204b0380670e2e1c5404e807b07664f3c7679109217e07bc94281cf009a0e44116819e813b004cb03829d0dde1b1c0248017280e081c7f8809d24822e2a04ed6070d8e05e452840678026581c14e8729007a194432782d9013a1c8c1e48067053a1b1c07b80ff0f7a081a07fd06b22e62cd207bc0490d8e005c356807b1fb6) (ReplayFast.packedGroup 6 0xe2c81290850272296200bc1b500aa005c58b81dd159a1bc4008840f1611077604c8055002202aa0dac01700aa2c5c376840f15a103c66d08ad8802f005c008809900aa58ca00bc0110132015497180f1224e190c08a84a1179a0a7443b8017159a1fa48418191879e2b7a078c0070022015456c80f1147628fc51a80c326a903c656c801115be001c0da8ad2818f41fc0fe40bba0fe2a5a04cc011013207740c8864300aa2f344358f7910e61d0c436882d0f6604541e6829d000e012405d8a8c813307740c880f107ee190c02a8bcd10e61d0c42687a910da1efc3d98115079a0a74003884f00920e141c586a5137605a45528643287a50243308fe3045616942d1809900ca0abc1eb87d9018e0da416b8e690d2507760c886bb0dda190c02a8bcd10e61d0c43687b30d520a74024840f153506463218055179a21cc3a1886d0f7e1ecc08a829d00920642078c64300aa2f34439874310da1efc3d98115053a01240788191945a2a541c58139158503c63218055179a21b43d988730e86045414e80490f7e4fec32c80f12c7a28941c58139156d03c69fd86590c8601545e6886d0f6621cc3a18115053a01243df83cd000e119c24f80f1150e2abca148a2281e321dc3f488730f5221b4416864300aa420c753836707a2016416b80f10322198438091ad157d06464358f7910e61d0c8128c810d2616941599142830b0d841b38ab2825b0d9c54c40e78d62307419c957d077a0ce417592d280ef35141618d5a80cf0e5446740558c8e019c206932f013a015432f86510c6a0c3c93b846d1e050156206829d25c6191c0339165287e072c0088ee70daa21b43df80550cb216a456840558022103477386cf0daa21cc3a192e30c8e4cbc14e809d0c861a34347851706a60da41ad80e7072a05a40968f03000619b4337847100ee06440c28f5901ca379c71284f1042e0152096c353090e0782073c12d1e71019e008840d1dce4cbc32381b7287e0a7404e90bf05564f243288f570cbe1b5443987a90e86079432191df01ce121c03381dd16461a3a0eecee70daa21cc3a1864300ce21b43df81dd03c33004125406780ce58f20eec353080e1a3c84581dc81cf0a74367964b072a05a476c8ee905ba1ebc3a681e106a60de41b982d71b12039c70f41e180064ca40c8910d03c1079636783710722277c32184871e7107867848ed91b123ba473f91691bcd076e2668b8883ab297ca3d8b9483a71b3498941cf8ab612520dad22510ea211c436882d10364b7a0d2c5870386068e1df89f722b5067618e822f064506565c4907f1609064e64a8006831315ec003418397264b84588417b8aa6003a0b3c167226e07a20b3c303285a1e3c3c98ff10fce0e2c17e840082c31adc43e40b5816a56520a0c025099104ce35b885a807b00f42d981408213059c97d816717461964579810914c204cc14e8161175e0c2c2bb416197462bcc0848a6102660a740b08bb302f61bb435b865900524b949fe8fc5170220cc7f8812f070a1a7c2828007283a2cea0bdc65902f505860848133053a29845798ba30cb205840bdc2df0aed05860b386c7021204cc5308161175e00f4185951b2b0e408c1f341619746058442c884302ce530498d4133869a059a084c167069a2bcc0b3829d02122ecc0bd89f902662cec325815e82f754f40b3410997462bcc32c810882c32bcc0bd8baf02c21adcae18ba282f71adc3ff87bf02ce2e8c32c851d25ce20245c086ed0dde1a8c5d98007070a1c9c0f5829d21ca2ac43068a6108860d720b3caf302ce29845d8947b1675059e5d886b302ce21bc0bd818317661bb40358e6d1561060e0088bb082f72e8c5d88011176651dc07f416797620044a194083a0fe1f7c14e808282c31bb437780711765057e30393f50c1105664df8a57026e28c20a6d1ed070d0516a8f845a827b1614003412d890e277a08ed2e3050608fc816934901c9027622584fa800f08cc003809d25f6003c180855316c604740968b6d1eea0784782412d825a19845b7412d8cbe1364003411d800e28545088a050a3a49b47828a170cbe136204ecb3f15ae08cc5ac811d02d2001c04e813d154201ac5a6865914f604b209ec007013a196c09e872d0aae249c93482550a2e16445b7863f244504f632d8b5902d204b65b680f916c504765ac811d054204b209ac6ed05a904b64f5813707161f1441089eb26fa2d8a08ec11d16da08cc4f58b591cd62d8a08ecaa1000e1cb422f809c82230f3c237401d85420d7c35b927c800f001c59f8b71013a044400e8b7282230d9c5b88643013a4224436887310ee1ecc3a187e921522cbc16f8aa104f60a8456b4007813a0dbc08e8b71000e2dcc088908910e62a845b687432b920e243308b4d287e2dba08ecb71013a01ac354829d000e2dcc16f836f022242244398743023a213c5c38b310fae132c3308443265e2e62091c755095104764398743013a01ac5b98ad91606147426586592992110c9978b1c8223190c5b8410b8caa0f9c21b84b30042064c306410587863fd204ec10b16e208cc08e81230aae1cb456b86b7013a1bb4082880910b209549398b6e820b0d9c0828b3e82131bb42a5409d813a196c550409d8216048c082809d0e521cb45b98a79176a2c7c4d48659179612840888b9b0fbe0f3c3df95c4813b048c04e82310211)) (q (ReplayFast.packedGroup 6 0x70e0e1800685f714f400342ed8a7e001a16ec587000d0b5e2c1800682ef0eec0bb402fa5c600ba0e0d2e30925021e04381c08083034402042d3a5c6128200dc24d003509d603782750cb201ac0fe42c38a3a07f2145c66b0d9600aa0b3c6b700fe300a0a6c1fd03ee07d40fc828b02ce1a8c0a642b3822203720efcef91c82157c77d419f833e21240ef42b186fa043a153d2e30a610a8e126816685371f8433f90a880230044ae941838022060a07ac01101e901fe008807e83df00440f7429580222e72148c01107dd0236008808c833f00440cf41b3802206ca147c01113e10a360088b7e8517004424c428980220cc2143c01107b900b6008802c82db00440b6428380225a5a13ec01116f509ee0088f6284eb0044b38427380225972137c01117e9098600895d084bf00446f84259802257ea125c01113b9091e00882a2848300443c0423f8022287a11ec011175508e600894a6846f0044a58423580223eb2119c011127508be00888de845b00444d7422b80222642113c01117a908860088b68843700445cb421980222f9a10bc011163108560088b82840f00445dc420580222efa101c01116a508060088ab883fb004458341fb80222f120fcc011174907de0088bce83eb004453441ed802229f20f5c011145507a60088afa83cf004457541e580222b720f0c011162107760088b4483b700445af41d580222b020dfc011159106ee0088ab4836b004456541a580222dda0d1c01117a106560088b9e832300445f5417580222fe20b8c01117b9045e0088b8a822b0044556410f80222cd2085c011172503fe0088b2481e3004455340ed8022299a06ec01114b9030e0088a8081570044562408180222a4a037c0111479018e0088a7480bf00445284055802229c2024c13725c1011e1ca811a807f37f484140199c9e3d3c2af8f48802f2fcc003401180220124569401180be012400b804700d61aa414e801900aa190c4278b9100222cc41b78ff7007e2cea008c05f002201543218bcd10e61d0c0248019002e011c03586a9053a213c5c28da11721017e024801116c101260238049002e0dbc1fb80550022540403586a9278e0a740eb86cf0c861b54031800105a60e5402f816900de2b646d98ad080df012402a80112a021b5400b804700d61aa414e806305a6017c36793c700020e540b4806f0c8621cc3a1886d0f7e0dbc00c907f010101be43a884710e61d0c43687bf0c86011c00b836f07ee01ac354829d0032075c02a81950186196497381db1661018e02a80112a021b54439874310da1efc32180470092005c1b783f700d61aa414e801903ae018c05581950cb2030c973806f1661030e02a8ada8157020483f8adf01e22b42040cb3716623684594404981560124320801100aa011c00b806b0d521b3c1c88bcd10e61ea42b48315061e540414e82f50032075c040836705ae355c44094a103222b32055c047002e01ac35480490c820a740088019159e2d1c4278b268103011c00b806b0d521b3c1c88049002215a4187801907da3baca1e807786ce2d1a024c04700aa005c03586a9278e1b3c1c88001002215a418a830f00320fb468981711dd6357c1628f190c0a123c23e8f0f1e264d7c788403f86ce00fa023c643002201545e688730e8621b43df87b3022a0a7400c804901762a0a00cc011002e045400c83bf0b161bf416f92e3034a408c76781a30376011c08582f105de42fcb488f5b195e013413785f103da312c86c40478b160b7c0d1836f077e114c2948775280643042644019808e00640034047822a005c16f81a480330154708886d103600649838115053a01545ae86411ac62b4a00cc0c300aa005c16f8e1110da206c0558115278e02049d2849f0886011c32a864f1cbe342c86090bf2d0613b402693890032130c25e8076818704bc061824300aa540436a8875108e2d6c9248b6081871b3c00b82df25c604541df80c3204603749b584532756555cb1a96470e66430499f40dd802e06fc377855d05be042c230863b156e424a061c115002e0b7c1df805301850206097855d0d9e005c16f80ab022a0e640eb8055274a110c0238643179a21b441691eb235a06a4112811703621e0c3c280dd0e664dac08580812182082a040c2df077e014c9b580ff02160bbc3ac93c725c6075c1019023021e099c040864f19c65a0c0cd8c5d01da025c6b2408189da140c2858c4b033600040768cc701021cf2087d4151c7e577206ec017077e014c16f80550c862f34435811501ba03fe02682aa81bb0154a8087590886181c02385370dde02ac08a93c7002e0b7c0eb86cf0d6603fc13483950002389c031828f0346122c23c847501ba03b4222842f190503fe00b83bf00a604bc08a82df0187412c10540ab822a005c16f92e321be43bcac280e5021e425c5e181a500aa05d468540999b760adc84d9400802f026402a80110156030c354829d002e54040da8643179a21b43df907f0aea03fc52a41b580220154a8080990156030c00b80110d520a7435986d508e621b43df907f0aea0e2c376813924822e12061d2e3002e026402a8115227a114c14e863b0942004418b8007036a2f3443687bf20fe2cc40ea80c30b2e50245c841b5822a0264971801108a60c5c250913d0c760a7400b80550eea0c545e6865110da197c3df907f0aea) (q (ReplayFast.packedGroup 6 0xcc08080fd0112100c04581210239022e00f865507521ac4685864f0c3e18b44ef4089a5c601f40128655077e0ecc1c082df15ee0472019c2df003e4b8c05781770d5e11047c54023803e0b74019808b0192034c06a80d70046053c1b785be80670efc16e86fd003e00cc1b7808900a6008408986af05da0ecc1db8037068e537a089c3bf05ba008402982df000e0c3c2f2830b04222bdc057956b1fdd02261b783bf05ba007c07083030a42001a019c3bf05ba1bf400f807d00660c1c0a785150c9d01f61df82ef2bd60ed2019c2dd00420efc029803315ee3fbc7c58037076e005c9b4967280671ccc012c25d2d29007e1df801f03860b7402986fd00420094045821304f1009616e81c3077e053c18787131169008617d8305061d007e00982df00424b8c130936b003e1c4438986510c9e0bc493f807c803f5a3c1df80332aca0ecc1d882ef05e20224b1a860d01ca009404f801e80670dfc019808988a2115c7f7403387025a3c1df860d00660ebc0a04033877e18342c683b513ee0472010c6ef280e008401986f50f8e127c32a808900261abc6de837f06f6079460d94c4806700cc089872b26d6015a089c2df077e581c010849f0dde501c08983b30c9e1c449b5818e8227044c16f83bf2c0e004c178927f04721bbca038883106606a42b185910e4a197c16c81b1037e0e8410341b185be501c13b82390226004c178927f0dde220c41981a90ac61644392865f10c61d0c13e90b503620cdc0dd41b185be02320c7c0f104ca0692089d5f7004100ce16f83712aca0efc00996070e560f840e294dc8043008416f82390dde0efcb039407002601a437a88830b221f1c41994dd0ace06a41da83b706f6195432886710e224dac68c803301022b640f4835503f900ce21b94c480430b7c11c86ef077e501c44188330ace06a408980330042047617880891eb6456c3064113a80e08e41df80690b221bbc44188330ace06a4009808902260ea47c5872103fe1bdc0c74113a80e08e41df80690b221bbc44188330ace06a403e801329ba55941d9811305ce4daa089c3bf2c0e0b7c11c86ef280e220c419856703520eccab280690b2201f4112801329ba0bc404482d903ae0e6418e86f70e3a197c08e8037022606c43c28323011a164c2d0822d037e0d8cb45408d811a085a191c2071ede042208ec6ef280e218c3a181b70c760c94191811c864b09049774323a80e54aa18ec6fd05cf438c327407d80260b7c1df82f105de022432687250e3a0fa41d486f70d62520c03e8d1905ce084e4fb818e80fb12ac072807d013e0844109826727dd0b9e7e18fc1240d09e629280370e26005a13bd5ab05de191cafe8cb484cb07741aa8202838b137c8df4085810a0712131c36703f1074e1918f2c83a30b740e183bf029e005c003808b087e0b9c66f818fa76618320a7c1c305ba0c4208ec2070fae07e2033c5350a8d01061e0814f066a010497185e103a602a40564041866a053c89383c12aea019c020834f0c1a469c327404180ce0f040c7831d023a0cd4893957500260744020803c831f0f0403392f5029e42f439880671f9a047419a814f0c1a074c2d9960f1a150106033860d089e449c0a78d1900820334067811d224e55d41fa839703a104764428067831e02b4131818f029e449caba873100ce047413b4067aaea053c1e0827904ca16f40334277829e1cc42fd81d305ad098e0c7814f224e55d43988277126e02b408ec3c109a2047495a8426831f004c7e7807103ca0a74aba912706761cc4a9881d10bb20e2c11c87bd1ff24b8c0c7414f8a4e034489383c12aea0cec3988fcd183a0c940e8893704c6134430696271e860aec22a91e10bee58bc20c814f000231ac15f8db0864b16c428691c884c70c9460e852701a2449c1e0957503a2098c268432581c2034406b966484c7501c0f2827d126e4534131863f0649098e16c825f224e0f0419d8731053a0f64131838b0bda1ef43e3842720d60f248b98d6d022d0d7666f94d483a755d41e0912703a20d3c32781d31a31019eaba83c1224e07441a7873125c64d2485e8caf01ca24dc13c8066869f342426841d186761cc4038801325c61c74390834f07ca32bc0e88937072a05246cc8dd50abe373c2878316864b449caba833b0e620d74038801306d60c9439094dd0e3a0f940e883690a1e510c68c432586ba0dac7e7833b0e6217642eb85b30b620f0419292e321790c96213871b06490dae009957518450d76acf9127078255d419d87311f9a18249ee80ad09a20b5c95a82e506ba3424b41864d01c214540e88369126e05221b4cde11bd2157c6ce435d8e623f3416b8607224e55d419d864f0316583c21b8d1901a224dc0a484a519390d6e009871e812703c4049820286af196c0da435185620e1a1a6c05f073e043a1a2c0ff0272030a1a1d12b1e990cee1b7817b0365063e03883c10e6216442d88561031e127cb0f8426866b1cc4198c2d71f9905660ac89e083c3078415081d4864b378c6e486851bd50c8e798855f1c8d08de11b81750b260642190c30b027a548418781890062383218fc13d06160c4218bd3131a310c4e2ae858e83a315740e840078afa001a188c57f000d0c3e2c08006861712c40034307896a001a0e4c1c9000d0c1625b8006838f071c00343038b56001a17ec56b000d) (ReplayFast.packedGroup 6 0x15c87780b9015e0204058800d15b24b2401a8e1900de01fc602816726ae4d1c14e8443249e18fc05240b180d20cec0724069801a0dc41c880b100d203d2058d05b01624cf4a4280cf2c7e0ae44d940e580ae003470c807f0026001205cc35300ae0962044c3bb07c207bc0154073807602bc08b81e7022a0d84150808904fa18fc05c863f00e502e637786a300e20e1459883f90f8502260f3811505420d8435b866b0ca202e416c821506b21a8c7c1403b81121bbc08781e50d6e02bc37a87c70075022608792e3011102be32c8202805f00bc057833881c319640fb40d7827a3f3a06acb670b464f02069c08d01a607241ef83bd2675034e04693af183a42f2064c19102e20d1480b40af860a3e2a046d2e305be079435b83bd05d6195416981430ca2072c0ce82a70c3e337c04683051fe24d6c10140a5ac7e09f2049c13d0616138a042c34502e101a6049805e807f0a84078403d8fd24ab2012c0250cbe0e64328872906b6004c8b6803d0e39009632f865105b212ec130807106de4dd402f402383ba0794034801d034a017c00e8069004a008c1268013010a03c437b8365215600fc3f3859125e10216120851d040a04e40a6403f8e3a1c8432f83c90fc900960348023003a0214378837d004a366c01f408580d24b8c00e8313010a02260e5888506720c1466f4085803a01a406e811702162cc428e9411043500ee01d808c80d30b5c0ee823903ca021400982d7004601a43779407003a1bd43e38089011a027e06e813902150236073951d11090226a0386ef0e76207437a87c7200a0e2c1bd829d01ce18340de810a80d30794011801d280e0b5c377801318461bdc034872107923a040784069803a02cc16b86ef0df616442f08069093e195432782d90cbe0e8410081eb03aa09cc6ef81f2810b079400e805f05ae1bbca03802310fa08e42144023803a098404281e500460bac045808905ae19640fa8179040902260f286f3004a00fcae087bf0fc2196462a81f6804b07b401481f48047098437d819d003a004c61186510ce619c432a81e5010a4b8c13086fb0dee0a7415480230116039c0e5960d0d5e0dec7c58391079223041f483050e82039418982430f123eac0cf402384c20a740098655093e0794042801d0df61bdc1cc802305fa1c848b690a527ad008e83f87bf0fc21ef47fc8013003e1644a928720803f46b42b281ab00a900760eb82dd0b1a003400f801d004609d40458085004a194432a8671093e469c306829d20fe08e489d40858cb207e2012c023003a163437b80130b16075c13a826105b2003404580890792137c17292e305ba196410281f7201e0a3c1338025053a0c54a0981a9041604bc506402580261bdc26f8267001a0b7437d86090c1a110c963812f010a353c012408580261bdc26f8267010a08ec012c4850049022e32c811681130b74377858b0b1a45cc3e68ff1103a41fc14e8285007f2d6c0148204804b12240d04023803a19642c6801d003e00340eb811704ea0df40d181f9079e09842b482d922e643f43e5829a803b008c2c582dd0dde501c00f8025007e00742608206803b0b742c586ef280e007c0118025007e003400e808909822cc2044c6ef079e05d401480fe803b1bbc37a87e90df600741fd819501fe0d7c23781b4807f501c00f800d05ba042c59d8171079e0072012c58b05ba1bbca0386f50fd2218c3a186f7002600940448b3b007e2d6a044c58b05ba1bbc0118025280e21f47fc801f235a127c6878089040e09bc9fc40898dde1302012c58b05ba1bbca03887d1ff2007c0118025235a12f4a4e403585862b62012c51d16b5008e16e86ef280e1bd43f4887d20d600342c686fb0dee07f408b81f926720a7401181a30026009423783c90e3e197c099863f081a09f2012c58d03fa003408b827b2671008e99c837d0df648d4854811105ee080200ec6ef10fa3de4813869d0039007e00f858b05ba163401181f70b2607ea011c6590dee164400987210792501c2c582dd0dde003437d8023004a164c1038b3108de2b62012c2dd0dde003437d8217043611bc08440238dde1bd43e3887d20d6008c2c9820701ee07640df82f71f29008e10b810901560d943d1401f8b1608dc16e401d80d2118c384400d804a196c00e836f006a1634006801f0046076c0d4823705b500d601a8089040500d616f92e3004618ec30481b7006a0aaa044c2df04c2008c0ed86b50dde4b740128361003a0dbcb2181a4803b0774012865b0046076c35a86ef004a0efc37a87c703ca029400e4035806200d401b82f10ca2195403ec50f1a3100ce0468108804b0b7c07840238386008a006c2df077e014c011800d01a2009457b934d00660ecc2018417003e4b8cb4c82370d9a01f417f855b1e6d01f601b86b1087258d2019d2e31f161144b1a4025803e4b8c1df86fd004a03841fb802303ae0e642088269235e10745d4864f0a2a08dc70b8ef31e2e392c08c832d2185009606882df077e12ac25985030a164d3420882690a4a4ecc82c81ce801b0efc16f801f25c601f4012821115ee00cc48a800d01fa008c04f8d190202127c107812f01120f2411b8d85052205c45ad82270a3a41ca044c3bf0422245421b843b092a4824210400d877e014c00680af02ee0e04277403385be01f432a83bf25c600941078af70422)))) (q (q (ReplayFast.packedGroup 6 0x2442628519221500b600a801d03ca0a7403f860d08860a84016407f80ce079400e8015011a097c03f80c3048e0aca03fc1e5002a019c046825f0136076a033c00503b600740f2807f00ce1bbc37886a10d46037404083850f8a208416992630081020600286f101ba0a7405382a103d5019e00e807f03ca001425d86ff03b61adc00a86f50fd202040f583651d0242ac15086b70dea1f1c83f8066810300140e0801d000a079435b80150dea1f1c040407f83ca076c00a813903e6110c03f94391f8901fe09c928a80df00540c88f7d01fd019e10e88630f6e3f147c1830d02760ccc075809707b61f543a9401d801a007202ec30b23920c7a00ec1e50562017411f801d03ba345c078401d83ba017411f810f03ca00741e98202803b0f1400e8ec280bb0794002810f0de21adc00a887d0dea41ac3e3805d00ce020c0dd4067821e148c0f2405d821e079435b80150de21bd43e388630f6e21f4835880910b2001425d801d03ae08cc02e82d9240a45cc0d482230796019c03780f106ca0a94184854f2d1603bc04b84f5024501be00a86b70de21bd43e3887d20d6020c00240679a023db4097919901e101760029339053a242c01f40598dda1a8c02c8131018500ce679803300c603e406140598dda0642023c13900cd0106185864f0caa0d2409e860d012613a4959800d05c100d6086825105420452019c13905450086a05813d06160084327865500fe00dc1768129038e062435891b700264da200ac0af006a00cc2e292e3281601040238059027a0c2c37e864f0caa01fc01b82ed03121454387801480b300d40f2806b05a6016404f806f10461f1c1a840598066016404494d9044e00d40198059011253640f2806b0a6e018c214805c8113016401a81e500d60b4c019849f0caa0b6404487d10f8a47f40d5855f00aa4034221860d053a015a044c49f0caa0b6402c81e50066211c2e4855f23fa1f347f8803503ca01ac1698081a9ca015a02cc03503ca01ac169851708a6503414e80570f8a20840378059093e535c32a406f8216027c9834059806a0b4c0f2803300d6503414e943f04fa015c3e187a90d121a1c16882af00b21efc3f087bd20d63fe428f851b0cb60df400f85990b2e171ca0784a3080256ec1ce4057a0fe027c1c54047a5c600d40f280330cb61be437d804708a6503418d9163093e0c2c275851729b1011e123822700d208d2020c453284500d632d80f08067196c01a800d008209840df836f03ca011c019872904d643c2023c65b037604541ab80470f961f8412c90a8808f196c0b6811522e60d5c16c84770cb605b40dd825912565342020c06b015d00d6971803500820f040f2804703ca010401a8659040a03840fa81fb066a05e408b807b110a0dec0aa404785a608340234041806a196c13081bf0b120cec646865b022a07940ea81eb015614d498295c0806b196c07881e525c600d4046808100ae01bc020406980d205e409e4081811a19640d18205011607d40fc95c10f7e1f8413190a880df4b8c046806f00ae162404080dd01da030ca06829d0ee1020604692e300d20654044865508ee127c09c80a528620202044d2e300d204e429b8089093e029414e860d0886151c0508818814b0e2c3de80a19ff2517c10d4089a5c601a4327865f0102110cb30860c810304e429b85471032208c7bc87c7070e086c34f94c680ff1144b30950e80df1624a05830b1cbe193c32a82e9004201bc64882fb006d01be2c482ed038e062429680a1236d01a6a0595c102f21ef4185906b0caa0b6417491fd03520086010830f05da00da02bc08d02e22cec02a810b047a0df41b39083016a1f840d587cb06161f8c91a4035800a0b4c02b80710b1244cc11c8247006a042c21487bd29ca41fa01ac071000a04e498388230f8e00d202bc00505a64b8c023cb5b0083086400881ed00822cc429a87c502f2208418585470caa110c174806905da0bec1ae404180220912019c057008e00cc01280710e520104009821b00fe089a019c04700e21bbc3948041000a01bc118803280df015c125804700e20104147801300de086c038872900ff054c031406f82162cec0f1805480af011c0208005020a01c439480051f261bbc019404780820a3c02b8047000a01ac039800d00de1bcc0194073ad1e0012037c0490435011e1478057026e01bc023814904fe0a1c2ad8da680df010410d828f00ae04dc002837d141a1f7c2a487c508862084a51853300d304f4185860d064213a418a865480af089c020c1db051e4df441187c7026e001401ad4e50715009600285890e52480a011c52303d50016101803503ca03040d281e5000a00940118247006a01c437880af047210a40b040238e52008c37e4025800a00d40f281a500d20102002c025000a015c01a833b0fbe1ef43e2879306de01c401a807300be01bc2148539015501ce0fa854103f501be19d807111b6017a034c33b00e20e64365866b0cea22e41e4900705b20c5c32b400595b20cec1b7807f000900960f2802500af06fc1508035015e4ce2012c0350a4600d437880af037608040129339053a182431d8132800b004c059800480771a8c1a18384806b00ec039820300d2003405c80af006a015c351828b011209f432f863f0d1e21643df81b3070d015e07886b70542344402f403580d2) (q (ReplayFast.packedGroup 6 0x37542ce8b608093001401d8007029205ec5ad800b0fb6368c124804880ab2d5c01d8007007e015409b81f080ab001401c8b670076001c0a4864b0c7e375a024c007148d00ee1808004807339ec0024015867e0ae2005c2970009001e0028039000e24440054007800a00ec397803926d609a4121803f000e00540248b5513e6055c5b04049800a0054003803b007209a4397936b00b20f0c01f8bd7178e284c09b851d24f2374200ac007007209c45bc4007807600e41388269000e005432c8b5b007e2d9409f89ec802b001401c82710e5e4dac5a74007800a39ec024803b0e5e00e4138936b00b209b41e180070b220052024c6c10d862d9a003c005007600e473d872f04e24dac02c826d0786001c00a8f310d820122003c0051cf600ec397803904e24dac121801f0b3a0cf43308b4b05ba070c00380db0d56571a00ac2430b9a49bc42083c91ef23c8c00a8f31009314745a84015802a5a6416e81c307661abc187403b807209c41348243007e1adc03186ed00762b9432c8b5b166201244f6403b80c6015401c827104d2090c002872f00ce2cc401d8a0680cf2d244f28005007e1cbc09b967b0325018e0028067007e018c397806d172a4c2c0c9406d800a019c01c82710e5e1bc4036803b8076064a036c00500ce00fc031803904861adc3978f8f00864c2c5728bc080cf001401c827104d2090c01f86b713c228743788ae512222822031c37d166d017e3258004807700fc01d8a0d16b5016600280590b1a0f0c01c82710e5e03a47ff4059913e001202bc0050b9619e468c816b18ba2d4201cc00500b2015c1e1830125f239ec0bd80550e5e1094215834103ae003c86f90ef06e63ffcb1881011dfa082c16e945122ea431c8df8d1910a655ec64381d30002017c15f803880bf000464b82bf090a34f48d18e9280b30014325819880af001439783c3084a015c1d6811b1cf610ac1a08e8680af001414b80050e5e0f0c21290d1085501564888004808700143978192807f0114568800506021cbc02186c72ac6001405f800502f60154a4c804500160c044eb8ad9001e121c23f8adb0a3a18fc01f4055800a05ec56c8ad515a600143258607295e110cb024043800a2b540bd8ad9001e010c589851d24da01545874043800a010c0bd8ad515b21cbc32586070886064c2c9851d2019010e0028ad50602275c0bd8ad915a6010c517405580f239ea022d2fb0009010e0628ade807f00147378e130dc233940b78e20807701b456c4033800a100c20d948128b2499c20a8005071a0524019803b007e2cc44f0824918c500fe002803b25c60e340a48c9d007e010463882cf05963192020d3c71d9e0a4c7ad932e807f32746dd8dc918d237146df82cd073636bc6cb8ecf21aa073201dc005006b0e340a34033800a0e340a38a47145e29041288a48805b04dc1718042805300143648faf284e11b481a4025800a11a421e8cdd08fa0fac0c4402399ba062200fcb6716ea16745be401d88ca34fa00ac00d0eed00469ae90f8801b037c80a400583ca007400a86b7001a0044011801f013e0454012802d1fe20014a8880d6804b004400f800d013e0d4200fc01f034a003435b8015004a1cec40e8809111e0074019845905d64b8c146802908ee464c3a3822700c6165c09c81b901a500ce01280230d6e00549258032804b00741dd80230dda1bbc01a81b5004a001201ac023006a1a8c35086ef0dda003400e845925c60214069829d23b500d6376801d045607540548170804b1cac09e86fc8047076c110801f034a008c002801d0e56003435b8015004a480c09e804500bd009617a8011001a027c01a40238a6a003400a8059275a017a00fc01d003e008c39886ef0661008e00e801f0e620cec35b80150dea1f1c1a88231200a0dec03d401f803e007419d8011002a0094038810b04361bbcb01401f803e00743988011004605c40ca806f0dde0b5c90140238dda007419d8015007e3f1200fc00d00bd004635b80150de20df400f86f50f8e0e1c006801d0676004200fc00d002a007c12592e0803f007c0b486b7002a0034378888310420df4014802301f2366c0314029801a0322011c055011e089a00fc00d0de21adc00a887d1ff200a42c8801d000a008c06b801f02d21bd43e3888310420e641fb82391f42158c02a822f00c606b40d790171fc24c9485c9033027610c43cd8475053e015a019c00d03aa0a0c80b80aa80470034011800d0d6e005437886f50f8e0df41cc80571b360782014c01d001a1bc435b801510fa41ac00980290dea1f1c1be839900ae07846cd805e80531cac39083c9000a0e641a680d6801b00740398029007604bc00e800d2aea0b7c59881950216086c14a8137051e09a4768811700664f54936884304ae09f2014c01d001a55d416f825f00d6069401482028077003416f802d802a060c12f82d4801b0034016803b036a148c0ca403b803a0cec08780150a4607540df804901f202aa016c25f005900ce598851d022d00b6a038015051100760ee801d03ca1adc00a8067005a00cc046825f0dea1f1c02b4033805a019c0ed81e5003a005401980c3036a07cc965836508861bbc01d8041034500ce00e802d002a079403381db0d6e1bb437a92cb1f8a1fa43dd822f03d604dc8558f6d00660d94740821d05b20c341e8859508ee) (ReplayFast.packedGroup 6 0x27bc37f802901a63302014c0990dfe003404f89ef00be277c31f866101823d02005c00d013e2b645ad8b7513da002c171888f1e45003e00e800d013e0094007800b16ca2b645ad85910b4627b402892fd05422cc40e88aa28017002c5bc400f801a027c014800f001600ea007c00d013e003c009c00b13e5003e006800f013e004c016800b15bd00b6127937d189a00b441182c90079004e5b58b5715aa27a40098091201d00a62ce802716ae2b5405e89e8802f003404f8025003a44d400b80fd00523f64082810702060404024820b1e8e133c7c84029801a121c014804d0c1900a6006848d002a0074820849108f6033c06680d102220ae42e0867902d62d9c70d82bd1de9005e006848d226a121c012801d0096124423d90411b0e45d4a288111019e03449b48017056e3e2402b4025803a003404f805f00e2052401480251bae368c31f811280bb2b6c09c8a4e804b003404f8146803b026c006c00d00be029a006c0ff0166007479b9369001a0484039956d01664da40069699259a021c02e401d80ca040c00e8025002a011407840258a2e017c24e401d80ca040c00e80b301c62d9c06a8591018a00941a08f252af215345fb8e15016a39c402285c708160052032c01d019601949e38e9680cb038c00e80cb05763bc408c9111289e019404a40cb9de2000471382c51e720196247956c803b02cc0718b6701823bc400e8f2500ca13f42a68e15188a000419582c51c4e3ce42478489016a005478f8e71024e03ec10f80ca81c7038c02f8f3881c7038c0918f3b0c26185479289530001048e0598c45003a166a071c0b301c6040c15c8ef100021a0c30b8f3b003a3c92090c00d24b5047609581290d61007e00f8ade80ef03a45aa4007800e01da08dc007025904660038184822f001cb3e4115800e0512002c2530009044e003814a822300140038318821f001cace410d84aa0012085c329000904265908004820b001c65e4103800e439a080c007216103fe374800481fb001c0ad40f7800e2bc207ac007192503c60038df481df001ca2d40ed800e547a075c007110d03a6003953881cf001c14040e5800e3c72070c00713b103760038cd881b7412400240d9800e248a06bc0071a25034e00389888193001c62940c5800e4ef2061c00725d903060038ca0817f29ec00240b9800e454205ac00702fd02ce7d180048163001ca9140afa0220012055cd9f000902a69348004814f3f5400240a5800e21fa050c007078d027e2ac80048137154c00240978aae001204ac6eb0009024e371800481231c9c002408f8e5a0012046c6db0009022e36c800481131b240024085800e290a041c00716710206003894880ff001c490407d800e2cea03dc00715dd01e600383ec80e7001c1bb4071800e09fa037c00715f101b6324800480cf001c5a14063800e2a6202cc00713c501560038ace8093001c1b840438dca001201fc007168100ee0038b468073001c5934035800e0e3a019c009148d00ae00392931675009e0038108803f001c9198ace802b00143258f33000e005474a82cb059a0b047778ccb1b4a000200ac015003700143248028802b001414b8005002a192c7994015800a001c31d8fa5278e00041628eef194242c48738f350b82185400f8f3080132d5c004800f15a6001c0028b3b16b61adc2ce86ed00364bec5a4400f800e00141798b6080130024002907b16c100265698005000e1adc59d907b0a262d7466095290012082454e4009800a41ec0564007800a001c39783c31f1a002402c8b5b007e2d2400780c11655003e002800900b22d6c003872f07863e345a4851d007e1adc00a819316ba1bbc31f83ab0065001e0028027001201645ad8007071a00fc0158b49028e291c007813d0dde57c41938b2b0067040c54e402b800a002402c8b5b0a3a196425d8007071a0524013803f028e291c12484dd181253c46064027800a001c1c6800913cd003e002800f000e1b841c68032801300243778043000a002401c86f10dda003c00386dd071a1b844e38159006a0f84013802a80731a8c35092ff007d00d600286ed000e0e3422c89c680130014003838d007e00e409c8137137a00140048039007e04dc003800f0dc2010c8f88005000e0e3401f800f0dc24e9441187c70c120a740818298801300ec01f8039026e0cec01a8005000e0e34ae6800f0dc200fc35b80090542148c1b08229101227847c1884713da279442c82d9263652bc30483f10ca20054af44009800a001c1c6800f0dc227444e6851d295e02743038043002a51cc21b818b00fa00244e9403b800a00e43978f8f006b001401a80068067499c4fa803280730014003800f0dc2057c01f4015800a02540074007800e00ec0a38015000a00ec003814900ce3734007806302f6015400581510a9a37549b487db055a1244243914d0c150056002803b000e0524031817b002a000402480550a6a1514411877d0e5e36440b981a702c60afc1e08ecf1b61005601d8039000e036400a4067800a003c01c803b000e052423d847918d6375c16782c71b864f2c0004063800a01540248535007600e4005803f0e5e01642a2881910463de441287c709360eec219800126a227bc4f989ed2326167430c95de80b305ec0024049809200ec4f34049800a015401d80070292002c0bd8b5b0092))) (q (ReplayFast.packedGroup 6 0x3e00183bd0021002600780070d6e0014376801300ce3a040048aa48027003c0018005022218fc33092bf1982224c3a1952f015a018a007c0070d6e00140078013001208240314013801e000c08880ad000a198431f86ed000e04cc0229644801f0f2400180070d6e0014304829d0dda019c5ae836700122a9432d83271f064cd402e82d90145002600a8003800e1adc0028609053a1bb400980030dea4ce43f490830071000e00b800d00120f1407a86590026001c304829d00d6000c00785a8802f004c00380050c120a7437680170cb602ec3de800f1ef202240db82ab052618cc32f954f0e09005e35b86f526721f1c05d8e810071004e0008007000a005c08880ed0162004c064865b0a4603e45964013801a04440008005000e03b400486b70c1201ac1e2807701ea196428e800301ae18fc83740098002001c35b80050c120a743768111018e1f143e387bf10421bd43f086590cb6002407680b1019203840748c550272567c00d8021037a181a004c0050dda001c35b8609053a031c3e386f50cb61f14410800f0112004c51080092a7e4cbc09c86b1088651fa009c609053a001c06380050dda1adc3e386f50cb21efc3f080332106021401c808300fe01a2007c7bd1ef2001495f80070c120a74599877100cd000600380050c120a7400681110216022435c80010026162c16b801d001e031c3de8f790f824afc00c401d800200340858089002b04440564013800200340478007000a182414e8111017e486408586b901121aac04b8079001e023c06387bd1ef21f0495f859116ce005470e85a30045003e05880eb017e031c07087c5104247c402340018c120a740008007001e031c3e3808f01423dfc35b80050dda591437a400f801a001c304810b0112408c00990bf1d9e1ae400280a91092164414e800f025e0e2c3de8f79247e1942007c26b0b16025c0478e590c0d00060008609001a042c0449023002642fc08880ef22ba1942000c609001a042c0449023002642fc1558097011e43d4a0086fb0c0e0004019800d0c124424024810b01124f1c0038005193a003c00f8a21003a017200fc361022d001e3048005001a04440148ad9012e007c0034013809a016c0094007801a00140148ad902160224015800700dd00ae006802915b200140858089005655340888609005a197c6598704805b181c02d93c7011e194432782d902fa42fc175849f19ba1bf405780790a5e0b5c0378a3b15d214dc17c4029800a00a401686b50d2e03dc0158367011202da016c029000a1bb40168809111e1c1c56a402d805a00a43048005001a19649718045000601ec6608b04805b00a40028007005a196cb1e943f152100b637688090fc2223c8418707004d00a6006809f000a1824088801f803e2b4c35a8029077a004405640298792009456d82091505009608686f92a7e06dc85f83b08023182400680f50005001e660805480074cbc06d843519be027c0014005800a044456f400381123f04001842d034205740084005800a04443788b370de61bbc5b089450c0e1824221805b03e600bc52982ab077e070c0294005800a04445b08945000e196c32c8aa916aa567c169802100d62cdc0bc8a52800f044435b888310422d846198b6a800b04440068097021602240038b7d0c7e01145aa86590009001e0068111021602245be863f011e001c37786f1185a0b5c59b92190091001601d8b610d6e0014197858b2c75007631f8c2b0411006e06180808033168c5b3401782d20032000c04f0001005606e800080130024513400380da0004001819b0069000e04480930df2023c0018015014a039c072801725a20baca368dd8802f000405580790112024c047800d002a029400186f901ea065c37b80db2b3e10341548511013a341414e8037023a01141a593c305b2585c08a80170621005604e8014802f005c0ef8019059e334a00bc0ab01d6164c03a8ce7059e3c1a00ac001001a0634001808901261be407a818104b61bdca7580892ca1000e0448093011e02ac1218003021e4fa400a807d002e2c4c561952d0d6e009200bca9d0dda01f432d836529761adc569401581560224049808f0006005408793e904861ad400b801b003a275432d802586ca309ca5d401d939627a432d80f880371ad400d801d1cd601846c7401d8dda2a7c56a865b19e5006e56f8aa907aa2daa00bc0ab0006016403180550076196c09b8134802b0224049808f0156090c5ad803f0d6a2a8c5bc865b06ca52f2001c0010112024c0c68003011e1be437b94ed01b1000e00081970092000c020840c8027025c8a2400d806a0006006809f0002058c00a800d000254dc0928012802b00040b18125001a54dc00a808b0d610056000816502c6010c04480df00620ad400a810113bd005600081870019004e04686b0801f04e4004400180360002005c36102350006012801d001a027c007800b0026009c03e806700b2015436292fd26fa00e440c881b01323de441288430002577c30c9193007604249ea808280270074007800b0026003404f908713cd004e00e800f0016003404f801313d22b5408f9030802700740128017001e002c006809f0026275c12790311086212c40d87e91fc2405c8558443025e2a0c6478edb0172005463a851d15a1004e006809f005a004c006809f005a) (q (ReplayFast.packedGroup 1 0x1c3048005001a0024007800b00220f2404f802480234bcc7678089053a54fc997844301e618cc32f80112106534445e87e0802301f401f9247004d) (ReplayFast.packedGroup 0 0x2f80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36093 : (runProg 6 (evenMask 217) (s36093,get4 s36093 0) p36093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h44 h46 h56 h64 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z691,(R Z4849 u106 106),Z691,Z691⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6023,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z7216,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z808,Z5056,Z808,Z808⟩,⟨(R u100 Z1856 100),Z6761,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2884 56),Z7490,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4259 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1092,(R (R Z5364 u90 90) u107 107),Z1092,Z1092⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7719 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z578,Z4547,Z578,Z578⟩,⟨(R u121 Z1280 121),(R Z5512 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u125 125),Z7025,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z716 7),(R (R Z4922 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,(R Z6411 u28 28),Z1653,Z1653⟩,⟨Z2645,Z7285,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3974,Z289,Z289⟩,⟨(R u20 Z875 20),(R (R Z5214 u27 27) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1893,Z6801,Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R Z7568 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4320 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1126 u118 118),(R Z5396 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2052 u36 36),Z6916,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3260 u125 125),(R Z7745 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z594,(R Z4619 u107 107),Z594,Z594⟩,⟨(R Z1471 u30 30),(R Z5598 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2412,Z7071,Z2412,Z2412⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,(R (R Z4952 u27 27) u91 91),Z754,Z754⟩,⟨(R Z1706 u113 113),Z6677,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u20 Z2675 20),Z7344,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z309 7),Z4042,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z974 20),(R Z5275 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1930,Z6837,Z1930,Z1930⟩,⟨(R u57 Z3029 57),Z7598,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z467,(R (R Z4366 u27 27) u91 91),Z467,Z467⟩,⟨(R u71 Z1163 71),(R (R Z5436 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6961 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3333,(R Z7768 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z632,(R Z4742 u107 107),Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z5716 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2452 u107 107),(R Z7108 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z790,(R Z4982 u107 107),Z790,Z790⟩,⟨(R Z1790 u36 36),Z6731,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u56 Z2830 56),(R Z7413 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u53 53),(R Z5327 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1968,Z6869,Z1968,Z1968⟩,⟨Z3117,(R Z7647 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z541 u107 107),Z4425,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2316 u46 46),(R Z6993 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3384,(R Z7844 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4799 u27 27) u91 91),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1583,(R Z5791 u107 107),Z1583,Z1583⟩,⟨Z2488,Z7161,Z2488,Z2488⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z696,Z4858,Z696,Z696⟩,⟨Z1638,Z6111,Z1638,Z1638⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7225,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1860 100),Z6779,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2894 56),Z7499,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4275 u90 90) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1100 u30 30),(R Z5372 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2013 71),Z6896,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3235 u64 64),(R Z7728 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z582,(R Z4562 u106 106),Z582,Z582⟩,⟨(R Z1312 u28 28),Z5537,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),(R Z7032 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z723 7),(R Z4928 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,Z6521,Z1657,Z1657⟩,⟨Z2649,Z7295,Z2649,Z2649⟩⟩,⟨⟨Z293,(R (R Z3990 u27 27) u91 91),Z293,Z293⟩,⟨(R u114 Z909 114),(R (R Z5221 u27 27) u91 91),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1899,Z6807,Z1899,Z1899⟩,⟨(R u57 Z2948 57),(R Z7584 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4331 u27 27) u91 91) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R (R Z5420 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),Z6923,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3293 126),(R Z7752 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨Z1484,(R Z5609 u106 106),Z1484,Z1484⟩,⟨Z2425,Z7080,Z2425,Z2425⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,(R (R (R Z4957 u27 27) u91 91) u107 107),Z771,Z771⟩,⟨(R Z1734 u36 36),Z6705,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2700 100),(R (R Z7358 u28 28) u44 44),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4057 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z982 20),Z5296,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1940,(R Z6842 u28 28),Z1940,Z1940⟩,⟨(R u121 Z3046 121),(R Z7614 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4372,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u71 Z1171 71),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6969,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3351,Z7785,Z3351,Z3351⟩⟩,⟨⟨Z641,(R Z4768 u90 90),Z641,Z641⟩,⟨Z1553,Z5725,Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7126,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z796,Z5010,Z796,Z796⟩,⟨(R Z1817 u107 107),Z6737,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2851 u53 53),Z7421,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4195 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1056 117),(R Z5335 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1975 u118 118),(R Z6879 u44 44),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3121 u122 122),(R Z7683 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z546,(R Z4435 u107 107),Z546,Z546⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2321,(R (R Z6997 u28 28) u44 44),Z2321,Z2321⟩,⟨Z3390,(R Z7851 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4804 u27 27) u91 91) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1595,(R Z5810 u107 107),Z1595,Z1595⟩,⟨Z2493,Z7170,Z2493,Z2493⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z702,(R Z4868 u107 107),Z702,Z702⟩,⟨Z1642,Z6213,Z1642,Z1642⟩,⟨Z2613,(R Z7248 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨(R u1 Z828 1),(R Z5203 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1864 100),Z6786,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7521,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z386,(R Z4306 u90 90),Z386,Z386⟩,⟨Z1105,(R (R Z5380 u90 90) u106 106),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6900,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3246,(R Z7734 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z586,(R Z4584 u106 106),Z586,Z586⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5546 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2401,(R Z7043 u28 28),Z2401,Z2401⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z739 71),(R Z4938 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R Z6555 u28 28) u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u113 113),(R Z7322 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z297,Z4006,Z297,Z297⟩,⟨(R Z943 u27 27),(R Z5238 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1905 117),(R Z6814 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7589 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z450,(R (R Z4339 u27 27) u91 91),Z450,Z450⟩,⟨(R u7 Z1141 7),(R (R Z5424 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R Z6928 u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3306 126),(R Z7760 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,Z4667,Z620,Z620⟩,⟨(R Z1495 u125 125),(R Z5623 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2435,(R Z7085 u28 28),Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z778,(R (R Z4964 u27 27) u91 91),Z778,Z778⟩,⟨(R u114 Z1744 114),Z6717,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7383,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4063 u27 27) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5316 u27 27) u90 90) u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1951,(R Z6846 u28 28),Z1951,Z1951⟩,⟨(R (R Z3092 u44 44) u64 64),Z7624,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z493,(R Z4383 u106 106),Z493,Z493⟩,⟨Z1177,(R (R Z5459 u27 27) u91 91),Z1177,Z1177⟩,⟨(R Z2212 u44 44),Z6976,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3359,Z7796,Z3359,Z3359⟩⟩,⟨⟨Z649,Z4777,Z649,Z649⟩,⟨Z1562,Z5752,Z1562,Z1562⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7132 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3861,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z800,(R Z5019 u106 106),Z800,Z800⟩,⟨(R u100 Z1848 100),Z6746,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2865 117),(R (R Z7449 u28 28) u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4215 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1067 117),(R (R Z5342 u90 90) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7693 u28 28) u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z557,Z4463,Z557,Z557⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5486 u27 27) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2330,Z7003,Z2330,Z2330⟩,Z3424⟩,⟨⟨Z682,(R (R Z4811 u27 27) u91 91),Z682,Z682⟩,⟨Z1603,Z5831,Z1603,Z1603⟩,⟨Z2499,Z7189,Z2499,Z2499⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z4884,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z6337,Z1649,Z1649⟩,⟨Z2632,(R Z7255 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z270,Z3899,Z270,Z270⟩,⟨(R u65 Z849 65),(R (R Z5209 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1868 100),Z6793,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2936 57),(R Z7529 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4314 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,(R (R Z5388 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u56 Z2033 56),(R Z6907 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3256,(R Z7739 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z590,(R Z4591 u107 107),Z590,Z590⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨Z2405,(R Z7058 u28 28),Z2405,Z2405⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R Z4944 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z6633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u113 113),Z7337,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4014 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z968 u84 84) u91 91),Z5266,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1919,(R Z6829 u28 28),Z1919,Z1919⟩,⟨Z3018,(R (R Z7593 u28 28) u44 44),Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R Z4351 u27 27) u91 91),Z459,Z459⟩,⟨(R u7 Z1148 7),(R (R Z5432 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6936 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R (R Z7764 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨Z626,Z4731,Z626,Z626⟩,⟨(R Z1499 u125 125),Z5636,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2448 u107 107),(R Z7103 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z783,(R Z4970 u107 107),Z783,Z783⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7398,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4083 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,(R (R (R Z5320 u27 27) u90 90) u91 91),Z1023,Z1023⟩,⟨Z1957,Z6864,Z1957,Z1957⟩,⟨Z3103,(R Z7628 u44 44),Z3103,Z3103⟩⟩,⟨⟨Z515,Z4391,Z515,Z515⟩,⟨(R u20 Z1187 20),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u100 Z2288 100),Z6986,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3376,(R Z7828 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z653,(R Z4785 u90 90),Z653,Z653⟩,⟨(R Z1578 u27 27),(R Z5766 u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2484,(R Z7154 u44 44),Z2484,Z2484⟩,Z3610⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z804,Z5034,Z804,Z804⟩,⟨(R u100 Z1852 100),Z6753,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2876 u120 120),Z7471,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4251,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z5347 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z7699,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z574,(R Z4519 u107 107),Z574,Z574⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5493 u27 27) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2339,Z7019,Z2339,Z2339⟩,Z3430⟩,⟨⟨Z686,(R Z4829 u107 107),Z686,Z686⟩,⟨Z1614,Z5852,Z1614,Z1614⟩,⟨Z2503,Z7200,Z2503,Z2503⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z692,(R Z4850 u107 107),Z692,Z692⟩,⟨Z1633,Z6081,Z1633,Z1633⟩,⟨(R u57 Z2522 57),(R Z7217 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z809,(R (R (R Z5193 u27 27) u90 90) u91 91),Z809,Z809⟩,⟨(R u100 Z1857 100),Z6762,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2885 56),(R Z7491 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4263 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1095,(R Z5365 u90 90),Z1095,Z1095⟩,⟨(R u71 Z2007 71),Z6893,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3232 u64 64),(R Z7723 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z579,Z4551,Z579,Z579⟩,⟨(R (R Z1282 u90 90) u91 91),Z5519,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2377 126),Z7026,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z719 7),Z4924,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R Z6435 u44 44),Z1654,Z1654⟩,⟨Z2646,(R Z7287 u44 44),Z2646,Z2646⟩⟩,⟨⟨Z290,Z3975,Z290,Z290⟩,⟨(R u20 Z878 20),(R (R Z5215 u27 27) u91 91),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1894 u53 53),(R Z6802 u44 44),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2944 57),(R Z7578 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4326 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1127 u118 118),(R Z5401 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u100 Z2057 100),Z6919,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3261 u125 125),(R Z7749 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z596,Z4623,Z596,Z596⟩,⟨(R Z1472 u30 30),(R Z5599 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,(R Z7072 u28 28),Z2413,Z2413⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R (R Z4953 u27 27) u91 91),Z758,Z758⟩,⟨Z1712,Z6685,Z1712,Z1712⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7347,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4046,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z976 20),(R Z5276 u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,Z6838,Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z7603,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z477,(R (R Z4367 u27 27) u91 91),Z477,Z477⟩,⟨(R u71 Z1165 71),(R (R Z5438 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6965,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3335,(R Z7778 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z635,Z4746,Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z5717 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2453 u107 107),(R Z7118 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z791,Z4983,Z791,Z791⟩,⟨Z1791,Z6733,Z1791,Z1791⟩,⟨(R u56 Z2832 56),Z7416,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R Z5329 u90 90),Z1051,Z1051⟩,⟨(R Z1971 u118 118),(R Z6870 u44 44),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3118 u122 122),(R (R Z7648 u28 28) u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4427,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1196,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1196,Z1196⟩,⟨(R Z2318 u46 46),(R Z6994 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3385,(R Z7845 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4800 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1588,(R Z5794 u107 107),Z1588,Z1588⟩,⟨Z2489,Z7165,Z2489,Z2489⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z699,(R Z4863 u106 106),Z699,Z699⟩,⟨Z1639,Z6149,Z1639,Z1639⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7227,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z823 1),(R (R Z5198 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1861 100),Z6780,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u56 Z2897 56),(R Z7512 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4278 u90 90) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),(R Z6897 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3242,(R Z7729 u44 44),Z3242,Z3242⟩⟩,⟨⟨Z583,(R Z4570 u106 106),Z583,Z583⟩,⟨(R (R Z1314 u28 28) u30 30),Z5540,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),Z7035,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,Z6525,Z1658,Z1658⟩,⟨Z2656,(R Z7303 u44 44),Z2656,Z2656⟩⟩,⟨⟨Z294,Z3994,Z294,Z294⟩,⟨(R (R Z911 u84 84) u90 90),Z5224,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R Z6808 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2956 121),Z7586,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4334 u27 27) u91 91) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),Z6925,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3294 126),(R Z7753 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z609,Z4646,Z609,Z609⟩,⟨Z1485,(R Z5615 u106 106),Z1485,Z1485⟩,⟨Z2429,Z7082,Z2429,Z2429⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z773,(R (R Z4958 u27 27) u91 91),Z773,Z773⟩,⟨(R (R Z1735 u36 36) u50 50),Z6713,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u114 (R u100 Z2706 100) 114),(R Z7359 u28 28),(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4058 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z983 20),Z5312,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1945 u46 46),(R Z6843 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z3055 121),Z7615,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4379,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z1172 71),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R Z6972 u28 28),Z2204,Z2204⟩,⟨Z3352,(R Z7791 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z644,(R (R Z4769 u27 27) u91 91),Z644,Z644⟩,⟨Z1555,Z5730,Z1555,Z1555⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z7128 u28 28),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z797,(R (R Z5012 u106 106) u107 107),Z797,Z797⟩,⟨(R u100 Z1845 100),(R Z6738 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2862 117),(R Z7434 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4199,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1058 117),(R Z5338 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u118 118),Z6881,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3123 u122 122),(R Z7688 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z547,Z4439,Z547,Z547⟩,⟨Z1210,(R (R (R Z5480 u27 27) u91 91) u107 107),Z1210,Z1210⟩,⟨Z2323,(R Z6998 u28 28),Z2323,Z2323⟩,⟨Z3413,Z7852,Z3413,Z3413⟩⟩,⟨⟨Z679,(R (R Z4805 u27 27) u91 91),Z679,Z679⟩,⟨(R Z1600 u91 91),(R Z5816 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2495,Z7172,Z2495,Z2495⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z703,(R Z4875 u107 107),Z703,Z703⟩,⟨Z1643,Z6273,Z1643,Z1643⟩,⟨Z2619,(R Z7252 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨(R u65 Z840 65),(R Z5206 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1865 100),(R Z6789 u44 44),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7523 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),Z387,Z387⟩,⟨Z1107,(R (R Z5381 u90 90) u106 106),Z1107,Z1107⟩,⟨(R u71 Z2022 71),Z6903,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3247,(R Z7736 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z587,(R Z4586 u106 106),Z587,Z587⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5549 u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2402,(R Z7049 u44 44),Z2402,Z2402⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z740 71),(R Z4941 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z6559 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u113 113),Z7326,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z298,Z4007,Z298,Z298⟩,⟨(R (R Z964 u84 84) u91 91),Z5242,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1909 117),Z6815,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z452,(R (R Z4342 u27 27) u91 91),Z452,Z452⟩,⟨(R u7 Z1143 7),(R (R Z5426 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6929,Z2083,Z2083⟩,⟨(R Z3315 u120 120),(R Z7761 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z621,Z4670,Z621,Z621⟩,⟨(R Z1496 u125 125),(R Z5624 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2437,Z7093,Z2437,Z2437⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z779,(R (R Z4965 u27 27) u91 91),Z779,Z779⟩,⟨(R u114 (R u100 Z1750 100) 114),Z6718,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7390,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4067,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1952,(R Z6852 u44 44),Z1952,Z1952⟩,⟨(R (R Z3093 u28 28) u64 64),Z7625,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z497,(R Z4386 u107 107),Z497,Z497⟩,⟨Z1182,(R (R Z5462 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u100 Z2285 100),Z6979,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3372,Z7825,Z3372,Z3372⟩⟩,⟨⟨Z650,Z4779,Z650,Z650⟩,⟨Z1563,(R (R Z5754 u106 106) u107 107),Z1563,Z1563⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7133 u28 28) u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3862,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z801,(R Z5020 u106 106),Z801,Z801⟩,⟨(R u100 Z1849 100),Z6749,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2866 117),(R Z7450 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R (R Z5343 u90 90) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3181 62),(R Z7694 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4466,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5487 u27 27) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2332,Z7006,Z2332,Z2332⟩,Z3425⟩,⟨⟨Z683,(R (R Z4812 u27 27) u91 91),Z683,Z683⟩,⟨(R Z1604 u91 91),Z5837,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2500,(R Z7192 u28 28),Z2500,Z2500⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z4887,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,Z6383,Z1650,Z1650⟩,⟨Z2634,(R Z7256 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z271,(R (R Z3915 u27 27) u91 91),Z271,Z271⟩,⟨(R u65 Z854 65),(R (R Z5211 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1869 100),Z6794,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2938 57),Z7559,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4315 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1119,(R (R Z5389 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u56 Z2038 56),Z6908,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3257,(R Z7742 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z591,(R Z4595 u107 107),Z591,Z591⟩,⟨Z1461,Z5564,Z1461,Z1461⟩,⟨Z2406,(R Z7064 u44 44),Z2406,Z2406⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R Z4947 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z6641,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7338,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R Z4015 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z969 u91 91),(R (R Z5268 u106 106) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z6832,Z1924,Z1924⟩,⟨(R u57 Z3019 57),(R Z7594 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,(R (R Z4361 u27 27) u91 91),Z460,Z460⟩,⟨(R u7 Z1149 7),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z6942 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3323,(R (R Z7765 u28 28) u44 44),Z3323,Z3323⟩⟩,⟨⟨Z628,Z4734,Z628,Z628⟩,⟨(R u126 Z1530 126),Z5652,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),Z7104,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z785,Z4971,Z785,Z785⟩,⟨Z1779,Z6725,Z1779,Z1779⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7400,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4086 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,(R (R (R Z5322 u27 27) u90 90) u91 91),Z1044,Z1044⟩,⟨Z1959,(R Z6865 u44 44),Z1959,Z1959⟩,⟨Z3105,Z7630,Z3105,Z3105⟩⟩,⟨⟨(R Z519 u27 27),Z4415,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2291 u106 106) u107 107),Z6987,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3378,Z7830,Z3378,Z3378⟩⟩,⟨⟨Z654,(R Z4794 u90 90),Z654,Z654⟩,⟨(R Z1579 u27 27),(R Z5772 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2485,Z7155,Z2485,Z2485⟩,Z3611⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z805,Z5037,Z805,Z805⟩,⟨(R u100 Z1853 100),(R Z6754 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2879 56),Z7481,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4254 u27 27) u90 90) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),Z7702,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z575,Z4523,Z575,Z575⟩,⟨Z1235,(R (R Z5501 u27 27) u91 91),Z1235,Z1235⟩,⟨(R Z2342 u125 125),Z7021,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3433⟩,⟨⟨Z687,Z4830,Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6011,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z7203,Z2504,Z2504⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z693,Z4851,Z693,Z693⟩,⟨Z1635,Z6083,Z1635,Z1635⟩,⟨(R u114 Z2602 114),(R Z7223 u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z810,(R Z5194 u90 90),Z810,Z810⟩,⟨(R u100 Z1858 100),Z6764,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2888 56),Z7496,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4271 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1097 u30 30),(R Z5368 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2010 71),Z6894,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3233 u64 64),Z7725,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z580,(R (R Z4554 u106 106) u107 107),Z580,Z580⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5532 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z7029,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z720 7),Z4926,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z6443,Z1655,Z1655⟩,⟨Z2647,(R Z7288 u44 44),Z2647,Z2647⟩⟩,⟨⟨Z291,Z3983,Z291,Z291⟩,⟨Z881,(R (R Z5217 u27 27) u91 91),Z881,Z881⟩,⟨(R Z1895 u53 53),Z6804,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2946 57),Z7581,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4327 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1128 u118 118),(R Z5417 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2058,Z6920,Z2058,Z2058⟩,⟨(R Z3263 u125 125),(R (R Z7750 u28 28) u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z597,Z4642,Z597,Z597⟩,⟨Z1475,Z5606,Z1475,Z1475⟩,⟨Z2415,Z7075,Z2415,Z2415⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z762,(R (R Z4955 u27 27) u91 91),Z762,Z762⟩,⟨Z1717,(R Z6689 u44 44),Z1717,Z1717⟩,⟨(R u114 Z2694 114),Z7348,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z977 20),(R Z5283 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1936,(R Z6839 u28 28),Z1936,Z1936⟩,⟨(R u57 Z3032 57),Z7604,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4368 u27 27) u91 91),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1167 71),(R (R Z5441 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6966,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3337,Z7780,Z3337,Z3337⟩⟩,⟨⟨Z637,Z4749,Z637,Z637⟩,⟨(R u126 Z1546 126),(R Z5723 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z7119,Z2454,Z2454⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z794,Z4986,Z794,Z794⟩,⟨(R u100 Z1792 100),Z6734,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u56 Z2833 56),Z7418,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4118,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u117 Z1053 117),(R (R Z5330 u90 90) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1973 u118 118),Z6876,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z3119 u122 122),(R Z7649 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4431 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u56 Z1197 56),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2319 u46 46),(R Z6995 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3386,Z7848,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4802 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1589,(R Z5797 u107 107),Z1589,Z1589⟩,⟨Z2490,(R Z7167 u44 44),Z2490,Z2490⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z700,(R Z4866 u106 106),Z700,Z700⟩,⟨Z1640,Z6151,Z1640,Z1640⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7244 u44 44),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u1 Z825 1),(R (R Z5199 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1862 100),Z6782,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7518 u44 44),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4279 u90 90) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1102 u30 30),(R (R Z5374 u90 90) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),Z6898,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3243,Z7732,Z3243,Z3243⟩⟩,⟨⟨Z584,(R Z4582 u106 106),Z584,Z584⟩,⟨Z1439,(R (R Z5542 u106 106) u107 107),Z1439,Z1439⟩,⟨(R u126 Z2394 126),Z7040,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z733 71),Z4936,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z6527,Z1659,Z1659⟩,⟨Z2657,Z7314,Z2657,Z2657⟩⟩,⟨⟨Z295,Z3995,Z295,Z295⟩,⟨(R u20 Z921 20),Z5233,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1902,Z6811,Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z7587,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R (R (R Z4335 u27 27) u91 91) u107 107),Z436,Z436⟩,⟨(R u7 Z1137 7),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6926,Z2071,Z2071⟩,⟨(R u126 Z3302 126),(R Z7754 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4647,Z615,Z615⟩,⟨Z1487,(R Z5617 u107 107),Z1487,Z1487⟩,⟨Z2430,Z7083,Z2430,Z2430⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z774,(R (R Z4959 u27 27) u91 91),Z774,Z774⟩,⟨(R u100 Z1739 100),Z6715,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u117 Z2761 117),Z7365,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4059 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z986 20),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1948 u46 46),(R (R Z6844 u28 28) u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7616,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4380,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z1174 71),(R (R Z5456 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6973,Z2207,Z2207⟩,⟨Z3353,(R Z7792 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z646,Z4773,Z646,Z646⟩,⟨Z1556,Z5731,Z1556,Z1556⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7130 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z798,(R Z5013 u106 106),Z798,Z798⟩,⟨(R u100 Z1846 100),Z6741,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2863 117),Z7442,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4203,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1062 117),(R Z5339 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6882,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z548,Z4443,Z548,Z548⟩,⟨Z1222,(R (R Z5481 u27 27) u91 91),Z1222,Z1222⟩,⟨Z2325,(R Z6999 u28 28),Z2325,Z2325⟩,Z3415⟩,⟨⟨Z680,(R (R Z4806 u27 27) u91 91),Z680,Z680⟩,⟨(R Z1601 u91 91),Z5818,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2497,Z7175,Z2497,Z2497⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z704,Z4876,Z704,Z704⟩,⟨Z1644,(R Z6311 u28 28),Z1644,Z1644⟩,⟨Z2620,(R (R Z7253 u28 28) u44 44),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R u65 Z843 65),(R Z5207 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),Z6790,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7526 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,(R (R Z5382 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6905,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3254,(R (R Z7737 u28 28) u44 44),Z3254,Z3254⟩⟩,⟨⟨Z588,(R Z4587 u106 106),Z588,Z588⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5550 u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2403,Z7051,Z2403,Z2403⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),(R (R Z4942 u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z6563 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u113 113),Z7332,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4010 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z966 u84 84),Z5245,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),Z6816,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z453,(R (R Z4343 u27 27) u91 91),Z453,Z453⟩,⟨(R u7 Z1145 7),(R (R Z5429 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6930,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z7762 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z623,Z4671,Z623,Z623⟩,⟨(R Z1497 u125 125),Z5630,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2441,Z7096,Z2441,Z2441⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z780,Z4968,Z780,Z780⟩,⟨(R u114 (R u100 Z1754 100) 114),Z6719,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7391,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4071,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1954,Z6857,Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7626,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z500,(R Z4387 u107 107),Z500,Z500⟩,⟨(R u20 Z1183 20),(R (R Z5463 u27 27) u91 91),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u100 Z2286 100),Z6981,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3373,Z7826,Z3373,Z3373⟩⟩,⟨⟨Z651,Z4783,Z651,Z651⟩,⟨Z1569,(R (R Z5759 u106 106) u107 107),Z1569,Z1569⟩,⟨Z2481,(R Z7134 u28 28),Z2481,Z2481⟩,Z3606⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z802,(R Z5027 u107 107),Z802,Z802⟩,⟨(R u100 Z1850 100),Z6750,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2868,(R Z7451 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),Z4227,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z5344 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7695 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4467,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1232 u120 120),(R (R Z5489 u27 27) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2334,Z7013,Z2334,Z2334⟩,Z3427⟩,⟨⟨Z684,(R Z4816 u106 106),Z684,Z684⟩,⟨(R Z1605 u91 91),Z5845,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2501,(R Z7198 u44 44),Z2501,Z2501⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z4888,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,(R Z6387 u44 44),Z1651,Z1651⟩,⟨Z2635,(R Z7261 u44 44),Z2635,Z2635⟩⟩,⟨⟨Z287,Z3919,Z287,Z287⟩,⟨Z864,(R (R (R Z5212 u27 27) u91 91) u106 106),Z864,Z864⟩,⟨(R u100 Z1870 100),Z6795,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2940 57),(R Z7561 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4318 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1124 u118 118),(R Z5392 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u56 Z2044 56),Z6911,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3258 u125 125),(R Z7743 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z592,(R Z4614 u107 107),Z592,Z592⟩,⟨(R Z1469 u30 30),Z5570,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,Z7066,Z2407,Z2407⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),(R Z4950 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6653,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),Z7340,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z307 7),Z4022,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u20 Z971 20),(R Z5269 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,(R Z6835 u44 44),Z1925,Z1925⟩,⟨(R u57 Z3020 57),(R Z7595 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R (R Z4362 u27 27) u91 91),Z461,Z461⟩,⟨(R u71 Z1158 71),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6949 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7766 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z629,(R (R Z4736 u27 27) u91 91),Z629,Z629⟩,⟨(R u126 Z1535 126),(R Z5709 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2450 u107 107),Z7105,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z787,Z4977,Z787,Z787⟩,⟨(R Z1787 u36 36),Z6726,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2792 62),(R Z7401 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4087 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z5325 u27 27) u90 90) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1963,Z6866,Z1963,Z1963⟩,⟨Z3107,Z7631,Z3107,Z3107⟩⟩,⟨⟨Z520,Z4418,Z520,Z520⟩,⟨(R u56 Z1191 56),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,⟨Z3380,Z7831,Z3380,Z3380⟩⟩,⟨⟨Z657,(R Z4797 u90 90),Z657,Z657⟩,⟨Z1581,(R Z5788 u106 106),Z1581,Z1581⟩,⟨Z2486,Z7156,Z2486,Z2486⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z806,Z5040,Z806,Z806⟩,⟨(R u100 Z1854 100),Z6757,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2881 56),(R Z7483 u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4255 u27 27) u90 90) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R Z5351 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7714 u44 44),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z576,Z4527,Z576,Z576⟩,⟨(R u57 Z1242 57),(R (R Z5502 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u125 125),(R Z7023 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3439⟩,⟨⟨Z689,Z4833,Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6015 u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2505,Z7204,Z2505,Z2505⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z695,Z4852,Z695,Z695⟩,⟨Z1637,Z6089,Z1637,Z1637⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7224,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨(R u100 Z1859 100),(R Z6769 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2890 56),(R Z7497 u44 44),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4274 u90 90) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1098 u30 30),(R Z5371 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2012 71),Z6895,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3234 u64 64),(R Z7727 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z581,(R (R Z4555 u106 106) u107 107),Z581,Z581⟩,⟨(R (R Z1311 u28 28) u30 30),Z5534,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),(R Z7031 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z722 7),(R Z4927 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R Z6519 u44 44),Z1656,Z1656⟩,⟨Z2648,Z7294,Z2648,Z2648⟩⟩,⟨⟨Z292,(R Z3986 u90 90),Z292,Z292⟩,⟨(R u114 Z897 114),(R (R Z5220 u27 27) u91 91),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1897 u53 53),Z6805,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z7583,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R (R Z5418 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u100 Z2061 100),Z6921,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3291 126),(R Z7751 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z598,Z4643,Z598,Z598⟩,⟨Z1479,(R (R Z5608 u106 106) u107 107),Z1479,Z1479⟩,⟨Z2423,(R Z7078 u44 44),Z2423,Z2423⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z770,(R (R (R Z4956 u27 27) u91 91) u106 106),Z770,Z770⟩,⟨Z1730,(R Z6695 u44 44),Z1730,Z1730⟩,⟨(R u114 (R u100 Z2695 100) 114),(R Z7357 u28 28),(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨(R u7 Z317 7),Z4055,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z980 20),(R Z5284 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1937,(R Z6841 u28 28),Z1937,Z1937⟩,⟨(R u121 Z3045 121),Z7613,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z488 u106 106),Z4371,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u71 Z1169 71),(R (R Z5442 u27 27) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),Z6968,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3341,Z7781,Z3341,Z3341⟩⟩,⟨⟨Z638,Z4750,Z638,Z638⟩,⟨(R Z1547 u90 90),(R Z5724 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2463,(R Z7124 u44 44),Z2463,Z2463⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z795,Z4989,Z795,Z795⟩,⟨(R u100 Z1794 100),Z6735,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u56 Z2834 56),Z7420,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z334,(R Z4191 u90 90),Z334,Z334⟩,⟨Z1054,(R Z5332 u90 90),Z1054,Z1054⟩,⟨(R Z1974 u118 118),(R Z6878 u44 44),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3120 u122 122),(R Z7650 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4434 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2320 u46 46),(R Z6996 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,(R Z7849 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4803 u27 27) u91 91) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,(R Z5800 u107 107),Z1594,Z1594⟩,⟨Z2491,(R Z7168 u44 44),Z2491,Z2491⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z701,(R Z4867 u106 106),Z701,Z701⟩,⟨Z1641,(R Z6155 u44 44),Z1641,Z1641⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7246,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R u1 Z827 1),(R Z5200 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1863 100),(R Z6783 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7520,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4286 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R (R Z5377 u90 90) u106 106),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6899,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3245,(R Z7733 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z585,(R Z4583 u106 106),Z585,Z585⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5543 u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2396 u106 106),Z7042,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z736 71),(R (R (R Z4937 u27 27) u90 90) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z6549 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z7315,Z2658,Z2658⟩⟩,⟨⟨Z296,Z3999,Z296,Z296⟩,⟨(R u20 Z924 20),(R Z5237 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u117 Z1903 117),Z6813,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R (R Z4338 u27 27) u91 91),Z440,Z440⟩,⟨(R u7 Z1139 7),(R (R Z5423 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2074 100),Z6927,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3303 126),(R (R Z7759 u28 28) u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,Z4665,Z618,Z618⟩,⟨Z1490,(R Z5618 u107 107),Z1490,Z1490⟩,⟨Z2431,Z7084,Z2431,Z2431⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z777,(R (R Z4961 u27 27) u91 91),Z777,Z777⟩,⟨(R u114 (R u100 Z1741 100) 114),Z6716,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7368,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4062 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z989 20),(R (R (R Z5314 u27 27) u90 90) u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1950 u46 46),(R Z6845 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3071,(R Z7619 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4382 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u71 Z1175 71),(R (R Z5457 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z6975,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3355,Z7794,Z3355,Z3355⟩⟩,⟨⟨Z647,(R Z4774 u106 106),Z647,Z647⟩,⟨Z1557,Z5736,Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7131 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3594⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z799,(R Z5016 u106 106),Z799,Z799⟩,⟨(R u100 Z1847 100),(R Z6744 u44 44),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u117 Z2864 117),(R Z7448 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4211,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1064 117),(R Z5341 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),Z6883,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨(R Z1229 u84 84),(R (R Z5483 u27 27) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2326,Z7002,Z2326,Z2326⟩,Z3422⟩,⟨⟨Z681,(R (R Z4808 u27 27) u91 91),Z681,Z681⟩,⟨(R Z1602 u91 91),Z5821,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2498,(R Z7178 u28 28),Z2498,Z2498⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,Z4878,Z705,Z705⟩,⟨Z1646,Z6329,Z1646,Z1646⟩,⟨Z2623,(R Z7254 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨(R u65 Z845 65),(R (R Z5208 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1867 100),Z6791,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2933 57),(R (R Z7527 u28 28) u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4311 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1113,(R (R Z5385 u90 90) u107 107),Z1113,Z1113⟩,⟨Z2030,Z6906,Z2030,Z2030⟩,⟨Z3255,(R Z7738 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z589,(R Z4590 u107 107),Z589,Z589⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5557 u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2404,Z7057,Z2404,Z2404⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R (R Z4943 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z6593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u113 113),Z7334,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4011 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5258 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),Z6818,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z456,(R (R Z4350 u27 27) u91 91),Z456,Z456⟩,⟨(R u7 Z1146 7),(R (R Z5430 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6931,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R (R Z7763 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨Z625,Z4730,Z625,Z625⟩,⟨(R Z1498 u125 125),Z5633,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2443,(R Z7097 u28 28),Z2443,Z2443⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z782,(R Z4969 u106 106),Z782,Z782⟩,⟨(R u114 Z1757 114),Z6720,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7393 u44 44),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4082 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5319 u27 27) u90 90) u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1955,Z6858,Z1955,Z1955⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7627 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4389,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1184,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1184,Z1184⟩,⟨Z2287,(R Z6982 u28 28),Z2287,Z2287⟩,⟨Z3375,(R Z7827 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z652,(R (R (R Z4784 u27 27) u90 90) u91 91),Z652,Z652⟩,⟨(R Z1574 u27 27),(R (R Z5760 u106 106) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2482,(R Z7135 u28 28),Z2482,Z2482⟩,Z3609⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3864,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z803,Z5029,Z803,Z803⟩,⟨(R u100 Z1851 100),Z6751,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2869,(R Z7470 u44 44),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),Z4247,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R Z5345 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),(R Z7696 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z573,(R Z4515 u106 106),Z573,Z573⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5492 u27 27) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2336,Z7016,Z2336,Z2336⟩,Z3428⟩,⟨⟨Z685,Z4821,Z685,Z685⟩,⟨Z1606,Z5846,Z1606,Z1606⟩,⟨Z2502,Z7199,Z2502,Z2502⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R Z4921 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z6409 u28 28),Z1652,Z1652⟩,⟨Z2644,Z7275,Z2644,Z2644⟩⟩,⟨⟨Z288,Z3967,Z288,Z288⟩,⟨(R u20 Z866 20),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1871,(R Z6796 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7566,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4319 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1125 u118 118),(R Z5395 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2050 56),Z6914,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3259 u125 125),(R (R Z7744 u28 28) u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z593,(R Z4618 u107 107),Z593,Z593⟩,⟨(R Z1470 u30 30),Z5586,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,Z7069,Z2408,Z2408⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),(R Z4951 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7343 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4030,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z973 20),(R Z5272 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1928,Z6836,Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R Z7596 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,(R (R Z4363 u27 27) u91 91),Z462,Z462⟩,⟨(R u71 Z1161 71),(R (R Z5435 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6960,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7767 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z631,Z4737,Z631,Z631⟩,⟨(R u126 Z1536 126),(R Z5715 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2451,Z7107,Z2451,Z2451⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z788,Z4978,Z788,Z788⟩,⟨(R Z1788 u36 36),Z6729,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2825,Z7412,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1047 u53 53),(R (R (R Z5326 u27 27) u90 90) u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1965,Z6867,Z1965,Z1965⟩,⟨Z3115,(R Z7633 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z540 u91 91),Z4419,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u20 Z1193 20),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2310,(R Z6992 u28 28),Z2310,Z2310⟩,⟨Z3382,(R Z7838 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z4798 u90 90),Z663,Z663⟩,⟨Z1582,(R Z5789 u107 107),Z1582,Z1582⟩,⟨Z2487,Z7158,Z2487,Z2487⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z807,Z5049,Z807,Z807⟩,⟨(R u100 Z1855 100),(R Z6760 u44 44),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2882 56),(R Z7484 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4258 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1089,(R (R Z5363 u90 90) u106 106),Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,Z7716,Z3211,Z3211⟩⟩,⟨⟨Z577,Z4546,Z577,Z577⟩,⟨(R u121 Z1279 121),(R (R Z5508 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u125 125),Z7024,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3441⟩,⟨⟨Z690,Z4836,Z690,Z690⟩,⟨(R (R Z1630 u30 30) u64 64),Z6017,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2506,(R Z7205 u28 28),Z2506,Z2506⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36093 ok36093)
