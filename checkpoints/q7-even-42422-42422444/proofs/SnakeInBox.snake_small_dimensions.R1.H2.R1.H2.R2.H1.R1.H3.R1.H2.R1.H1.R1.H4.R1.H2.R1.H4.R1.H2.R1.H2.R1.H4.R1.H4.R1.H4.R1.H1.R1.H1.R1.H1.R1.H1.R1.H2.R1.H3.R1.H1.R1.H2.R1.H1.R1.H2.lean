import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21369 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116998271173656604) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 136354744451162) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027697860) (lf 6051207673089068548108) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3440955)) (node (node (lf 1155085) (lf 125355869323308) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 138001058529300) (lf 11879702695) (lf 11879702695)) (node (lf 12765696388745191309338) (lf 6493992586751244533782) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9328558104)) (node (node (lf 14161191059) (lf 8265060179407863906358) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 1130511270018580522) (lf 12684992669) (lf 12684992669)) (node (lf 8523735087) (lf 8781442902787499622436) (lf 8523735087) (lf 8523735087)) (lf 15301959738)) (node (node (lf 846764701413228692) (lf 126459139588160) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369576645) (lf 5682272789415183171592) (lf 15369576645) (lf 15369576645)) (lf 2105581) (lf 13422198808))) (node (node (node (lf 1335435) (lf 1117015863359963164) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 16644866154) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 7305658327697637818380) (lf 16040714443) (lf 16040714443)) (lf 3260743)) (node (node (lf 7527046280383705464964) (lf 125357210992692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 1130522263792844822) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12986944727638820388896) (lf 114359276273686) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 85771235573788)) (node (node (lf 819742003734659206) (lf 100064014712886) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550638) (lf 138001998348358) (lf 105565935550638) (lf 105565935550638)) (node (lf 958563) (lf 111061815083046) (lf 958563) (lf 958563)) (lf 123158725189728)) (node (node (lf 855771900802187414) (lf 13422641238) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1035941177349128326) (lf 6493974564656153624584) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3293443) (lf 15302459416))) (node (node (node (lf 11074117765) (lf 1116992774689177644) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1130496974085505032) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7010438369321756573716) (lf 1728595) (lf 1728595)) (lf 3408225)) (node (node (lf 1433759) (lf 136354072313908) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 1130493677161185312) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 129757741859012) (lf 8781505947684724785178) (lf 129757741859012) (lf 129757741859012)) (lf 136350985707564)) (node (node (lf 1269787) (lf 7114244154) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 13288513606) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859795) (lf 130853695766576) (lf 1859795) (lf 1859795)) (lf 126458468032602)) (node (node (lf 864779649745649808) (lf 13422805098) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 50033081294923) (lf 7674593206973476683784) (lf 50033081294923) (lf 50033081294923)) (lf 3326223) (lf 136354072313880))) (node (node (node (lf 9739988966106397196292) (lf 125357748748332) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 1130500272888872972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14094467220) (lf 6272640663966070390804) (lf 14094467220) (lf 14094467220)) (lf 3375485)) (node (node (lf 11879456909) (lf 1008906378532044854) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1130507971080994852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61030076604459) (lf 6494001601647080685604) (lf 61030076604459) (lf 61030076604459)) (lf 109963377696822)) (node (node (lf 1286173) (lf 109964048384064) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 5903588682303826657288) (lf 15235326147) (lf 15235326147)) (lf 140754200477880) (lf 9060728938)) (node (node (lf 15235080355) (lf 125358956036182) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 12349145096) (lf 981897982089117834) (lf 981897982089117834)) (lf 3195179) (lf 1116987276057215004)))) (node (node (node (node (lf 548899) (lf 136352864895004) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 126458467958874) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027648652) (lf 82472767504396) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3277119)) (node (node (lf 81000833945388945089052676) (lf 136350985601068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 16845537300) (lf 12819226795) (lf 12819226795)) (node (lf 1126020317460381850) (lf 828753600967917590) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 105562444922904)) (node (node (lf 12013756563) (lf 100062672371766) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244527) (lf 16845717546) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040902830) (lf 114360215797796) (lf 16040902830) (lf 16040902830)) (lf 9060565050)) (node (node (lf 1302559) (lf 136354878455872) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 6493929528659879837704) (lf 125907840311429) (lf 125907840311429)) (lf 69826975227967) (lf 109963377033240))) (node (node (node (lf 1597603) (lf 136349911695388) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 16644882558) (lf 58827831861283) (lf 58827831861283)) (node (lf 6510223437) (lf 7969759128750899150860) (lf 6510223437) (lf 6510223437)) (lf 3457357)) (node (node (lf 81605370723245044590002182) (lf 123158724870196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995960976) (lf 1130493676758532122) (lf 105564995960976) (lf 105564995960976)) (node (lf 140752589619408) (lf 6125039693076896153626) (lf 140752589619408) (lf 140752589619408)) (lf 981870490002604060)) (node (node (lf 819742003734659206) (lf 105560230330426) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1130511271360757822) (lf 1581121) (lf 1581121)) (node (lf 974899) (lf 828759099868315690) (lf 974899) (lf 974899)) (lf 16644636811)) (node (node (lf 53328528777241) (lf 136354073215066) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614601) (lf 6125057697579801018376) (lf 114912455614601) (lf 114912455614601)) (lf 3383707) (lf 13422805016))) (node (node (node (lf 13221798021) (lf 125355868766252) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 1130512367248523272) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1794259) (lf 6125012668180596998164) (lf 1794259) (lf 1794259)) (lf 3457387)) (node (node (lf 1187857) (lf 15301689396) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 138001058627616) (lf 34638307581975) (lf 34638307581975)) (node (lf 129757741613220) (lf 6493992592248802672672) (lf 129757741613220) (lf 129757741613220)) (lf 105562444922932)) (node (node (lf 50031738724379) (lf 119853881704506) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 13556949066) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 958517) (lf 13960151120) (lf 958517) (lf 958517)) (lf 119856096591962)) (node (node (lf 1008911880453062800) (lf 8265123241897275113548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979607107) (lf 6494019600652427411464) (lf 58829979607107) (lf 58829979607107)) (lf 3408153) (lf 15436906520))) (node (node (node (lf 109960357789828) (lf 109962706534444) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 1130514566540247052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104419007622332438) (lf 6494019607249497178132) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473789)) (node (node (lf 14026940553) (lf 900825490804703286) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 1130534359360454692) (lf 136902151184567) (lf 136902151184567)) (node (lf 893035) (lf 7674593222366639472676) (lf 893035) (lf 893035)) (lf 981884783653765174)) (node (node (lf 18143888187405) (lf 109964048547904) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 7010393326728413020168) (lf 14161633475) (lf 14161633475)) (lf 2056315) (lf 16644137086)) (node (node (lf 1351717) (lf 15436906582) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 104462731952136) (lf 42336231399437) (lf 42336231399437)) (lf 3457325) (lf 125354794975260)))) (node (node (node (node (lf 1204357) (lf 918820093004709916) (lf 1204357) (lf 1204357)) (node (lf 319525) (lf 126459139850336) (lf 319525) (lf 319525)) (node (lf 7449747535) (lf 6051252709085342334988) (lf 7449747535) (lf 7449747535)) (lf 3408193)) (node (node (lf 112710479126669) (lf 100062672109620) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 1130493676490096662) (lf 16040583343) (lf 16040583343)) (node (lf 6510321741) (lf 7969786155846221561878) (lf 6510321741) (lf 6510321741)) (lf 15301926936)) (node (node (lf 10537312403) (lf 1117012566569861174) (lf 10537312403) (lf 10537312403)) (node (lf 34638576148527) (lf 1130512369932877872) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449976913) (lf 7305703377987562766374) (lf 7449976913) (lf 7449976913)) (lf 109964048785472)) (node (node (lf 4228112411) (lf 981896882375311436) (lf 4228112411) (lf 4228112411)) (node (lf 1468216364241534982) (lf 82472499068936) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 14093884496544902529086) (lf 119852807700504))) (node (node (node (lf 2483101701) (lf 94561892728876) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 138001460928574) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556937) (lf 114358605185036) (lf 123709085556937) (lf 123709085556937)) (lf 3359067)) (node (node (lf 1433745) (lf 16644636724) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 138001058578458) (lf 3959857203) (lf 3959857203)) (node (lf 1153045214162190496) (lf 6272640667264605274138) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 819749699509993516)) (node (node (lf 18143619768329) (lf 123158724870202) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 12751642686) (lf 175926222913568) (lf 175926222913568)) (node (lf 111830139851395718072385586) (lf 7674638261661448142890) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119856096297046)) (node (node (lf 87045020344130017658339344) (lf 123158724952160) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119310502109321) (lf 7305649318299359805448) (lf 119310502109321) (lf 119310502109321)) (lf 3195149) (lf 136353132675096))) (node (node (node (lf 319495) (lf 864785692227010604) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9127763976) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 828750302298767380) (lf 14698569875) (lf 14698569875)) (lf 3408241)) (node (node (lf 2214731785) (lf 16644882484) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 1130517866417356832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108016365720846534) (lf 91270202834976) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 119856096297012)) (node (node (lf 85232590957989897410068490) (lf 136354475016250) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602263833815416992) (lf 16846028880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7986667575) (lf 118760007204926) (lf 7986667575) (lf 7986667575)) (lf 136354475368544)) (node (node (lf 3422904355) (lf 1117015866581188684) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 828759097586614280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3440925) (lf 16644882456))) (node (node (node (lf 106507) (lf 136350985273388) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1130534357749841932) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 6125012669280108625942) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 1204243) (lf 918844287360794678) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 1130507971215212582) (lf 16644571321) (lf 16644571321)) (node (lf 892973) (lf 7453250307880231714852) (lf 892973) (lf 892973)) (lf 100064887128118)) (node (node (lf 88521223397517) (lf 125357211172928) (lf 88521223397517) (lf 88521223397517)) (node (lf 1459208065340948484) (lf 5903624711100845686792) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1007675) (lf 136349911056408)) (node (node (lf 94569074278532) (lf 16643866710) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114897932) (lf 114358336749576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3424565) (lf 819740901202378780)))) (node (node (node (node (lf 1204359) (lf 8265123215508996046876) (lf 1204359) (lf 1204359)) (node (lf 3288637449) (lf 136354475098208) (lf 3288637449) (lf 3288637449)) (node (lf 14027448523) (lf 6493992581253686394892) (lf 14027448523) (lf 14027448523)) (lf 3547567)) (node (node (lf 112711552835717) (lf 15301296180) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1130507970141470742) (lf 4362477613) (lf 4362477613)) (node (lf 53332287299617) (lf 7969849206241004863510) (lf 53332287299617) (lf 53332287299617)) (lf 9329164312)) (node (node (lf 17044108140563) (lf 126459139506230) (lf 17044108140563) (lf 17044108140563)) (node (lf 96114251527134608856825886) (lf 16845766704) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 892977) (lf 909828290939273254) (lf 892977) (lf 892977)) (lf 126456723234880)) (node (node (lf 12819112095) (lf 112163608674380) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 7305604282303086018568) (lf 927851487757353094) (lf 927851487757353094)) (lf 141303889002688) (lf 109964048203800))) (node (node (node (lf 10000343173) (lf 94566456131628) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1130485978969063432) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 6124994653782087483412) (lf 941365585509941392) (lf 941365585509941392)) (lf 3490139)) (node (node (lf 1695883) (lf 119852807929908) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 1130517866014703642) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 91269800181786) (lf 15504007363) (lf 15504007363)) (lf 981879286095626284)) (node (node (lf 48930482233365) (lf 13422805050) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691323553) (lf 1130512371275055172) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023603) (lf 882806693846089776) (lf 2023603) (lf 2023603)) (lf 16644104278)) (node (node (lf 106113677893777) (lf 15302459518) (lf 106113677893777) (lf 106113677893777)) (node (lf 972888033719779464) (lf 8781388844198808289288) (lf 972888033719779464) (lf 972888033719779464)) (lf 3211535) (lf 1008926169741606936))) (node (node (node (lf 1368199) (lf 918844286689706028) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1130488178260787212) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564237461) (lf 6125057704176870785044) (lf 14564237461) (lf 14564237461)) (lf 3252619)) (node (node (lf 5436088337) (lf 109963377066038) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 1130534359092019232) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108016365720617126) (lf 104464342564896) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9329000500)) (node (node (lf 711654513434574986) (lf 16643866682) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644359235) (lf 16846274670) (lf 6644359235) (lf 6644359235)) (lf 136356019617974) (lf 16644882567)) (node (node (lf 12013838499) (lf 136354878554188) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 7969786148149640167432) (lf 120410416439491) (lf 120410416439491)) (lf 3244321) (lf 16644030488))) (node (node (node (lf 1155211) (lf 1117015864433705004) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1130493676355878932) (lf 4228243495) (lf 4228243495)) (node (lf 51133398212635) (lf 7969714098252183502870) (lf 51133398212635) (lf 51133398212635)) (lf 3506559)) (node (node (lf 82814444134824463330082835) (lf 126457260458038) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11585104751532957909018) (lf 1130534359494672422) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906480301) (lf 7305703376888051138596) (lf 15906480301) (lf 15906480301)) (lf 112159514787898)) (node (node (lf 88521223348365) (lf 1117012567240949824) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 828743704423596040) (lf 125907840311491) (lf 125907840311491)) (lf 1711434936395595868) (lf 981879282806915096)) (node (node (lf 1026915284114751620) (lf 1008926170412744794) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 6051198665889813790732) (lf 130306155323589) (lf 130306155323589)) (lf 3359031) (lf 85769020981276))))) (node (node (node (node (node (lf 548869) (lf 864776898818342940) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 125358956331098) (lf 127005875364007) (lf 127005875364007)) (node (lf 936861435992506508) (lf 6124994649384040972300) (lf 936861435992506508) (lf 936861435992506508)) (lf 3473723)) (node (node (lf 42333143932933) (lf 136354878292012) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819243183) (lf 1130507970007253012) (lf 12819243183) (lf 12819243183)) (node (lf 137453652033738) (lf 7969732112650693017622) (lf 137453652033738) (lf 137453652033738)) (lf 100064618266648)) (node (node (lf 10403111059) (lf 1026932877440942134) (lf 10403111059) (lf 10403111059)) (node (lf 105565801250972) (lf 1130512369530224682) (lf 105565801250972) (lf 105565801250972)) (node (lf 69826438324303) (lf 12349374500) (lf 69826438324303) (lf 69826438324303)) (lf 15436144698)) (node (node (lf 846764701413228684) (lf 125357211336768) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495621) (lf 5903633718300100444168) (lf 13490495621) (lf 13490495621)) (lf 2105533) (lf 15301247000))) (node (node (node (lf 1597579) (lf 136354743943196) (lf 1597579) (lf 1597579)) (node (lf 58826892337187) (lf 15301853290) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 7453232280287582666764) (lf 16040714439) (lf 16040714439)) (lf 3342663)) (node (node (lf 7527046286980976582794) (lf 136352327270452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 16845553686) (lf 105564995961004) (lf 105564995961004)) (node (lf 141302345441489) (lf 118757322850326) (lf 141302345441489) (lf 141302345441489)) (lf 864776899690758172)) (node (node (lf 86871553228934) (lf 136351656689718) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565935550622) (lf 138002266783818) (lf 105565935550622) (lf 105565935550622)) (node (lf 958515) (lf 114360350015526) (lf 958515) (lf 958515)) (lf 15302459527)) (node (node (lf 1318945) (lf 16644636758) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 828750301493461000) (lf 114912455614661) (lf 114912455614661)) (lf 3350935) (lf 15436677144))) (node (node (node (lf 13221601413) (lf 864785690750566444) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 1130500272620437512) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 7969669061156398088212) (lf 6107619411) (lf 6107619411)) (lf 3490145)) (node (node (lf 1695903) (lf 125359358738484) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 1130494776672829472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 129757741858980) (lf 108861986488346) (lf 129757741858980) (lf 129757741858980)) (lf 94567329153068)) (node (node (lf 32437673631771) (lf 16643702842) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695665) (lf 16845946950) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859763) (lf 12752191550) (lf 1859763) (lf 1859763)) (lf 119856096428122)) (node (node (lf 1008894837821505680) (lf 16644636798) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 50032947060803) (lf 7969741112153366380552) (lf 50032947060803) (lf 50032947060803)) (lf 3424531) (lf 125359358738456))) (node (node (node (lf 79174032212100) (lf 126457260376108) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486564) (lf 138001058463756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14497120404) (lf 6494001592850987663380) (lf 14497120404) (lf 14497120404)) (lf 3391869)) (node (node (lf 14026940557) (lf 125356539854902) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 1130512369127571492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 109412288176133265261609034) (lf 828753601907441700) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 109963377729590)) (node (node (lf 18143888236565) (lf 1008916280579457088) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 6051162634893771505672) (lf 13624729795) (lf 13624729795)) (lf 1153058410315055288) (lf 8456585227)) (node (node (lf 12013887651) (lf 136354072313942) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 7305766411889671651336) (lf 1679437) (lf 1679437)) (lf 3309867) (lf 819740897712701468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043699236229295472668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 136354072445018) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 5903651734897633214476) (lf 1695823) (lf 1695823)) (lf 3309887)) (node (node (lf 81000834017446539126980612) (lf 109963377033268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1130534358286712852) (lf 16040452267) (lf 16040452267)) (node (lf 6510321755) (lf 91269531746326) (lf 6510321755) (lf 6510321755)) (lf 13422878744)) (node (node (lf 7748434236364146507923) (lf 136351656362038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 1130534359763107882) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407076245678) (lf 118758262374436) (lf 131407076245678) (lf 131407076245678)) (lf 9329000506)) (node (node (lf 2214846491) (lf 136352327614528) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 828744803935240200) (lf 15369543813) (lf 15369543813)) (lf 1720444884832141422) (lf 981884780365135896))) (node (node (node (lf 7158066364012550996100) (lf 85770363551772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 16644030570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 828759097855049740) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3490125)) (node (node (lf 1187979) (lf 15302459444) (lf 1187979) (lf 1187979)) (node (lf 105564995944592) (lf 1130494776270176282) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709555343520) (lf 6493974574551758274586) (lf 123709555343520) (lf 123709555343520)) (lf 125354795687964)) (node (node (lf 18143619768341) (lf 136352327270458) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1130512370872401982) (lf 35738356162593) (lf 35738356162593)) (node (lf 811091) (lf 7010555475006696325162) (lf 811091) (lf 811091)) (lf 981896878281670732)) (node (node (lf 53328528777233) (lf 119860190232666) (lf 53328528777233) (lf 53328528777233)) (node (lf 119310502125705) (lf 6272631650169745866760) (lf 119310502125705) (lf 119310502125705)) (lf 3178761) (lf 981896874993221656))) (node (node (node (lf 7231862348606289805445) (lf 94565114003500) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532857727317475340) (lf 1130514566271811592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728707) (lf 6051252713483388846100) (lf 1728707) (lf 1728707)) (lf 3539307)) (node (node (lf 1140957193) (lf 16644866100) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 1130507970812559392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407143526599) (lf 7969732118148251156512) (lf 131407143526599) (lf 131407143526599)) (lf 13422911540)) (node (node (lf 85231410240267290920763402) (lf 136354072313914) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545760) (lf 16845979722) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023543) (lf 15973417070) (lf 2023543) (lf 2023543)) (lf 126458870685792)) (node (node (lf 1335331) (lf 1026940575498846284) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 7010528434717234380808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195163) (lf 15301689368))) (node (node (node (lf 109960827576454) (lf 1026932876769853484) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488437388) (lf 1130517865075179532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 972878684514615316) (lf 1777753) (lf 1777753)) (lf 3506557)) (node (node (lf 11879587985) (lf 8043645207327418089526) (lf 11879587985) (lf 11879587985)) (node (lf 12886417590) (lf 1130496976098770982) (lf 12886417590) (lf 12886417590)) (node (lf 7315742797) (lf 7969741127546529169444) (lf 7315742797) (lf 7315742797)) (lf 1008906381418037302)) (node (node (lf 10478164982626875818004) (lf 136352865189952) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 7969624018563054534664) (lf 15235375299) (lf 15235375299)) (lf 1040507) (lf 819740897712504856)) (node (node (lf 3557138469) (lf 16644866134) (lf 3557138469) (lf 3557138469)) (node (lf 51132458639373) (lf 8781505937789120135176) (lf 51132458639373) (lf 51132458639373)) (lf 3522861) (lf 136349911253020)))) (node (node (node (node (lf 1335429) (lf 1117004868243521564) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 136354744500320) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 6125039685380314759180) (lf 5302214727) (lf 5302214727)) (lf 3440961)) (node (node (lf 112711552868493) (lf 136351656099892) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1130496975025029142) (lf 1450033) (lf 1450033)) (node (lf 6510321693) (lf 96767089967126) (lf 6510321693) (lf 6510321693)) (lf 15436144664)) (node (node (lf 10537312389) (lf 981884782781349942) (lf 10537312389) (lf 10537312389)) (node (lf 69823216705591) (lf 1130514568956166192) (lf 69823216705591) (lf 69823216705591)) (node (lf 909393) (lf 7969786164642314584102) (lf 909393) (lf 909393)) (lf 109964048818240)) (node (node (lf 4228112407) (lf 1008918480139583564) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 5903651732698609958920) (lf 127007083520195) (lf 127007083520195)) (lf 17249018081) (lf 15301296152))) (node (node (node (lf 4630585349) (lf 109962705928236) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742090) (lf 2056309) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724066449) (lf 5682272796012252938260) (lf 114912724066449) (lf 114912724066449)) (lf 3391835)) (node (node (lf 1695889) (lf 13422805044) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1130507970409906202) (lf 3959873587) (lf 3959873587)) (node (lf 15504023779) (lf 828753601236353050) (lf 15504023779) (lf 15504023779)) (lf 94561892663303)) (node (node (lf 48930482233367) (lf 15302459450) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 16845881406) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056439) (lf 7969786166841337839658) (lf 2056439) (lf 2056439)) (lf 123154631229526)) (node (node (lf 106113677910173) (lf 136354475868256) (lf 106113677910173) (lf 106113677910173)) (node (lf 119311039013001) (lf 7674584199774221926408) (lf 119311039013001) (lf 119311039013001)) (lf 3244301) (lf 119852807929880))) (node (node (node (lf 581639) (lf 1026926279699988524) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 16845438984) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564352197) (lf 7010483405318030360596) (lf 14564352197) (lf 14564352197)) (lf 3457393)) (node (node (lf 3288473609) (lf 16643866676) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1130522264463933472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108016365720846502) (lf 96767761055776) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 123154631229492)) (node (node (lf 87421711769747) (lf 16644866106) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 1130534362313244752) (lf 1597507) (lf 1597507)) (node (lf 16712130791) (lf 114362497499206) (lf 16712130791) (lf 16712130791)) (lf 15301959786)) (node (node (lf 6644129827) (lf 126459139686476) (lf 6644129827) (lf 6644129827)) (node (lf 113813212455107) (lf 7010555456314998652936) (lf 113813212455107) (lf 113813212455107)) (lf 3490077) (lf 15436070936))) (node (node (node (lf 221195) (lf 1026940573351362604) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1130485979774369812) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 6051252714582900473878) (lf 16711885001) (lf 16711885001)) (lf 3408255)) (node (node (lf 1543675923) (lf 109963377295414) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 1130512369261789222) (lf 34638576115739) (lf 34638576115739)) (node (lf 7315497005) (lf 7969759141945038684196) (lf 7315497005) (lf 7315497005)) (lf 136351656763446)) (node (node (lf 103914654638235) (lf 136352327450688) (lf 103914654638235) (lf 103914654638235)) (node (lf 112713432342723) (lf 6051198663690790535176) (lf 112713432342723) (lf 112713432342723)) (lf 2056411) (lf 85770362912792)) (node (node (lf 125355869642914) (lf 8456585302) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082885) (lf 118756383326216) (lf 114912724082885) (lf 114912724082885)) (lf 3473717) (lf 864776894657544220)))) (node (node (node (node (lf 1335431) (lf 1117012564825030684) (lf 1335431) (lf 1335431)) (node (lf 401445) (lf 136354475262048) (lf 401445) (lf 401445)) (node (lf 14027448519) (lf 7969732107153134878732) (lf 14027448519) (lf 14027448519)) (lf 3342661)) (node (node (lf 112711552966797) (lf 7114014772) (lf 112711552966797) (lf 112711552966797)) (node (lf 532529) (lf 1130512368188047382) (lf 532529) (lf 532529)) (node (lf 1585320401323098192) (lf 104463671476246) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 85771235524636)) (node (node (lf 47832447000599) (lf 125356540248118) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 1071953476190060592) (lf 106115691372719) (lf 106115691372719)) (node (lf 663601) (lf 12349390886) (lf 663601) (lf 663601)) (lf 136352327852096)) (node (node (lf 10671579287) (lf 136353133690956) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 84671522357256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3195139) (lf 125357210992664))) (node (node (node (lf 11074084997) (lf 900819992575393836) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1130488177992351752) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 6272568606372032331796) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3539291)) (node (node (lf 1302663) (lf 15301525556) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 10335723546) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 828755800259641370) (lf 15504007331) (lf 15504007331)) (lf 1008900883859898412)) (node (node (lf 48929945329673) (lf 125358016397370) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557171377) (lf 1130534361507938372) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056419) (lf 12349472816) (lf 2056419) (lf 2056419)) (lf 16644137046)) (node (node (lf 123705863938193) (lf 15436677226) (lf 123705863938193) (lf 123705863938193)) (node (lf 972891882211819656) (lf 6494001586253917896712) (lf 972891882211819656) (lf 972891882211819656)) (lf 3244303) (lf 125358956036120))) (node (node (node (lf 1630343) (lf 109962706206764) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1130491476795719692) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497235140) (lf 6272631656766815633428) (lf 14497235140) (lf 14497235140)) (lf 3449251)) (node (node (lf 5436219409) (lf 918834384642457654) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1130496975964553252) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076870067985174806694) (lf 108862389141536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16644104244)) (node (node (lf 981871590655615114) (lf 8456585274) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13356277955) (lf 5460866824533992112136) (lf 13356277955) (lf 13356277955)) (lf 136905775325369) (lf 16644882571)) (node (node (lf 15235063971) (lf 136353132920908) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 96766150443016) (lf 927853687049044106) (lf 927853687049044106)) (lf 3277089) (lf 900814493943431196))) (node (node (node (lf 1269899) (lf 1008900882987483180) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1130494775867523092) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 87970996813846) (lf 50033349713947) (lf 50033349713947)) (lf 3539327)) (node (node (lf 10134659219) (lf 109963377459254) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1130500274902138922) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1957999) (lf 7453277329477995986980) (lf 1957999) (lf 1957999)) (lf 9328836666)) (node (node (lf 103914654638229) (lf 981890280339488832) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543875) (lf 7010429355525432049672) (lf 15369543875) (lf 15369543875)) (lf 2105595) (lf 125355868651544)) (node (node (lf 125355869642884) (lf 1117015867520712794) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724033677) (lf 6124985642184786214924) (lf 114912724033677) (lf 114912724033677)) (lf 3424567) (lf 8043645193033766928412))))) (node (node (node (node (node (lf 286739) (lf 125357748617244) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 126458467795034) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062963875027697804) (lf 6272568601973985820684) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3522875)) (node (node (lf 42334217805837) (lf 136350985437228) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 1130512368053829652) (lf 16040468655) (lf 16040468655)) (node (lf 137453652033690) (lf 90170020102166) (lf 137453652033690) (lf 137453652033690)) (lf 100064886702104)) (node (node (lf 12013723795) (lf 918834386655871030) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1130514568553513002) (lf 1564735) (lf 1564735)) (node (lf 13503584176538449985582) (lf 104464611000356) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 15436177466)) (node (node (lf 846763051944411276) (lf 136354744238144) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369609413) (lf 6051207670890045292552) (lf 15369609413) (lf 15369609413)) (lf 1941693) (lf 7113965592))) (node (node (node (lf 1335443) (lf 126454307045404) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 16644866174) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071971074416656582) (lf 91268860657676) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3195211)) (node (node (lf 7527046286980775231620) (lf 112163608428596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 1130534358420930582) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709622460577) (lf 130851950936086) (lf 123709622460577) (lf 123709622460577)) (lf 109961632899100)) (node (node (lf 100065692762246) (lf 109964048203834) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565935485086) (lf 138002669437008) (lf 105565935485086) (lf 105565935485086)) (node (lf 974947) (lf 118758396592166) (lf 974947) (lf 974947)) (lf 15436677255)) (node (node (lf 53328528793629) (lf 13422805078) (lf 53328528793629) (lf 53328528793629)) (node (lf 110514274869385) (lf 7969714090555602108424) (lf 110514274869385) (lf 110514274869385)) (lf 3449251) (lf 13422641176))) (node (node (node (lf 11074183301) (lf 109962705977388) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 138001058430984) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151171) (lf 82473304375316) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 1695919) (lf 136354475016244) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 1130496975696117792) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 125909249589412) (lf 114359544709146) (lf 125909249589412) (lf 125909249589412)) (lf 100064886702132)) (node (node (lf 32437539397651) (lf 125358956036154) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 1130534361642156102) (lf 141300197630113) (lf 141300197630113)) (node (lf 1728691) (lf 1071961177267748926) (lf 1728691) (lf 1728691)) (lf 136354072313863)) (node (node (lf 1008911880453079196) (lf 125358016479308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979623499) (lf 91268592222216) (lf 58829979623499) (lf 58829979623499)) (lf 3227927) (lf 126458870366232))) (node (node (node (lf 900799099506311300) (lf 109962706370604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 1130507969470382092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587207) (lf 7305658332095684329492) (lf 48934106587207) (lf 48934106587207)) (lf 3416479)) (node (node (lf 10805715081) (lf 100062672142390) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1130514568150859812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 109412288176133265261609002) (lf 7305658340891777351716) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 100064886964278)) (node (node (lf 18143888236557) (lf 125357748912192) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 6272523563778688778248) (lf 14161600707) (lf 14161600707)) (lf 136905708208312) (lf 9329164394)) (node (node (lf 15235113123) (lf 125359358738518) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 7453340364479616499720) (lf 44535388921925) (lf 44535388921925)) (lf 3391789) (lf 109961632186396)))) (node (node (node (node (lf 1106053) (lf 8265060165114212745244) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 119855224012890) (lf 3288653861) (lf 3288653861)) (node (lf 5436465227) (lf 6051225687487578062860) (lf 5436465227) (lf 5436465227)) (lf 3350935)) (node (node (lf 81000834017453136398098442) (lf 1008906378532012084) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 1130488178931875862) (lf 12819226791) (lf 12819226791)) (node (lf 6241869901) (lf 6494019608349008805910) (lf 6241869901) (lf 6241869901)) (lf 13422911512)) (node (node (lf 1220629) (lf 8265123229802647207990) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 138001058758704) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040706222) (lf 828755801064947750) (lf 16040706222) (lf 16040706222)) (lf 16644104250)) (node (node (lf 2214846487) (lf 105561572851776) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 7010438362724686807048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14093884496544902529086) (lf 100062672109592))) (node (node (node (lf 872488965) (lf 136349911859228) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 137998105485324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858317001) (lf 7969786150348663422988) (lf 114912858317001) (lf 114912858317001)) (lf 3178833)) (node (node (lf 1187975) (lf 15436677172) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1130496975293464602) (lf 1466419) (lf 1466419)) (node (lf 140752589619360) (lf 6272631660065350516762) (lf 140752589619360) (lf 140752589619360)) (lf 136349911965724)) (node (node (lf 13745439023113) (lf 112163608428602) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 1130514569895690302) (lf 175926223028272) (lf 175926223028272)) (node (lf 811059) (lf 7305703380186586021930) (lf 811059) (lf 811059)) (lf 126457528541260)) (node (node (lf 53330676293661) (lf 125359359590496) (lf 53330676293661) (lf 53330676293661)) (node (lf 119311039013061) (lf 6493992579054663139336) (lf 119311039013061) (lf 119311039013061)) (lf 3227913) (lf 125358016397336))) (node (node (node (lf 73735) (lf 136350985044012) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1130517864806744072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 6125039689778361270292) (lf 1728659) (lf 1728659)) (lf 3211631)) (node (node (lf 2214731789) (lf 15301853236) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 1130512368859136032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135805726941383) (lf 90170691190816) (lf 135805726941383) (lf 135805726941383)) (lf 112159514787892)) (node (node (lf 85232590831888008332066826) (lf 119855223881786) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595480224) (lf 1130534361910591562) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523800663) (lf 108864402407486) (lf 8523800663) (lf 8523800663)) (lf 126458870718560)) (node (node (lf 2885984291) (lf 1117012568046256204) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 7305676339897124077576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3277083) (lf 16644866072))) (node (node (node (lf 109960827576452) (lf 1035940076024594476) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 9396199436) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348761) (lf 7969849205141493235732) (lf 53332287348761) (lf 53332287348761)) (lf 3539325)) (node (node (lf 14027071633) (lf 864791191127326774) (lf 14027071633) (lf 14027071633)) (node (lf 16644513974) (lf 1130500274633703462) (lf 16644513974) (lf 16644513974)) (node (lf 7315742765) (lf 8781397866791225835556) (lf 7315742765) (lf 7315742765)) (lf 126456052146230)) (node (node (lf 10478164980977407000588) (lf 1026932878112030784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8338874188302428700867) (lf 5534689829625983565832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1007723) (lf 85765799510040)) (node (node (lf 125905692565667) (lf 15301853270) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947140) (lf 108860778528776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3375413) (lf 900819991501651996)))) (node (node (node (node (lf 1597573) (lf 981870486714236956) (lf 1597573) (lf 1597573)) (node (lf 401447) (lf 125359358984288) (lf 401447) (lf 401447)) (node (lf 7449731147) (lf 6272613637970259607564) (lf 7449731147) (lf 7449731147)) (lf 3506497)) (node (node (lf 95118293049477) (lf 13422247988) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 1130500273559961622) (lf 4362477613) (lf 4362477613)) (node (lf 6241755165) (lf 972878684648833046) (lf 6241755165) (lf 6241755165)) (lf 16644104216)) (node (node (lf 85771907383428) (lf 1026943872557383734) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705567) (lf 1130517867491098672) (lf 69823216705567) (lf 69823216705567)) (node (lf 909361) (lf 96768163708966) (lf 909361) (lf 909361)) (lf 981890277923356679)) (node (node (lf 10805829787) (lf 125358017413196) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 6125012661583527231496) (lf 127007486189767) (lf 127007486189767)) (lf 17249018049) (lf 7114014744))) (node (node (node (lf 4630618117) (lf 126455380344876) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 1130480481410842632) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085524113) (lf 5903633724897170210836) (lf 123709085524113) (lf 123709085524113)) (lf 3440987)) (node (node (lf 1302667) (lf 125358016397364) (lf 1302667) (lf 1302667)) (node (lf 3959840803) (lf 1130512368456482842) (lf 3959840803) (lf 3959840803)) (node (lf 15369789635) (lf 7305658335394219212826) (lf 15369789635) (lf 15369789635)) (lf 94567328596012)) (node (node (lf 48929945346057) (lf 15436677178) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389089) (lf 1071961172771455038) (lf 106115691389089) (lf 106115691389089)) (node (lf 2023651) (lf 96768432144426) (lf 2023651) (lf 2023651)) (lf 15436144726)) (node (node (lf 123705863954589) (lf 15302459498) (lf 123705863954589) (lf 123705863954589)) (node (lf 7969930299079227113608) (lf 7969732104954111623176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3326221) (lf 15301525528))) (node (node (node (lf 1122439) (lf 1116998272247398444) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 1130534357481406472) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564352149) (lf 7969714097152671875092) (lf 14564352149) (lf 14564352149)) (lf 3482023)) (node (node (lf 5435957257) (lf 8456585268) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 10738376736) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071983720075411622) (lf 972878685319921696) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15301959732)) (node (node (lf 120407194837147) (lf 15435907130) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 16846094424) (lf 4765294659) (lf 4765294659)) (lf 16712130743) (lf 16644866187)) (node (node (lf 11208532131) (lf 136354744336460) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 7305703361494888349704) (lf 120410416455883) (lf 120410416455883)) (lf 3178785) (lf 16643866648))) (node (node (node (lf 352267) (lf 1117012565898772524) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1130488178797658132) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 6493974572352735019030) (lf 136904298930377) (lf 136904298930377)) (lf 3441023)) (node (node (lf 1812127763) (lf 1008916279908368438) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 1130514568285077542) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676941) (lf 828759099465662500) (lf 15906676941) (lf 15906676941)) (lf 136351656796214)) (node (node (lf 86322065875085) (lf 8265123235300205346880) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495683) (lf 6124985639985762959368) (lf 13490495683) (lf 13490495683)) (lf 1007725) (lf 864785690750451736)) (node (node (lf 1026915284114751620) (lf 16644030550) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 130851011411976) (lf 114912724082829) (lf 114912724082829)) (lf 3506485) (lf 109961632235548)))) (node (node (node (node (lf 1597575) (lf 1026943870812553244) (lf 1597575) (lf 1597575)) (node (lf 303113) (lf 16644882660) (lf 303113) (lf 303113)) (node (lf 16040730831) (lf 6272640659568023879692) (lf 16040730831) (lf 16040730831)) (lf 3211591)) (node (node (lf 6346382602072256233604) (lf 16643473460) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 1130514567211335702) (lf 106114751783085) (lf 106114751783085)) (node (lf 1585320401323098144) (lf 107762206408726) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 819740903148535836)) (node (node (lf 84022336846697872777953286) (lf 136354744156214) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 1130534360165761072) (lf 106115691372703) (lf 106115691372703)) (node (lf 1657385143260282928) (lf 104464745218086) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 136352327884864)) (node (node (lf 12819095707) (lf 15302459478) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 6051252706886319079432) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3219847) (lf 105560230330392))) (node (node (node (lf 13221568645) (lf 1026920782141767724) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1130491476527284232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 6493929535256949604372) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3318163)) (node (node (lf 1433735) (lf 16643702836) (lf 1433735) (lf 1433735)) (node (lf 100067571941522) (lf 16845586458) (lf 100067571941522) (lf 100067571941522)) (node (lf 125909316706469) (lf 8781415875692177211418) (lf 125909316706469) (lf 125909316706469)) (lf 125355869429804)) (node (node (lf 48930482233353) (lf 136353132675130) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115557171361) (lf 1130514570432561222) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056403) (lf 108863462883376) (lf 2056403) (lf 2056403)) (lf 1008926172627337306)) (node (node (lf 123708011454621) (lf 15436677246) (lf 123708011454621) (lf 123708011454621)) (node (lf 972891882211803272) (lf 828753600028393480) (lf 972891882211803272) (lf 972891882211803272)) (lf 3260687) (lf 126458467663896))) (node (node (node (lf 1122313) (lf 981894681473007660) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1130493675819008012) (lf 103915460010125) (lf 103915460010125)) (node (lf 14497235092) (lf 6493992585651732906004) (lf 14497235092) (lf 14497235092)) (lf 3187075)) (node (node (lf 9731940489) (lf 100061329965110) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1130500274499485732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61030211084363) (lf 118757993938976) (lf 61030211084363) (lf 61030211084363)) (lf 16644137012)) (node (node (lf 981870491076804746) (lf 16644030522) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 5534653800828964536328) (lf 13624713411) (lf 13624713411)) (lf 141303956054201) (lf 15436177534)) (node (node (lf 11476983971) (lf 112158642618444) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 8781442887394336833544) (lf 981897982156300426) (lf 981897982156300426)) (lf 3227943) (lf 7527046286976412385308))) (node (node (node (lf 1400971) (lf 125355869159468) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1130496974890811412) (lf 7449600047) (lf 7449600047)) (node (lf 12765696388745191374922) (lf 6125057705276382412822) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 16644136967)) (node (node (lf 10403094675) (lf 136352865108022) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 138001058709546) (lf 12953559213) (lf 12953559213)) (node (lf 8523735147) (lf 7969786163542802956324) (lf 8523735147) (lf 8523735147)) (lf 119856096297018)) (node (node (lf 103914386137229) (lf 1026943873228472384) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758963909) (lf 7969660047360073564168) (lf 13758963909) (lf 13758963909)) (lf 2056429) (lf 94565113888792)) (node (node (lf 1368103) (lf 1008926171754922074) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 81373255860236) (lf 130306155323533) (lf 130306155323533)) (lf 3359035) (lf 1026926278626246684))))) (node (node (node (node (node (lf 548883) (lf 126457260245020) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 136354878668890) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 6493929530858903093260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3244351)) (node (node (lf 80999653353768227677749252) (lf 94566456573996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1130514567077117972) (lf 11745452199) (lf 11745452199)) (node (lf 137453651968154) (lf 6494001593950499291158) (lf 137453651968154) (lf 137453651968154)) (lf 9328607256)) (node (node (lf 14161207443) (lf 1117004869988352054) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 1130517867088445482) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040902862) (lf 108862657576996) (lf 16040902862) (lf 16040902862)) (lf 7114014727)) (node (node (lf 846764701413179532) (lf 125357211500608) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13758931077) (lf 6124994647185017716744) (lf 13758931077) (lf 13758931077)) (lf 140754267504828) (lf 16643424280))) (node (node (node (lf 1597587) (lf 136354878160924) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 16644882538) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 6494019602851450667020) (lf 1712209) (lf 1712209)) (lf 3342667)) (node (node (lf 385041) (lf 13422477364) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 1130491477735243802) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 141302345375905) (lf 6051252716781923729434) (lf 141302345375905) (lf 141302345375905)) (lf 85771235803164)) (node (node (lf 100066162565254) (lf 981890277923356730) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015575691422) (lf 2056376) (lf 105015575691422) (lf 105015575691422)) (node (lf 974931) (lf 130853024677926) (lf 974931) (lf 974931)) (lf 16644636807)) (node (node (lf 35736342732825) (lf 1008926176720978010) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013063) (lf 87970057289736) (lf 119311039013063) (lf 119311039013063)) (lf 3482023) (lf 16644636696))) (node (node (node (lf 13221666949) (lf 981879282807029804) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 1130507969201946632) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 6051225691885624573972) (lf 5839151123) (lf 5839151123)) (lf 3391851)) (node (node (lf 7600842271574581133446) (lf 15436906548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 1130500274231050272) (lf 1499191) (lf 1499191)) (node (lf 1062975421309026468) (lf 6125057710773940551712) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 9328607284)) (node (node (lf 50029725442067) (lf 126458467663930) (lf 50029725442067) (lf 50029725442067)) (node (lf 7121298999747529801888) (lf 1130517869235929162) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126035161941164210) (lf 13154844740) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 136354072715354)) (node (node (lf 1008911880453079184) (lf 136353132757068) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979639883) (lf 8781397851398063046664) (lf 58829979639883) (lf 58829979639883)) (lf 3277079) (lf 136354475016216))) (node (node (node (lf 900799099506311300) (lf 136352865026092) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1130512367516958732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106488855) (lf 7453232284685629177876) (lf 48934106488855) (lf 48934106488855)) (lf 3441021)) (node (node (lf 11879456905) (lf 136351656132662) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 16845668388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1941613) (lf 7453232293481722200100) (lf 1941613) (lf 1941613)) (lf 981884780365135879)) (node (node (lf 15944730714125) (lf 126457260539968) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 6493884492663606050824) (lf 15235342531) (lf 15235342531)) (lf 140754200232120) (lf 16644104318)) (node (node (lf 8338730055520019054755) (lf 136354475016278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 7969849198544423469064) (lf 44535388921869) (lf 44535388921869)) (lf 3440941) (lf 981870486713958428)))) (node (node (node (node (lf 1138821) (lf 1026932875696111644) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 136354072608858) (lf 2617548809) (lf 2617548809)) (node (lf 5436465223) (lf 6125012663782550487052) (lf 5436465223) (lf 5436465223)) (lf 3375425)) (node (node (lf 112709673787525) (lf 125356539822132) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 1130491477466808342) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 93468555034646) (lf 6241869853) (lf 6241869853)) (lf 119856096296984)) (node (node (lf 29139004497941) (lf 1026940574022451254) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956087) (lf 1130507971886301232) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407076245678) (lf 828759099599880230) (lf 131407076245678) (lf 131407076245678)) (lf 16644137018)) (node (node (lf 2080595991) (lf 136352327778368) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 7969669054559328321544) (lf 1630279) (lf 1630279)) (lf 1720444884832141374) (lf 13422247960))) (node (node (node (lf 1409359877) (lf 819749693805723692) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 137999716098084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573325) (lf 12349177868) (lf 123709085573325) (lf 123709085573325)) (lf 3408215)) (node (node (lf 1302673) (lf 13422641204) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 1130500273828397082) (lf 3691421747) (lf 3691421747)) (node (lf 140752589553824) (lf 6493992588950267789338) (lf 140752589553824) (lf 140752589553824)) (lf 94567328546860)) (node (node (lf 48929945346069) (lf 13422477370) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028256) (lf 1130517868430622782) (lf 175926223028256) (lf 175926223028256)) (node (lf 679987) (lf 7453277332776530870314) (lf 679987) (lf 679987)) (lf 136353133191244)) (node (node (lf 53330676293657) (lf 126458871218272) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455598217) (lf 828752500516749320) (lf 114912455598217) (lf 114912455598217)) (lf 3178765) (lf 126457528025112))) (node (node (node (lf 188423) (lf 900825490133614636) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1130522262853320712) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 6493974571253223391252) (lf 14698569923) (lf 14698569923)) (lf 3285391)) (node (node (lf 3288473613) (lf 15435907124) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1130514567882424352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407143297191) (lf 6494001599448057430048) (lf 131407143297191) (lf 131407143297191)) (lf 9328836660)) (node (node (lf 85232590957989897477251082) (lf 125359358738490) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933327044768) (lf 13959602256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523800631) (lf 8781560010671462629438) (lf 8523800631) (lf 8523800631)) (lf 123154631311456)) (node (node (lf 2886000675) (lf 1026943874033778764) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 93467615510536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3293467) (lf 15301853208))) (node (node (node (lf 1138699) (lf 1117004869317263404) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 16845471756) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 118757188632596) (lf 15101272265) (lf 15101272265)) (lf 3359103)) (node (node (lf 14027202705) (lf 1116998272918487094) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 138001058676774) (lf 136352328261814) (lf 136352328261814)) (node (lf 893005) (lf 6494019616045590200356) (lf 893005) (lf 893005)) (lf 100064618692662)) (node (node (lf 88521223397525) (lf 981890277923536960) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 5682263782215928414216) (lf 1613893) (lf 1613893)) (lf 1007707) (lf 125354794778648)) (node (node (lf 125905692565637) (lf 16644882518) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947084) (lf 111059801817096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3391797) (lf 7527091322972686172188)))) (node (node (node (node (lf 1138823) (lf 136349911531548) (lf 1138823) (lf 1138823)) (node (lf 319497) (lf 136354878718048) (lf 319497) (lf 319497)) (node (lf 7449731143) (lf 6493974566855176880140) (lf 7449731143) (lf 7449731143)) (lf 3522881)) (node (node (lf 112710479093893) (lf 119852807700532) (lf 112710479093893) (lf 112710479093893)) (node (lf 401453) (lf 138001058545686) (lf 401453) (lf 401453)) (node (lf 1843297) (lf 12349259798) (lf 1843297) (lf 1843297)) (lf 16644136984)) (node (node (lf 1237015) (lf 1117015865104793654) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 11812118576) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449747505) (lf 891813892429758502) (lf 7449747505) (lf 7449747505)) (lf 126456723202112)) (node (node (lf 10805829783) (lf 126457529040972) (lf 10805829783) (lf 10805829783)) (node (lf 127007486173379) (lf 7010456377123196321800) (lf 127007486173379) (lf 127007486173379)) (lf 17248821441) (lf 16643473432))) (node (node (node (lf 9463472261) (lf 136350984994860) (lf 9463472261) (lf 9463472261)) (node (lf 95668988559498) (lf 1130484879457419272) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322191048) (lf 6051207677487115059220) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3473755)) (node (node (lf 1433739) (lf 136353132675124) (lf 1433739) (lf 1433739)) (node (lf 3959840787) (lf 1130514567479771162) (lf 3959840787) (lf 3959840787)) (node (lf 15369789603) (lf 7453232287984164061210) (lf 15369789603) (lf 15369789603)) (lf 94567328825388)) (node (node (lf 18143619751945) (lf 16644636730) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744825) (lf 1130534361105285182) (lf 141300197744825) (lf 141300197744825)) (node (lf 2023635) (lf 12349423658) (lf 2023635) (lf 2023635)) (lf 15436177494)) (node (node (lf 123708011454623) (lf 16644866248) (lf 123708011454623) (lf 123708011454623)) (node (lf 936859236700815496) (lf 90169080578056) (lf 936859236700815496) (lf 936859236700815496)) (lf 3162383) (lf 16643702808))) (node (node (node (lf 1237127) (lf 864785694911365164) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1130484879725854732) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161584277) (lf 87970862596116) (lf 14161584277) (lf 14161584277)) (lf 3359091)) (node (node (lf 3288604689) (lf 16644030516) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 16845635616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108012517094375590) (lf 12349341728) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15436177460)) (node (node (lf 120407060603027) (lf 16644882490) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 15972868206) (lf 5033746499) (lf 5033746499)) (lf 16577781943) (lf 15436177514)) (node (node (lf 11476967587) (lf 125358016806988) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 7674638242969750470664) (lf 120410282221763) (lf 120410282221763)) (lf 3211553) (lf 8456585240))) (node (node (node (lf 614411) (lf 1026943871886295084) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1130491477332590612) (lf 7449468971) (lf 7449468971)) (node (lf 136354476007624) (lf 828750302432985110) (lf 136354476007624) (lf 136354476007624)) (lf 3473791)) (node (node (lf 3422740499) (lf 125357748830262) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751532957909034) (lf 16845684774) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676909) (lf 7010555471708161441828) (lf 15906676909) (lf 15906676909)) (lf 105562444922938)) (node (node (lf 103914386186389) (lf 1026940574693539904) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758931139) (lf 6493920521460625080328) (lf 13758931139) (lf 13758931139)) (lf 893021) (lf 109962705862680)) (node (node (lf 125355399856260) (lf 1026943874973302874) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 5534689831825006821388) (lf 130305886871693) (lf 130305886871693)) (lf 3522869) (lf 981870486714007580)))) (node (node (node (node (lf 1204363) (lf 1035951070067294236) (lf 1204363) (lf 1204363)) (node (lf 401417) (lf 15436906622) (lf 401417) (lf 401417)) (node (lf 13893198023) (lf 828753600296828940) (lf 13893198023) (lf 13893198023)) (lf 3227975)) (node (node (lf 7526974222789667537028) (lf 109964048203828) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 1130517865746268182) (lf 106114751766673) (lf 106114751766673)) (node (lf 1585320401323032608) (lf 108861718052886) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 819740903416971292)) (node (node (lf 100615985488019) (lf 136354878373942) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 138001461477438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 974965) (lf 108862791794726) (lf 974965) (lf 974965)) (lf 13422878806)) (node (node (lf 12819095703) (lf 15436677206) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 6125039683181291503624) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3227907) (lf 136352327270424))) (node (node (node (lf 10000375941) (lf 819749697295401004) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1130494775062216712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 828744804740546580) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3375457)) (node (node (lf 1695879) (lf 125358956036148) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703204) (lf 1130534358689366042) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 130307497435301) (lf 12349292570) (lf 130307497435301) (lf 130307497435301)) (lf 94567328989228)) (node (node (lf 10330573015638421454868) (lf 119852807929914) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115557105825) (lf 1130517868967493702) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056371) (lf 118759067680816) (lf 2056371) (lf 2056371)) (lf 125358956437594)) (node (node (lf 123708011454609) (lf 16644636778) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 7305658325498614562824) (lf 1663051) (lf 1663051)) (lf 3293455) (lf 119853881704472))) (node (node (node (lf 1677860873) (lf 1008916279237279788) (lf 1677860873) (lf 1677860873)) (node (lf 130303739076749) (lf 1130496974353940492) (lf 130303739076749) (lf 130303739076749)) (node (lf 118761350267028) (lf 7969732111551181389844) (lf 118761350267028) (lf 118761350267028)) (lf 3219847)) (node (node (lf 10805715085) (lf 981884780365168694) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 138001058660388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61030076801099) (lf 6272640672762163413028) (lf 61030076801099) (lf 61030076801099)) (lf 100064886734902)) (node (node (lf 981871590588432522) (lf 918844288031883328) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 5682227753418909384712) (lf 14161584323) (lf 14161584323)) (lf 140754200477912) (lf 16644137066)) (node (node (lf 12013854883) (lf 136353133084748) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 972878683709308936) (lf 981896882577490058) (lf 981896882577490058)) (lf 3260711) (lf 1026915283509805084))) (node (node (node (lf 1663115) (lf 136354744074284) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1130500273425743892) (lf 11879702699) (lf 11879702699)) (node (lf 12765696388745191374874) (lf 6272631657866327261206) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 85771235328024)) (node (node (lf 12013707411) (lf 8043699250522946633782) (lf 12013707411) (lf 12013707411)) (node (lf 12953559197) (lf 1130507971483648042) (lf 12953559197) (lf 12953559197)) (node (lf 8523735119) (lf 96768029491236) (lf 8523735119) (lf 8523735119)) (lf 123154631229498)) (node (node (lf 720662262378037388) (lf 1117015865775882304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840344261) (lf 81372987424776) (lf 125907840344261) (lf 125907840344261)) (lf 2056381) (lf 136350984929304)) (node (node (lf 10846928735012479320070) (lf 125358956167258) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886822541) (lf 5903633720499123699724) (lf 130305886822541) (lf 130305886822541)) (lf 3391803) (lf 864776897476165660))))))
set_option maxRecDepth 524288 in
private def p21369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37640ce8ab09cdf01ec2b9815f02b615fc012801101fa07c412b81869cdb19cc319c6650c6539ae73585691b4e19cc33285ff1c8d0b566e5857f0ae60cd4199819d1ba237040ad83270022061c148806301020b547228e2114850b5654782d5026e28e2735c2b311aa15242b482f90bfa19c42f6853b0afa235415f81e90986288a734c5691cd60acc7344e6b8ad222441588e6985f217f4338860f1ccf0a6c1964e658b7e02a2731cdcb157939866ee8de485ab397c0cf8dcb05aa048407d8a749cbf2a3471a8a729cbb2a5c72dcdcb156139662a482b1058139561f08b2c92430ca44908e5512b5395e4908928931b212c4438313107d2486490830706262632490c921061a23b272ac30f11c9394e2a6858e9ca30ac415f4e4d80f63932727c19d064d393611a8233004a03046dc4e4b84420d046f38a5d14c208fc56e4dcb8336372a724c07b0ae603f40ba815c9c8f0acc18982f89be7037c6f94e45826204b453b8de714ad390e20e850c9c832ab42708ab69c7f38e45934e3d883a031a717ce2f064d38ee0cf82d5064d38e610a8e211c720a44061832705a62bda71cce211c6f0a442864e3581fa37426e2c0af016a3712719ce331c6a295c0b18a589c6b05a40b28a749c6729dc553816714b538662a48e189c6300f42304e2f8186143270cc2b11c3d35f670c8a8d03162a3a028cd7d00a2389e2ef81fe94bb389c52e8a5e9c5b15cc5828d89160538ae5498a7d148238a6096811c9c4f090411e8ada9c4b17642d6c6590b59388e02b81269c4314545ac4e1f857e367c17c4e1d8ce217f270dc57300fe36241ee8a6707ea2cfa70cc18d031e2a9a52ec23b14b9385e29f85330332375417183268b63197c2d84d658a6215e46b286569c2b16a42c74e1380820272708c65f0bc1383e2db865d0b5d373e2bf803700720612311c4191b9d168e31180a90b461702706c5bb0151382e05483910b76196430f4e0980a2014c5794e07839608da6e7c0790ae6373a702c025046d380e14482369beb379c5634dcb80f6372a6f7cd891685292e07a8dfc83f72d6452581fb164d167601c806283f737940fd828d00b215cc1698dd5064e081405a80c3031200a40e581d507c237bc58c804f16122d2c2ce823b047a2972525c28d00b2292c0ea8df5164d37f66fe80a89c0319642e24dff8b8a19642dd4dfd8b7a35f66be811c9bf7145c55c4df9831e2a8a6fbc41b16a136fe03980751559292e5258dbe9be701e40bc8dc49b7f0a3419382d31b7e00dc6f94a4b95ce292c58c4df180b2018a6e4c0a9164b37242d54a4b96b20a3403c8ded149637c40e68199033e06240618059047637d403c85730a2e2a5c592804f0b3a373c5914df585a608126f8c28d00b208141698afc94970a3403c8ded16b215cc00980291b7e02bc061818903320f8458481cb002601646f8804f15ce292c58c45cd8c9e1732525c219047616740318a4a8b3b09dc03a841509c208b42f0859d0b7202a406b8ad69b7f0a3402c832705a636fc0318df395be2c3410c8a449be30a346f7832705a60b6c54b4def833e2a8a6dfc57f0af602bc06f8dbe9bdb077411b4deb86660b4c1904de986520b1c1904de782e2376a6f2c57f0afa099c135807d051237826f1c26b1bc3075c11b4ddf8cbe16e26eec19905060ce41924ddb8ae601ec0ad4dc79b8e059403c8a709bb315fc2bd83211baf0c9c14183509b8714fc299805700b20b8c6e14dd583320cd41924dd381ba018a6e8c19d1b7107ee03e81fa9b9f0fd41ee4dcd806e018a323c6730cca191a6e5c5731b9507ee144823283e707cc00981fa9b97040c0af4dc98cba16da6e3c16102c605945458a711b8b00fc04e4b4d968a36245a64dc3817602f41934dc1815e02c4193465383aa0812034c05500d1169e2d386529b7f0d44192439d80b60d6c1ce466f802a00a40f843af807a0eba2c6c58d0b5319bc2d486618cc215e26dec0e500c536ee1c0845a9b7315cc191c07b02bd0c8619180c10641367e6cf85fc83c3077c0f085469b6f11cc2af4db5892606a424e4db3812210226d8c14902d517be33285ee9b5f11246d6c37d08b536ae224845c9b4715e424f8da30cc5158e2aa859505d2158a6d4c1d90055369e2a7858e9b4b06bc19745f98ce217e26d1c6650c8117c62b5858e8b4b17c419785a50c2536863378d9f8ce217b26cec2c103b715e40ed85f09b37046c1664d99808a07d2318c6710c61365e0de84b09b2b16942fd82cc8ba317446c9c65b0be1364629d8d6a9b1f13d41c28400887f11c42c9855e886f10dc059843e9b1b01546c5c0e700c5362603f841f06c60f826c3c0fb022936162c985669b07045401281f69b030bf42c34d7f8166030c0e1439980b60e626bec64f0b8d35ee05c80bf0055076e32d866683b307640ed85469af3154c2b24d7781ca072602a806280cb039402a83b100c907160e480af038935d60758d7386820aa2253c4a70b0d0e6e20d805b07460d6c1cd4d71883635c21d7c05501d20ebc0324d71875210f26b7c579065a198c33286109adb0c042c34d6b85fe161a6b4c48d0ade0f142758d6788fa15e43188d658ce219826b1c2470af217a432a86689ac313e42c34d5f8a8a14dc0cd819d05c13576245847e9ab719c43374d59889611340154d57891635562b7844308f90fb6277849107d9) (ReplayFast.packedGroup 6 0xb1c19081a3022e06823fcc32915ee0f0600080af0182084c1e082a9155d0f060c48213026201343be85c70c9e177c1e0820f0bb5194e585824f15d1176e0608a31039e09cc0ff40018bb6000457b415d84ea09b458740018f0a194c3fc8195033a062405780c1016a01342b98b3315ae2c24068813100ea09d453f80a90b6e16ec32e86590b5e17542e28a57023a0ca419580f1000203cc58c815d15120a840b08e490472021c5374a7f818603042b98a79169636245a1841714f714345ac4a7981860304209841516862d6453bc4cf0a1d194e16385db15ee194c10e8ae694eb13845a54a7384fa2c2a329c0c10176194a52dc353072128fe19482a88bb7372c55185db1227084c58c46ef8ae6244c18688de8bb7030405782a9032a083c37783290bb62b9c1278b08947b2b141278ac08ddf02bc06080d101962b043778a5a8bb728fc0ca804d147a193c2e385db15ae295e0c480b5009a15cc098811d036203c452b4a3f8ff20b2451f4a5782c2057251fc19d166528f613981cf1c4d28d600580a91bbe166a2dfc5bf0456178e31e85e294632b7457d807d1bc1093e0eb824e824b015c09249dd80ae03ec4ee4a2383ee27ce0eb826693bb065c091425180f20944119498d850a14324a0ce0f015124860eb81f091db16e4054478580fa0c42127c07d049e08d23b0ca310ec11df607a811c8ec7122c221847e8783030446a42d580ea08aa0adc2d5157a056c1e08dcb00f615fc29f85330afa06546f38e610ec60b822fecdb901fa061a0adc8ed043a2b7c55e8dcb043a23b454883c100f615cc0ca815b02de29e40968abd032a393456d87850efa392c2fe48ed957a0b5447681f11b9614fc299802503aa37441734909852a0cc2476c07b0afe15cc0088045008205740af8195030d1d8e173831104ce03ac1a08762910f0c34196458f870213021e0cabd1b960f0456b813115450f0616a83c10b1e0ba43ea47d78ce617fe33285fe8bb30134068818d0362047470085d88f3b15fc03d857302b636e407e81870102372c3ce458f87822af46e582d50afe14fc299857b06a20b840ce8e6f0b1d1e767228a73026e2a3a2c7c21d15bd0f0655e82d5110e0f043ce858f065a08642fe87848b1f1e543eb85690c22185c33286190bfe19ec17c85290b1d221e02e8dcb00f615fc2b9853f0a7614cc2be8a310ec2087c4768137026229cc72f8a951c9203f4173815f050202bc6f682a104d20754022888703ed23b66e5807b0ae614fc2998ac7151e04b453b8e3501fa0b9c0af828111ab02bc154488788b21302415c055007236f23f8c0550072362a3c6c0eb05511d96070825705411d8e14082a88e1301e407082571c2517f62b487d70f2a1e741868e1887831f5c3ca830d0f390c460ee8287046d0b562bf82d50bfa250418881a3078229d40c08709062620ac476810f11a91c262bd857f05aa248472b83050622068c1a683c1128206043f88e3301c229d42fe88ed147a04dc51d43c185aa17f44a083110ff20f04544812b0f1916862f1800b0c7a16821e0cdcb07822a8a377c2570549193614082048a0b0e1426343c185920c4c1e08a7b02561f5a1e0c57b0afe248472b830503460d3437787090626288c29d857d09850c464a082d50bfa1bbc4908e57060a15fc2b9857b13e60c441898a0d0eca1d8c484834d154e372c54782c915860a046f68709040a2b1456080250052072c46a81eb02ba057c443822d030e030c04d85e107c214344ee865f159e2b641e0864d0a0924264a082d50bfa1bbc4908e570afe15f44848a751b9606546dc8de714e6009452b82c9150229ec1a08205050e29fc4c68a7c921317f416a83130eca1bbc4908e570ae624246e581951b72379c0ad8025002206e403188ed146a0d04522812d1cb928d651a8a39043e2a5251ac57f0afa04b41648a35148628fc102828714822636133823d131924262fe82d511da2424569811b032e2a32569c2d50bfa23b437781271212046c54649f395a627ca577c0a9164a0182569c94115120b542fe88ed15a61bbc09687f9151a065c0934ad394a625042fe82d501ca28f6377853d1c62018a4f9c6f112820b542fe86ef1242395c182857f0ae615ec1a68aa714ee372c54789f3147a039c0318aa1802200dc0c3815c93e704b43c6494185aa17f42b9894100f6372c07e815d1b7205bc476859d1546294c0988ad69213242418989f2946328c4547813d147128c609a813314791d865508ad30262293a377c76106261bba4a0c5fd05aa248472b83050afe15ec44d8a8d11da250451d80550072018c07380e5069925060988ab1154e0d0410f8aae91db1e3418987d68b3b02bc05d859c9137015c07d81248bfb17f455e4891850a390a2fec5fd0ff3372c55147098502194a2fec8e50f2a046c4a042d5966617f444d832111221fe40ce8327051a0a0c16a8dd915de2c341068ade85ab17f444d83210e161c2444887f905aa1e523fcc57f156229d419a81810ff2043c3ca48919c6a2ac441f8e39155d20fe19983208bfb15a473585fd03d2386444845fd8bfa39a47358b27157a0674193828911da0ccc2bf85690afa098c448883f0a920ac40f58e1e8bfb39ac4488a311cd614ec2b4857d05620be42fe86710bda0afc0f484c3123537666ec8ab1033237746e88de7004a00446f281f09bb3)) (q (ReplayFast.packedGroup 6 0x30c05787f8814f062406a80cb01a60c5c5a580a716310c5e537862316a1029e08b87850312032c1e08b0903322ccc17a8197154603d451880a7000236fc060835716b229bc270831715ce1c240d9876487830f040c44317809a00c40e685a10461062608b8001018603042b9831703122ad46c48a771bb1062618b8001022e1e146df81890186030402685d5079e065c0cc8ad314f202a42dc865f0b9617843128ac114ee15cc5608d8916122a9c41f80f502a20bd45994aa7954a2a9c59b4ac195362c0c5958aa781ea0bd40a8483f95322a741e48d8a879f045c3c283cf14620304061831715a62d6413b8ac11bd62bf21e7ca31022e2b0418b8a790baa00043c28dbf0312013405483cf1bd6067c5ac8aa7107e2b242b98d890002045c3c28dbf0312013405485b90cbe18942db865d0b56175454b813115b6362c5914adb809a000c0304aa7862e2c8241fc1170f0a2bf21e7c5b90cbe18942f085cb1b7e06242b983cf029e05340038b0905ea2cac59b8d891b162cb21e7c189015e02d42b9816116122b6c41f8b2b159636240b18165165a2a0c53284e1007e0f3c1f1809e907f15cc17a883f154e252256dcad9166e371c17a823902a2001411545c18b8202a22eac3170002045c3c28dbf0312030c060804d0ae617540cb819916662b4c5848a7905ea02a42dc865f0b9617843128a31168636245ac8aa315b603d40a54adb96962ac624782f50ad2138423d83c912b608bc11883cd146616245584ad395a609d413b8b2b14ee2cda569c78515fe2c0c53b8a72955b29cc709483f82c22b340b18165150a299c3848dc5107e2b8a2eac3170002045c3c28dbf031201345848a7915a6068456d8b5904ee02a42db85bb0cba19642ea85c5155a2a8c6f48ad6955b000408b87851b7e0c5c53c8189009a2c245698adb16b209dc05485b90cbe17842b9816102922ab45a14adb9582045c00081a11bd60c5c06180c114ee2c82569c117062e29e43c28b09000236fc0c4804d0ae6067c59982f504ea02a456985b90cbe172c2f08a31029600141188b4316b22a9e6c48a7494f315cc5a18a79154d2b4e0b081170f0a0c5c584819f166609d417a80011b7e06240268573015216e432f85e114622d0c5ac8aad95ae36240b1816516962a2453784e11b8a08e41174a958ae62d3218bc001022e1e146df8189009a28c456d8317157e2ab4574827701510c5e2b983171bde2a544a4894d146213f45ac4a9595b628c400081170f0a36fc0c4804d1bda2a5418b8e00952b0c5c0a38a94862f0c5c5694def9bde2b6c5188001022e1e146df8189009a38046f6cded0151384e57f8277166d37b608b87851bda2d62700c5bb0cb217142db865d0baa380456081170002062402681a11bd62b247098de9826206c46f4877c9c272a8c700c317033e2cca6f7c317028a2a54569c1a315a537b613b8b08952b2a545608ac3022d2a560b0831715b628c45608001022e1e146df8189009a2bfc59b8acb04ee058c0b280a9150629942dc87091b8a197c57082390b36178454a4de59b7e37940a880f51545379617a8b0895d32b6c51880c3016a15cc6ec8ae907c12c961f183dc94b72b140b18a7c88570f8c215483f839a20fa18bcb251462296c6ec8001022e1e146df8adb0312013453980a90b72197c2f082f5062e08ac11c8de4862f28c452d8dd905ea000408b87851b7e2b6c0c4804d14e602a42de864f0c122b0405780c10176072c3c28a73040a0b1c51f83169bcb2b046f0c0af01820a926efcaa3151229bc07a81670295376608b87850002056c7208abe9b1713841e84b25822e2c363c28b0894e709d45394a5b95b628c400081170f0a36fc0c480c3016a01342b983bf07c2296c585827d01522ba62dd86590c3e0d4c56fc04d0721296e00081170f0a36fc56d8189009a09d405485bb0cb2187c52d4add858e081256dca31082e2d62569cb3303322b5a561cdeb164d2b0610f8b189563074c0e884f31ac90f2613a82f5000e00240a883c90461296e06180b5009a15cc52d4aa79b122d2a54ac1170f0a2bfc0008dbf018602d4026857300620734005822d06a6138472a4a8d8262176252bc1310ef9210e19582f51085181e0ae826f15fd045e06180c10a1a045c0cf860704f7295c13d827d15e1295e57c8279166d181e5ac8607022e067c000857315ee2ccc55e8a5716120bd45468a91882a105c547cdef16952a3652b8b09039e000455e80730312030c05a804d0ae602a42dc85bb0cbe19642f0861f0462138452dcb4b1b120f8452d8b4294af030405a823712f7075c1078ae68c0f045c0cb83c181a22b5a08bcaa307822bdc52b811700022af41078213059209e40c4804d12f62b1c51e81cf05ea0c5c30386590bba07fa4bdc21312f62c9c1a08b1895032bf41278ade94c7138457f41178182045c1e08b331c2e2b5a52bc32915ee25ee05780c104260aa458c48eb839e0bd441fc23904551fe625283a708791bbe2b986ef060e0c3c4a645df8ae623ac4bd8313124d0f063fc8a5715ee0f0448945db808a04521e0c3c1058e20fc59343c18002084c2ed8aaf15620ccc1e045db8312084c098804d01ea1df42ec85c702c2059432783c10bbe083c2ed833314c61c2456f4a7f85ea0c5a518c0c3018214323fcc32914621fe252bc1a3022e00040d04a318002) (q (ReplayFast.packedGroup 6 0x29c59640a38396028a2e3c00105060c941998ddd1591028e0518b32878315cc03e8a630e850c465ac85730a7614cc1c785c68147028c2b9831115222d62188c40b1319028e57b83c10c5a263413d81470ae6188c1c78d8901460c44212c2f514ea2522188c05b000208ae5a88b0901de10920a7c4d30741028e0c88073009a02a42dc865f0c4a17842e581470ae62d4c1888a9501de0bd40e783c907961bf40a7822b07c602140b08239014629c2311c1470ae614ec29986228c5b0f04316827b0ca637dc5a146538a7614cc1c784db15ee0644039804d015216ec32c85dd018a02e40a38573128e282417a83131612381c0ff462d8782187620e8b508b5f187432f8624884b01f413f80c687bb01fc1ee43c1884a16bc1e08b328b5f15cc2068a8e87830f04212898d04f62d0c57b80730322013405485731b1216e432f8625028e01cc31685af0e062d622d7c5731b1216e432f8625028e01cc2d7462d8b72197c2e585b70cba16ac0c8814700e600040268003000e01840a8814d041e0bd40b08a81062218b4075865287830f0459947039b162d2a2d7cb4b16120f2c12883e714dd0f06212804d028e16bc2058073032209ec0548b4307822bda1f2c5b90cbe17842e5819100e62a5418883c907c90f062b98d890b72197c312870307ca102c06280b9028e01cc1e043e58b72197c31285cb0322102c05980b9028e01cc54a831107960bd41f183e507ce053c59d8a7102c2010c04f43c187822d2c6c58b088e0716e432f85cb0b6e19742d581910166051c0398001009a000c003806102a2053410782f502c22a04188862d0ca70d040e0462d884e15cc2bd84af147a06a44fe84fd13f116be0c8840b018a02e4039842108462cf45798279015216dc2dc865d0cbe16bc2e585e10c4a18b41e5800307922c0c128823314ce08e4045462d84f202cc05c807307c60f941f38b3914ce09440218b0311d60282212c1470ae614ec299838f084a2634311c4db08562d62212c4251665171e26d842b941213f45024425881e0e3c2138073000201340c8862304f6109405485b70b72197432f862d0b961c0c2e380bf017215cc0918653004e125c21545c7817e051c00085c68e0701cc0c8804d015216e432f85cb018a02e40a3814107823792311c191081e01cc0268623015209e457b4653816602fc29f8533024e071c1a082de8c47108420785b90b76197c32c85cb0c3e029c56f45c78246064406280b900e6009407880fb046e05440a682f514b5029e0c8814700e6001c1ab815105ea029a0c5c141031635f456582db064d0f362b983c380fe0f821a9cdc3018d0c665678a8d153908c65358251160d08be585825114e102962e585e10c4a029200ec07f0ae60f841ae801d07ba15f414085a10f2a031a0e9c28f14ed0746140850c839b02cc06282a4814b0bd413a819100e615a423d8479079213841e682310e1608bc4ad83e309e600140e681d303a208e42c4814b02c202146b28a2d145e01040524317851e1432188cb0b00fa0c4457c820f0ca509b6137827915d9051e13681470b8e0f0c004c31700e6064417a8008862f032c06a831680132d6413b85731b122d0c20b807f009a02a42db865d0b5e002458c851716a2188c20c87f914dd00262b98d8916b22d0c20b8277009a02a42dd86590c3e177438185bd0c9e18242dc865f0bc22b7c140827700fe15cc1a9800907c208c405984fd06311c0e5ac82770002013429d853315ee136c0e781ff0e060b1c16481271545171e0a38b0900fe0c4457b891300fe09fc1e0414784da2d645a5814701a2034c0658ad7163229bc6ee8b3304a22c2427082f50b8e18861408d75164d171e29d853309a625522cdc53b0a66136c4aa425184fe09420a3c26d1696051c1e1cb3304fb09f457b8ac303f509f648981cb80020a0c2e38324828f09b45ac841500e601340c8827d015216e432f85cb0bc218940a387851612138417a8ab1046200140a5414784da2d6420a80730322013413e80a90b72197c2f08af7028e2c2427082f5039e08c20a3c26d16b210540398191009a09f405481470a2a2c620a3c07d0b72197c2cd85b70cba16bc039804d04fe0944119823714de08e40e5802d0c42021c1e1814700151fe611e87f8885710ac1ef47f9964a18822d0c07f0ae616823cac0e10811168620c80ef0b420f8218cc78514e628fc18c4621805a022a136c26d0c420622136c6211c8609b4310c285051e2c641098af684db09b428643cf881a01341ab839084db2d2c5a880b908462d0c3ca8b3307822c2413683cf1bf109b6000832716960d5c206804d04da0e422e3c333164d09b61638b4b081a0354039804d0c3e188432c864f0b76171c054826d04e62c6457b8ddd05b62b5c52b8aa28f2b108c5a183570172103406a8073009a06441e08b0904ea382a1e0c31107811d9606980cb14c1045e03e82370036045a2eac23d1085045e2bf857d00fa08cc11b80c703ae045a2d0c01d018d0f3e71d8b26878308dc4bd8af683131084286411781c609aa053cb0500fa0c44145823715ea075c1078ae48003030406180010312032c06a80a714b22ae4311850d1bb1029e0c480cb01aa030c0538e1b1696029c1e080c10186045c2868b590f0a2c240cc8b3305ea065c55184e116860f3c5aa81350f290f3e0c480d516a2) (ReplayFast.packedGroup 6 0xe5998003000e00042b9802f00fe0f840138db9157900be02f8003000e056c0008147005e09fc018cb0914ea2d62017c57f0ae60322001c003005e031405f805f0f0a01746e58573017200040af802501e2376c0b0853f0a66193416382e1006202cc062800702b635d4154832901460354270831881ab2a945468ad881472a4c5468ac480bb001c0ad800115722afc2d08e40805f000c0628001005e00c62d08b50805f001c00e805f04f6031405c815b000215cc0178dcb02be009407880fd046e017406880cb1612062c2708acf1bce29a2017c00702b62afc5558e41049e083c55440038172017c00380010ae6000c00e80a30f0a29cc0188dcb02be03f43c28a73000e007406a840b009a072c03a80a90b6e19742d5851301aa01345528a8b005e04b403041cb8a262c2a051c0070006007402f827b01aa102c06280b9000201342b980311b96057c01280f101fa08dc02e83bf1b1238b45798a9b150a01d4164812d1bf90176205800702b6013402e8075015216ec32c85c50146138457a8a9d03962a1a051c04d154a2a2c0e58af880bb102c06280b9009a01740518aeb152601dc16480a91bfe38aa018c0d50816031405c800702b601342b98ab5157e36247208ab7049e094411980771552296411c80a900620f9c707808a8457035420580c50172013400480a3153a2a1c0e8c075005e04b457740038a7e14cc02f81471b96014405f8573017200040af8025018a1934170823714e603542058007009a00745848075015216dc2dd865d0cb216ac30f8391000635d43ce806083970b2471440519b96031405c85730002057c012823701fa03c4028418b95b2379c5384051800e0074539804d16122bdc5518a89039e0b240968050828f001c55e405f96660a14286805f0316187202fc007003a108c20580bf017222440a88285000201342b9805f156a01d413a8dcb02be02a454d80f101fa16ec5428659025a171408e814705922bca0c5c4211696062c3c28007003a102c4488151039600220c5c4211696001c00e840b01720a1400085730316057c012823703a209d40fdc27915d5074644881510011062e003801d081622440a88aab04f20022064c07b1bb6057c00c80fd0192031a0a8c0070002034406580d515a229ac6f38ab8828f001c000804d0ae62ad46e5815f1536009407880fd150a04b408e82c70c99032607080eb030d017e00380010ae62ad402f8b028147001c0008573156e2c1402fce0502bd00760c98e631545002602680770b460f3a003c001000e032406880d301aa007402f8765158e2c5403c80a303f60022051c291083a37541a9405f803a001c06885c6803b001c0698b19028e001c0c580a302a22d6406a8001003a0a045a885a1165a13842b9805f0f7d05460008147000e03545a8801d050216840c5857305ea252453a80a316b1007600e81510317001c0698b19161a001c06580d5014608bc0008147031607445a1805b045507462b9853b0a660e3c26d87410455062e0a3800701aa028c5a8853b0a66106c26d85730855028e0c5841d131a001c069800101aa028c0a88b0e8317001c06a80cb01a62c54597823102a30bd400381470ae6017c3c841178dde177a053c573151d028e58a8afb0516045a003c21f000e2c6200ec21715e1002610b8aec800f051c0008573014601641408007081600242868b59082a007407780c70e92140c3a1401d803a2d1a004c40b081e10442068a9503a6007459e400781460a040008151000e028c140878500b2051c0398141000201342bf85730012029c6ee8325064e0ca416382db031614345ac81d104ee02a42dd86590b8a09f407785a1018e01e43a1818309c21aa4567816514d107460008b07158a2a4c077813101ea031c2ec807902ca297a0c5c073009a062c0e88277015216ec32c85c504fa106c1f2427d809a2b4452b8a9e814f002400380a305021e1402c81470002029c2868653165e2d6407785a10782031a053c0a7084a2cbc20d8b2a83a3029c5a9841b1689062e583841b1605029e20e8423167d002600480a7131a09f2053c009000e187413e4009800e028c1408785028e01cc000804d0012143455680a90b72197c312862d014d002600380a30f0a01cc026861d155a02a459985b90cbe1894003861d0011029e57f8b2f16b216840538b2c800f028c1408001000e05460c8818b1bba188a003c1d101460004140832705b60b1c6f58ddd000e1e140a88a7a83a3001c05181d1062e194c59943c187822cb2329c785028e10962b98b4316122d646c4842483a3001c0518785028e01cc000804d03a22ab405485b90cbe18943168aff16b2029c00e8b2c8c5b16e432f86250013028c3c2814700e62d645848009014e2d2a0e8c1d101450f9654d8a5715990546039804d15fa09dc05485bb0cb2171454b877d02622b22053c3571b15001e0038ac30145001e3118b3301461e140538aad00e601340548007028e15cc1f28b0905ea252427e894c800f028c00080070322063c3168a98800f2ccc0518785014e2ab4039804d015216ec32c861f0b72197c2e58147161a0bd40a8800715bd18b658f805905ae19340128128814f108c31180a71685188e0c88b32814f1084051878500e6013405380a91666072e13a8b08814f16ec32c861f0b72197c2e583cf15be)))) (q (q (ReplayFast.packedGroup 6 0xd1a02ec60d0c4d00c602f800305060ccc46a83248007000c03d8573006206540af8019002236f4028403180060144064805d00aa15fc0318dd3015e00c2064c0fd0b3a36e202fc0011489017601c807b0afe15cc5504031830e376a001cabd00ba000c018805f161e000452380e50f0a2bfc59680590afe15f4036806315c2098c01c80371b9e00f411d8a8314ca0324594405f8002017c523405d8062000c02c805100ba2c9c07285330af601ac0318dcf038a0bc4054c4750abd0176018805101ca03540018785015201740c88dbf00b215fc2bd8329069201ac0318013002200e401b80db01e204741638a7f0c1618f42e78116823b016429d85330af60bb4104855f0756134208bc2f50322377a078c059032e0b5c09040db80a2000c02c803101ca15ec054857f0692018c01b803900261e1419480d505ea01740c88dbf051e081416382d714fe182c31e85cf1bbd035601880030f0a02a402c8001148203945828afb0afe15f4036806304c600e401b8dcf007a29f452f8a5d16020326203816707d21f72054c0310c42000a02fc0a9006e017a054c0eb05021e142bf857d01aa016401d8dbc80bf03ac6f8403196662d2c00180310af615fc1a6878500be2c2417a8b1915ae0cac064405f80060a3c7218003014e00c40c8878500ba36fc58480a91632017c2dc85bb0cbe19642e585e10c3e0f2405380a901b60e4428d8b3e81b7104c2068b3e81ab09a41524031800600c402840a980a62d0a053c42303a500c62bf801d01ce0a043c280590afa0a946e68268803b00ec6c64003957a2ccc5a58003006202a4053807d0afe15f406c80bd01620144036826b003a08d2064c0d5125100c65a580031632000c0648031014a0142018c57b0afe0d340c18ad70ae615a41958b59146629bc0b287fb0fe6200c01887fe81b301f42bf857d1bc608ca064c57d0afe000c064807d051608cc11b81d704d6006c0098dd300a103265a580a9800603245848b190152029e053805081530bd4001826d032201cc2bf85730afa099c537823d019e211c359884b078e2bdc05481cf0b7d034e2de80a8819315ec2bf8003069a0144052857f0afa099c5848b1915ae175453740a7806e35da052c03700aa374a036c03b1aed017e5a8840d0152036c06c8ac680072af4001806d00be014406180af017614ec2998063002a053a036ca310005017e5998b4b0006030c4c680c1016a01440368b0900be08da051c4431ad1000e001807d04fe08dc028805f81ce006c00ec01300c5001e4a0808a8007000c311801d1565000e0018007157a2c245998b4b0a7e14cc173805f05ea0354472403185e611ec23c858909be13746b24007957a000c584800700b6108c44882850a7e14cc173857d00a2039c0638079080a2ccc2b982f50dbe1bf438586f915460f141648af4800f14fc29982e7000e36fc0288b33131a224417a8031014a028c5a540a58ae6045c46f893f06821e4408d8a96814715f45518af716860b2447288dd078a119c46d8b55080a100401b8064806338242bd84af0061017e57b82c9154500c62058aa315ee2b5c30e80f50592036447080a90b7216ec32f86590b9617140a581a90239000e028805f1612000c55e80a300a2001c599838f157a36fc5ac80a705ea15cc20a84e10e0e25240528ad70cbe16e405480cd01b229bc5a883a90061028e299853b09b60144073805701462cb45958b59062213844aa8149104a373c03140a3969601b65ac82f509c2166a028c00114a5000e028800280bf015c09180111b790146075828500ae14fc29981271ae60b7a001c98d000e000c56b80d90c3900c601b80e700ae019a017c03d00d90026063801f0245001e003827504e62bc2003c1fb15fd000e2118e09081636fc05485bb0b7a196432785dd0c122c2400180b3050a0aa2001c003058e02cc02b8001024200440318a5280070ca42118e09000e29fc0018aaa800f108c7048af10007073c0ff4001800638fc58c81470006001c000828d064e0b1c19283291bba00c2003c003000215cc003807f005e372c0af802707c203140284007800600042b9802f00f6057c0128e03005e0024001800702b6017c71f80d280bf000c0008dcb0522014619283271c2e0ca416380318ae601ec000815f01e2376c0b08dcb15462a3456b402f80be00260018007000214fc2998283064a0c9c1998e5b05c5000e5998003000e002401780590f0a0174018801d0ae601fc0008051028e057c051802701fa0f8420584191632032428b8b50819301345858aa503a22a2a028c0011b9601441e68027024501460038abf155e10646fd403188420c5a017c003001200bc2b9807f0002051c0af802700a20f82017c007000210841e680271b7200ba004c00901921e14003803102b503562708b5881a72c4c57d84e116390026004831701932bdc10980031631028e00080d101a637d43b2405f800e00be557800704262aaa004c003000e00040268573017202fc062840b083a108c0a8801d0012372c0af802501e203f411b805d005e2c4459e8a9b150a01dc09680a90b7619642e28213023a2b74579402f8006031405c8573000200240af8025046e017407e8dcb000e007420e802e80bb05743038afa805f08ac10f8b148013001c00e841d02a2108c2058aaf156e2ae455a826f0011) (q (ReplayFast.packedGroup 6 0xabc2a4800f004208e40f882c1073e364c326856f062201fc03e848b0dfe07ac322874f08f20894678464d89ce152437e873d0ae209ec248872b09ea1cfa166c3c504590b2636f86c50dd6152415882c905820e7c2b8807f0006193c2c386e909ce1932164c07900f604340c2416b816e0084102812902d60b341648685021e1b12164c64f0b2a196c34086870d1e052416480ab001e072403d8c71042e2e02164c0ab001e072403d865d19720b24107840e8cbb01e403d8b9516be0b240b48b97066a2e4a32dc10f0dae093c36542cd803e003c08a86570d4a16ec355416b803e003c08a812900fa01ec0b5869f0d4219fc34d82b3058217b42fc86a705660b3232bc4730d4905ae327801f001e045405b8021040a04a40b5865b0cae1a1a32dc16b003e003c08a80b70042081405581c9025201e403d865b0df6046c61c8b6d0cba084c1a08c3c8cb705ac00f800f022a02dc01082050156072409480b500f201f403d865f0236196c0e1866303521cca32dc16b003e003c08a85cb0cb505ae00f800f022a02ac0e4812900f201f403d86df0d0a1b1432f82b1058217d41a3816b091e124c37485cb0dd505ae332816b035204c4375847116f905ae0b581490dd21b8c2398daa8ccb11ac0998dab02d60524374465f8cbe197419a8c40859b154408d865f0599198e6268b71186a0b241098c530666313a32ecc3317ee059461a465b825202dc01082050cae0acc03e807b0cba0b042f6865b0cbe046c16487310292312232fcc3b05ea30ca32ec07b0da21b3c0a4811b1865196e15985f91c3a0be40a487310cb315446cd4657856601ec340868f058205242f68c331892387416482f88cab0524329c7470c9f01fc03d81fa8c9b122c188464980f201ec0c1464580f201f403d8c0d195a08f4657464385fe01e403e807b04c20d040c14129816a007c094463d8a921b7231cc4ed044a0bec1f486378656180a316c0b701560aa2315c00f004207da2bcc57907d118a62b8828a8c3b15c430e46279b2a19d2312c4ed0de1188e21e84048c430ac46ce461f80860282122c5490bde0a2c12282c48c3b13b411286611c3a0bda0f1c57b03c607942a3461b83aa081a2d7c5af07a11866077843a8c2f39b41e7461386a60b6a306c0490055182e25c86098aae151a303c19b020604a2302c34f0cf218dc19584fd07ca17ee29283da8bef096c155c0e101410a8e15580b1054517ae6c98612828f098c133806d02e209740a5815b05ea051a2f4c09b030d179614183268bc3356c1ed45df86a619e22eec5950b0d176607e81588baf13f41e345d586fa118a2e9c5410981173e224845a8b9711c46d545c781c610ea2e2c5870a66157a2e1c44908c116fe22485bd870a11822ddc38108c516e62cb84a88b6f0abc18782cc8b5718046c98e588b43190424d459f896e00aa1f7c42909de0fba2cdc11308c1164625b84b50055162e22481fe836b06ec0da80c68b1311bc6dd4579865609f22b4ce1d05f514fe15882fa8a6301dc038842907dd0a261448e4e8a2f00440f844838b0a1002043c1b10906021a289c04503ed140e01b809e89cb066c081815889c713e420344df816602c428644dd876601aa266c0af0549132e01380ff0202032426584cd0a8d0d9e1b383650a8d0cfe1a2833f0b0d099612d8264891303bc154448783b60b0a242c02502290cee19d8586890716c42eb425f85620bda12ec25f04ba161a240c35b019111fe00d81f088fb00ec0e443fd88360322132c3fd01410986132858504c111ee1bf84f51b221302215c0e307f602821b0c31107520cba1afc36106be151a212c2db06a6126a172c34905b50b7616e853905c9001e0388006882b15ac70a4411808a360a207c5711c3110362b88e46881701140f843ed8ad6369a030c04d00c10fa62b684e487cb15b427143e18ade1202116c56f08f9022e038808a80eb01d4116414d80e605321c8c0530721021e0388086879701dc1e5408980e20222046c07101190f7e21483ec8587152416142c18a920b02162c54905890afe2a482be87a301dc1e843db8ad6162a17bc57105ed0f3e2b7847e879315bc6ae42fb8ae20bea17cc57105f10f1e2b5859081f3196c07c43c18cb617ea145c66505150eae33285e48017196400543a98c32185a1d0c6190c090e7e30c85f6871f18642f543538c8a190a1a7c6450c710d26322862a868f19142e9432b8caa192218cc6550c5109e63388278862f183430d43118cda15e216dc66b0af10a2e331857884fb19a42bc427b8cce15e213cc6570a6103e62e180f88017167c005427780b21932139c5491ca109be2b7876284db15ac729424f8aa636da11bc0e91ae1028603c80a0840b0164102423580fe0f6a119c07f07bd082602c8208840f0164103420b80b2082a118c07d046d08be03e8232845701f411a41ff8ae612120fdc573090d074e2b984828253015c094406b80aa01aa04fc079013d027603c809c8247015c091406780aa019a0acc07b02b107462b98488839f016c1cf4065807a01920e5c00114a906460008a4e83170004526415f800229220aec0011485056e0008a4082a3000451c414f800228da0a5c0011475051e0008a46824f13d42c341218be6047632a85e8822f065c71140f18b2e036e17e8d6081ab13e420040c980b60e82031c34f0b06) (ReplayFast.packedGroup 6 0x29044fd848f104129062458493103527de4e7848d13ed28fe086865a947b28f44098491104128f624a849313a128ee2248a3980920114230459f840a135a1c4c4c909860e242cf4a378dd62502519c1e9098528be15782be8d570da435547338e660c421b0c1ad06c128b620c84a89413106411a43f387e6106422d844b08920f0a502c0b30785238e72c82c1055e238a4fec1ad034e1f0a4fcc54d0829177e2ef849a931b0f0c20c84088a6314c43fe497b870e166a2eec2fd0bb9255607e8114929b09fc11846158c2a0cc22d0c6330b4114fe0a0853e85870abc16149478b26161a4a0c54f061e0f1a1b5c36b078524fe6cf825e925315c4310c5490c4107960f281d70985244e1bf84a291cb12cc47248eb88d6158a472c55309a123866c982c49087356c42148df802a07da46ec1950699236e186895291ab10c423a84a891230dfc263484b89d20b6a423c3890faf07bc263440f861a103a302c27f055114c60d4879a881b0c4c20682718fae0f1a038c07104e1132e21184ca845b13f411642d189d218120efc4ef0a61066e0ef82d08207040c0cd4843861e0fb2132c0e304c920fe02a8050904b10a424d480388de12a23ffc1bd095d1fe60ea82048fe715341ed47e988b61f7e29b855e8fbb0a04105479d804a00440fb42d185a208223cac1d504111e462a68a288efb26f427e89ba8ecb155c25984d08a0703742814763891e36c23a0c4bb00551bfe37f82130e8114263ef81eb0fd1141e28380c50a111d3e03980f5031e28d205fc0bf017a1432309c1ff0785128630984a0810f05a406680868e93122434a461586a618523a1c5370a8a0b9a3a0c20f19f111fe006847e8e7f157c39ec53708b91cde26087358a82118219dc34306751cce1cf82c48e63165c2c3833d0959136625984c289ab136429a84d48e5713e404d84088e4b17bc15f471f8e3e2dc45ad872382ca2dba38fc71f16c2059c5c9471f82d2058c5af46e58b4a3962370c48b08291226244855b88e6156a33fc55505d219fa368c65f03ed156e39285530da21c8a244c489084e016c02b80550ab61b942b183bb0d161b8438f87218236328a372c0bb015a071c2ad8489084e016c02a83bb0dca33722adc489084e016c02a83bb0ab51c1e14d83308e0b119c63e46ff99ca086468846fd841a083c5ec46fb842604ec62e46ef971204bc5bb455b8d161c7c23687208913156c02c86ef0df6122410b8d248913156c37780570dfa328437f86fb00ae016464580bd0426122464946ff8ab61bbc2ca86ff0e07154c2af46ff8d2611b43a546fd8ab61bbc37d81350dfa1654345824f0d251bf602d86ef08ce354c2ad86fb00b2016c68f80bd0426122469e46fb80b6015c02a8bf31722119c5f646ef80b602fc05e80590dde1cd236acbdf02662e2a365c12b17151b163628131026e30fa362cc51025a31da2adc4730d96156c36286d48d9711cc36546f98262335a378c05700aa2e445d3812b16fd18fe2f0863e8ddf154c28684d88dd70cb4374c3a90cf517a618085e88dcb1c8434581af0e211b56006801b0daa07dc36887248dc708545d646df973e08545d046d9842e087c66746d796ee085c63146d580b2015436a8ce9042e2eca36ac05900aa084410e8bc08da7084c1078cf48da3016c02c86cf8966135a366c00d003607da365cd490d8b02fc056843c8d6f004c102419b8336048a353c0370d4d1ace06180b3038d1ac612982a484e309c40678e0c8d5f078410246ab86d6151a354c1750bb11a9e06e80668d4b05dc2ec46478306061c07e8322836b06d4257400980ae00221fec5971b010ee61dc83fd077914ae01c80688a4f11cc6d6422d89d208b4295852707ca191c1ed469f96b20a44284422d89d2181411644a38966130218cc27d06320fc21efc5810812128c22d422d891608b2172c49105ca0f7a34cc30109f2026c13346718a92190a336c6990ce2051c09480b7016a1bb433687368d3319c40a380b9016e02d434c8553064e1bd43b483130ebe143427e8d448d33051c33f86250eaa1ca4347c4f70b1f12cc2c746858aa619fe2ca85608ce319c438746258c4a1c3c3128671828e16542b085530e091996189861c8c4b051c312866505fe01e403e807b03061adc6178cbf1a6e0bd411e8d43067234ea332c625028e193c353807b0cca1cc2312c625028e04a405b80b50cdb0c9c03e807b197e350c18982f50d32046c647466b86ae28d2333c11b192d19960a48cbe8cc7008410246258cca198c37586b10c4a15c403c807b0916199c34f82ff03061b940d186850d8a11b42a486698c261272333c1490dd6122c35886250ae201ec372826f069e2aec16d4665828e198c0b5869f02921ac403e807b1976089437846638c9e1ba232fc4f70b0d18ae03c807d04ce098427b862a8cbb11bc22d465b855e0b02326c07900f606120b5c2ff00f201ec0b54645989605945fc464383b609ca0a3c14705d90b260f586d482d706f40c1414780fe16540b582ff0c920d0419a81bd00060b2432286c7028e1abc36a86d9044a161c36980b9015601f427a86cd087610a414b8d30828f0cd41a082ff00fa190c0a3464580fe0bfc3248335000606f41a0859500f201ec2a4864f0b0e0614273810d0c8a190c35a86b90d7615c472c848b03b5190e00780210c8613dc0fb464589ce))) (q (ReplayFast.packedGroup 6 0x165c22984ac8de3068c2cb86f108e212b2378c6f107f2266c042886709ee26da379c867010a266a378c1a30b2e12ba36dc137160e2dda2dac1a30b2e00f42da80e9096211bc03445b58346165c2da4627875e12c22dac03d075e019c1d884b0862f0c5c2da44dd81d213722e3c59309610a1e0ee828704090d8e20f8363019116c651681d289b7136c43741f9809207e226dc85910da21ac12783f58702160425143cb9ab2116a1b3c3f50b8d0b562a7862707d902361ab841300a601dc0c785c111da017470885b107960b540a4808c8337066c064836700520b641044137826e04c461e43db96ba085c60142ad95ca184205fc1311905016e39c805b09121b6a02dc4890e92016c08d8057058e325a02dc05b0e92295c02c805700aa122437980bf07b60ab426d8b911916325c1a082131925136e1ed805900aa04b45f0834115b10ab61ed87670a9a016402b82ad066a1d6417343db80ae1bc41ed8c57026231121edc12d026e31ea05fc0bf017602b402b81c70e361bc40d78c57025a31ea02dc749021a295c02d805900ae12243b386db0a9a0ab416386f30e1a39642f68d5b04da0f6c18284fb05ce150c26d475980b601642a1870d1cb217b46ad83db09f6136e26d87588ccf1534313826c855b015c15686670de50ab636d876700b2015c16e82e3060a0ab453c826c85cb13bc172473989121ce258ac6e915c51be664b86f917c12b962ff8a5a84df05241374a5b85620be20d8c0d1036238940304a5789122b9452b8ae50d2a015c02a8a5b042e2e2a52dc7390236296c37942c7858e0bb2572c2ed14b7155c3ac4a5780b2346a3a5c05b00b2015c2ab8aff0a860b9a05fc0bf0e95256e27b8735098d1d2e3a5805900b61352271c09b09c51ffe2cb87fe908f13e4423450589ea14120efc49103bd1d8e27b8ae48df715ac4ad45758a92232a198c04f1bf9091610786fa84870cc42ba8243048a296a198c28b04f618446c98a5706610a7e14f829d018d17463b185d11cb12a865508ae2962713a427789da962331ac5ef812d19292c3e01e8068961b0c343754b0b80f201fc20340dd81ba0282584c4b506f61302583c13702562e22582cddd00052c0e2a1853505c12c0617f81bd030d2bfe2ab84d695fb11242268322846708cc0014ae5896e07b426141e583ca08c20cac1950645263e572898e8d97089412346c58d8a2e8c3658b7895f738fc0ae4af9870a102257bc4910c85256e2b8856d12b5168624585a095eb0dec225846095db01fc5764af395e634cc616823f19f92bce579823b048230a2579cc1b047a33ca564c157159109fe13f822e8bfb161c2fe818295e3089417b4aef833a0c8a28bc0250a2d2bb61ae802a95d708cc25a835d098d2ba65748c5516fa04c46214ae995b62e3c09b8c7895b704ac0968ba48f232b6c41b45a5805200942b983231ba2030c1e6c3cd0005065e2d282be82a71e444f7410b82a606040cb810a95cf3504693821317e916de2a785b695cb2574183892295c70c341974ae187ae100256fc15503fd2b465688c6c959b155c56b854691df2b344774acf89e60932369cacf175e1b4c6714add83d609ca083c1070a8d2b6e44e822511a52b5e15c8ada8857010c2154acf95ae2b3a56dc2bb00552b6656c8d15043e2f1256cc215042e2f6a477c92b062623ba56bc219041a2ef2569cd590056044422e440581361012568cc99025a2f9a567cd0f0da62f42566c30f061a239a565c3c10ce903fe07f81010a8d2b1e5638d0f042e2f4249fc273061a24fa564c45103fd2b1e10a821f17792b161be843108c612a42c0840902f212aa1bbc44b06ee116a561c7c1091a1ec2560c55709a52afe2a7830f157d2a5e54b8660957f13f414c86ea957b15342a7890a9577154c054c5930151185e2a684430c2e0f6a3a0c4b90e812ae61bb8460956f2abc1374ab58c620f821d5c3ab0c212ace54b85ec946f0c3c27e8a369563153422186170be12abe0a081808bf717ec1f444a188521282556c29915152aae30889088c7f11b42a684fd0c7e1272554c54d0bc12a9e27e83e890fb13a443e4aa58ade15b44ff40e581ca061a551cda5154317ac16045c98bde172254fc4210d560f0a1b3c36701912a760838124953703b40e380c308752a6614d884e952f18c41e74a95885214724a0c4fd12812a4e2b5856d14552a461478204951f0abc53f4a8d89661312545c1af066118262598608941b15b45064a898a9e0f1a543c297048d2a1614a832c8c4701e403f80ab0172188a541c45b0b02174a540c0ab016a071c324461f8166187a412c491104929fe2a48d9c91ff124424588fe931b26342034a7d885212442124a7b870a0d7411a4a799b420b0253bc3c5045929d62b68549084916862d08d569497013c5254a738a9a13f41ed4a5989d22962538c595049d29be0dc834c94d714dc229855e8bc3178433046eb8dd60f1a534c1eb057d299e1008a6589ae134c2118398922713d4489490d8a9e0f6a480c90d091a2402531c1d903e11c96392867294c313d41c284a294bf13f41f28525078d28362b5856f141928be0f58a2e94bb0a2c52dc61106612966278888494af09041624a55835219a2529c443149f15bc6b3487d89e221f2526c03f0139292627a84c0948f124424589ca948b155c25d8546948728042458a129483) (q (ReplayFast.packedGroup 6 0x1da40b586ad017202dc03e807b044a13f42868655197903d605b80b5064a1c7407a870e823313e46b640f58ebe15b403780b9016e01fc03d87690a1a13f41868b351a9e330407a8673051611e40fd874681eb175c2a6873a811b01e403e807b18160bd460a406f89d21d7a016c49306c1005e1588aa08003023405b80ab000204640168017055218aa00bc017023202ac05b82a1043a087c026807f00f201bc007807d004201ec0f8812919ea33ec6578cf9183233bc16b82d308260d5c0658c8119ee0e440c782750b4500b610e821f002e155408c80b70156003c03e802100f6160c2b0802d01ea0a840f88129195e33bc16982f519ed03d62aa85830ac2087c10b80b5015601e400f800f00f60c0408a81c101ea095409b81450d021a6c0d38c4f182e059c65541458abe087c32b800f003e04542af8145034e043c6274137816a02ac0e0800f003e045403c807b0d921a8c344810f0eb2313c16b813681eb02d405581c1001e007c08a821d00f201ec07a86c90d461a2408782238c8a311a07ac00f003e045410e807900f603d4340869b034e051e6088ca702ce312a07ac55f043a195c007801f022a157c07a814588e61a3207ac1a7021e312a016c21d043e02d4055801f001e00b418086f70d8e1a1c08a81c10d42069c0878c4f04aa312a016c21d043e013405b80ab00fe01e4037800f00fa008403d82a103e204a46578cf9183233bc67d82d705a6104c1ab80cb005a320467b870b031e03d435a8275044628d200bc11905d6005a094c0b70156003c01082a103e2002a00bc017016a02e405580b70cc6085c68d41198cfe19b2005c217043e087467040018e1e0004005816b0ea21d7c2b6808d043a02dc0108119040e13a43aa872912261b74397854915ed046604682170ebe002c08c875b0aae1b3c3aa4119809a02e405b80b5002e02ac03f807900fa01ec3318129028e346460f8cb31a2e343464480cb005a104c1ab8229044e1d3a045c4130cd5002e38e80010ebe023410f804d016e02ac03f807900de01f4045870f00160a8436082251a5e34b46138d2b08260d5c065830b0612382a005c0b701560aa4180800a811702dc05a8324801701e403e8267000f13dc3aa40018e1e1d7c046821d043e085c00080b70042001c10382050eaa1d94005811902861b0427686cb0bce364c045414389ee0ff208cc71d0dba09cc2f786110232050c207876882870bd41964119927e1da2005c6ad00161d42045c2730db9002e249875f0c7a13a427d85710e5209f448985a7152a1cba003c6ad0016022c0038079003e01f403d8cb1183a337c0b385db18c1022e03f8079003e01ec6738c23196e059c2ed8c66801701e400f807b184232d467281670bb63192003c08d00f201ec0038655181d001e1ab841304520894113804d016a01bc00f807b019600b40a18b39000e022c2d985ad001616d408c812318e1050e0a181451469023618f850f011a13843ad8555087e1d4c33f862d0c4713d4311462d817202ac21d87190e9a1cb414d842917ad188e311837f1615136e35f86c30d761ae453b84da8a1f0c7c287808c8b9b0c04324459f82ce304a287c0b701560aa433f875a863f02342708b370ec90236336862d01190c1e3918b70811b023405b80b50cda0c7a0a6c07900fa034e59e80d316c608ec5b340d3847a08fc5d6408d89c201fc03c806f00fa01ec59f87530a1e19f437a875f0e3a04a43878b3b060e2e5c5e58b6917ca2f4c5c68227044a08a4067841306ae063c07a808d01a628d41e285cd01060532287c4e1167e143c38c80b7004212cc2a9859e8a1f13843a98b43016e02e4287875d0dda1d5c27e830f17d52d0e05c80b70a1a239259dc07d00f62f3459d8b98967f01e403e862509ee0bf413344e189c21d4e055800f03911b8e3718ba88e030c4c20a44e180fe2cdc3a98bef0e0213845fa470180fa2f3a35ec07900fa09843a986bd044a1c0259ecb65175609045e44b3b85ea2f8a59cc3c50ca52cde05c80b70a190e2627a8388966711cc2ea4735870a1cd42824b2f889e074a596c52706fa112c4c64b2b87aa074a3ebc4f707161f5a594c0e1013d2c9625b81ed0a092c8e584898c9643124c1454b1f861a0ab45714b1d8f8e10a43d8487783d621da58cc1bd09592c1e27789c495cb0c3c16a4a798562089417d4a5f8ae235ba357c28d0d5d295e27b84c2945b0e1422d48ed8b0a060a289c1d50a2503762b98586806f00dc06e435d879a0d74001488f808e116a436c31305660bda166c443059921ae27a84c8907b03f408081fe8b5305a40b18c0e87cb0f5c1b643c78ada13a41e3832b07ca297c29085a8878f19dc13e851f078d073e20d81ce8ecf1d9c10d82111a1d1d9e67a821519c512a625480ed09591d665fd8c4902ca31323a4c1eb11951bce44781eb1079198e33180c6829f068c2cb86f3029d1b5636a813d0262325239cc739027a04c464847398e922e2205fc739027a02fa3a4c13317b11ce65da813317090b66105820705b207820d8c2ff0305053e2cb814f01022c040d184ad08de11c4404418d831a04c40d8470d871a009c08a414f8b2e068c0a786f388b212b2378c35708260e422dac02d00c1053e0b485b5029e1c3422e846f08e21bc41fe86f3070a26da378c70d08ba11bc378471b815e030c21c470d8346) (ReplayFast.packedGroup 6 0xb1c16e868302c2015c02a8019001a0454237840485bb1c5c02a80590382015c00c800d05ba0ce408a86c50d291ce605e80ad054a002a23fc05900aa02f405682a508fe002a38cc05900aa31645b9821318b91b366318b77041e3172163c2c708de1b32387c115001d1b3634a81c1001a015c02a84050032089c0de81148ab72e1c1068b848913083c64342a181a62bcc09a81f88383006c00681c100b2015405680bd054207c400542a9887e11c439e412980b2015409441c180b2015405e80ad0552122438c870f00ae0a6c36682f1038205142ad8738838320fc05d80ad038e1c8c0e046cd80b2015405e80ad05521b3400544898e761224345873b0d272aec349474789ee35b239dc2f10e311cde08d8c788e5f13dc25340cf819e326a396c301013613e41354723860213dc4a3471d83ee1b4a387c70f0e3302f4056805900aa0aa4563471780b20154369470f80b61c3c178471184322f0a387c71115761c5a385c2b30562223237bc1fd059d1bd627a83850e6d1bb61bf8a4888af0e042398a830abd088e29b84731b7503fe07f84570cd905a625a866f06f6131a0b1c8771185051e111814702d2058c606407380e6292a1e3c4fd078d1ba623784628dc7356423046df86aa105a06bc4671a79033e6a684671aa103360668c75019e2ffa066c0d7019a301a20bc053082e382a228c451089e00aa07ac0f517f91b661b98ae08daf03bc21e46d58b9228a2365c87f09da2882364c44d02290f2651685410a090ab60a082ac85f317fc31982f90a5e0f22197c4b307210ab6156832e8cb7196c42185ec8d8f2dec09a8c408d8704cc5b646c189de275a35fc4e914fd1af60a48ab31cb11aee0d68ae28d73026408a46b586260fb2356cabd0aa2248a351c3d7165d1a8617f8a6e8d3713a4553469789da1b2a166c48d05991a362378ac48b6b165c58c40cb819616d21b3c41906cd1a262c988d481bf05e406f44d78a6614ec28384d7084615cc6c48e3700051a1e0978ada87df12441f742b98572291212ac35b04a91a060f981e68cfb1524460466d808a36a20c9c115008e173a027c04f03263992335c11302221d02333c37f08011856146820a87eb234c30a88c9119e0fd44574615915e11cc30a855e8cc70a6c52e465985260c2232bc11b0ca512061de8481077519562398dae8ca70c4c15986668c9b11c42b1464585661962321c2990c7b153418688870dd217c231bc48f02922a5a316c10d155d18ae25985048c2b154c467460d89e209ea2e6c4f1150d172627e8a268b7713d41eb8379080d138620e843c83f313840fc8c0487c312341f045b381d6071a09fc11b027d0b8e2d985ef0c220b8c41d85bb109e0a6c196830f10d116ee43088630b2a154c2af8459151916ce41982e3147e20ea1b8c49314a90b8e171855510c2130c262858108b2157a171c5430a761504430860910c5078617082e3051a078218bc4711b090226189884c806b00d41b88317011116ae186826c8b4704c40998b6a8a1f0dfc43544e1810207e463f82411919136e0c1803f0301022e03b808a87d30fa431b82f681bf037c01f809e827f043c09f85c90cb501a629980f0807700ec03444a18b22131224cc5491add04de09b8bc7043a33b2243c495062111e601380150229104e43c842910dd103e2188408880b2c442028c3f02762e2a202c135025e2de21f0c3c505a20f82127c059049d089e36a8226872313dc263436583b628ba1b0c22510d90d7e22e83ad08c10c96071809c863f13e4202430b8a8614d416f430985fe0d32127c1d5049d07860f0820685af00f40e442c981de0a1471e406181a204f4030427581d201aa12ac36508c1041e0828106849f0d7c30642438b56296a11eca850bd629a211dc499199908a646d8984844f33545d1813518ed085e477898e83f704d409d813d186907e60fc823f0476301a0fccc01047a3202079c0f3066105fe21180c8829b053410b8211175d0536671821d1779051636c86de826f084410b8bb8825304a46638217173904a610e8211173d02de05b86d6821304240ac40b7825208545ba400b816e002c37140b7843608741088bba816b06bc30a849c805f039c017408d861a297a03ec491094101be27a83851615003e23785ba80030004003c6530002001c007870f0d5a1d44245856f0d2e01e403d86dd0a920ac4037817f0c92173408682ff0d821c740d78aa304860232037c001000e1c3c36e85490ea2122c2b780b700fa0a4c03786c109da09f408e81eb0d9501be2a4800700021d44245856f0eb601bc3aa8643096613dc519407d8002003c35680b50156001c0e382ff0e1e1b7415885490ea2122c2b7807900fa04dc34c8261162619340f4810d090d04de05b800103461b7400080070e1e1b0411284ed0a921d44245856f00fa368c28d8d34816f00043af400f8002001c34b8751035202d405581610386007c00786dd022a043c62b4001800202e401180b7019104a610b821f18c502de05c802300020e645388001000e02dc0558079003e003c327824f08e616042c18b2d150204542dd8463074a0aa403c807d0042099c26d81f9029a01f416486bd043e33ba07ac23f047a3172003c0010172008c003839915760322003c1290d821d7c07a82fd0b2e02e405b87690a1a13f45ac80070b0d04a607a870f0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x313c5d0812d18e902764c6803f064a027420080b306d5232607a8c5a876b0ed42004821835e069c4104801919220040d7882090031e7c464880091ff1dc424987c691df26fc4cd83c51351236e56f80c681a707e409680d291ab27d43ec811b124522be457877091a710d425848cf8c0e162a2f2c5450bc917862b585e0919306a40d3897e915f1f1c0d6879e911f124c4e4488d8ade15c44a548878daa352a1eec11b19490f4e1a281b086db0f4c1b6435d8ae615f4001835d07b91b5e0e686d68ee719b40ae885d1c411db60428ace8e3f1db41898772828f051c38f487796e608345ba42d9851a0b62436c22f03cd167e4cd84291365051e0a3820f0b3d1c4622d806f02b108fe6178d03047e34da37ec7110dfa2ed41098cfc8e23344c3888cea90c7342c69f821917e50f7620483dc838702c406081c290bb0a4471745e58a860db2266c11b122d0d46076843a85070d441a585e505061332428c5730cbd210e1c581130b850ff61fe8734907f1244246849510310ff6037838509ea2bd44c6804107fa2c9404e80b301c60f0c6c7480d891e123440646a38d4606d2305c60b060e0b7241ec36308010c661b78318903b23fc480480b8e6a0e1459281ef07f90ed61b183b48ffb13a4145476f83d2043439a4769852e214202ac72d00aa02f23b2c3850e551d5e1c0847681cb09a44a6826a80d701ac353852b01c914160898111058d08c639a85050226044403782c682171cac118831e818703040614105824a388c082810a8e7b1cf440545318eae27f4298897c8977195459641958d9e065200dc4bb00351b3e25a86ce8af3112c55c408b8ada15e2029c05301151d7627a8b228ce315c4338475989d2246a3abc7fd0ede06bc40e4047802a0264023898c8ea7291c4fb47518bb2162a025c09700951d3e0de8b0101fa06c23a6c7271c85113e56585d687cb12e41c98373089e0f922c1c5810b06098a155c25705551d2e092889b089a117231bc4430c6d1d061e282e48ba713d42e9473d8916203235cc37d09f236b42ea8daf0896113435c898c8b530df4204459f8eb216a42cf8ca88e7711bc6d74207870a081a39cc859091a217237ac141010206c2215cd9708562c0225ec37b038108062598001161208042604453897a114a367c379149106fe13281bf05fa0d321adc041008a061a185c4b30d9e0d6c532420789ea1bd44358111061507862488aa8833f165c6b5412394921bd429a85430a7615040f080fb024603040cf82068e4f02c4062843a8d7f12cc2ab800109862a342be838b06f6299c369420194ca0804259838b0da51436101850c89c3137c27044c989920c2e58480010982150429d85350d7d081e25b82070615114e22985468993000426484c30e3b0e2c163471b80762c3c26445d3870a174c516471985020b6238bc30d13f11c3e1ba81c085bf0044050411f89b602840d840098aae0b7c1708203023e0022372c5730892151a018c03115f51b8e1c986d382b20b72368c88f08b91afe1e584608b370e0c2cd46bd850a135234ec443091e1af22f5c2730bd6221a1ecc1d316561ffc1ec8a088d2b25ec349c111005501f6277807c863b0c7406343ed936212444cc42f986260fb40a482f90ce51a46180868b8136060a16ac11b05a91a0e4988491125919b62cb81bd061119ae33985d6827f06a4236813e832720f40c946678fda124c47a460592be10a44b145a389d226d2250cdab08ba113402c40bf817e1284665813518e516460f588aa894302fc5ce405980b2061223fc47708c5114619181b0880b122c4c840bd860202f2032c0650d4e061a07fc2af0d7d003600680fe87fb003437143db801a11421e5c00d0cd90e26006866a867300342504307801a1d02164c00d05910b760068acc858f00342c8429f801a0f2a132c00d053d08c60068aec8383003456941b5801a2b5a0cac00d0711031e00680c6805700340154159801a35620a7c1ad0e0d04a60d3810f0dc9030e00680c30e3606d2083c32d04420a4c34c40eb89f2177205ec4f9013609a204fc1bd0361016e2b6856b138101660ca818680af037c0bc8115020236b202ac0eb0c09006e1008ac08033041c091400d813e003402d86930d15003604f80bd038216542af853700b6006c41f805900ae015400c800d08b6117408a82ff128e06f42e3800b025209940a785a307b502f602d8471013d006e0e0809f0b2a006a04fc09f0e4d02ee6858bf3041e349204fc09f00b5006e006801b017607c2056c4f50ccd027e02c80550036003404f81f10e71027e0e0883f07fa070404f80ad09ee02f4199874b143902f60e085970176016402a800a8177070417e883f001a006c36840ad8382165c41f805900aa003400d80ad05fa161c27b80bb0e3902b605e80ad00b20154006801b054a07c436940bb80b2015412c814c813f0b1c04f869d038206f402b805505da1a0c2378226813f1014348847f05ba070419c8405001a00640b0811500ae015405d809f0e3230dc5b983410262312a05dc10f1195027e00681c102c220fc05680bb01e2027a05dc01902c202ec0ac800d038200640b0811517fa02f402c8055003608c41308341060d1016006801902c21c3a183c759041e0c1a19cc00d0032058408a801b001e07da16ec2dd08fe006c00681c1107e050c0fb42dd82c2) (ReplayFast.packedGroup 6 0x281c2dd8a1c8143010c50e82f511a2289c050888309ee052a050c2f512ae39646cf80a08297067c28386d516b102de2748a2680871f4417a82ff12ae15c408688d10a92010c50b80b7140e27bc236825b029606044ec847f048213c4441425b89160b6c334834f03462ada0c0c14b13b20e1450e414b92ae15c435f40b7808604342e18dab08ee0e0450e404385ea04343e882ff0b2e06f458081810206096c0a58a0701ba170c6d5804307fe01942fb86c5016e0b4c336414b85ea0bfc0de8181028227bc5808443079e12344ec809b0296220a12dc10d05ea0bfc0de8b010b2e255c46882b10c6a18ec6c983a1057e0c8c0f48305069a29a412d888285eb123c4ec84ef12ae23441588901104e15c417a44db83d61732247c957144e123c441844f11a1123e41388d112ae0ac4513857105fa13e4274825105eb29fc08787d084a3124c2478a1712fe281a123c30d048d052e4688a2712ae0ac405086011b2629a2050c2b1044a29e417b8141060a19b40de82ff03021fc40c180e109b6165c45380a1143a049c4ab814b04a20bd40ad48a78cda06f417f81830b2e095c12dc25b13922872448c5490c511a4e27484ef133105160a286fc8bbf177c3f940f58b361a4a069c0d301ea2322242c0130909216e1638a4886b70d6c0f847498226056228acde111b90d763a4887e851f00541ae802904ef14ec299827709ae072c269877c84ef09dc102815d051e14540e5435d8d4e019c05980e91b820d72429c5530ac1210616a82ca8ff312cc2a98a650ff20314147839911c9204e3be81368d0b2c542d545d1821e06a42e844fb86260fa2165c99f05962672227c2970f190b2e45384b3134a113c42d8a5703d20b2c4d1867f12c21c14497444f934a0b2c453829703d6268c33f89610bd624ba165c2cb09f623cc227885b114e28bc2f68d5b121a2692227c4f709660b2c26087631346154c548830a84e30d8418982708597204c4b089a1114e268c4ce868505d2154c25988f309a6269415781fd05960c4c49742cb8a9e113c16548139342229c14d89a5133a12cc49787050f1a07a452b885a8f1b07ac090c69702422b723b5c5491155093e22585370a82088c532844d0a8a14f42af84630b02093c26c41ed83de07b4015471985d6155417845438a6a150c38c8b0281130224420471f8e3e1daa204c58108111dd60b181af0ed322840f5885286131654184409f8102027a382c29b0bd51a5627a88908b77026c2dd844910162c9434a46ff8b2e049a361c5490e651a1e23785d4848b1dfc112879683eb010412e81f4841b04947118011015e072206bc0d71a7d07ee14b829b0ee9035e06b8c92828b05140fd8245041a204c2338b86848b2ec42338b8483f71bfc10c82130e0904ee09d8245026a30e209ccae903f61b0c343813917051b0e0fd86c316e112266858d3f041a34920a2c14508ce32042448b888d8f0964151429585361da2123c295048d16ce2d98ad0841f34145f4820f1a3916ce363813b025e2e32192c5b301821e320a2c81319f102de19280b7028a087c10a812b170d012e089804a910f141c443465d896e1f5c32e4a55870214142604a4b88e6158a523c6d515cd0e5e3b1802b03de06521b6c39706d912de27b84b703da131a3ebc5410fae05621cec56f1b450e461c2839086e311b41b8436386c6073c1ce84008e77123c24a8a010e762752522c4f1106d28d62248a34947f0e144354a358ae628ec531471d8e3a14122d0cd5f15f909061be872b09c6109c2d040f597fa03d41208c68946715ac334425588f2095237ac5f30bda047470e824d0dea296a504c149118126c623c857882a7054c2f848df942e12444ec46db82261b6a46dc4fd111f15342f0483f89fa17821c3c37703820e1c08984628b430efc2d04457907e115a11dc23b1a11012e1c3804a8e23286c24889de88af1c4422b888e901b13f41fa470f86a61d9a04ac095139d0a7e387829e8d9336b436485d48bff17bc2ff8322881f0df4207434b886636ca164cdd70695062651882c903120c7a316c5330b0d0f6601488de864739643168a5a85bf11241ec411f823e0b7c19145e587261792401c43110051cf62b5827a8e1b1174368870d08b51c4641f873c8e030e14388445789162032111c22308ad048e1c2812280130aec00442018b1e080235fc4ef14f90ec62a68700837f02ac0df406587620192215c9b10d7d063e2cb842a80af00fc02b4073831e01ca0c9c1931b551c6638c82e687b305ac1ec88da93fb1eb44078767138927e614b824c85230a441a649f789ee1362428c30110a11b962b9864f08920b72282c5410a0a1182084c44902121b924e7c0110226016216fc2df08a1047e0de82ff023d2726261853b0b0d256e575800288a306f43a78450897b1f5c25e4391872214144ad49b187022a324c7c4e909de2042084c10903fd25fe2cb80dc8ecf11b46da414d829a36343b348d391a614aa00ec0a5003a099a313c03d1aee189a4bdc7c1078a1ec2409c6ff177e08345ea43ab8536204a123c24707562a124a6c7dd06110d661ac841685570104155494789de273a409c29710a916fe2df881b091a204a2dfc495091e27321fec5bf07f9234e41588d3039124fe27884ef10dd248e2748a209237208c2498a129203209c24a89d88db70e0c2e143258db6)) (q (ReplayFast.packedGroup 6 0xfd2136c26d0cf20d4c3b383e882130c2c13b8108861712940b0830b08fe1ad433c835313f911fe33f890286170c2c2d5896c861719ec1d486bb12d904262528161094e257c4cb84b30aa6165433f836508fe130c2628a57061615cc2c2858b14d61abc28a8108894f088c252c4930f62276c247c1a90c7d11fe24b8457141a11fc3f783130d6a19cc4c78811051613f45ab885d166111fe23f849708ae052417c861709fa241223fc47f1322088c4e6447f901e272c4eb890305f224ea23dcdc1039111d623a85930887157c38c856683db0e141fe81ed079110f6128829e88431e5c3c9822307d1107e1288476817302e423143ff85d2017a1f4c3e90f490fee1b284d887d30fa43bb829703de1e343c743e98f4e0fa433f802d0f4e1e8c1b289f687d31e8c3cc829b0f5200b44fb81e903de17ac3c741cb89da072a1edc4b306150f3e1898a88858f172c23885cf0892162c0aa86a90b261a940b785fd0b8e03f42d886d10c9e15cc111874706f60b1c25f8439038210fc05885390aa61554105886c879b154c21f4397835e1a121b6c4b906d90e461c0865c812b0c0404a41bf8b2e06fa1bfc06f1015048e530812286f300e4469428f8ade18da100c557040107862b581e0837f02bc0df42338ae60a3c11943658ff219bc27b8b0884ef06b43424153805a23f43c4805b02a609dc1b2837906fe1fb408780db072220ea06dc00301b50e462a4860d03d623821bfc05510760dfc46c437991b20de402a883b06ff113c47d43798cce11c42e943658f12054c13b82eb10a623e213bc54900b616542c988e911ea06bc383861104ee0a2c103866684ef13a447d41538f12152402d88f109de054c2ca859311d223d40d784910cc5054e47884ef0f12016c0a987ed021e125453f82b111b1054e4788153107607ac13b843f062e11c42da871884ef13bc47a84910ce223620a9c4f70ec61c6c13b8746805b26dc0a988f7005a25943b5805b0c9a0ba42b189ad08d61afc593899501d607cc43085911a050d3e32282ca82a726e4499831311560abc4dc88410f4100b601689b911ee0a6c51b89b4805b0d3c01641078536054a016c5a3135a22ac3b589b900b624cc186802d100a0d942488995020e218414c83698c7a0b2a1b2c9b90ed602321a7c9b705a3155421f42cd85a20b32185c55306161312196c8c3065a23121a2c31303110cb611188a886570f140a48e59156a17b2191c37d086211bc40184091be612aa18fc6cf072d0bde4a889310446253a17ac999125a216422788a4855b250c3cb811b11cd09c627e85de84cf13344f3425f8a921f040f28a5284a311cc12887b108de11ac0f78b1d0f8e1f54277849114e909461288473040e1f32128c4730f9a11cc23788ff04a20d4c0f785490faa15b4425425188e611bc3e3846b104a1ec4123c9130085088622481ff0b8628ec4aa41ef8f0e1e0c1118780811b0a6c04641ed808a02e20f2c97b0fa9072e1128246837312d426341b3909a22241868854833f22040f588cc81db0acc332852101d9065644d8a9d08c1041644d8a9d0209062611280670c3906161828658817b00fc07e8175022900c6180809b006202f20c0c54906c9054e18684fd0a9a1baa085c77b03d61e0a080c2a303e60eac1ae82f119e903b62768225056613ea06cc0d9043e086c5dc40d997ba08746804061809a372403040d1809a03446e4803300c102e608a810108b5019e27e857705ee0fa41d0852500cd02ae2ca847a80cf19ec2eb4031830a088429f402f9ab629ca001c53b108e015427b86cf14ae13041bf80030e120fec353815d0a36062a001c57f0006019c01780b101b2099a001c5730a7614cc0018d8907861084268877d0395000e018800280ab01542f483010d1603f403d819500aa17a4180868b01fa01ec36781ec80ab01540558029004e00541bc810b09c612941b4845a8157015404d830109ee1d9421784a71cc20f3202ac0ab0d6602e4367805481730c7c076815280ab188c02a80ab0d662b241e14055815607b402a40ab815606041c840ab80fe02ac05c816b02a506063678301072e06042f480fd0d15060627b81b300da060434c829d067e0d141a08265031214cc29d81cb160a158420f84d10da906060dc809b0d9e0e5c3a781ef0ec613dc0f280c502a60f0c1ed815703fd054e18f84e306fe10f2021c04312ad052e2cc81188087010c51441078296043472c85ed0bde3874308810704bd052e04d83010bd206140d182ac816f39643b78272808723440a58043131202dc14c88828297010c4c4830d065a0ea40a940b78086262418680b70602052c0a983a907422b8c0d1832282a719ec0218989061a054a0a5c04313120c342f68d5b02a502de0218989061a234441381290fa1010e4ab814b143a09c427b82fd033e209c12885710086247c51480b70301067e4688a29144e010c48f85490296287427b85710eb6172428384e916b206040cf88df142e16ec2458a0685a7153c18986e0848313c412042718a92234212dc38509ea132428b8a3e848328bc0f585f3023a27e20c0c54f062617242c6414b9106010c48f8a2712ae28a436a80a18a9e09c2021c043016e0284441895711a239642f68d5b0be60cac5148a270daa08942fd40a18142285c05b804312ae0bd446882b10ae21d6c53f848b11be) (q (ReplayFast.packedGroup 6 0x83c38f80bb08da207a058c56300ba04ec2ca80af007a141c40940af8e061f7202ec05d0b2a158c2af8a6b0aa60824242845c80271c0c009405d801600f62ca8563014a083458783a5075e00f416b8703044635dc05880af01ce082c02e85630416009407c8595064e0d3406782fd045e02e4244823b05ee014c3e28313023607e443d40b982c6042c0d485088157118c03ac039017100962da80cb004a042407c8563002216542dc8051095212b41a0833d015604243a587030e5e073c21c80c500e902ae3ef870c80eb082c0a285170bb60aa2012c595004a12b2034c0f7090a0822022c1370fba0362012c223055206f406583410ac6165455d8379090a1044104800a8027082c062819a8023165400880750026189c231401380ea158c2ca80cb01f2004408b804503de04e419e80130e061a2427a812706c60542009c075019601140f785630b2a03e4008811702720d04034815f0d0e004c012407580d200440af80cb0b2a0de41e4856301f2045c02281ef0646004c05f8341004b222c08d816d1901004e2c88832802303e402281ef065a11b42b18011119e004c01280ab00ea01a402281ef01f2158c0718831105e195c41c40e380d207cc07c804503de11b42b180e3017e1bcc0cf811b0ca62262071c069019601140f78563068237cc37e8287054101d60658069008a07bc07c85630272038c19a834100ea16cc14b812c802700440c980cb014a03e402281ef065a11b4034859505fe02ac09281f30e06061c1a08d77002608ac57988348023009417f80eb014a04940c38059002235da092c52b030636b2075c06901f201140f7832d08da009405581f30ac60bfc08280c1017e1c8437940c181f2032c0f7832d08da0d04431402581f2032c02281ef065a11b40348563004a226c242840b0792030407583410386081437e40eb88da02fc28486f303521cda060c12f0a55009607c804503de0cb42368563004a083405b8c6f194604ac66e40b781f2032c0f7832d08da158c1a081c300da35dc35b8488804b03e4065804503de0cb423680690ac6009409c83770baa118c1a08d7f07320e1406b81f317e608646854025824a388c01285170182081405d406981f201140f78069065a11b45aa80ea80d31654034855e808b16540228803016e01142b18595019603e408b819104ea054439883f90fd106462dc8044816f01142dc8191008a10bc05b41918b6a011208bc1170959057e2e981f282a306440a8846702bd03a614387dd04c501160d280e9090a077c38080450791077e0d280e9090a158c44d81df02120ddc208821104261d8407580bf03d60b8a109c1df07d1084607c80cb0ac60d040e18d7f040a0e640a241a58b2a0bfc0d2802d03bf16543ef8dac83070294415859d15fa060a0d5c5950fd1038e0f98c4318be046c37940ab85fe165409380ab01c50696093853d145905b614b883282cb2a943d687c30f761d043e5413b8b2a1c0a097c0390d9101c609c834100e104b64178831062620e2084cb0f0a56118a038c0710df903e616585950abe154c11189e881ef18544a640f38016185418440e98b2a1cfa071c06b0321034614b876c819716542b340b784aa0e62043c719087d020e72c82f680ef368c21281a308d6061c2318081063101ce14d879a80e301cc09d8071025e156a03acc91025a2f62039c6cd10ee08641098c5880e304ec3774061852e2a6202ec05d0422086c667405d999208546634053922a088c47a404f84e60bda026c4f901360ddc4c64005892615342b58497016e0f8c27784290212087c27f8501009a1afc14784150c52198416d83b11b4611b418a830d0c5e38741a481ab03be013c21b800502820bcc0b2807300ea0fbc2208445077e0f440e8805d0b821c543a28a4b0dcd001624980b709de10a42a683e3043e13fc280856b009a1afc20a83b11b4611b418a82db069206ac0ef83470c5218bc235800507e205b41b786df021a03cc234844108bd001624980b709de10a424b854d07c6042410f84ff0a0215ac02686bf082a0ec46d1846d062a198470e82db069206ac0ef804f0c5218bc186827b02c2020c042808700c20014038805300ea119403b84e5173608dc6614077993e08dc5c8407588d20d6413c40538ad614042a6852f056a11a436f805305c901c622382b701f1013e0b08071010a059466284e51942001602783310bc6001407b807505f501c61f183f1186203442818bf0809b02dc1f184ef0852087c28084ff092e15342498109169e013456a849f06a2190420d84190c662d045a4826f06ae16bc378404d892e06a40d581a5009a106c20c8b4116920d5c03b8416809b10ec30c80e901c62c5c5288a6d009a032c2d68070843f124c2a684970fe6178433b85a70a3a2d5c5a7841d087603a410f8a50821313f42f08b570e9a2d3a05bc2f9021202dc13b8673061729cc51042f9821202dc249854d05f213a427e8a730bc219cc2a4863304de22fa17cc109016e124c18589ff029209bc17c8ab10c2e18cc3ac830d0a2219044c188eb09350c2e2b583f50f9615241b84109816e04245108a730cf20d4c3b387cc821302dc0848655005909de319826f140102de05b82230212091c05b426d821a0dfa05bc26d061a0c4c05b867314e625a447d867f137d02de08485ef016e124c1f481a90c7e) (ReplayFast.packedGroup 6 0x25a42c285810afa197c42780610f1a2492046c585016215f401684f50b02197c04680d109221254067885f0fb60b1c39c40cf8b0a02c42be802d011a034424880cf09ea160432f812b03d6021c0a340d18b0a16042be802d0cbe13d417a408d819e16142be802d0256160432f84f50a92139c02d83110752018404687070346052406882f4829316142c0857d0cbe2112068c54909ce161402d827d023a07ac068824d0d86020408681870fe9051e42f83ed12c6072c34141458236250456585b682770b541f4412b828a04ac09d8147005a23ec43282af145e26ec2f685f907d202c416583650236154437b83da828f0fd4095c12b09fa033e067814589ee00b2095c3e9028a04ec2c285810afa00b4095865f019e0f3c189867507820d3a0a2c13b0162002c2c285810afa139c016865f09ea11c402d88d9112a21143418180827719fc05840cf938222cc49c844f10d102c64e182cb016225ac49b8107137d03262778486816324dc0588867028a22c2058c9b7019226cc0678143020a15cc05840c9937e270c0678809092622c42a480c90ce629cc16540cf926e04ec4d988b1028e26fc4db80551336033c27e89c2828f219c0a2c44f137d04ee45889370b2e1ca44df89c3089e219c4db8851020a26a44cd88ef0186039c2468305078d039e082859710a21d1c33682ab01cd04e62a783130bfe19aa09bc4770941013e0b1804f065904ce1428290825f0df4201412d97da327c0988cda8257054c4454087810e0c5a092c9e90086088c165411789e207ac338410986f606e200cc4d314620062082c003028500ee01d8b0f098d03e627a8af881ef276c4378225127903ce14b829b10ad03be2ab8aff0a1a1342067c4ef092210a406740e98f2a03a2075c28d0502018a073c4f70006256a068c1eb01a1038e087892881bb283c4d582231405035e27881ad01ad03662a7840c816f032c3e381ef0a921f5406c87b109d612442b68311073e037420f8dab021a02da06ec7d501961f1c06c87b1092213ac0f7825f0f6d03663e687d503de037402a80d881bb07b412883e8819f19c4448865104361472065c7d90faa13f406e87b101961dc424a81ef09d6152444787b68197033c3cf85970f9a032c428844903fe07bc3bf87d5028210841228a790c06047426d40cb81ba032a061c5970186114206ec0dd008618ac3e640df81362c0206ec7cd03d2038c06f85f30bda364c08e8e1d0f2e1f5427480cf0f3e165c0f7854901d60bf413684f701ba039a075c1ef05621f54067879f0efe091434b8a7915e2092c149830502ce19b43b840df83d2037c0f740e383d207bc47080cf0f3e038c17e84f701d6000c37f40eb83de033c3cf859701ba1f54274854901cf2b0c07340e381c61e5a073c73d0fb1038e3bf85e70faa07a414b869681bf09cc21040d98efe113c21040cf819e1f62018c10d0061033e067879681af2c8455540cf83de0c34158823d0efe1c140f480430f9a0cbc1c083e881971edc3ea87d90f621f040f282cc819315b43fe40c188de0a7a05fc471001502ee239800a80d70bfc6b5806b07fd02e618d831c816f07bc72c84208107020c19640b1926e266c4d48809138626fc0a483e0815f0994010407594461cb2038c4f9008d01b6504889c804327cc135401f8042007c0224069923a284c5008a2505a6254a02eca3903ed014e1ec80e4808b00ac5408114807b20044574025862229fc1cf82b1058a07ac426401392462c4c02a8a5880232af435689f4801706ac01e85950ac629ac22e86d100160b5c3f8847b0d41002e02e8563019603e40088025007a014c2ca855f0aa60114535845d0222043417f862d09ce1b442a58533020a0dd4009839b00d2002c07981fd050e0b640b780df04c207fc50680cf018215240368071103a1cca038c2af058617b42fc82cf1a16119c683406d83d61bcc0cf8313109101a601e859514d61b4417f855f0c5a14d429c8053004a00440658563068202bc0778649087607340e0825303cd004e01e859505fe157c31685530a6a14e429980530196158c24083bb018a02cc6bd801303ce1ac4005405d8ac6014c2ca855f0aa600b4022c2230212141c3be804480a700f417f859500a6017422d84bf0b8901762ca87de80a716543f48595009207dc0ea803d03e60bfc2af862d04b22b642ca803d03e60f640088049071a1c0c2af853305fe18b412c825d03ee07542b180f9020a01b423e83a5075e02cc11a80d7042a33446128c8b1a4a3484691813307ce1eba01ec03d035616542af8a6b0a6611742428411081612fc2ee403d8b2a00f4029846308f201d41f487030771014e01e8463007a01d407c8563113601742ca870300a6088c283877d07ba054a029c07101f2158c44d819300ba01a408680250022115c55280bb08da014c4a38a8e80d316542b1870300d101c6065848508f203e42b1889b004a16541a081c31afe081438180c90289017601280f90ac60cb42368ca302361f8c0d48cdd016e030201ec0250022032c0c9845701f216542b1803d00ba02bc058822300a201c4086833b09ce283405c80bf065a11b405d40bf8a92076c47140b9941a115c0f78621084101c601e85630b2a032c008805d015e0d040588383165203e40c9813b0446009419980b900e20dbc0f7854902c902e6303889b028e)))) (q (q (ReplayFast.packedGroup 6 0x2540288d6100ea00660288343067e0f4c08186f8802b0024128800306fa292c21880270032121422a801505fa13e421881d306ce039200ac0090862292c001801504a100661be80090862292c001801904a1009e20880198b8600560138016800700242188a4b09f20df45858433085a02e4213868f096e0dfc00180550fae36b4235831f0dda141c07d80fd0a861bec2c586d51482285c6a08b570a321092004c37d002a13e42d480a500120ed406883b68013002400a84f90b520df400c80d4804f208c4658a130ba2254a00cc0a501dd00262ab8913002a13e42d4809301320df458580d50e5615cc2e184490caa1b641ea86a3057200ac07d879d00320bc405d800880330bf405c8d6105c20b9c1a187850b0500561be80150ae6193c2e184490caa016c00c891307ca0ae407a801b8df6170c2ba887d021a232c48d8024803300641be80150892170c00d84f5021203e405680bd07aa184a00dc0150caa287200cc25b03e5005600a8039020e006400d8913015a0f0c06280270c360f0c0e68a46804f13d4037837d0d2a1cd4282809c803700e41be80ef004e0df40978079002a10042c0857d090600e4083801900360ef41db81f504a20e540278461007e37cc0258d8701bd013e235801b0aae01e443e805b002e15bc2a0815909a6025c04781010aea080c52080b9054a0d3413d82db0346364c1a9849d009d009e0838a1c802b005427a8168802b00e41be801501de100200ac10b0896041c1be857d07ee287400a802700461794305410b80720df420180ef9b120eda01cc10700b60df405285a901f2100c2738585077e00e41be80a508060dac6c480f901de287201cc0a5002e02cc0e4803908c215d422089cf1482293a083c37d1666149c2258107007202940e48a050805041e239837d077903fe0f982a3021607ec67f401986fa006429384730aaa14f42a28a9f08021604381850681bf07cc1ae8106814f244c080401980320df405383b71b1202b408040a7814a03e408040198032029c01c84df0391029e00c837d077a0edc22a8d890846029c200812f0906135c2c08079007e37cc26581330a160c1c15c86e280330df423085790a6e14f42a08545153e04bc05283b702fe0e542678e3700321d0a06ec8bd021e205a068c37d074e20f205dc44901761d42067ca25144227ac52188da8097012c1c486d2819716a420383b307e5011e0de859705fa13e406f811901361a444bf80470b4a07dc07240bb833a07fa00bc017001902c60bc898c802f02c41118017016202ec4bb4017802e02c404288be80d70dec1c581b4802f034400680b1019601ac06e801713fe243c0a289e0802f03743df80170ef203fc55f878a802f005c11c80cf0f5601543dd40cf8ef2005c1f187bf0f6613ac06e8549065202c427e81e10f72164c23880ff0f7611d43918703019d03fe06882d10161034606580dd154a034407f84e913fd03fe2a486611ab627fc53989e081a3005c06888730ea6026c27c80b109760032068c0cb01ba07ac38289448197003411180b08183166c06040b1940202c427b80430b1e0032058c8751296282c22788c0802f005c05880cb010a1eea035c5550151005e00b806b010e02c200bc8c101ba01ac4bc881b021e069c00b894a8163037406880b100d6249c3fd800512dd02c606880ff0fce02c444b40ff81a203fc3fb80dd102a04a614d863c81ff03740d680ff09ce13a44a4868505620c34094819703d2278426c87bc81ff15242b58b210c22053a068c32d00d60bdc4ba881901ba0c3409487b8810b088c006406b810a19fc03540b19172001406e40858162252c44680851036230433e80b7021e39641cf80c9139a041450040b193f6252c40d80dd000a278a042c0dd016202142df805b0019021643a84f10cfa1cf46c98085118102c643a84f1118219f4520873d1b26021656e894a80d7018450080611182244440d806b10ea0904021808514c22732035c0dd00c201ac4e684ef0b7e13dc4608911055e19f439e8d93057e07a426c804280d709b406e856b00c204145208911118203fc50540618176003202dc3230d0d01264ae84fd12b100b627c809b07ae0dcc203400d8162003405f80b1005a259c02d8049016201842aa82cb11f20abc187813a80c302c421f800c80b726f402d8061025602c202dc0b105a20032024c0b1115a00b61e6800d82920034016889f05960fa40d780490d0a2252024c00d116500b6068800d02920184058859511662254165800500d61f92006c0d10162016c006896705d22c9c00680b100b6259c49a82b105960fa42ca814900c235ac403810f05821c3c2fa400d80b600b405880d10aaa018433f84d90966128c389804914c22c2438d81b5086e18140c582dd001a051a02dc05b02a224d202dc1490a920344030805b005a136425984a300922984584829b0dca054c1f48a8b0c220a2c248840482a72984349415182a207a4030829b005a13641b489bc82a309cc2f7861102920a6c54583e88293034419689af00c200b425184d909660e141c5837b03d2264c37284ef134e123433882f6828f114c12740d181620344030812b87f600b2083cbb7199a04c464240d191f226f416583e90cae24d2067c69f0465023614c8b0c80c30184095889f112a0fd4459810705950186016812b011a) (q (ReplayFast.packedGroup 6 0xfd401a80170066006450c848b1456004c4ac82fd1526152439e83111b260e8472c8009021a276c2148076807f2c4c0828922807320a44ac8039145500d60198a93006a006450c83f513e2152401e89db0d7e11b405b403d8006003201ac959145620a401a8a19007300144f84035905200cc4ac8573028603c449189db092a02dc07183f48067005401a8a59006606f44ac83f50562221401c830503d60a5c37a8a68807300d452c8033037a25641fa82b1110a19b41498de103d629a42f9811d049a02040d8800d15fa162201ac0351432122c248801713b600a62248028806b0fd4442811712b100ce414895907ea0ac42a48a93016e043c160839f0192276c1fe8385090a102c43540318a92035a016c80d11ad00ae2248016805328b40018476804f170c00b402383a6005a010c58b002d007e03584528033165c0b580190286015442880210186039c353802304ae05743b98e210636007a011c019028614ec52b4021803205ac1c8401f9c861ffa00dce4309a100662da846f017e26da00ac01900360054010401b9196254c41180b7021e39646c9892300321524512873d0e7626da00cc953119602dc00d80150032261200dc0271045005600a8a248033007c00c801b12a6232c1588a2500460b042f68d5b061627aa00cc0b70036284c4ea849113d611b400c40278562043c16085f506a6284c3b389ea8047026c180810d000604da010c9850036007e43f88cb1442113c4a9401b92a628945108575008e275400d8017014627aa00dca2105fe06f44658139123a1d543ff801b003e19b40df829d05bd007e05c8435136d006e06280b305bd00664ea8429144a288413889ea802b0ca41148015065208a473340159442183c6ad85d70a9a27aa008c971010a25ca004c2731cb207a40184003801211cc005800305d6002423985270a6e1592004c247001200440018015016d0046008858110050046343840f007e11bc36480098d1a081c004837d00221184226800300320bfc02c809b0aea1b2c03440118006081c00c800300220bb400d84f903e60d74681401b80060df40ca82ed192e351c194802902260584004834b03922f84019818d0162335a00cc321005900461be80090032004458583870b521d74089846b0222109c015800300360c04029401b8aea21f4512802705ee1c2c50c8917068a21e2008c1130006161427c80110046189400f40118032002427c822b09ea36642ba84e702260434001837d032a005c1c3843d08d60044512801b00421b842f88da1010500860d18217011200841a0823e804302240fc8267091628ca00dc4f909ea000c00485850b02139c088864711da00845778515042d0066001837d032a00240ba817902fa0064273858109ea008418282170342006a010c575002e004451286e105ee0cb450c8139122d0066089811100f200ac21e83870e92000c15e802100320c8425c8d91066e221a010c009013605f4235817902ea01e4001837d032a00842bd80350a8e1aac28284b9080215d443e8507084e1b540138267194900d60bc8175012201e4001837d032a15640d0839306da031c001802d05da018c07586bc805b0bbc10b8d428043161c0d0801b05de2c9a00cc0790222026c3a4817d02f2000c15e832100320bb41414019800600242bd85470ab2244c2ba887d019d0056465891d142627ac09f88228013002448980151b5e11bc1288a21142627ac411891b091e289200acdaf08de15cc1be80150e5600b40a5401586fa170c2c5864f0db600241f2811100560e244898003002a393c42e8289051a134c29c8680802b00546d7858b02aa0df42e180bd02ee05bc0b080091226094400188cf07c6006c2c08409019600641d3812d004200e40668c09193a0d5401a4039855a2354189891c8043326c66c813117d1006e17682c8802b029c004c37d143a143c10382208007000c00d8015001219540804009802a000c004801b08660df4010810113622ccc2398a4d00721c0c2c0898c80730df401080150036000c0808473015626c41dc40218036008411182f10245008600b856f0006002400d82a3086210cc213810103e62ccc29384730222044c22581c901fe00840d1805702f627740e3804503321d0c0ee887d054200e40cf81630ed22124245830d1662368a01cc1f3176e342c09a8c848043000c0048431003610cc0808b3308e603fc08981c903e600846668bb7027a342a010c2a302c61dd466e8cd308da0a5200dc003001210c41be8a4b002a006c22d85d51b5e008417f818303e602dc1ae8bb71a1604d409e8c8513ba3332010c10d1482005c2b781f30d9602dc1ae86c31a160cb423688bc8037292c00a8003001210c4213846b00361b2c2ba8021004f005c245856f08490086196816305ee290c338401b80121374001801503e6292c218837d0ae6193c2e1844900420ae400d83e5009500865258a1d002b0df42878015147601043ae401580de000c1be851710b5000e00484310006005426e847305e2017c0a582f1038a00f466b401586fa17546d7804d0029000e1be84f916160bf4001845b0a7a3584013809b070e00841a185a107a5009e00186b8802b01c4364400384a2002426e8003002a009c016c09b05fa13e41be8b0b085a170c01686db0b1604440aa80af0055009e04d82fd09f2) (ReplayFast.packedGroup 6 0x3c2c2817702e6131c1c080b7020600dc01f400f801600d40a0801b005a24fc00180250076008c08680b7001e004a011c027030e187c011403b80160054012803502de01ac3ab80268047005453d8022806f00ec00a4025801600ac012807508b5009601a800b020602dc00d800302820054016802f004a068c0dd816f02e2008c0138af5046a0194062822f054e034c4448b1f1099009600d8003006a00b42a48009152624fc01b8187021a116402183ab054601a40128d3907d630aa021c00305e100de08180b70036000c01b8175007f0bc4362403580160082017c66f005d003e0078086805f0054005802f00e2009a017c00b005628e40f4801b002a00c449f805700060434088802f079612fc36387190756248454980171a7234a40ba80f70f2230ac1f586c2806301ec02c402f802a2954006401b802a081c0058057002a0e1401585bd00060c0c093801b07be02f4010401b80061662005ca590015006645e89e70062205a005c00b00322574014848d002a222446b89df046207a413985f3023a0a6434b80088033002c04088d68017002c00d8019128622742a685490092178200cc56f00060c3403b87170a92006200dc00b10e2213441b85490e2d002e001801500521234005887110de21340d988370a9a08c42f882b103d21c92005c029091a005400582071279002e00580198c8622f2007c92904860c34388400b85620c3411e4003801e00b4004800f000600ac02b80010016010c00c802905fe06f40b58055057203041ad807e803313a42a48a930049003e00180570002050c00a40038002000c007804f003200fc2a480090052236c000800f003200a4004804f0b2e002c416895d0656005406d89de801f003c0008003111220dc005884d1cb217b40178008801f003c021801b001200b401a81e90c560d7201ac001037a000c2cb800b058a17b46ad8e1d006a29cc4ae4035856201e4090401b8036001449e400f800200a42b7800b00b61524012800f0001006e24684f30ade0004005804b0059000e0018871000a250a001c8bd0002002c00c803f005224a44a14001801a000c01a800100862c4c044800900ba2a4c01685490622198404283a10c620f146aa801a806b0004015800d0006022c49f8009005a00d408684610702005201ac0351526020a045c00d008602263478014810729fc01a8711010e0b0427e85ed0112356c041408981b20504010408785ee124449e4051927e00a441f401f865a235c45e800904e20144006846b005636ea000c087002a13dc01684f50012022c034857d09ce010c0448a930aae15240128081021a29dc03580270002007c215408b80d21244044c32d05ee113c43c4087802a010c2c784b3007600f4021858f0b3e10dc0c58200810b277c4e38907076224f2041ca731215018e03189de8103222408b895c80f3061457840058012113c002401380262a4c03c407f885626da03cc54912520c4442682f712560ea4556404d809a0cb203bc8bd002221c414c849880d321bc45b844f1279016603f8058808f1c743eb804680c710a450d405580aa02dc2cb84af095a137417682c905fe018c2728a9d002d018e36285d9004101566f081b705da018c0ce80208037242c43889f506c2250a007c00b09e21f84426869d10e1002e006810d0b2e1ba4237800f00aa006c00584b0803701a405f80b7037a006c00480b70a9213f427480dd0a9a00a42f04069817e016a00dc8d7021e20b2005c07500d2154c21f800d00060e8c393800b0a82006a005c00d00d201d41d683a30016154c21f8003075e0d7c54d8079083a1354289807680f301a403a8553001a10fc00183ad06be0d4400583af082201de2988ccd043a2e9a03ac01500e30e04006406980d2010a037c125143e231c3e48981055e046c572406980da01a400680030702002c21389d31422287c4c084ef092215ac3e488c7035e15246d1406d88e60032035c02b08b901a6006838100d2231c50e82a9021a02fc4c0865b143d01a60068381143a02a4033c5551231017e05f808680bb122c24689d080b7013c016c837000b00b400240238056008a00bc1ff002d01660e8801680af15cc00b40558032063a029c48b0739013e02788ca80a30f14166404f807a22dc46b804f065a124421488bd016e11b401685de809f1b74022c39100190016004889d11ae028444980430012227400a855711ae013c4518005008a28d421540458012227400a82970f2229142b8801700a201142968189060a014c01487eb0cc201b42b440538b2e0bfc3368de104fe114405280e102b6049c08f4045811612340224051913a1484291869b0c72192c0a0806d071e1fac04f8248800b002444e8015052e235c3c88a450ae20cb40028017091608b453b83bf116e000c3158d8f03d21b5c2708b1b1ac500160028008809f0234186851f0a520622026c429116d0016196889d11ae013400287ea809b1e4446b802d113a01344498043002a210c32784490ae6182415c82bb00d607c419c404d85660c4c03380ec809715240124005800a22f2023c4bd08b5011601e88b6805300f42df844900520054020c589001900a600a8a41005228f201cc1d900b900d615882af11cd00ce0ab8016801327c4004898b145604a44ac40098066002450c800d0ebe0e4400a40098072))) (q (ReplayFast.packedGroup 4 0x275c50a8017119a002c3608429035e1524029806b0012001a00ac0250ad6005400e8019003e152435f4015804a005419688b50536124405a4015804a0054013c29b004d00562a4856b035e0e5c03e893a802300440064003802a000a009c0130005009e31e82f6800b001403940018abe0002012c5930001008e2aa8000804311cc000401f800a25b200ec00512f9006e002879a803300144504017800a261a00ac55d0001004e00282ea8023088c000400f800a0042001c0050005001e01580070da201ac08a80fd00410026000806d00020014221802b0062044400980090602044c007829f0019003e00080050b02003c2a985550e3203a43a5814d03ae00745638325044e1f4a007c5810056015c01c800e80271d8c023400f83c609a405e8016801700140f9819f01e60a8c67e400980be0002003c06d000100160308000800700040068473044615946bc806f00cd00060008007002a0114004800310aa00144954009802a0024005802b0081002600780290036002c0158015127e0024026841300c6167c2a4856b07020c4422d83a904a220844844009802a003c014801b0012007c45b400980362a4c00c8009001e1524009854d00a10066007801910e1004e00788891436035c416400f801600bc00a802b0062000c01a80330e3a) (q (ReplayFast.packedGroup 1 0x94001800f0f6a27144f688bb13ca2c1c248856b0a9206bc331400380061f3c00d80050c7a1082001c025000611b400e80271429000e0128003002a) (ReplayFast.packedGroup 0 0x6004c011800d00420002001c03d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21369 : (runProg 6 (evenMask 217) (s21369,get4 s21369 0) p21369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h84 h90 h93 h106 h107 h110 h111 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s21369 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4989 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R Z5826 u50 50) u60 60),Z958,Z958⟩,⟨(R Z1971 u110 110),Z6903,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3593⟩,⟨⟨Z247,(R (R Z5302 u50 50) u127 127),Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z6132 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2319 u47 47),Z7204,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u65 Z422 65),Z5457,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),Z6464,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2834 56),Z7521,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4400 u50 50) u93 93)⟩,⟨⟨(R Z701 u110 110),(R (R Z5638 u50 50) u51 51),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1752 106),Z6748,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u126 Z3201 126),(R (R (R Z4787 u36 36) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5040 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3647⟩,⟨⟨Z296,(R (R Z5346 u50 50) u90 90),Z296,Z296⟩,⟨(R Z1229 u84 84),Z6220,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2480 u64 64),(R (R Z7284 u47 47) u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z540 u76 76),(R (R Z5505 u117 117) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6544 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2935 57),(R (R Z7620 u47 47) u111 111),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4486 u36 36)⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5676 u36 36) u107 107) u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1817 u107 107),Z6782,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3325,(R (R (R Z4843 u36 36) u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5220 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z5984,Z1088,Z1088⟩,⟨Z2083,Z7044,Z2083,Z2083⟩,Z3759⟩,⟨⟨(R u71 Z330 71),(R (R Z5395 u60 60) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6296,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7369,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4248 u60 60)⟩,⟨⟨Z599,(R (R (R Z5555 u93 93) u107 107) u117 117),Z599,Z599⟩,⟨Z1649,(R (R Z6641 u47 47) u111 111),Z1649,Z1649⟩,⟨(R u121 Z2961 121),(R (R Z7731 u47 47) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4630 u51 51)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5704 u36 36) u117 117) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1873,Z6813,Z1873,Z1873⟩,Z3390,(R (R Z4881 u60 60) u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5252 u36 36) u50 50),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1123,Z6060,Z1123,Z1123⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7095,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3873⟩,⟨⟨(R u71 Z363 71),(R Z5424 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z6368,Z1390,Z1390⟩,⟨Z2735,Z7490,Z2735,Z2735⟩,(R Z4322 u36 36)⟩,⟨⟨Z652,(R (R Z5589 u36 36) u107 107),Z652,Z652⟩,⟨(R u65 Z1695 65),Z6716,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3119 u116 116) u122 122),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5790 u50 50) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R (R (R Z6845 u28 28) u47 47) u111 111),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3519,(R Z4935 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5000 u36 36) u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R (R Z5831 u51 51) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1976 u110 110),(R (R Z6914 u47 47) u111 111),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3610⟩,⟨⟨Z269,(R (R Z5312 u60 60) u127 127),Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R Z6160 u47 47) u111 111),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2347 u111 111),(R Z7217 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u65 Z430 65),(R (R Z5477 u107 107) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1555,(R (R Z6484 u47 47) u111 111),Z1555,Z1555⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7558 u47 47) u111 111),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z705,(R (R Z5645 u51 51) u60 60),Z705,Z705⟩,⟨Z1757,Z6753,Z1757,Z1757⟩,Z3229,(R (R Z4801 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5052 u60 60) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,(R (R (R Z5868 u51 51) u60 60) u127 127),Z1041,Z1041⟩,⟨(R u56 Z2044 56),Z6978,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3675⟩,⟨⟨(R u7 Z317 7),(R (R Z5356 u36 36) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6240,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7294,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z4092⟩,⟨⟨(R Z545 u107 107),(R (R Z5517 u93 93) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,⟨(R u57 Z2941 57),(R Z7633 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4508 u36 36) u60 60)⟩,⟨⟨Z771,(R (R Z5685 u36 36) u60 60),Z771,Z771⟩,⟨Z1851,Z6793,Z1851,Z1851⟩,Z3341,(R (R (R Z4848 u36 36) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5229 u50 50) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),Z6004,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7055,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3806⟩,⟨⟨Z334,(R (R (R Z5404 u50 50) u90 90) u117 117),Z334,Z334⟩,⟨Z1358,(R Z6312 u28 28),Z1358,Z1358⟩,⟨(R (R Z2612 u116 116) u122 122),Z7400,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4264 u90 90)⟩,⟨⟨Z609,(R (R Z5562 u93 93) u117 117),Z609,Z609⟩,⟨Z1654,(R (R Z6661 u47 47) u111 111),Z1654,Z1654⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z7760 u28 28) u47 47) u111 111),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4648 u127 127)⟩,⟨⟨(R Z810 u76 76),Z5725,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1888,Z6818,Z1888,Z1888⟩,Z3433,(R (R (R Z4889 u50 50) u51 51) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5257 u36 36) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1127,Z6080,Z1127,Z1127⟩,⟨(R Z2215 u47 47),Z7107,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3877⟩,⟨⟨(R u71 Z367 71),(R Z5431 u36 36),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z6400,Z1427,Z1427⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7496,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4340⟩,⟨⟨Z663,(R (R Z5594 u36 36) u117 117),Z663,Z663⟩,⟨(R u65 Z1703 65),Z6722,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3124,(R (R Z4732 u60 60) u127 127)⟩,⟨⟨Z864,(R (R (R Z5802 u50 50) u51 51) u107 107),Z864,Z864⟩,⟨Z1931,(R (R Z6853 u47 47) u111 111),Z1931,Z1931⟩,Z3531,(R (R Z4946 u50 50) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5008 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5838 u50 50) u51 51),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1987 7),Z6932,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3615⟩,⟨⟨Z288,(R (R Z5323 u90 90) u117 117),Z288,Z288⟩,⟨(R u71 Z1175 71),Z6180,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2362 62),Z7244,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨(R u106 Z473 106),(R Z5486 u60 60),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1564,Z6508,Z1564,Z1564⟩,⟨(R u56 Z2881 56),Z7581,(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4422 u36 36)⟩,⟨⟨(R u7 Z719 7),(R Z5655 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1788 u36 36) u51 51),(R (R Z6761 u47 47) u111 111),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R Z3237 u47 47),(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5194 u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5918,Z1049,Z1049⟩,⟨Z2067,(R (R Z7028 u47 47) u111 111),Z2067,Z2067⟩,Z3733⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5361 u36 36) u60 60) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z6256 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2506 u110 110),Z7320,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z4196⟩,⟨⟨Z551,(R (R Z5525 u36 36) u93 93),Z551,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6589 u47 47) u111 111),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2948 57),Z7638,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4592 u107 107)⟩,⟨⟨Z779,(R (R Z5689 u36 36) u117 117),Z779,Z779⟩,⟨Z1859,Z6799,Z1859,Z1859⟩,Z3373,(R (R Z4857 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5238 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z6017 u47 47) u111 111),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z7072 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3827⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5410 u51 51) u60 60) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z6332,Z1369,Z1369⟩,⟨(R Z2660 u116 116),(R (R Z7420 u47 47) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4284 u90 90)⟩,⟨⟨Z625,(R (R Z5570 u60 60) u93 93),Z625,Z625⟩,⟨Z1658,(R (R Z6680 u47 47) u111 111),Z1658,Z1658⟩,⟨(R u57 Z3034 57),(R (R Z7791 u47 47) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4668 u60 60)⟩,⟨⟨(R u1 Z828 1),(R Z5736 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z6829 u28 28),Z1897,Z1897⟩,Z3454,(R (R (R Z4896 u51 51) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5283 u60 60) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2280 106),Z7175,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3881⟩,⟨⟨Z387,(R Z5443 u36 36),Z387,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6416,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7506,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4356 u117 117)⟩,⟨⟨Z680,(R (R Z5619 u50 50) u107 107),Z680,Z680⟩,⟨(R (R Z1734 u36 36) u42 42),Z6733,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5812 u60 60) u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1950,(R (R Z6875 u47 47) u111 111),Z1950,Z1950⟩,Z3566,(R Z4962 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5029,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R (R Z5848 u60 60) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2007 71),Z6948,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3620⟩,⟨⟨Z292,(R (R (R Z5334 u50 50) u90 90) u93 93),Z292,Z292⟩,⟨(R u56 Z1197 56),Z6200,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2472,Z7261,Z2472,Z2472⟩,(R (R Z4048 u76 76) u127 127)⟩,⟨⟨Z494,(R (R Z5494 u50 50) u51 51),Z494,Z494⟩,⟨Z1577,(R (R Z6524 u47 47) u111 111),Z1577,Z1577⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z7591 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩,(R Z4452 u51 51)⟩,⟨⟨(R u71 Z739 71),(R (R Z5659 u36 36) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),Z6772,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4826 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5207 u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5964,Z1076,Z1076⟩,⟨(R Z2079 u120 120),Z7040,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3739⟩,⟨⟨(R u71 Z326 71),(R (R Z5382 u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z6276,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),(R (R Z7329 u47 47) u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4224⟩,⟨⟨Z559,(R (R (R Z5531 u36 36) u93 93) u127 127),Z559,Z559⟩,⟨Z1640,Z6604,Z1640,Z1640⟩,⟨(R u121 Z2957 121),(R Z7689 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4614 u60 60) u107 107)⟩,⟨⟨Z798,(R (R (R Z5697 u36 36) u50 50) u127 127),Z798,Z798⟩,⟨(R Z1868 u116 116),Z6805,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3384,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5247 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z6040,Z1115,Z1115⟩,⟨(R u106 Z2177 106),Z7082,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3854⟩,⟨⟨(R u7 Z343 7),(R (R Z5419 u36 36) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,Z6348,Z1376,Z1376⟩,⟨(R Z2664 u116 116),(R (R Z7458 u47 47) u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1675 1),(R (R Z6708 u47 47) u111 111),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4702 u51 51) u60 60)⟩,⟨⟨(R u65 Z845 65),(R (R Z5745 u51 51) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,Z6835,Z1908,Z1908⟩,Z3471,(R (R (R Z4903 u60 60) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5296 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6116,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2304,Z7198,Z2304,Z2304⟩,Z3885⟩,⟨⟨Z410,(R (R Z5449 u36 36) u51 51),Z410,Z410⟩,⟨(R Z1470 u30 30),Z6448,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2818 126),Z7515,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4380 u93 93)⟩,⟨⟨Z689,(R Z5630 u60 60),Z689,Z689⟩,⟨Z1744,(R Z6738 u28 28),Z1744,Z1744⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4776 u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z5819 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1962,Z6887,Z1962,Z1962⟩,Z3572,(R (R Z4975 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4990 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R (R Z5827 u50 50) u127 127),Z961,Z961⟩,⟨(R Z1972 u110 110),Z6904,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3594⟩,⟨⟨Z265,(R (R Z5305 u51 51) u60 60),Z265,Z265⟩,⟨(R u71 Z1163 71),Z6136,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7211,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z5458 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6468,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2839,(R (R (R Z7528 u28 28) u47 47) u111 111),Z2839,Z2839⟩,(R (R Z4402 u51 51) u93 93)⟩,⟨⟨(R Z702 u110 110),(R (R Z5639 u50 50) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1753 106),Z6749,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u126 Z3203 126),(R (R (R Z4793 u50 50) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5045 u50 50) u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1030,(R (R (R Z5859 u50 50) u117 117) u127 127),Z1030,Z1030⟩,⟨(R u71 Z2022 71),Z6965,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3651⟩,⟨⟨Z297,(R (R Z5350 u60 60) u90 90),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z6224 u47 47) u111 111),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2497,(R (R Z7287 u47 47) u111 111),Z2497,Z2497⟩,Z4072⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5508 u60 60) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6548 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2937 57),(R (R Z7624 u47 47) u111 111),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4490 u36 36) u50 50)⟩,⟨⟨Z758,(R (R (R Z5678 u36 36) u60 60) u107 107),Z758,Z758⟩,⟨Z1845,(R Z6783 u28 28),Z1845,Z1845⟩,Z3328,(R (R (R Z4844 u36 36) u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5222 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,Z5988,Z1092,Z1092⟩,⟨(R u57 Z2095 57),Z7049,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3762⟩,⟨⟨(R u71 Z331 71),(R (R Z5397 u50 50) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),Z6300,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7380 u47 47) u111 111),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4252 u127 127)⟩,⟨⟨Z602,(R (R (R Z5557 u60 60) u93 93) u107 107),Z602,Z602⟩,⟨Z1650,(R (R Z6644 u47 47) u111 111),Z1650,Z1650⟩,⟨(R u121 Z2962 121),(R (R (R Z7738 u28 28) u47 47) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4636 u117 117)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5707 u36 36) u60 60) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1876,Z6814,Z1876,Z1876⟩,Z3405,(R (R Z4883 u50 50) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5253 u36 36) u51 51),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1124,(R Z6064 u28 28),Z1124,Z1124⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7096,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3874⟩,⟨⟨(R u71 Z364 71),(R (R Z5425 u50 50) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z6376,Z1391,Z1391⟩,⟨Z2740,(R Z7491 u28 28),Z2740,Z2740⟩,(R Z4324 u36 36)⟩,⟨⟨Z653,(R Z5591 u36 36),Z653,Z653⟩,⟨(R u65 Z1698 65),Z6717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z3120 u122 122),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5794 u60 60) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6849,Z1924,Z1924⟩,Z3524,(R Z4937 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5004,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R Z5833 u60 60) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z6917,Z1977,Z1977⟩,Z3611⟩,⟨⟨Z270,(R (R Z5315 u36 36) u90 90),Z270,Z270⟩,⟨(R u71 Z1171 71),Z6168,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2351 62),(R (R Z7224 u47 47) u111 111),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R (R Z4002 u36 36) u76 76)⟩,⟨⟨Z436,(R (R Z5479 u60 60) u107 107),Z436,Z436⟩,⟨Z1556,Z6492,Z1556,Z1556⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7561 u47 47) u111 111),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z5648 u60 60) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1758 106),(R Z6754 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z3232 u47 47) u64 64),(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5053 u117 117) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1044,Z1044⟩,⟨(R Z2052 u36 36),(R Z6982 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3677⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5357 u36 36) u50 50) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6244,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7296,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,(R Z4100 u50 50)⟩,⟨⟨Z547,(R (R Z5519 u60 60) u93 93),Z547,Z547⟩,⟨Z1614,Z6576,Z1614,Z1614⟩,⟨(R u57 Z2945 57),Z7634,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4524⟩,⟨⟨Z773,(R (R Z5686 u36 36) u127 127),Z773,Z773⟩,⟨Z1853,Z6794,Z1853,Z1853⟩,Z3351,(R Z4851 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z5231 u93 93) u117 117),Z87,Z87⟩,⟨(R Z1101 u30 30),Z6008,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7068,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3809⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5406 u50 50) u60 60) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z6316,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2651,Z7407,Z2651,Z2651⟩,(R (R Z4268 u36 36) u90 90)⟩,⟨⟨Z620,(R (R Z5564 u60 60) u93 93),Z620,Z620⟩,⟨Z1655,(R (R Z6664 u47 47) u111 111),Z1655,Z1655⟩,⟨Z3018,(R (R (R Z7767 u28 28) u47 47) u111 111),Z3018,Z3018⟩,(R Z4654 u51 51)⟩,⟨⟨Z811,(R Z5726 u50 50),Z811,Z811⟩,⟨Z1893,Z6820,Z1893,Z1893⟩,Z3443,(R (R (R Z4890 u50 50) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5262 u50 50),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1128,Z6084,Z1128,Z1128⟩,⟨Z2242,(R Z7133 u28 28),Z2242,Z2242⟩,Z3878⟩,⟨⟨(R u71 Z368 71),Z5435,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6404,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2780 62),Z7497,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4344⟩,⟨⟨(R Z675 u30 30),(R (R Z5596 u36 36) u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),Z6727,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4736 u76 76)⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1942,Z6855,Z1942,Z1942⟩,Z3534,(R (R Z4950 u60 60) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5010 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R (R Z5841 u50 50) u60 60),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),Z6933,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3616⟩,⟨⟨Z289,(R (R Z5325 u60 60) u90 90),Z289,Z289⟩,⟨Z1182,Z6188,Z1182,Z1182⟩,⟨(R u62 Z2364 62),(R (R Z7245 u47 47) u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R (R Z4030 u51 51) u76 76)⟩,⟨⟨(R u106 Z484 106),(R Z5487 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1566,Z6512,Z1566,Z1566⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7584,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4424 u36 36)⟩,⟨⟨(R u7 Z722 7),(R Z5656 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,Z6764,Z1794,Z1794⟩,(R u126 Z3302 126),(R (R (R Z4820 u50 50) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5196 u36 36) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5942 u47 47) u111 111),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2069,Z7037,Z2069,Z2069⟩,Z3735⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5362 u36 36) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z6260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2535 121),(R Z7322 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4197 u93 93)⟩,⟨⟨Z553,(R (R (R Z5526 u36 36) u50 50) u93 93),Z553,Z553⟩,⟨Z1637,(R (R Z6592 u47 47) u111 111),Z1637,Z1637⟩,⟨(R u121 Z2954 121),Z7639,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4596 u107 107)⟩,⟨⟨Z787,(R (R Z5691 u36 36) u60 60),Z787,Z787⟩,⟨Z1862,Z6801,Z1862,Z1862⟩,Z3375,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5241 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R Z6020 u47 47) u111 111),Z1106,Z1106⟩,⟨(R u106 Z2164 106),Z7073,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3829⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5413 u60 60) u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z6336,Z1372,Z1372⟩,⟨(R Z2661 u116 116),(R (R Z7441 u47 47) u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4288 u90 90)⟩,⟨⟨Z626,(R (R (R Z5575 u50 50) u60 60) u93 93),Z626,Z626⟩,⟨Z1659,Z6688,Z1659,Z1659⟩,⟨(R u121 Z3046 121),(R (R Z7824 u47 47) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4680 u50 50) u117 117)⟩,⟨⟨(R u1 Z830 1),(R (R Z5738 u50 50) u51 51),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1898,Z6830,Z1898,Z1898⟩,Z3456,(R (R (R Z4897 u51 51) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5286 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6104,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2282 106),Z7188,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3882⟩,⟨⟨(R u1 Z389 1),(R (R Z5445 u36 36) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,Z6424,Z1459,Z1459⟩,⟨(R u62 Z2792 62),Z7508,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4362 u60 60)⟩,⟨⟨Z681,(R (R Z5623 u60 60) u107 107),Z681,Z681⟩,⟨Z1739,Z6734,Z1739,Z1739⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1951,(R (R Z6878 u47 47) u111 111),Z1951,Z1951⟩,Z3568,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5034 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z5852 u60 60) u127 127),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u71 Z2010 71),Z6955,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3641⟩,⟨⟨Z293,(R (R (R Z5336 u90 90) u93 93) u117 117),Z293,Z293⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6208,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7262 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R Z4060 u90 90)⟩,⟨⟨Z503,(R (R Z5495 u50 50) u117 117),Z503,Z503⟩,⟨Z1584,Z6529,Z1584,Z1584⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R (R Z7594 u28 28) u47 47) u111 111),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R Z4462 u60 60)⟩,⟨⟨(R u71 Z742 71),(R (R Z5661 u36 36) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R (R Z6776 u47 47) u111 111),Z1814,Z1814⟩,Z3319,(R (R Z4832 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5210 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5968,Z1077,Z1077⟩,⟨(R Z2080 u120 120),Z7041,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3741⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z6281 u47 47) u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),(R Z7333 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4228⟩,⟨⟨Z561,(R (R Z5536 u50 50) u93 93),Z561,Z561⟩,⟨Z1643,Z6628,Z1643,Z1643⟩,⟨(R u121 Z2958 121),(R (R (R Z7694 u28 28) u47 47) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4616 u60 60) u107 107)⟩,⟨⟨Z799,(R (R (R Z5698 u36 36) u51 51) u117 117),Z799,Z799⟩,⟨(R Z1869 u116 116),Z6807,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3385,(R (R Z4877 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5249 u36 36) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z6044,Z1118,Z1118⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7083,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3861⟩,⟨⟨(R u7 Z344 7),(R Z5420 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z6356,Z1384,Z1384⟩,⟨Z2665,(R (R Z7471 u47 47) u111 111),Z2665,Z2665⟩,(R (R Z4306 u60 60) u90 90)⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3107,(R (R Z4704 u51 51) u60 60)⟩,⟨⟨(R u65 Z847 65),(R (R Z5748 u60 60) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R (R Z6836 u47 47) u111 111),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3472,(R Z4925 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5297 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z6120,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,(R (R Z7199 u47 47) u111 111),Z2313,Z2313⟩,Z3886⟩,⟨⟨(R u65 Z415 65),(R (R Z5450 u36 36) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),Z6452,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2825,Z7516,Z2825,Z2825⟩,(R (R Z4388 u93 93) u107 107)⟩,⟨⟨Z690,(R Z5631 u127 127),Z690,Z690⟩,⟨(R u106 Z1746 106),Z6739,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 Z3195 126),(R (R Z4778 u50 50) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5821 u60 60),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1963,Z6888,Z1963,Z1963⟩,Z3575,Z4983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4996 u36 36) u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z5828 u51 51) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u110 110),Z6905,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3596⟩,⟨⟨Z267,(R (R Z5308 u60 60) u117 117),Z267,Z267⟩,⟨(R u71 Z1165 71),Z6144,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7212 u47 47) u111 111),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z427 65),(R Z5460 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z6472,Z1553,Z1553⟩,⟨(R Z2851 u51 51),(R (R Z7536 u47 47) u111 111),(R Z2851 u51 51),(R Z2851 u51 51)⟩,(R (R Z4404 u51 51) u93 93)⟩,⟨⟨(R Z703 u110 110),(R (R Z5641 u50 50) u60 60),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1755 106),Z6750,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u126 Z3208 126),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5047 u51 51) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R (R Z5862 u50 50) u60 60) u127 127),Z1032,Z1032⟩,⟨(R Z2024 u111 111),(R (R Z6968 u47 47) u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3663⟩,⟨⟨Z298,(R (R Z5352 u36 36) u90 90),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),Z6232,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2498,(R (R Z7291 u47 47) u111 111),Z2498,Z2498⟩,(R Z4076 u36 36)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5509 u36 36) u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6552 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2939 57),(R (R Z7627 u47 47) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4494 u36 36) u51 51)⟩,⟨⟨Z762,(R (R (R Z5679 u36 36) u107 107) u127 127),Z762,Z762⟩,⟨Z1848,Z6789,Z1848,Z1848⟩,Z3333,(R (R (R Z4845 u36 36) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5223 u36 36) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z5992 u28 28),Z1095,Z1095⟩,⟨(R u57 Z2097 57),(R (R Z7050 u47 47) u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3763⟩,⟨⟨(R u71 Z332 71),(R (R Z5401 u60 60) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6304,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7389 u47 47) u111 111),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4256 u90 90)⟩,⟨⟨Z605,(R (R Z5560 u50 50) u93 93),Z605,Z605⟩,⟨Z1652,Z6652,Z1652,Z1652⟩,⟨(R u121 Z2963 121),(R Z7740 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4641 u60 60)⟩,⟨⟨(R Z807 u76 76),(R (R Z5719 u50 50) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1879,(R (R Z6815 u47 47) u111 111),Z1879,Z1879⟩,Z3425,(R (R Z4884 u51 51) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5254 u36 36) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1125,Z6068,Z1125,Z1125⟩,⟨Z2191,Z7100,Z2191,Z2191⟩,Z3875⟩,⟨⟨(R u71 Z365 71),(R (R Z5427 u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z6380,Z1392,Z1392⟩,⟨Z2741,Z7494,Z2741,Z2741⟩,(R Z4336 u107 107)⟩,⟨⟨Z654,(R (R Z5592 u36 36) u50 50),Z654,Z654⟩,⟨(R u65 Z1700 65),Z6719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z3121 u116 116) u122 122),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5796 u50 50) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6850,Z1925,Z1925⟩,Z3528,(R (R Z4940 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5005,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R (R Z5834 u117 117) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1981 7),Z6918,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3613⟩,⟨⟨Z271,(R Z5320 u90 90),Z271,Z271⟩,⟨(R u71 Z1172 71),Z6172,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2356 62),Z7227,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R (R Z4004 u36 36) u76 76)⟩,⟨⟨Z440,Z5481,Z440,Z440⟩,⟨Z1557,(R Z6496 u28 28),Z1557,Z1557⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7568 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4414 u60 60) u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z5649 u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,Z6755,Z1761,Z1761⟩,(R Z3233 u64 64),(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5056 u60 60) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5878,Z1046,Z1046⟩,⟨Z2057,Z6988,Z2057,Z2057⟩,Z3689⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z6248,Z1235,Z1235⟩,⟨(R (R Z2503 u110 110) u111 111),Z7308,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,(R Z4116 u60 60)⟩,⟨⟨Z548,(R (R Z5521 u36 36) u93 93),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6580,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2946 57),Z7636,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4536 u51 51)⟩,⟨⟨Z774,(R (R Z5687 u36 36) u50 50),Z774,Z774⟩,⟨Z1855,Z6795,Z1855,Z1855⟩,Z3353,(R (R Z4853 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5233 u60 60) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z6012,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7069,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3820⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5407 u50 50) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z6324,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2656,(R (R Z7408 u47 47) u111 111),Z2656,Z2656⟩,(R Z4272 u90 90)⟩,⟨⟨Z621,(R (R Z5565 u93 93) u127 127),Z621,Z621⟩,⟨Z1656,Z6672,Z1656,Z1656⟩,⟨(R u57 Z3030 57),(R (R Z7779 u47 47) u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4656 u51 51)⟩,⟨⟨(R u1 Z817 1),(R Z5730 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z6822,Z1894,Z1894⟩,Z3446,(R (R (R Z4892 u50 50) u60 60) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5263 u51 51),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z6089 u47 47) u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2249,Z7141,Z2249,Z2249⟩,Z3879⟩,⟨⟨(R u71 Z369 71),(R Z5439 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6408,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2781 62),Z7500,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4352 u51 51)⟩,⟨⟨(R Z677 u30 30),(R Z5602 u50 50),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1706,Z6731,Z1706,Z1706⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z897,(R (R (R Z5806 u50 50) u107 107) u127 127),Z897,Z897⟩,⟨Z1945,(R (R Z6866 u47 47) u111 111),Z1945,Z1945⟩,Z3563,(R Z4954 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5021 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5842 u50 50) u127 127),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1993 7),Z6934,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3618⟩,⟨⟨Z290,(R (R (R Z5328 u36 36) u90 90) u93 93),Z290,Z290⟩,⟨(R u20 Z1193 20),Z6192,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2368 62),(R Z7253 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5488 u50 50),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1569,Z6516,Z1569,Z1569⟩,⟨(R u56 (R u52 Z2885 52) 56),(R (R Z7585 u47 47) u111 111),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z4437⟩,⟨⟨(R u71 Z733 71),(R (R Z5657 u36 36) u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,Z6766,Z1797,Z1797⟩,(R u126 Z3303 126),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5203 u51 51) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5956,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2074,Z7038,Z2074,Z2074⟩,Z3737⟩,⟨⟨(R u71 Z324 71),(R (R Z5367 u50 50) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1253 57),Z6268,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2541 121),Z7325,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4200 u93 93)⟩,⟨⟨Z555,(R (R (R Z5527 u36 36) u51 51) u93 93),Z555,Z555⟩,⟨Z1638,Z6597,Z1638,Z1638⟩,⟨(R u121 Z2955 121),(R (R Z7640 u47 47) u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4602 u51 51) u107 107)⟩,⟨⟨Z788,(R (R (R Z5694 u36 36) u50 50) u117 117),Z788,Z788⟩,⟨Z1866,Z6802,Z1866,Z1866⟩,Z3380,(R (R (R Z4870 u50 50) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5245 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z6028,Z1113,Z1113⟩,⟨(R u106 Z2166 106),Z7078,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3830⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R (R Z6337 u47 47) u111 111),Z1373,Z1373⟩,⟨(R Z2662 u116 116),(R Z7449 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4292 u50 50) u90 90)⟩,⟨⟨Z629,(R (R (R Z5577 u51 51) u93 93) u117 117),Z629,Z629⟩,⟨(R u1 Z1663 1),(R (R Z6692 u47 47) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3048 121),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u65 Z840 65),(R (R Z5741 u50 50) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z6832,Z1899,Z1899⟩,Z3469,(R (R (R Z4899 u60 60) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5290 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z6108,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,Z7191,Z2285,Z2285⟩,Z3883⟩,⟨⟨(R u1 Z398 1),(R Z5447 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z6428,Z1461,Z1461⟩,⟨(R u126 Z2815 126),(R Z7512 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4364 u60 60)⟩,⟨⟨Z683,Z5625,Z683,Z683⟩,⟨(R u106 Z1740 106),Z6735,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u62 Z3181 62),(R Z4771 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5816 u60 60) u107 107) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,(R (R Z6882 u47 47) u111 111),Z1954,Z1954⟩,Z3569,(R (R Z4967 u36 36) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5036 u50 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u71 Z2013 71),Z6959,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3644⟩,⟨⟨Z294,(R (R (R Z5338 u60 60) u90 90) u93 93),Z294,Z294⟩,⟨Z1210,Z6212,Z1210,Z1210⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7269 u47 47) u111 111),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z4062⟩,⟨⟨Z514,(R (R Z5497 u50 50) u60 60),Z514,Z514⟩,⟨Z1585,Z6532,Z1585,Z1585⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z7602 u47 47) u111 111),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4464 u60 60)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),Z6779,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3320,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5216 u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5972,Z1079,Z1079⟩,⟨(R Z2081 u120 120),Z7042,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3756⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5388 u60 60) u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z6284 u47 47) u111 111),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2596,Z7342,Z2596,Z2596⟩,(R Z4232 u50 50)⟩,⟨⟨Z564,(R (R Z5540 u60 60) u93 93),Z564,Z564⟩,⟨Z1644,Z6632,Z1644,Z1644⟩,⟨(R u121 Z2959 121),(R (R Z7715 u47 47) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4624⟩,⟨⟨Z800,(R (R (R Z5701 u36 36) u51 51) u127 127),Z800,Z800⟩,⟨(R Z1870 u116 116),(R Z6808 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3386,(R (R Z4878 u51 51) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5250 u36 36),Z141,Z141⟩,⟨Z1119,Z6048,Z1119,Z1119⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7084,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3866⟩,⟨⟨(R u71 Z361 71),(R (R Z5422 u93 93) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z6360,Z1388,Z1388⟩,⟨Z2722,(R (R Z7483 u47 47) u111 111),Z2722,Z2722⟩,(R (R Z4308 u60 60) u90 90)⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5586 u60 60) u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),Z6714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3116,(R (R Z4708 u51 51) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5749 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),Z6838,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3501,Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5299 u50 50) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6124,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2316 u47 47),Z7202,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3966 u60 60)⟩,⟨⟨(R u65 Z418 65),(R (R Z5452 u36 36) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R Z6456 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2827 56),Z7518,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4392 u93 93)⟩,⟨⟨Z695,(R Z5632 u50 50),Z695,Z695⟩,⟨(R u106 Z1749 106),Z6744,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u126 Z3197 126),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z917,(R Z5822 u127 127),Z917,Z917⟩,⟨Z1966,(R (R Z6898 u47 47) u111 111),Z1966,Z1966⟩,Z3589,(R Z4985 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4997 u36 36) u51 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R (R Z5830 u51 51) u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u110 110),Z6906,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3609⟩,⟨⟨Z268,(R (R Z5309 u117 117) u127 127),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6148,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7216,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u65 Z428 65),(R Z5462 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z6476,Z1554,Z1554⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7549 u47 47) u111 111),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R Z704 u110 110),(R (R Z5642 u50 50) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1756 106),Z6751,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R (R Z4797 u60 60) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5049 u51 51) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z5864 u51 51) u60 60) u117 117),Z1038,Z1038⟩,⟨Z2030,Z6971,Z2030,Z2030⟩,Z3670⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),Z6236,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2500,Z7293,Z2500,Z2500⟩,(R Z4088 u107 107)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5513 u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z6560 u28 28) u47 47) u111 111),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2940 57),(R (R Z7631 u47 47) u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4506 u36 36) u60 60)⟩,⟨⟨Z770,(R Z5680 u36 36),Z770,Z770⟩,⟨Z1849,(R (R Z6790 u47 47) u111 111),Z1849,Z1849⟩,Z3335,(R (R (R Z4847 u36 36) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5227 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),Z5996,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),Z7054,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3803⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5403 u50 50) u51 51) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z6308,Z1341,Z1341⟩,⟨(R Z2611 u122 122),Z7398,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z606,(R (R Z5561 u51 51) u93 93),Z606,Z606⟩,⟨Z1653,Z6656,Z1653,Z1653⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z7745 u28 28) u47 47) u111 111),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4644 u60 60)⟩,⟨⟨(R Z809 u76 76),(R (R Z5723 u60 60) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1885,Z6817,Z1885,Z1885⟩,Z3427,(R (R Z4887 u60 60) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5256 u36 36) u60 60),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,Z6076,Z1126,Z1126⟩,⟨Z2198,Z7101,Z2198,Z2198⟩,Z3876⟩,⟨⟨(R u71 Z366 71),(R (R Z5429 u60 60) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R (R Z6392 u47 47) u111 111),Z1393,Z1393⟩,⟨Z2772,Z7495,Z2772,Z2772⟩,Z4337⟩,⟨⟨Z657,(R (R Z5593 u36 36) u51 51),Z657,Z657⟩,⟨(R u65 Z1701 65),Z6720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4730 u60 60) u127 127)⟩,⟨⟨Z859,(R (R Z5800 u60 60) u107 107),Z859,Z859⟩,⟨Z1928,Z6852,Z1928,Z1928⟩,Z3530,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5006 u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R (R Z5837 u60 60) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1984 7),Z6919,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3614⟩,⟨⟨Z286,(R (R Z5321 u50 50) u90 90),Z286,Z286⟩,⟨(R u71 Z1174 71),Z6176,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2358 62),(R (R Z7235 u47 47) u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z4020 u76 76)⟩,⟨⟨Z452,(R Z5482 u50 50),Z452,Z452⟩,⟨Z1560,Z6500,Z1560,Z1560⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z5652 u60 60) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6760,Z1765,Z1765⟩,(R (R Z3234 u47 47) u64 64),(R (R (R Z4814 u36 36) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5193 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,Z5898,Z1047,Z1047⟩,⟨Z2058,(R (R (R Z6998 u28 28) u47 47) u111 111),Z2058,Z2058⟩,Z3718⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5359 u36 36) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z6252,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2504 u110 110) u111 111),Z7309,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,(R Z4192 u90 90)⟩,⟨⟨Z550,(R (R (R Z5523 u36 36) u93 93) u107 107),Z550,Z550⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6584,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z7637,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4548 u60 60)⟩,⟨⟨Z777,(R (R Z5688 u36 36) u51 51),Z777,Z777⟩,⟨Z1857,(R Z6796 u28 28),Z1857,Z1857⟩,Z3372,(R (R Z4854 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5235 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z6016,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7071,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3823⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5408 u51 51) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z6328,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2658,Z7412,Z2658,Z2658⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z623,(R (R Z5566 u50 50) u93 93),Z623,Z623⟩,⟨Z1657,(R (R Z6677 u47 47) u111 111),Z1657,Z1657⟩,⟨(R u57 Z3031 57),Z7786,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4660 u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5732 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R (R Z6826 u47 47) u111 111),Z1895,Z1895⟩,Z3447,(R (R (R Z4893 u50 50) u76 76) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5266 u60 60),Z194,Z194⟩,⟨(R u7 Z1137 7),(R (R Z6092 u47 47) u111 111),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2279 106),(R (R Z7167 u47 47) u111 111),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3880⟩,⟨⟨(R u71 Z370 71),(R Z5441 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6412 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7501,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4354 u117 117)⟩,⟨⟨Z679,(R Z5617 u107 107),Z679,Z679⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨Z909,(R (R (R Z5809 u51 51) u60 60) u107 107),Z909,Z909⟩,⟨Z1948,(R (R Z6871 u47 47) u111 111),Z1948,Z1948⟩,Z3564,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5027 u60 60) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z5845 u51 51) u60 60),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1996 7),Z6935,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3619⟩,⟨⟨Z291,(R (R Z5332 u90 90) u93 93),Z291,Z291⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6196 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2454,(R (R (R Z7254 u28 28) u47 47) u111 111),Z2454,Z2454⟩,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z493,(R Z5492 u60 60),Z493,Z493⟩,⟨Z1574,(R (R Z6521 u47 47) u111 111),Z1574,Z1574⟩,⟨(R u56 Z2888 56),(R Z7590 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4450 u51 51)⟩,⟨⟨(R u71 Z736 71),(R (R Z5658 u36 36) u51 51),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1803,Z6770,Z1803,Z1803⟩,(R u126 Z3306 126),(R (R (R Z4824 u60 60) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5206 u60 60) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5960,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),Z7039,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3738⟩,⟨⟨(R u71 Z325 71),(R (R Z5371 u60 60) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),Z6272,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2542 121),Z7326,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4220 u107 107)⟩,⟨⟨Z557,(R (R (R Z5530 u36 36) u60 60) u93 93),Z557,Z557⟩,⟨Z1639,Z6600,Z1639,Z1639⟩,⟨(R u121 Z2956 121),(R (R (R Z7649 u28 28) u47 47) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4604 u51 51) u107 107)⟩,⟨⟨Z794,(R (R (R Z5696 u36 36) u50 50) u60 60),Z794,Z794⟩,⟨(R Z1867 u116 116),(R (R Z6803 u47 47) u111 111),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3382,(R (R (R Z4874 u60 60) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5246 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z6032,Z1114,Z1114⟩,⟨(R u106 Z2171 106),(R (R Z7079 u47 47) u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3833⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5417 u60 60) u90 90) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R (R Z6340 u47 47) u111 111),Z1375,Z1375⟩,⟨(R Z2663 u116 116),(R (R (R Z7450 u28 28) u47 47) u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4296 u51 51) u90 90)⟩,⟨⟨Z632,(R (R (R Z5579 u51 51) u60 60) u93 93),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z6705 u47 47) u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3059 121),(R (R Z4696 u51 51) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5742 u50 50) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z6834,Z1902,Z1902⟩,Z3470,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5292 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6112,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7192 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3884⟩,⟨⟨(R u1 Z401 1),(R (R Z5448 u36 36) u50 50),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1469 u30 30),(R (R Z6440 u47 47) u111 111),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2816 126),Z7513,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4372 u93 93)⟩,⟨⟨Z684,(R Z5626 u50 50),Z684,Z684⟩,⟨(R u106 Z1743 106),Z6737,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u62 Z3191 62),(R (R Z4772 u36 36) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5817 u50 50),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,Z6884,Z1960,Z1960⟩,Z3570,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5037 u51 51),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R (R Z5856 u50 50) u51 51) u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u71 Z2016 71),(R Z6961 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3645⟩,⟨⟨Z295,(R (R Z5340 u36 36) u90 90),Z295,Z295⟩,⟨Z1222,Z6216,Z1222,Z1222⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7275 u47 47) u111 111),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z4064⟩,⟨⟨Z531,(R (R Z5501 u51 51) u60 60),Z531,Z531⟩,⟨(R Z1600 u93 93),(R Z6536 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2933 57),(R (R Z7615 u47 47) u111 111),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4478 u36 36) u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),Z6780,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3321,(R (R Z4836 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5218 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5980,Z1082,Z1082⟩,⟨(R Z2082 u120 120),(R Z7043 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3758⟩,⟨⟨(R u71 Z329 71),(R (R Z5391 u50 50) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6292,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2605,(R (R (R Z7359 u28 28) u47 47) u111 111),Z2605,Z2605⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z569 u28 28),(R (R Z5551 u93 93) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1646,Z6636,Z1646,Z1646⟩,⟨(R u121 Z2960 121),(R (R Z7727 u47 47) u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4628 u50 50)⟩,⟨⟨Z804,(R (R (R Z5703 u36 36) u60 60) u117 117),Z804,Z804⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,Z3388,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5251 u36 36),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1121,Z6056,Z1121,Z1121⟩,⟨(R (R u106 Z2186 106) u122 122),Z7091,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3868⟩,⟨⟨(R u71 Z362 71),(R Z5423 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,(R Z6364 u28 28),Z1389,Z1389⟩,⟨Z2731,Z7489,Z2731,Z2731⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5587 u36 36),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z6715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3118 u116 116) u122 122),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5752 u60 60) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R Z6844 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3503,(R Z4931 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5301 u50 50) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z6128,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2318 u47 47),Z7203,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z421 65),Z5456,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),Z6460,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u56 Z2833 56),(R (R Z7519 u47 47) u111 111),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4396 u93 93)⟩,⟨⟨(R Z700 u110 110),(R Z5636 u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1750,(R (R Z6745 u47 47) u111 111),Z1750,Z1750⟩,(R u126 Z3199 126),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R Z943 u51 51),(R (R Z5824 u50 50) u117 117),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1969,Z6902,Z1969,Z1969⟩,Z3591,(R Z4987 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21369 ok21369)
