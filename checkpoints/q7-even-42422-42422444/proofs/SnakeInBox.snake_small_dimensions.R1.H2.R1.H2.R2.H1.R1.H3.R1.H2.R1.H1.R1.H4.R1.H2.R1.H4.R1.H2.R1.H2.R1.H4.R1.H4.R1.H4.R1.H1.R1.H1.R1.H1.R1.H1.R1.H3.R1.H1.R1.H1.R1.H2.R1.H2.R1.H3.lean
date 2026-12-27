import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015862219309152) (lf 57349) (lf 57349)) (node (lf 783720904639398026) (lf 136354743648356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 828753600833699860) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 13422895238) (lf 1116978477548240924) (lf 13422895238) (lf 13422895238)) (node (lf 837769598262853778) (lf 9150611991234194735176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321749) (lf 828755801064947750) (lf 6510321749) (lf 6510321749)) (lf 3440961)) (node (node (lf 100615985488019) (lf 1026922976333217832) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325103) (lf 134702523662358) (lf 12819325103) (lf 12819325103)) (lf 131407143526567) (lf 3506547)) (node (node (lf 123158188507292) (lf 954857686116761644) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166964805) (lf 8191102041038283653128) (lf 48933166964805) (lf 48933166964805)) (lf 111830139851395718072385586) (lf 13422878792))) (node (node (node (lf 1204359) (lf 5100601368) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1026920777310224438) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376071239) (lf 6125057705276382412822) (lf 6376071239) (lf 6376071239)) (lf 3244303)) (node (node (lf 774704907278172292) (lf 819740899189112860) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015642742935) (lf 1035951066443415628) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 8781623047872106397734) (lf 15101321375) (lf 15101321375)) (lf 3375445)) (node (node (lf 85231410240267290920763402) (lf 7114162216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559225) (lf 1103490773510832196) (lf 12953559225) (lf 12953559225)) (lf 57731273269289) (lf 3506557)) (node (node (lf 15235113123) (lf 12482871354) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 7969876220142187741192) (lf 13490512009) (lf 13490512009)) (lf 2007253) (lf 15436144742))) (node (node (node (lf 4630683653) (lf 15033171992) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 1026922976333479994) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 7969885235038023893014) (lf 8120901705) (lf 8120901705)) (lf 3195173)) (node (node (lf 1695919) (lf 85769021128732) (lf 1695919) (lf 1695919)) (node (lf 32439015923739) (lf 8486529211176512684116) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 972885284000301124) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 103914386186381) (lf 102266124582956) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 7231790284410349322248) (lf 15235375299) (lf 15235375299)) (lf 7315742765) (lf 837755301926486044)) (node (node (lf 88858040197222780681601030) (lf 13422395464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939107644646129676) (lf 828743704692031500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13872496543863466164312) (lf 900822189384204346))) (node (node (node (lf 581639) (lf 136347495530520) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 954873078205808712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123159866671304) (lf 747687705076613156) (lf 123159866671304) (lf 123159866671304)) (lf 3309873)) (node (node (lf 1220629) (lf 1026915279751708712) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 9150621013826612281444) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820260036) (lf 7969903275824812474438) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309929)) (node (node (lf 1302683) (lf 864785691555921964) (lf 1302683) (lf 1302683)) (node (lf 954873085387358340) (lf 7305604282303086018568) (lf 954873085387358340) (lf 954873085387358340)) (lf 1958063) (lf 126453166161960)) (node (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 828753600296828940) (lf 14966972615) (lf 14966972615)) (lf 2007229) (lf 9060433996)))) (node (node (node (node (lf 548869) (lf 126452897759334) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 900819986133090358) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 972878684514615316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3514795)) (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 11437512784544503578662) (lf 116554273030220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 792724800862027814) (lf 6241820701) (lf 6241820701)) (lf 3195205)) (node (node (lf 100066162565254) (lf 109956263641128) (lf 100066162565254) (lf 100066162565254)) (node (lf 7084410014100092207262) (lf 134702523793446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407143297191) (lf 3424633)) (node (node (lf 2617548835) (lf 1116987273641803820) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 828755799051681800) (lf 48933166964745) (lf 48933166964745)) (lf 2023651) (lf 622603))) (node (node (node (lf 1335435) (lf 7113867288) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 9150593966940080570422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375923735) (lf 738672809240461334) (lf 6375923735) (lf 6375923735)) (lf 3195157)) (node (node (lf 253969) (lf 8265006121918684200988) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 125351439925324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 909828291207708714) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490133)) (node (node (lf 102814874558611) (lf 1035944469373550632) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 134703462809670) (lf 4765294659) (lf 4765294659)) (lf 66527500509225) (lf 85771235328024)) (node (node (lf 10773096719422698307588) (lf 126456320278586) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119310502109321) (lf 8191246156226359771144) (lf 119310502109321) (lf 119310502109321)) (lf 8121147447) (lf 868363))) (node (node (node (lf 11074084997) (lf 16643981336) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 1035930175990972474) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 6493992588950267789338) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 1117009263874359380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 1071965575314260038) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 12684861581) (lf 116559775957036) (lf 12684861581) (lf 12684861581)) (node (lf 55531042054213) (lf 666607518621007880) (lf 55531042054213) (lf 55531042054213)) (lf 1941733) (lf 85771235967004)) (node (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 7453151215494289850380) (lf 6375989323) (lf 6375989323)) (lf 136905775325369) (lf 1008908580441292858))) (node (node (node (lf 1630343) (lf 7114276888) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 954873079279550536) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867454554312) (lf 7969759141945038684196) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035)) (node (node (lf 83418980732527781374738436) (lf 12482723880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 1103490769484300296) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 999907975907491910) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3441003)) (node (node (lf 10671579287) (lf 8265042159511796252716) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404100) (lf 828752500516749320) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1958065) (lf 837764098019508268)) (node (node (lf 57727649128457) (lf 136353669906516) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843407) (lf 7969759128750899150860) (lf 1843407) (lf 1843407)) (lf 134156258083004) (lf 125351037075467)))) (node (node (node (node (lf 548899) (lf 10469212184) (lf 548899) (lf 548899)) (node (lf 59926403964941) (lf 9150485880549023481910) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 7969885233938512265236) (lf 117112149942421) (lf 117112149942421)) (lf 3227913)) (node (node (lf 1269899) (lf 116558702215196) (lf 1269899) (lf 1269899)) (node (lf 105015777091763) (lf 116555346772044) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 909828290939273254) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 48929945346057) (lf 1035937872303685672) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 134703329247300) (lf 21475369008) (lf 21475369008)) (lf 1071983720075411622) (lf 3539321)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 7969786148149640167432) (lf 57729259970569) (lf 57729259970569)) (lf 1859763) (lf 14228217940))) (node (node (node (lf 1597603) (lf 1116987273641295896) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 7822320309438543102010) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 7453232285785140805654) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 1302667) (lf 8412616103305648078876) (lf 1302667) (lf 1302667)) (node (lf 12886417590) (lf 136347495776332) (lf 12886417590) (lf 12886417590)) (node (lf 15101321433) (lf 891806191687614506) (lf 15101321433) (lf 15101321433)) (lf 3424599)) (node (node (lf 837756402579759242) (lf 136347495645224) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13356277955) (lf 134705073422430) (lf 13356277955) (lf 13356277955)) (lf 109412288176133265261609034) (lf 109960223064088)) (node (node (lf 94569074278532) (lf 12885524544) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 972852293282758664) (lf 113263322349706) (lf 113263322349706)) (lf 2040055) (lf 16644137080))) (node (node (node (lf 13221601413) (lf 954873077803057176) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 105560230428736) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 972878684917268506) (lf 66526963769417) (lf 66526963769417)) (lf 3457321)) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 1035953265466703962) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1035953273856082082) (lf 118759604682840) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 8117414155484147122316) (lf 126455380754476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 6493929528659879837704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13503516619794991923246) (lf 1138728)) (node (node (lf 1035927981061849222) (lf 14227767372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (lf 1007723) (lf 109960491532360))) (node (node (node (lf 79790579942186610048679940) (lf 136347495776280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 1035937872303833160) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 7305703376888051138596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506491)) (node (node (lf 954848892909928580) (lf 737320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732412989545260630046) (lf 134702523580428) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029942616103) (lf 3285391)) (node (node (lf 14966579351) (lf 9150485875051465343020) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 738665112659066888) (lf 127007486189767) (lf 127007486189767)) (lf 974947) (lf 12214919222)) (node (node (lf 58826892337187) (lf 868442) (lf 58826892337187) (lf 58826892337187)) (node (lf 696403) (lf 891813890684928012) (lf 696403) (lf 696403)) (lf 16510730430) (lf 116557561544788)))) (node (node (node (node (lf 1204357) (lf 327704) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1035927976699068470) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 999880488116797460) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149)) (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 126450683035724) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 1071957877524906022) (lf 6510338079) (lf 6510338079)) (lf 3490121)) (node (node (lf 1261056275853262856) (lf 6040420392) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691389105) (lf 134704671424600) (lf 106115691389105) (lf 106115691389105)) (lf 57731273498697) (lf 3391869)) (node (node (lf 11476983971) (lf 12214681654) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 101164197412872) (lf 13490512069) (lf 13490512069)) (lf 958565) (lf 15033491552))) (node (node (node (lf 1409359877) (lf 13422362648) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 9150485882748046737466) (lf 7449485359) (lf 7449485359)) (node (lf 5973385241) (lf 891813891356016662) (lf 5973385241) (lf 5973385241)) (lf 3293467)) (node (node (lf 1433735) (lf 954848888547278876) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 1117009263874228308) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 7969885249331675054128) (lf 15101305049) (lf 15101305049)) (lf 3473755)) (node (node (lf 10478164980977407000588) (lf 1035953265466703912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (lf 109412288176132714901618730) (lf 126453166161944)) (node (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 6051198665889813790732) (lf 51132458688581) (lf 51132458688581)) (lf 2023607) (lf 100064886997046))) (node (node (node (lf 1105927) (lf 1035937872303685656) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 1008916274136842312) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 6494001601647080685604) (lf 136904298930389) (lf 136904298930389)) (lf 3522861)) (node (node (lf 12013723795) (lf 11543085096) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 136347495776346) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304280612) (lf 7969885260326791331908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539301)) (node (node (lf 6375596059) (lf 7822239236948668891180) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 7969669054559328321544) (lf 125908377215173) (lf 125908377215173)) (lf 1958119) (lf 6040125451)) (node (node (lf 22542605918217) (lf 15435874380) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 7453178237092054122508) (lf 1958095) (lf 1958095)) (lf 1007709) (lf 109960491778120))) (node (node (node (lf 79791760605869320014209030) (lf 1008892084880736284) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12282388643) (lf 1008916274808094792) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 972878685588357156) (lf 6510321755) (lf 6510321755)) (lf 3277119)) (node (node (lf 116558702747780) (lf 868392) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575599) (lf 134699570495500) (lf 12953575599) (lf 12953575599)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 15101075615) (lf 94565114150956) (lf 15101075615) (lf 15101075615)) (node (lf 1035937878814244998) (lf 7010510420318724866056) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1007699) (lf 12482723851)) (node (node (lf 90068884478223274941366282) (lf 15033253984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586579) (lf 972854492306014220) (lf 6107586579) (lf 6107586579)) (lf 3162371) (lf 9060565082))))) (node (node (node (node (node (lf 90117) (lf 1035953267949748324) (lf 90117) (lf 90117)) (node (lf 837765199746654346) (lf 15435907174) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972254741) (lf 747678908983590932) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 13422895236) (lf 94568469331996) (lf 13422895236) (lf 13422895236)) (node (lf 1499191) (lf 1035937872572366920) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 7453250308979743342630) (lf 6510321741) (lf 6510321741)) (lf 3522881)) (node (node (lf 819742003734659206) (lf 1035930175722176552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325087) (lf 134700241584150) (lf 12819325087) (lf 12819325087)) (lf 127008828350631) (lf 3252619)) (node (node (lf 15033958558) (lf 9150539918246993887276) (lf 15033958558) (lf 15033958558)) (node (lf 57729259987013) (lf 747672311913824264) (lf 57729259987013) (lf 57729259987013)) (lf 2023669) (lf 13422362635))) (node (node (node (lf 1335431) (lf 6040125464) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 100062672404534) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376071191) (lf 6272631657866327261206) (lf 6376071191) (lf 6376071191)) (lf 3260687)) (node (node (lf 85771370446980) (lf 7822239228152575868956) (lf 85771370446980) (lf 85771370446980)) (node (lf 7010591510958326464662) (lf 123152416637004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 7453277332776530870314) (lf 123160269275294) (lf 123160269275294)) (lf 3391829)) (node (node (lf 85232590831888008332066826) (lf 136347495530536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559217) (lf 1103500669115629636) (lf 12953559217) (lf 12953559217)) (lf 66527500738633) (lf 3539325)) (node (node (lf 1351717) (lf 12482986042) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 882780300735184904) (lf 119310502125705) (lf 119310502125705)) (lf 2023543) (lf 15435874315))) (node (node (node (lf 4630814725) (lf 15301640216) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 1116994970223067194) (lf 7449468967) (lf 7449468967)) (node (lf 5973286937) (lf 891795196571336726) (lf 5973286937) (lf 5973286937)) (lf 3227941)) (node (node (lf 927837191354269830) (lf 1116978477548535836) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11585104751532957909034) (lf 9150611997831264501844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 972886383511928902) (lf 7181475939) (lf 7181475939)) (lf 3375457)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 7305577260705321746440) (lf 1613893) (lf 1613893)) (lf 7315693645) (lf 900805696709787676)) (node (node (lf 88859811084653856798556166) (lf 116561655005256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601103884) (lf 7010429357724455305228) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1693419988264583272) (lf 102259682131979))) (node (node (node (lf 1122439) (lf 1008922871206674456) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 8265096218100487585864) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354476007636) (lf 6494019616045590200356) (lf 136354476007636) (lf 136354476007636)) (lf 3359031)) (node (node (lf 46730922074131) (lf 94565113888808) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953559197) (lf 1117018059967381604) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820260004) (lf 909835983359918150) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342697)) (node (node (lf 1302679) (lf 900814488574951468) (lf 1302679) (lf 1302679)) (node (lf 1026930679425286276) (lf 6125057697579801018376) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911055) (lf 136348770959400)) (node (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 747674510937079820) (lf 16040714439) (lf 16040714439)) (lf 1941725) (lf 9328869452)))) (node (node (node (node (lf 286731) (lf 126453166194790) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 900819987072614454) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 7305793440084505690132) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3547567)) (node (node (lf 352267) (lf 105563585773596) (lf 352267) (lf 352267)) (node (lf 11437512784544503578646) (lf 1008922871206674508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 855785095410728998) (lf 6241755165) (lf 6241755165)) (lf 3162439)) (node (node (lf 819742003734659206) (lf 954873077803057192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1103490771497566246) (lf 1581121) (lf 1581121)) (lf 135805189808295) (lf 3449251)) (node (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 7305676339897124077576) (lf 57729259986953) (lf 57729259986953)) (lf 2023635) (lf 1138764))) (node (node (node (lf 1597579) (lf 136347495235608) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 8486529194683838267446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856315781190) (lf 6494001593950499291158) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3162391)) (node (node (lf 647185) (lf 900805692481929244) (lf 647185) (lf 647185)) (node (lf 9076653869361651826838) (lf 1117018059967332428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348696) (lf 972878685991010346) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539285)) (node (node (lf 102815008776339) (lf 1117009263874179112) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033730115) (lf 1103512763877933126) (lf 5033730115) (lf 5033730115)) (lf 13282128667113555558440) (lf 9328459800)) (node (node (lf 10773348923200854310916) (lf 12483117114) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270217) (lf 891787499989942280) (lf 14564270217) (lf 14564270217)) (lf 974951) (lf 1138794))) (node (node (node (lf 13221568645) (lf 1035930175722176536) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 105559156686912) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 828753601236353050) (lf 66526426865737) (lf 66526426865737)) (lf 3260711)) (node (node (lf 1204243) (lf 85769021243420) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 1026943867054456922) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 972888582535184458) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 14832345229) (lf 11543461932) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 5682272789415183171592) (lf 55531042086981) (lf 55531042086981)) (lf 1941677) (lf 94567328481320)) (node (node (lf 127005875364007) (lf 126457259802696) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 7969660049559096819724) (lf 7449731147) (lf 7449731147)) (lf 136905708437720) (lf 102263910383674))) (node (node (node (lf 1122313) (lf 136347495645208) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 9150539933640156676168) (lf 12953460911) (lf 12953460911)) (node (lf 51133398212635) (lf 765702103586127908) (lf 51133398212635) (lf 51133398212635)) (lf 3391803)) (node (node (lf 117108525670547) (lf 12885426216) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 1103500665089097736) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3457387)) (node (node (lf 12819095707) (lf 8412616112101741101100) (lf 12819095707) (lf 12819095707)) (node (lf 6912811079) (lf 7010501413119470108680) (lf 6912811079) (lf 6912811079)) (lf 1941681) (lf 900814488306286599)) (node (node (lf 10920940892388331929636) (lf 15033172058) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1843401) (lf 765688909446594572) (lf 1843401) (lf 1843401)) (lf 16577847519) (lf 116557292978260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213133336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 954863182198439990) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 8191246162823429537812) (lf 119311307415701) (lf 119311307415701)) (lf 3260681)) (node (node (lf 1400971) (lf 10469720092) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 1117009263874179148) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160135106716) (lf 972878685722574886) (lf 123160135106716) (lf 123160135106716)) (lf 3293511)) (node (node (lf 48929945329673) (lf 109958276907048) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421881) (lf 134703463465030) (lf 106115691421881) (lf 106115691421881)) (lf 1108012517094375590) (lf 3187075)) (node (node (lf 11476967587) (lf 12214550582) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 792708308187611144) (lf 57730333745161) (lf 57730333745161)) (lf 1728691) (lf 1106010))) (node (node (node (lf 7158066364012550996100) (lf 12214255640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 900822186095870010) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 7969741119849947774998) (lf 6510288981) (lf 6510288981)) (lf 3522841)) (node (node (lf 1433739) (lf 8486403079600620503068) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 1008922871206723668) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 972870984980430890) (lf 15101321433) (lf 15101321433)) (lf 3359067)) (node (node (lf 1286173) (lf 1026943867054456872) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (lf 109412288176133265261609002) (lf 109960491499544)) (node (node (lf 125355869642914) (lf 116561118134336) (lf 125355869642914) (lf 125355869642914)) (node (lf 13826089098) (lf 999873891047030792) (lf 13826089098) (lf 13826089098)) (lf 16712130791) (lf 837769595577647158))) (node (node (node (lf 11074183301) (lf 109957203165208) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 1008911876090445888) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 101165405372442) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 10403094675) (lf 8486529180390187106332) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221082) (lf 125351439925338) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 1071975470918910040) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 1302559) (lf 11543593004) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 828744803935240200) (lf 117111478853827) (lf 117111478853827)) (lf 1648378493627121710) (lf 100064886702120)) (node (node (lf 1035927981531652230) (lf 737356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695947) (lf 6051225687487578062860) (lf 1695947) (lf 1695947)) (lf 1007707) (lf 954873081494143048))) (node (node (node (lf 79791760533807327459983364) (lf 10469310492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 109958277054536) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 7453277329477995986980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522875)) (node (node (lf 116558702747794) (lf 15033172008) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691405495) (lf 101164466003980) (lf 106115691405495) (lf 106115691405495)) (lf 57731273252903) (lf 3309935)) (node (node (lf 14966841503) (lf 954857684640301100) (lf 14966841503) (lf 14966841503)) (node (lf 127007486173379) (lf 6272640657369000624136) (lf 127007486173379) (lf 127007486173379)) (lf 974931) (lf 12214255627)) (node (node (lf 58827831877675) (lf 16643981402) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 972878683977744396) (lf 6107603027) (lf 6107603027)) (lf 16510599358) (lf 1117009265149542484)))) (node (node (node (node (lf 1335429) (lf 100059182333976) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 8265096208204882935862) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 6125012669280108625942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 80999653353768227677749252) (lf 10469851164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 7114276940) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087631) (lf 7969885243834116915238) (lf 6376087631) (lf 6376087631)) (lf 3260747)) (node (node (lf 1261056275853246472) (lf 123151745384488) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575609) (lf 118759604838488) (lf 12953575609) (lf 12953575609)) (lf 57731273498665) (lf 3416479)) (node (node (lf 12013854883) (lf 136351656640566) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 1071957875511640072) (lf 119310502125765) (lf 119310502125765)) (lf 958549) (lf 15033524320))) (node (node (node (lf 2483101701) (lf 622616) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1035930175722324026) (lf 3154468903) (lf 3154468903)) (node (lf 6510288969) (lf 909828289865531414) (lf 6510288969) (lf 6510288969)) (lf 3375389)) (node (node (lf 1695879) (lf 85767947386908) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 8412724220483030745172) (lf 16644571321) (lf 16644571321)) (node (lf 1843421) (lf 891809490222497840) (lf 1843421) (lf 1843421)) (lf 3490139)) (node (node (lf 10537361557) (lf 125351439925288) (lf 10537361557) (lf 10537361557)) (node (lf 14161600707) (lf 6493884492663606050824) (lf 14161600707) (lf 14161600707)) (lf 1941613) (lf 10469212171)) (node (node (lf 125355869642884) (lf 126456722931776) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710789) (lf 6124985642184786214924) (lf 59928551710789) (lf 59928551710789)) (lf 16577781943) (lf 1026920777309929483))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 1026930672914759752) (lf 1450033) (lf 1450033)) (node (lf 136903762026697) (lf 828753601907441700) (lf 136903762026697) (lf 136903762026697)) (lf 3178801)) (node (node (lf 14161207443) (lf 837764092583575592) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 8486529217773582450784) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076771388835266596) (lf 891820485338775620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079)) (node (node (lf 4228112407) (lf 7379535393577343860780) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 675614717875765256) (lf 125907571875973) (lf 125907571875973)) (lf 16040911055) (lf 123151745089547)) (node (node (lf 57727112241189) (lf 868428) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 6493992581253686394892) (lf 13893198023) (lf 13893198023)) (lf 893021) (lf 1117002667811340360))) (node (node (node (lf 9195012228) (lf 1026906483658653724) (lf 9195012228) (lf 9195012228)) (node (lf 12282388627) (lf 9150593976835685220424) (lf 12282388627) (lf 12282388627)) (node (lf 6241869909) (lf 101166076461092) (lf 6241869909) (lf 6241869909)) (lf 3309887)) (node (node (lf 30238650343447) (lf 16643981352) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575583) (lf 1103512759985618956) (lf 12953575583) (lf 12953575583)) (lf 108203214755541699262988326) (lf 3391859)) (node (node (lf 15101075613) (lf 1116987273641558060) (lf 15101075613) (lf 15101075613)) (node (lf 1035941177416278150) (lf 7305658325498614562824) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 811091) (lf 12483387450)) (node (node (lf 90068884532267569981440010) (lf 136354475212896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 5682272796012252938260) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 1035951068658057312))))) (node (node (node (node (node (lf 155653) (lf 125351439925259) (lf 155653) (lf 155653)) (node (lf 837764100167843978) (lf 136354877866086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400632900) (lf 7969759133148945661972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 1138699) (lf 7379472334386467536924) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 9150620998433449492552) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 828759099599880230) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 86871553228934) (lf 102261695397928) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292335) (lf 134702523777060) (lf 12819292335) (lf 12819292335)) (lf 135805726941383) (lf 3375481)) (node (node (lf 15033958556) (lf 1026915280154820652) (lf 15033958556) (lf 15033958556)) (node (lf 40136939708425) (lf 8781397851398063046664) (lf 40136939708425) (lf 40136939708425)) (lf 2007267) (lf 13422911560))) (node (node (node (lf 1597575) (lf 125351036780568) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1116992771199811638) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973270551) (lf 6493992586751244533782) (lf 5973270551) (lf 5973270551)) (lf 3293455)) (node (node (lf 94567463469188) (lf 837755299711893532) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651925158) (lf 1117015860944044108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 7969786166841337839658) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 85232590957989897410068490) (lf 1008922871206674472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 134703328591940) (lf 12953526449) (lf 12953526449)) (lf 66527500738601) (lf 3383707)) (node (node (lf 55528357404707) (lf 123157785346106) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564270277) (lf 7453376393276635529224) (lf 14564270277) (lf 14564270277)) (lf 8121147495) (lf 15436177510))) (node (node (node (lf 9463472261) (lf 15435874328) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 8486529196882861523002) (lf 7449600047) (lf 7449600047)) (node (lf 8120901657) (lf 972859989864153110) (lf 8120901657) (lf 8120901657)) (lf 3162407)) (node (node (lf 1140957193) (lf 954848888949997596) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 1035944469642133588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 999907981276201030) (lf 7181492323) (lf 7181492323)) (lf 3408225)) (node (node (lf 10537312397) (lf 109962706092076) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 7969660047360073564168) (lf 46734412161093) (lf 46734412161093)) (lf 7315693613) (lf 85771235721244)) (node (node (lf 88859811120685952419553286) (lf 13422510152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (lf 1693419988264583256) (lf 102263910137914))) (node (node (node (lf 1237127) (lf 1035944469373550616) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 8412670170690432434248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354006204616) (lf 828755800930730020) (lf 136354006204616) (lf 136354006204616)) (lf 3408183)) (node (node (lf 46731190542357) (lf 1116987273641295912) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 134702523547656) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 8191327255104513048646) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359083)) (node (node (lf 1564831) (lf 7822320301741961707564) (lf 1564831) (lf 1564831)) (node (lf 8412670170696942895236) (lf 6272631650169745866760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958125) (lf 11543085067)) (node (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 828755799320117260) (lf 16040845519) (lf 16040845519)) (lf 1941693) (lf 123154631229516)))) (node (node (node (node (lf 548875) (lf 1117019160754192486) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 8265042165009354391606) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 7453367392674450538516) (lf 119311307530437) (lf 119311307530437)) (lf 3178761)) (node (node (lf 614411) (lf 109961632350236) (lf 614411) (lf 614411)) (node (lf 11437512780695877238806) (lf 1026937269984591948) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 882806693175001126) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 13745439023113) (lf 109957203165224) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 1103512761730449446) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720846534) (lf 3473785)) (node (node (lf 2886000675) (lf 109963377180726) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 828759097586614280) (lf 57730333745221) (lf 57730333745221)) (lf 2023603) (lf 14228185172))) (node (node (node (lf 1335443) (lf 11543085080) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 9150620988537844842550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856315781142) (lf 828753600967917590) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3277079)) (node (node (lf 647199) (lf 900805693421453340) (lf 647199) (lf 647199)) (node (lf 9076653868811560468630) (lf 126450951569484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556802136) (lf 101166479114282) (lf 193520556802136) (lf 193520556802136)) (lf 3359063)) (node (node (lf 6862900449933387776138) (lf 123151745499176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644342851) (lf 134704670769240) (lf 6644342851) (lf 6644342851)) (lf 108807751456828358694338600) (lf 1105944)) (node (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 8781541966586139164680) (lf 58829979623499) (lf 58829979623499)) (lf 7986798647) (lf 16644104312))) (node (node (node (lf 10000375941) (lf 102261695397912) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 1008911876090331200) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 828755800259641370) (lf 48933972287513) (lf 48933972287513)) (lf 3309863)) (node (node (lf 1812111379) (lf 1116978477548650524) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 123152416637018) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 111063023288394) (lf 15504007363) (lf 15504007363)) (lf 3539297)) (node (node (lf 103914386137229) (lf 123156845821996) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 6124994647185017716744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676909) (lf 1105960)) (node (node (lf 819750800901554310) (lf 13422641224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (lf 136905708437688) (lf 1116994971498381370))) (node (node (node (lf 22541666230281) (lf 1117015860944044056) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953460909) (lf 1008916274136957000) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 828759099465662500) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 117108525670533) (lf 13422362664) (lf 117108525670533) (lf 117108525670533)) (node (lf 96111964126363120197550110) (lf 1103463281961631756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 65428391796839) (lf 3162479)) (node (node (lf 14966579355) (lf 8486403088396713525292) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 7305649318299359805448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15973843120) (lf 900814492802809900)) (node (node (lf 10920940892388331929608) (lf 15301640282) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15034073288) (lf 7969786150348663422988) (lf 15034073288) (lf 15034073288)) (lf 16040845503) (lf 116557561413716)))) (node (node (node (node (lf 1106053) (lf 1116978477548142616) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 100061598548022) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510330671253) (lf 891794097059708948) (lf 121510330671253) (lf 121510330671253)) (lf 3293449)) (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 123151745499212) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 999900283486847014) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 1261056275853262868) (lf 1117002666804314152) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691421873) (lf 134703731900490) (lf 106115691421873) (lf 106115691421873)) (lf 1108016365720617126) (lf 3219847)) (node (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098123534404) (lf 909828288926007304) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1108019663920054450) (lf 737291))) (node (node (node (lf 1089541) (lf 12482723864) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 8265042167208377647162) (lf 3288719399) (lf 3288719399)) (node (lf 5973385289) (lf 747680008495218710) (lf 5973385289) (lf 5973385289)) (lf 3244315)) (node (node (lf 1695883) (lf 900805694495195164) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 1026937269984641108) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 972878686393663536) (lf 1843423) (lf 1843423)) (lf 3391835)) (node (node (lf 1279072873654468628) (lf 1035951066443415592) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14161584323) (lf 6051162634893771505672) (lf 14161584323) (lf 14161584323)) (lf 109412288176133265261412394) (lf 116557561364504)) (node (node (lf 1026915284114751620) (lf 12885639232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624688778) (lf 5534689831825006821388) (lf 13624688778) (lf 13624688778)) (lf 16712130743) (lf 100064886882358))) (node (node (node (lf 13221666949) (lf 1008916274136809496) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 954873077803089992) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 7969903251635556663322) (lf 66526426767385) (lf 66526426767385)) (lf 3309867)) (node (node (lf 12013707411) (lf 1026906484061798428) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844155546) (lf 126450951569498) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731139018789) (lf 122058139566174) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 7305586267904576503816) (lf 125907571876035) (lf 125907571876035)) (lf 1648378493358686254) (lf 102263909990440)) (node (node (lf 8486322024707295297670) (lf 15033172044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695943) (lf 6272586616372495335436) (lf 1695943) (lf 1695943)) (lf 1007675) (lf 1008916276754251848))) (node (node (node (lf 79791760605864921497911300) (lf 900805692213231644) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959840787) (lf 1117002666804461640) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 7969786163542802956324) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211583)) (node (node (lf 116558232961156) (lf 15301640232) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575611) (lf 1103490769752735756) (lf 12953575611) (lf 12953575611)) (lf 61029808136231) (lf 3342703)) (node (node (lf 12953313437) (lf 1026915279751970860) (lf 12953313437) (lf 12953313437)) (node (lf 927851487757353094) (lf 6494001586253917896712) (lf 927851487757353094) (lf 927851487757353094)) (lf 974899) (lf 12214951990)) (node (node (lf 58827831861283) (lf 125359358771296) (lf 58827831861283) (lf 58827831861283)) (node (lf 745555) (lf 101164465848332) (lf 745555) (lf 745555)) (lf 15973728446) (lf 123154631229530)))) (node (node (node (node (lf 1597573) (lf 102258474024984) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 8486457137089800208438) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 828747003898052630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162383)) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 136347495645260) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913153249393756454942) (lf 891803992664358950) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375437)) (node (node (lf 1269787) (lf 125351037075496) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 134705074077790) (lf 12953575601) (lf 12953575601)) (lf 66527500755017) (lf 3441021)) (node (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 7305766411889671651336) (lf 110514274869385) (lf 110514274869385)) (lf 2040053) (lf 15301640203))) (node (node (node (lf 4630585349) (lf 14227767320) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 102261695545402) (lf 4228243499) (lf 4228243499)) (node (lf 8120967257) (lf 972878684648833046) (lf 8120967257) (lf 8120967257)) (lf 3440925)) (node (node (lf 1433759) (lf 1008892084881031196) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 8486511196778003169364) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 972874283515314224) (lf 1843417) (lf 1843417)) (lf 3539291)) (node (node (lf 10537361549) (lf 126450951569448) (lf 10537361549) (lf 10537361549)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (lf 7315742821) (lf 10470121500)) (node (node (lf 1368103) (lf 12885770304) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 1035927979182309430))) (node (node (node (lf 188423) (lf 116553870311448) (lf 188423) (lf 188423)) (node (lf 35737416605737) (lf 109958276939848) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930377) (lf 7010510435711887654948) (lf 136904298930377) (lf 136904298930377)) (lf 3211569)) (node (node (lf 12013756563) (lf 900814488306286632) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 9150621011627589025888) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304034852) (lf 8191327254005001420868) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424615)) (node (node (lf 6375596055) (lf 8486340038001930223660) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 8781325793804024987656) (lf 125908377182341) (lf 125908377182341)) (lf 16040911023) (lf 125353654517800)) (node (node (lf 26940786663433) (lf 16643981388) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 7969732107153134878732) (lf 14966972619) (lf 14966972619)) (lf 1711434936395595868) (lf 1117002668079775816))) (node (node (node (lf 109960357789828) (lf 1035913683047612444) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824099) (lf 8486529204579442917448) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 882795693897973796) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 3691192343) (lf 1035927976698888232) (lf 3691192343) (lf 3691192343)) (node (lf 105015911309471) (lf 1103472078591655956) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118569510) (lf 3424627)) (node (node (lf 12886196380) (lf 954857685043019820) (lf 12886196380) (lf 12886196380)) (node (lf 1035941177349128326) (lf 7453232278088559411208) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811059) (lf 12885426187)) (node (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 828744804740546580) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 1117015861950873696))))) (node (node (node (node (node (lf 286725) (lf 1117018061242564708) (lf 286725) (lf 286725)) (node (lf 837765199679471754) (lf 16643981418) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102762974726248130400632852) (lf 7969786154746709934100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 106507) (lf 100066027552796) (lf 106507) (lf 106507)) (node (lf 11437260579116744491030) (lf 1117002666804592712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820749) (lf 7969786164642314584102) (lf 6241820749) (lf 6241820749)) (lf 3178821)) (node (node (lf 100065692762246) (lf 1116994970222805032) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292319) (lf 1103500666968145956) (lf 12819292319) (lf 12819292319)) (lf 135805726941351) (lf 3408249)) (node (node (lf 1335331) (lf 1035922479409578028) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 6494019600652427411464) (lf 57730333745223) (lf 57730333745223)) (lf 2007219) (lf 622599))) (node (node (node (lf 1204363) (lf 126450682626072) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 8486511180285328752694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5570617367) (lf 7453223278585886048278) (lf 5570617367) (lf 5570617367)) (lf 3326223)) (node (node (lf 94568470126730) (lf 864776895462899740) (lf 94568470126730) (lf 94568470126730)) (node (lf 9076653869361651925142) (lf 1035953265466703948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 792726999885283370) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473749)) (node (node (lf 102815008792731) (lf 1026937269984591912) (lf 102815008792731) (lf 102815008792731)) (node (lf 869299194305118384) (lf 1103500669249847366) (lf 869299194305118384) (lf 869299194305118384)) (lf 57731139051561) (lf 1105931)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 7969885227341442498568) (lf 13490495625) (lf 13490495625)) (lf 991351) (lf 1106026))) (node (node (node (lf 10000343173) (lf 868376) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 1026922976736215098) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 6272631660065350516762) (lf 53332287332425) (lf 53332287332425)) (lf 3211559)) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 9150621005030519259220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504023779) (lf 108864000032838) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 12684861589) (lf 11543347244) (lf 12684861589) (lf 12684861589)) (node (lf 55530505183301) (lf 8191020976244990836744) (lf 55530505183301) (lf 55530505183301)) (lf 7315497005) (lf 85771235835932)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 7305577262904345001996) (lf 5302214727) (lf 5302214727)) (lf 1693419988130267224) (lf 102263910252602))) (node (node (node (lf 1368199) (lf 1117009263874179096) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681310224) (lf 8486457146985404858440) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007624) (lf 7010528450110397169700) (lf 136354476007624) (lf 136354476007624)) (lf 3522871)) (node (node (lf 46730922074117) (lf 12214255656) (lf 46730922074117) (lf 46730922074117)) (node (lf 864795044787617948) (lf 1103489669972656136) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 972886378143219782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391851)) (node (node (lf 1826975) (lf 900814489514475564) (lf 1826975) (lf 1826975)) (node (lf 1026937276495052932) (lf 6493992579054663139336) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040960177) (lf 11543863340)) (node (node (lf 57727112224777) (lf 14227947604) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695945) (lf 7453250294686092181516) (lf 1695945) (lf 1695945)) (lf 1810621) (lf 125353386082380)))) (node (node (node (node (lf 286739) (lf 136348770959466) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 900819988146356278) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 7969876226739257507860) (lf 119311307530389) (lf 119311307530389)) (lf 3211529)) (node (node (lf 1155211) (lf 10469605404) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503480342) (lf 1035944469373550668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101304989) (lf 891813892429758502) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 48929945346069) (lf 1026930672914726952) (lf 48929945346069) (lf 48929945346069)) (node (lf 21475369022) (lf 134702926594110) (lf 21475369022) (lf 21475369022)) (lf 1108016365720846502) (lf 3506553)) (node (node (lf 6644129827) (lf 12214435894) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 7305703361494888349704) (lf 48933166948361) (lf 48933166948361)) (lf 1859795) (lf 14227767307))) (node (node (node (lf 1597587) (lf 1035922479140667416) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 1116992771199942710) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104419557378146326) (lf 7305658333195195957270) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 8265042150715703230492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136902151184567) (lf 1117019159478976588) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321437) (lf 7453340383171314171946) (lf 15101321437) (lf 15101321437)) (lf 3408215)) (node (node (lf 711654513434574986) (lf 126450683035688) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 118755511042136) (lf 5033746499) (lf 5033746499)) (lf 61030076604459) (lf 1138712)) (node (node (lf 125905692565637) (lf 109964048269376) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 8191327221019652587528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974903) (lf 16643981323))) (node (node (node (lf 11074117765) (lf 109956263641112) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 1035933474257207360) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 7453250302382673575962) (lf 66526426865689) (lf 66526426865689)) (lf 3326247)) (node (node (lf 1812127763) (lf 8412724189696705167388) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 1117015860944044122) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 999917876880851032) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 121506572181645) (lf 125355869110316) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 6272568599774962565128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 327691)) (node (node (lf 1035923583015338118) (lf 136352864600136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 666609717644263436) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424) (lf 109960223096904))) (node (node (node (lf 40134926082057) (lf 1035953265466703896) (lf 40134926082057) (lf 40134926082057)) (node (lf 105564995961004) (lf 1026930672914874440) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 7010555471708161441828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3473723)) (node (node (lf 85771907383428) (lf 622632) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732417495893667069982) (lf 1103475376589717516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029942616135) (lf 3244399)) (node (node (lf 12819095703) (lf 900814490588217388) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 7969732104954111623176) (lf 127007083520195) (lf 127007083520195)) (lf 1007735) (lf 1116987274916986924)) (node (node (lf 1400875) (lf 15435874394) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 792710507210866700) (lf 1728595) (lf 1728595)) (lf 16510730462) (lf 1008922874092453972)))) (node (node (node (node (lf 1138821) (lf 94560953106456) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786243596) (lf 1008906378532192310) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406084) (lf 972858890352525332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 125351037190220) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338139) (lf 101166210678822) (lf 6510338139) (lf 6510338139)) (lf 3457353)) (node (node (lf 10330573011789929414664) (lf 116553870311464) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575613) (lf 111063023444042) (lf 12953575613) (lf 12953575613)) (lf 66527500755045) (lf 3375485)) (node (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527523827993837576) (lf 972878683709308936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 991349) (lf 1138778))) (node (node (node (lf 872488965) (lf 12885426200) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 8412616119798322495546) (lf 4228259887) (lf 4228259887)) (node (lf 8120901717) (lf 7453250300183650320406) (lf 8120901717) (lf 8120901717)) (lf 3277083)) (node (node (lf 1302663) (lf 9150485866255372320796) (lf 1302663) (lf 1302663)) (node (lf 16644513974) (lf 116555346821204) (lf 16644513974) (lf 16644513974)) (node (lf 15101305049) (lf 101166881767472) (lf 15101305049) (lf 15101305049)) (lf 3440987)) (node (node (lf 1279072873654468620) (lf 1117015860944044072) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15235326147) (lf 6124949611188743929864) (lf 15235326147) (lf 15235326147)) (lf 109412288167125515646877738) (lf 123154362794008)) (node (node (lf 125355399856260) (lf 123158187999296) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 5682263784414951669772) (lf 113263322349706) (lf 113263322349706)) (lf 2023655) (lf 954863185889493046))) (node (node (node (lf 13221798021) (lf 1026930672914726936) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 109957203198024) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493385) (lf 6272640672762163413028) (lf 123709622493385) (lf 123709622493385)) (lf 3326251)) (node (node (lf 10403111059) (lf 9150620974244193681436) (lf 10403111059) (lf 10403111059)) (node (lf 846779546229620890) (lf 1117019159478976602) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 130854232637544) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506533)) (node (node (lf 4228112411) (lf 7379517379178834346028) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 7453160220494521352200) (lf 125908377182403) (lf 125908377182403)) (lf 13503516619794991923246) (lf 109960491499560)) (node (node (lf 26940786663461) (lf 15301640268) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 828747003226963980) (lf 1827023) (lf 1827023)) (lf 1007725) (lf 1026930675263766600))) (node (node (node (lf 79791760605869319544422404) (lf 85767007567900) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550856883) (lf 8486511190180933402696) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 792723701350400036) (lf 1810525) (lf 1810525)) (lf 3244351)) (node (node (lf 954848892909928580) (lf 15435874344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 1103492968776024076) (lf 12953575607) (lf 12953575607)) (lf 108203214782563847118798918) (lf 3482023)) (node (node (lf 15100797085) (lf 1035922479140929580) (lf 15100797085) (lf 15100797085)) (node (lf 8486430125394151096454) (lf 828753600028393480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007715) (lf 12483354682)) (node (node (lf 90067113590792198824411146) (lf 126458870415456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586627) (lf 891789699013197836) (lf 6107586627) (lf 6107586627)) (lf 135255903944894) (lf 125351037190155)))) (node (node (node (node (lf 1138823) (lf 109955994943512) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 1008906378532306998) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 7453178242589612261398) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211535)) (node (node (lf 81000834017446539126980612) (lf 7379517370382741323804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 1026943867054456908) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321423) (lf 972868785957175334) (lf 15101321423) (lf 15101321423)) (lf 3490125)) (node (node (lf 50031738724379) (lf 126450682921000) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 16443179112) (lf 106115557171377) (lf 106115557171377)) (lf 66527500754985) (lf 3473789)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 7305793433487435923464) (lf 14564270279) (lf 14564270279)) (lf 2007269) (lf 15301959780))) (node (node (node (lf 2483134469) (lf 737304) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 954865382698156090) (lf 7449468971) (lf 7449468971)) (node (lf 6510288921) (lf 101165136936982) (lf 6510288921) (lf 6510288921)) (lf 3522845)) (node (node (lf 1695903) (lf 1026906483658948636) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 104465953521726) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 14832345243) (lf 100067101294636) (lf 14832345243) (lf 14832345243)) (node (lf 14161633475) (lf 828743704423596040) (lf 14161633475) (lf 14161633475)) (lf 7315742797) (lf 819740903416971292)) (node (node (lf 56628540153895) (lf 136352327729216) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285601153092) (lf 6493920523659648335884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 66528440295513) (lf 100064887128118))) (node (node (node (lf 319495) (lf 123151745384472) (lf 319495) (lf 319495)) (node (lf 26941055115281) (lf 1117002666804346952) (lf 26941055115281) (lf 26941055115281)) (node (lf 1117015867454554312) (lf 7969741127546529169444) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244337)) (node (node (lf 14161240211) (lf 94563100622888) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 1035953265735155812) (lf 12685107357) (lf 12685107357)) (node (lf 125909316706469) (lf 972885278631592004) (lf 125909316706469) (lf 125909316706469)) (lf 3457383)) (node (node (lf 6375858207) (lf 837764095804915756) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276696404162) (lf 6125012661583527231496) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1958095) (lf 126452897726504)) (node (node (lf 57727649128487) (lf 14227816532) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 738667311682322444) (lf 16040714443) (lf 16040714443)) (lf 2007277) (lf 116557292929100))) (node (node (node (lf 109960357789828) (lf 85769020833820) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824083) (lf 1026930673317609544) (lf 12550824083) (lf 12550824083)) (node (lf 6241869853) (lf 972867686445547556) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 84022336846697872777953286) (lf 900822184887795752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325111) (lf 134702523645972) (lf 12819325111) (lf 12819325111)) (lf 131407143526599) (lf 3473779)) (node (node (lf 15033680028) (lf 8412670155297269645356) (lf 15033680028) (lf 15033680028)) (node (lf 1646665) (lf 7969741112153366380552) (lf 1646665) (lf 1646665)) (lf 679987) (lf 12886040640)) (node (node (lf 102815948431523) (lf 15301689444) (lf 102815948431523) (lf 102815948431523)) (node (lf 116562394103954) (lf 7969732111551181389844) (lf 116562394103954) (lf 116562394103954)) (lf 3252619) (lf 1117015860944044043))))))
set_option maxRecDepth 524288 in
private def p23055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75603381d483a3019c0e841cf80ce073a0e9c06703a5081e04982068403024c10042038126080a102c093040910662d0841886ef01a41bb410b80ca042a040c0630101028604780a0814f023c053410580ca0412270c59f09c113a62cf84e889cb167c27244e78b3e139a20fc5a1083d106e2d0841a882f168420b441d8b4210722e6c59d0b99173e2ce85ce99ef024467b412f812204ba096c09102590de6034837886f701a41bd4de98b66355a691c3391a4533b60338cec9bcf09646ce4d95819236526f2c2e1044d364e0b1810880f701940b1807a9a3b12d468e449b8936364c1784de382ce12cc0bf437d80d20df233dc6c10cf5040e03381630532040a680c1630185188e0498d0080ff018c024807e815f188c0574de1808a345a6efc3d7018501ee081801900f5020e02580829bbb030c01381049bb70964061490d875a24326ecc68b0c190ebe19783ae838b07140574d77847635da6e7c2471b9d187602d80af0c3a1c4c3068075000e35e21dbc095076d375e03382490185003e142800e9bab0f4c1d94dd389a606d204fc037013d189605786250d821bcc2aa4dc781920f1c6e34dd181920f342798dc68c4318840574dcf8126030a6e6c09304a636726e5c3d501851886310861100e9372625e83ec875f14bc1d74dc783d20e2c2ffc05b0bfd371630e80ae9af335e40e14d939b8a02ba37dc71b0df61602326c05301dd18ae308865e8c4f016c01e839100e5003e02d86270d8219340e0800f000e18aa313c05b0c2a18bc6c941c58c4e07126e2c6230cf31bc433c4d83802602bc6c185fc8cab1b0432a410780ca041a6e1c06502e204126dec06501a236f26e0c193045536fe0328dbd82c6041234ac67d0d2934ce0a28d328c3f187c0574dbb864a0aea6dcc05b018a026c0398db78c22186a0fbc2bf03ed36d623c83f5092e11c26b9c0671ae536ce04581f69b630974188466b8e3619aa023c063008e01ea1bac06907aa0cc41ba4d8b811e08746c546818e121a026d7c249039936b62e18dab8bba1c1c38d87188ca31bdc3284da980ca034408346098c121aa26b9c2491ae51ad638d86b48e131c2c3844da78c4a02ba351c71b0d45369628b8a469b47145c67f4da18092345a6cfc0171a2d36761ec80c29af701940b78d7a8c931c0c32446118e061842084c0650211365602f81dd1b2919a639286689b1f12f40c143b3812a0eca052c08f0149194e3298d8f04c5366e0238d129b2b00e403846198e2a1862681c5810bba340c37c4d7f89b216046bf86ce9b17013c0504d898c8e191638a86528c4f362c324460580be3652301c695015e181431345fb8c8a19342fd86030c1a1a4c6c4468f8c4202ba2ffc0af0c3a18842fd85ff0c1a1a3c6c4cd8900e93666381868e9b2f193436086929b2b06340e14d9380e2001407f4d918136098430c8d8f8e2a19726c6c09507a6030a6c5c7030c41198630186609b1300241b6436f86de14326bac071015e35d43064d8780ce0a540e646378de218da051c08f014536066c086449b0b1c4c322468b8e261a2a6c1c7150c3d04c604881308c5703fc038862b1b031c4c30646298e2a18a26bfc7250df106ee04981ba9a4302546904d7d8c061932373c71b0dcd35ee14b81029af3193405786030c4906ee1288202836706cc00d81ba9aef06340e04d758e2618726b9c191039935c6034833106f135be00e8d6d806206c203ec04b00f91c5e38b85dc8ccf15642f8460b8c16199a0cec19b033a16522e5c59d08b6172a304c6090e1d35ae2d085e89ad312142554135823e04d26accd590cd1181e38486070d020c326b3c5ab06d610aa6b2c5b50b3a0abc2e74d63832e00ca331c7250cc517162cb85c49ac30fc46a546fd81fa0a2a359c6fd0b011a9638586a48c771acc392863a9abf16c42f846318c1218c2338c6bb0d9619c26aec6a11ab71c943594d598e4a1c126abc59d0b951ab639286ac9aab0b4c16a827d0401354e6a785949aa309ac0614d4f805a00bc2684d4d8342094c1004d4b8b5e10fc6a4c0fd0859351e17185e88d0f093c10043f987e60fe42fcc34d00261a1c38985f89a8b17046a1c4a70e121c2c3634d418b3e13842f184169a7f166c21a83f1080934f600c802f06c134ee0ca819305ad34e616982d70126064c12882009a6f0bd416940d581aa03ba69ac09507b60ce41db4d3381a203ba000c007000208d40e182630c8a1c4c32d4d3185ba0b5a697c2e10bd134b605f817e9a5701a41ba462d8de218b2694c0b5017600ca693c59909ba34962ee86d30e161c720cbc195032e1652691c06907b60dd2690c3dd076d347e1f280c29a3b0f5c68dc167094534660b1817e9a2f018c03d4d158b3a16c42e74d1380c601fa688c4bb0bd10ec604a83330761343e1ea8d0d80d20e64198837680fb018c1d3807c87630f4c1d84d0b87aa0e841ba4d098bba0c3438c871b0cfd341e2d484530b89341623e85d3075a14fc23785dd0d66340e39287169a03094c10145358ba614fc1d6853499ff165c2e184d919fb1c1c368c71b0da133ee2e9847d075a11d267cc5970b4e11142e24cf781be04ba67ac58f0b16144c2868257039933ce2cb85a90b8933c61fd83fd006533be2ea827305d60b0a676c199049e0752675c4790ba6125c1fa846e83d706fc0f545c18b2e17021cac36b0729) (q (ReplayFast.packedGroup 6 0x2c4013810a9c3b38741164ebf8a9608aa337c54103e60b2429986eb0cdd3af638086d509ad3aee37585329c430f1c7104eb9845a3ade00b8029036d390e72185329d6b1d9c754c5410f5536de2ea8ea88c17182c38847bf8a821efa04fc03700e636dc04f4eb38c12101a72ace550dfd3ac673084049d5f093c0cc81ce9d5b0e440f384d5121d3aae1248ea29217249c48b8347121510ae2b8857b08553aa62a081f30e2e19a41614ea7833e06842ca4e578d6a395a752c08b0466369a751c191039d3a8605282e501453a7e192826e9d3b02341e486ca9d3709040af868e9d3305940614e9782ce030a74ac3e306f5374e1048dd29d270594125831d06111f9e67e85c289b7130c26d47d79d06030c04882d68f9f1f5c3e783490fcd1f5e1a583450fad3a462cb8e8f9b5633ca2e7ce370a6515d65e5811117690a3e15885ce850f0a1c2ba828e9d1b014c07a4e8b8a120752090c155019e0482744c24b04dd3a1e364871c81d312d41f64041808203a2742c52f0aa53a0e049825101853a062a580a48bfb17f43074db38316083c6d94e7f899a16ec2ca4e7d879e13bc1b64e7b82d2035c0854e6d87b639b273cc16b059a09441844221844e08ac0a582209cef0bcc13b82d09ceb130426c4e7387e210cc2034e718db61b3a6bfc4c11afd39be24685e881f3123420b40f381f200640794e6d86720dda735c6d30dd139a62a485e89ccf16741b4c2e50a9617a21afc35f003a0da2732cd571cc716242714e618d521c7272fc4790955397629e8e3a9cb71a8c36884d70af6101272cc7010dd614da19ac58f09c6138402b833506c11a76372869c9caf1b142534d4186b2350272ac6a5080d394e26584c90065394613480c29c9f0b742f44e4d9c9617d2717c47b1c5d392e2b0855f1c8d39262b080c28d031a041874e4782ee030a722c4371c69390e37587009c830ba41874e3f9b56170271ec5990ba21c5a71dc08d011638c271cc5990e0138de38486e89c6b36ac2e24e339b6a1adc38485c49c63130c29b4e2f87e611d26ccc05f0d2636646be868f0016070a716c08f018538ae00c81b09c530cc41cd8d2a9c4f01440514e25857e0bc2711c1e91c430cbc1c58dd986da376403a4e1f82ce377a70ec59f036d386e01e80c903d20e4403a412d82d2035c0964e1982b60a1407f4e1780a202922b3c3ab010114162b385e885270e7c08382931bd913fe27f85050b290a7624885e885270a4c14e833d867a0cec2ca4d819b02070a70ac14b0145087e10f80a49c271acc35b846e9c23157c2f74e0f896a060a18fc31f0bd1383614181089af735ec00c8d169c1711e437f4d0180ca3402704c0bd02f915ae2b585e89c0f03041f64e0587da15ac6884e0382e60c22700c04d014537fe0b2817c9bfb0b942a5822c9bf7092c0b98dde9a3f05cc68f4df980ae0d826f3c16f00ca379a6fbc105005e34aa6fac3e106f937ce11a84f10aa1347e12c8d1e9be30f841bd4def86620f846954ded87aa34aa111c3d507d905360a685e88443088c11085e8829f053c0514dd18b3a17a2296c1c30c8e193c34486e306a210dc29640e9880603a269dcd3b036136e66dc83089b97008c0d84dc78582340a6e2c4eb06f936e612c85ee9b2f0f541be4d91808a028a6bcc25904530f8c0614225845217941124725809e08840a480a08e47356c237472182de042238fc04f01451c6e02680a08e331774341830e8e2b05240a585e8866f0cdc19a85948ca708cc105818b0ca607e2389c71d0d92129a381c23503ae031c01f82130e0519d6026814501450aae322867485470a8c2c682aa8e17365c1b6449b82be126a381c0871b210fe602f8d78838b017c0e243f787ee0fe237bc08d1b8d17ee11a8dd080c301842fd41f7811607da1d7c08d075d1bd60438db88de701a46e5409f810e027a378c053036101d602d807480e3016c038407780b601da039c05b00e501e602d80788a73174429c45378ba214da299c5d10a6514c62e8853088e7174c239446f8ba611ba26dc59909b5048604481208383017c0e041f9811607e2091c08902450496044812486db01841b6409b810e026a0e3c05f038d070e02f81c281ff017407f409d810e0272205c59b081510262cd8408880f166c20341fb811607ea2e1c5970b850b0e2ea82c288eb174c23a44718ba611c2164c5d505910b1e2ea82c6858b175416245c78b2e171a202c59b080913762cc84dc89af166426b44d98b321362359c70b0d651b7638586dc8d631c2c35846d38e161b4a376c71b0e31190e38186428d971c4c6e246858e261bb2341c6850d0519ce34286728cb31a1432c463f8d0a18fa319c6850c651b2636586c88d771b2c35d46a98d961aa234fc6cb0d3d1a6636586988dd71bdc37546df8dee1b7a34bc6f70d2d1b5637b86d48c031c9430046e58e4a1b9236dc7250db519f633e86f48dc719f437146c18d821bca370c6c10dc11afe37886be8bfb1c542fe46898e2a1a22320c7150c81177639185dc8e3b1c842ee47198e321772380c71f0bb91bfe38e85dc8b031c042c046f98dfe1602300c6f90b01004e30080128bfb17f400942ed857e055c11e82ec9aef017c6bb4daf80ce36ba6dac5d31b6937ae2d985ca9a9b024c6a6468781261a1a06ac05301a9342e0348d0a89c7167c27141cd80ce07321dac0950769) (ReplayFast.packedGroup 6 0x302e0bd82ba97530c8415d45158a2a018c034806516aa12d425e8ba908462e9a5d1c58f08392d262e08ef5072d2d1e2a487c4968707cc677441585be04ba07bc37f01ee0e0625e8eda81ef10541bf80250042005428a848f091a0d841c080f7168d2d062d385c48703008400a80f700d2018c1c08b43071e302a1c0c38907022d025a3c06900c62d146088385181d10561bf8b490a2a10541c2838b0712304c66f8c171de22d1c6884415969201a40328415164f31041c98c42882b2d2420a842306fe01a46088b27168e17a45cfcef117552d2620a806900c62d245d3806508522d625a4cb49168e0dfc5cf8ef106fe2e7c1b285e8973f01a40318ba3071b0e1c1c68b9e969301a40318b4897670c842f44b4996862d141c38b4897572eac66c839319b52eae1c7839119cd1cc632e8b27071e2c8232ec38507160e2466f441586fe1cc428a87fb0cba2eac1c28389176610542578cdc97671cc43fd865d17562d1c5d94c19831a0fe260ac23b1b652ece1bf838507122ecc609c36516452ece1c4838b070a0dfc2f48ef119bd2eae28a87fb0cba12d45d54605847618125d5c06919ca0e4c6744b47804200540a380ee8cbb14543fd84b5168d1906320865c974701a40318b9d97560e045d14b4b86122e721b2c025002a16842cf8364882b009400a841506c12d1e031806917522ebc1c38bb2885710ac27b47fd88f62d2a3fdc4bd0a291cc63988efb00c601a45a18c13182a0e4c60884b109521ff428e8edf0ff51cc61bf80bb0e620e2c1c48c17183212c41f6473180c62d1c1bf84b509521cc42338b449dfb18043824efb894a145277cc4c30a7a136277bc4c709c52e4e5c98b829deb1a643874ef38982135a28ac37f1db5144628a85890a2139a62cf8e689de3009400a854906c53b7e2db8ede9ddf1b443574dd98022001c6ec4eed8a921382775c6890c1d3ba62da82af0b993b9e2a685e8972316d46ab47d587e2101239bc1d703b22e42315c62b04c512a62d884a91aad1cc6398843f08861f52398c73708761cc2772c18305c605fa5c9c1d7172512a62548eda9ac30ba46af44a98e5210c422d84a88d8f128c2f944a99dc60abc3c68799090212a436386b10ee235843964ee3816e060a770c1dd03b231b276fc06900ce156428a4edd898e144a76dc0bb07d90c666af85b10632173270ec5e11c39018603081c29db3081c10082771daf0b741694ed582d20412769c1891da3090c0e14ecf808a344a766c0bf03053b2e2dc85f09d8f06740e64b6b82be09141784657868216520e3c23b038d07e6046852f031a07e40e1825f96d6193a0fcc25f03f2195c5b5c67d0aa1097e12f8b6b0aa13afe34085c69d531c0437585309cef1bac35c4ddd820a0ab26c0c2db1ced35ae421889701ca278a683c0651bb932a603381cf0052030a31dc7070da2135a09bc63b026d320e2d88d56989b0b6c2f44c238ab230762db85ee983716942e047c98a861f225ebc3490fe3130c26b47ed8b720bdc2f947c9868e148c26b47c782ca3a0a3e2c4c709c11f0628c84c10a86135c1df87b98d3e1b5a1aac35506b600ca028c05101411ece0df8c968e83315c10847359b0201d2108c2110e6a1f342cb87b30ed2306c3a087c918461ee438386ed0eab17443e5474184221cd43e687550f221da4047817b0e821f1404c8bf50a520fac3e047b988f21f1a3dac48901ca320a3a4c2e90ccf16dc33342118e6a08443d8473f8a7e3b1a39ac7910e5316c42e646738b661732108c7910ece1ca439a82110e7e1ee408f808f01221ed45eb42119d821e443b387290e6a1d243cb85970166023c0498029012211fc08f82730baa31345eb8c1d0422177433982c5050a073462547498e8e1e4404a80930e8a1d240f983ad195116062c087bf8d5210123bac08f004e005c04880f502a11cd60bd879a8e531d9c3df87750e6a165c2ea87ed0e8e1ca423c8d070e0e1bb42a087488fdb165c2ea879708f21fb437687071a0e1cba3f6c49105c614ec6b547358eea1cd424084790fd91cd625285d50e6a112475447358e6a15043f84ea98b2e175467987071d521bb23dfc7670b2e17542428ebf0f7e1c5c6ad87b91d93047c6da4ebf9d7e1d9a762c4a30be93afe2d484850b2e17547548caf8dda1c1c21e85c48f6b02643da4ca38a9e0ba42f84c67891611fc3f1422d811e005c0498029036e08b262ec08f012608ac112854d1d6d315e170808f012609b475f4c23887a33ca60dc5410f952dae3608da68f6f130c26c47918f220ada39ac5970e6a1edc3f78dab1a0d1e4676080b3012a023c00b80930052167468b81cd0f220c9418d87750ef61d4460d81b10ece2dac3d581f30f161e5c1d68be70426328a5b5c09316d5306e19282e30126088400b80291d8a15340db4bd3875a14c25b5cbd318360afc62e8b6b03ba31ba60dcc6718460a1462b4bfb875a11ba5a5c3f3080d1e460598029039a3b043c8873d0eea005c68b872f0ef61d443cb811f01fa024460d8b4b037e01bc3d28deb0f091e463c88bfb0ee91e4639e872f01ca1e425fdc73d0ef6009c00b80ef1d821cbc0488797023e03f45fd46fd8b5e1bf2641c3f10872101a61bc1f3075a32bc61b828519053b1e26181f3188f0eb429b4bd3811e024c0488bd3188e08346244ec5811e024c19282249d87005c01481b09d83))) (q (ReplayFast.packedGroup 6 0xbd46aa82d51f43094c2f84d4d85a235342ca4f9f85ea17ca7cec7171ab633ea793c5d31e4d395e24b8e5719d53e6e7cd853f0a8225ea7cdc9890a8e2ac27ccc49105be39a27cbc5491ba1377617982771bb93e5608e8cfa9e9713847a584e89f27144c2878f9187c634aa7c7c0bd02e6355250fca1f08fa285a0cbc19703613e362da82771f0f0b7c7c34f8b84ee0bfc1694f8984ee0bfc1684f5d8ba63d727c3c2d305a2049c09486871bb90cde019827d066d1ac635886b69f0b120c23c8a9a9f07152c7274f81890611e454b4f7f849215b27becf7d08fa11e45524f7d959e120c54e44cf8b76133c2ca4f7b93aa11f44f54f798a4a23da766cecd07653dde2a584e094a70b5c1698251040129362cb8e349497292c526847d14a5292e23c8483149538fe2cb8e3e953f350c2e248d1834e23ba467c1a711e522fe45f88c30906234245fc48b090a2a92454c8cf0906121445f48a7914e293424588a8914f120c24288a690f3122c43c48cf953e122c4674f759eea275424588949eeb120c242888e9ee7275c2458896868315241a04f0f9e1e08027b8c27705b11f9e29e87e70fe13dbe2a286ec8f7f1efc3f84bd786922f5c3dfc7bf0dad349669287f09edb1b043494f6b86960d2452e4f0f89963c3a7b4ca030a3e23e27b3c5431ecb0d2c7584f6388f63d8624389d29ebf150438e4f5d87e63ac272dc34b1cb53d6e0d38cfe952b11ec243848115293d6613882d69eaf07bc718440b88161b5a7aac4cf1b5d13de1b5851d088213da71bce370a6113de27b85c49ea71b6c38244f78e1a1b7c27b4f518862320a6d1c4c10b4a368a7a7c44913ed3d3621e8aba9e97164469c4f498d0636c27a3c5b508c2355a758c59b1d610456355863302293d162d885ee9e7316c4778c45d1aad195e2d28f3887830d2c29f859b0e3a1bfc778869f0da60f041078baa867f0cfc32b48c78a7a231a1a0c031003a0d02780c5410a7e251a554c0990781261624589d092f30b6c13b82f305a525d64ba85450a8625e24bac9850a8e2aa2463c5410a7e25d21b2c201048e3c021a0c34106660d9245ec8bd1e8a22e424188c69e8b12142458a8a917b121c240848911793d0e28b8c1a9e83089c38f822a9e7f14fc29e88be88171aa42054f3d866634a41db4f3b8b1a34da79cc5170b8518ee1a585430c753cde17f8f358b7217ca78cc53f1e313986730840a9e6727fc29288f89e6314f43764f2f823a11ca796c5d1098614f4795cd2509b13aa62e884c30a7a3aa2794c5290a3a24e2793c4970e253c9637486d30fe13c362cb859914011f6e1758f0c802b00543ed46718ce20b22657c5a7195d38c629e8e309e470aec5824f218d521b5a78fce7708e906860d0819309c53c760b480d7025d3c6e26385b30a193c662628e589e2f16c47084d5d87e638bc6ae84049e2b00740db4f13817a060a788c36b09ed3c3e0c984e69e1b1a046794f0b8d661ba2784c5970b3627a2783c161018539662e88e588f0300543c04f058e0e1702781c5991de13c06129856c9dff066412782069df70e7c2884ef58b6217ca778c5d10a7a130c72c4edb9b56171a76aca010a7a281a768c5d50ba226aa74dc2b31631111e2238449139d3a2e2298ebe9c470f1c711463b8a2e18ea70ec5df1c391ece28f87b28f830d1c3e04e2580be3a6a620c23d1c492eae29e8c408cbb19745d54bd78a7a2f5a743c24b1d3107de11e81f6875f0f1c1d746f5806e1bd226dc53d09b539ce06b8ed49c7b095c7454e3b890239ca69bc2db1a6d1d562ea87549c0b05b467b414f809a053a6e5c4f500c136ce1f28253018536561f08e288c13182467c4ce98b9a355c287850d04aa0a541f08e2909ca33960c881cc99c709dc1524ce187ea11d266fc4591bd11ea63c487a908fa1e523d4c5490f3a14ec3d48e3b0dca38f266ec2f71d95336e28d81a70a8a39d266cc24903a533360168019036d32ee0c881d0997303240304c9d864a2d62030cdd900c1071e0c681c6917711ec45d4c43999a335c2978cac98830d2c26d48bb8912121c45d4c39891a106260bc34b06922422609c1890482070209ac47f02690cde2ca83371823133c0194c0f85b60b5a343c1990d0d2ebe4398883034e225a5cfc54b04dd2d660be818304de0da62478368965306440ea4b27887210fc2228abe8ff7150c26b463b8b4a130431d85c281d313d4768401580ca1fec0748015164e0e241c58c44964f01940318b59070e2d6a1c0c47b07e61012074c37f070203a2303c6070b8d145674384ac897312c425144b7896e17a21b2c1b109cd03de2d0859d08bd03a607b80e9021a1cb2074c0e9084a0052074c01506fe018c76d84b508522eba00ac7fb00ca01a400a8c3906fe330c76d84b50846331200ac51501ee01a400a87fb01d232e41c98cba81d31fec1b280f70a2a12e408680c906fe02ec034806700b20ec45948393193a338c11a8d950c1a03a45938ce89653043406480bb00d2019c02c8c9b19c208d46ca860d01d23394593c15d1d3912e60348065164d0d9628a806906fe0e045d5401589720d9400a44b986fe0e041bf8069173d005603480e106fe02ec012801509722eac1f68e0506c20d8c25d84190b1e138c10d8c0e89730c9477184b9064a02e405b817d0bd20b9474f436586fe01a41b28b2907222c82607c0151b95) (q (ReplayFast.packedGroup 6 0x85e80a82168f6f16cc778445d88ba1edc3efc7df08f611f454947df9572121c54e47b785be3f2c25385b11de238bc2ed87e108f611f4548897314261f7c52a85af1c960fd424a885d122e03f40d38527085a3bbc3db47e19ec2277a3e7c2df0606049c16947bf8692297a357c3010ac217c2300c49f0be911764ba82df08ba16c43df83f50d5e16c456c85b70b46166416f87cf0c02357455787010daa336c491460195262b1c1d68f8f0e2e047430047bf8b622b6473b8fc915711abe4c189891aba25ea22ec45d0d5e0fd42e989750f7e1f3e5648f6515611efe22e86af05be27a46ae89dc8d5f129c77886af12a60fd44ba82df129235744b183490f7e237a357c6af07ea129c77885d312ea3dac4f346af87ea129c16f8ef10b3a3ffc08e85d312ea3f2c2cc86af1ebe3ac435d87cf08e2125472546af8d5e12547258f8f0fbd1abe806847088bb25d422e8ad915723f2454e445d92ea11743fc87e10fd617447e4445d85be129c7e58e4b092a355c22e89750af23e0222ec4a708ba38bc4ba85991f4215bc2e88ab714463f4c43486af1a913e864ba8f81a002277a725ce4b0bdd39de2d88a9c9b6b0c047d082d0918f39dc67d44a79b6a129c4fa84a71b6a27fc25388c7094e36d47c0902920571744657c597195d40a62538db520653f1674787709f8314c473b84729f3b11f45514f8f8ba211f47ce4c11899a30426dacdb51f6e3e3a6dacdb513f23e3c6da894d0b4e40b27c7cdb520513d6e29e81a720553c9e261853d1eb536d66da8f8f1f8136d67e284790ba640d42cc82df1e4e254c2a2871d0d7611e42e98e8f133236d408e8f8a9e4f3f1429e84790b323c9a7edc9d30f9227127e2cfdb206a3e3c4a58fc51f6640c281ad0351f1e1664503849707ea34144ee50359f1e27ca67ec53d19f938ce21e8e328d630fd43584f5b8a4a3d6a205c34b08162eaa819cf8f140140c62a285991f7e3a3c4c9502f8ab2308c6fd856c9e4b3c9480b49358a2e149449a502d8a7a23cc467902b8a4a33f2814cf8f13f5409e7478998a04b25544f98a07078227724c0c5450a7a260267ec5c119fa1eda358c5af01fa125c358501d9e422eaa358c6b108e11c8e39186ce878317441e04f8f85be3e3c80e412985be00b4094492d923611f4496502387c21442810cef52016128a80fc46119054076717901b85621ca280cc81901fa239a1e0c3ad0781405e26185329a4b174469250158cb21b62809c48108f22ad2569c5d30ba22b4a808c4790bb91efe29387be9d771c042618ebaa01f06fc27c500d8d763d7a805cd5f07ca3bd2358c6b10859402619f83b6a00f39dc298422980d208a27b5cf6b1d61401628c8e749eaf03f408c4e41892a390477a43bf875a0efa6aec3ad06960e046ae86a7023a1bac7ab82d6a00716c4147500193da274c7e4c34b1f9125d646389749fff294c16b802d00620ffc7534f2d8b323cb27fec34b0f7d3fee12982009ff3095c7634ff789c2015c0d84ff5887610fc4284855886a10e442a4ff1892a10b27afc5d11ebd38ce2d38e329f2f02fc1f641eb84ba07aa674c4c719d13d262a784951e89358606082531d8934ee2a78d6099d71ac467544a7894e0b7c7cb813f1a7517767a485dc9fdb356c2384feb88c234527e7c5d30ba22a6a7d1c49505d23bd27ccc3f5092e352a6b6c4950a62153c7a2436180ae35b41b04f8d852a0b427a5c02d00620ffa717c2ff1f1934ee7e785491e96138c02b8d3a9aab0bd46aa4d3f868a34fa253cf99152a3c2478084a713e63e647f589de894f3e6425389e913ba27ec78483f31f46281a253cf991e123fb47df8f99152a3fc47fa8ff705be3c041d684491c5e1adc35c86b50d4a1bac362838106863bb425f85890a62153c2f78495094d38be2a48e2f023a3d2c1a18f5c9fef11247808fbf1f322a547478fdb131d3fd678089d1075a1c7435d8cea9fe7153c2f74ff19e023efc7cc8a9513ce11247478fdb13313fbe1a18eec9fdb3e6454a89e11e023fae7df8e449eb3095c0e64601898a3c6430081ef1eb139162d38e449fd312542f94fdb85be3f6a797c5491ded2ace24a8f2e952b2a545594fe79d1e263a7f2cdab19e626427f1c49518453ed62a484e8802718dc0094f019e023ed44a94fe1814a05427efc3f319f53f7600d803106c13f6e7c581271fb53f4e35186ed0ba615e42e88fd308093f6e17f8f371d963f662af84a295672acc241847915112ace545847d15653f5e2b98eb09fab29542418a629fa72a6c1a28a72956f174c2e88ab69fa316a42d28a1c9f9f16442658a529f9b09741864fc987e23ac26aec47b1ab92afe7d382d0888f2afc223843d164e219a55fcabf086e3f2255fcabf0882298a7e5c0910052294a7e4c43514f53f1e08282a29f8b10f44f94f8f8b620bd47cf8d5f07ca128c0588f8e9f870ecc1efc3dd07be3d127e0cfb713f610fc4244fbf8ba617444f84fbd892e27c27ddc467082d3ee621d843f10713ede21e844510813b6e2cb8eda9f6b151c4ed4fb3890611e44e94fb185a60b540498fa69f5f024404982d49f5b0f9468d4fab8162060a094c12914a53ea6222844110a93e9e13e827f00653e96048808f02a1355616a82d3012616346aa4f3b9e763e7a56cc5d30ba22b627d1c4971a09288e2e985d114452856241847914293e3e0b68f8e9aab) (ReplayFast.packedGroup 6 0x2dc05d84a28afb02dc3b887ed03050a1e1438ee289fb0f3c0c4870a850f1e6461787ad092a10f42d185c50e1a1c1436f866309fa3e542dc87710b6e1e842d1828d050e15f417485f50a9e352c27c44fd8b4616dc3d085b90ee212542148f87087a171438286630e1a1b7c27e82e905ea1ddc144c273051113f62fa854f09fa352e28f874c985f16e43b8806900ce01947ca8d4b185e03f43964d4b8f321eb47ca85b90ee210f42d185c50e0a198c6a5857f084e0a326a5c5a30f5a1e6421e85b90ee2171438286ad1a961cb27cac5b90ee216dc3d08f87837e1d323d6c5b10f59351e2488d469f030d647764f7b8902112454f45fd8bfa01d2759ceb30b813dbe13982eb05113dae2a5826d0ad93d9607e8c349ec715345d1cba309cd1f162a483590f893d8628487d69883055c620445d8a7a11727afc53d202d1fc629e87f0835b15340d6449b80ba126a674c5b319d11c2e27a870b01d13d762cc8f6e9cc3166c73040f188fa1bfa02ac0551a7a03c2777c4cd1a553b862d885ef04b23bd2747d02f0ccd34fe2438d3e9cef17c41298db505aa037409746818d02170a726c55f1c9138d624f8e109c5f0c9c715c24d1d2d302617d82f901852e866048b97021a30f24c4c65d174226245d84d5d9f663dea1abc4c906ae13826a4c47b1eb9141e28385949a733f54240848714b134a629f8cf1890632ba0d6c4cb035a138a634ceff18d2143a652c1a1040d31a62ae820698a3132c56e4bf398fe2ec40ec8c9e9517114c545421583e608523f5cf630fd6277a5f6c2df022d0c36105830c97d3024404982d68667025419942d382e60b4a5eecbdd194a2fb41078c7497bb2f74105821317d12f765ee820d18d12e36059826e963707cc1614add8a92138a1a0c341076d2b260c98204832b16440ca8ff6958f00b47154ab780ae1382199c33300652ace136822e9563094410348df91be2552557c26d0f252a462488fba94e72e5c65a81dd1925294e2a4859f145f0b7c08b84a6944709540e7498987062e9a4bec3f507e22ae235dc5bb0d7616521c2c38516d23b8462d497b887a3ea24b9c2a901b61652491ccb518f2082c65548df935a07cc50346bb84f2237a1c2c6bb0709237e13d803290d30f5c1f647d784ae073a3c9c3ed07b215b20fcc24303f11d9e2b984048d77078c0eb8b768b032e6465b81dd192d10be2488cf1006603ac20c43c18a3a23b21d9c4331fe90e166428ee117190d4e2f6817105450b362478dd084ff09ec152413b827632140f08b8c84fb24dc0df8adc830f169c2e1413b83be07a45bb4117891e17a207ac117087203d2094c437088229a208bc867088629aa07ac43510b500561e0811704fa03d4253848f0b26061c20c80ed037200542de8277056a09c42cc8c79059a25d409484a7091e164c20b85bd04ee106415a8b1b01da09fc13e835302763e9c69483b718a21e4c7e2846b19950b36049808f0ece32ac1078bf2830f045c138801501ea129c22b89750253169c7df85990b8a061c38384c30da23f6c1fa86fa8243297423e8a72822f03d44ba801502520b7c7e585bd0f9e21a40858117056a334429285bd056a406461e4117894e115c090848f0b4e170438286ad0e0e1b443c08fbf0b32061c26187e7022e3f6c1a180e11c6a11f420e883b131e0fbc2c580fd1fe2392a0c3cfbf13e21aec4ed41178b4e170438786310e0a1ab438386d10b32130c3f38e351fb611f441d898f13820fd407e842f070a045a090c52300471494476401581ea129c24782df002a048401185930b1a09f420c86af040204ec16a4023894e123c16f812105a6008c2c5813b0831008e16f82d11f96129c35785f30402127c0118e4682431684253848f05be17a417f8303200604842c6827f05961594085849f0bda0ecc3eb4121894e123c090841902760c0c18084a705be294c011858082430484253848f05fe0c0c094810b05be168480185e90b160fec2088565076a17b40c382cd0faf0ad461e8cd3199632ac2978a2f01fa21c20c3c4a7091e0b7c529801b1fc10486253848f05fe0c0c094810b082e107c2c583fb076a0a3c15a8c3d19963304046832b0276017416f8133057a34e45298c5118f2061c09080cf0086004a2b2c5650bdd00563eb84a70b1a03d422c8457002a12cc3d88e4a8faf03d4253845908ae005416f8fcb0fae12cc72647d78f9e0b7c07a84a708ae116400a83010b030fa43eb445d898614c21e0c17b094d03d61e0845d04ee03d44f885d311be279a1e0c92308ba09dc13880f50ba214f426185991ec63f9c1a583c1129624fc1f985a90b010f061e0903092b303f461e492388ba09dc07a89df0fd614f42e885991fc91aee23e8e3488bb03d4434845d0d7627c42e988df88f6254c2cc8545204d1aee43482df0b32174429e86bb08f635747f346bb9296264c2d48f2711e111764f3886901ea117435d897c90d316e417f8f8688bb277c3f580f513020b7c4ef8ab708b9217617f86668d770b7c4b98959075a33cc38386b50dce38c40f782d707ea3e5222ec5991d1e3d7c37f870114261aec38486eb075a3d0c7188a1d03de308c55982d681eb117407a885c8f7f0d2c3df485d8fbe40944f440f5894e16347788c830f02163416f848f04fe03d42598e4a81eb005c07a8fa48ff316d477847eb88fa27423f0cfed0e2d)))) (q (q (ReplayFast.packedGroup 6 0x1ec42ce874b019e07c45ac8c5c83e31d443d2874b016609bc0f381e900b602540478085002e024c014809103621d846368c73189231c45ed8c63039e0a6414a83c7065e0e2c06284eb184a31bc1b68155047a180a067c75103ce07a43d285b50e9602cc00b8093005202442e680cf03e209bc0d887611892318c14a82bf18dd07c605882e502f9033e06782d70ef5033e0f381e900b602cc04a808f010a005c0498029012209bc0d88761189231c45ed8c6318e60a6414a83c7065e031401b8c251ee231bc3e58155019e1da411e81f11b051ef605a80b108b2128a3d2c7290e960ac23b0c0b3002e00a413781b10e551d5e2148c8e8e973ba43a082f50eb91cae0f081e903ce3162155c2ab0f6202c477485b51b1e355a18ac27717d10b5e049809104ee34c2155c72b05561d2c0598017012600a4048826f0a92201c3a0831505ae06c42c884e28e971d2c3a082f50ead1d2e80d87b08e57367c15587610f4a1d2c17a872a8e97023c049854d0e951cae00b802903621cac80d876e8f4b02cc058874106111cae04780930e561e9459a820b16751e96106820f16cd1d863b087b08ec715242b6476185561ca4158808f01261d74108854d05c208aa3a5c2dd04551ce605980b104220c22349cbb909aa2f12155cd9f05550af6049809105fe3dc2155c6930e960af43d2876309de13cc14180b3011e005c049802901221ca40e781b716c62dcc5af8b37170a062c107873916f2310415581f68e730a5c2f68b4d08522e02349c74b057a02cc01481d5012a024c349873916fa2ce45c284ef10151ce60588095004e024c27988030f7a042c3b0873901fa2d3c5ab8b5d04760f1c197852f0aae3db473e4693967a13cc40184f30f7a02c404a80270126042c3b0873901fa2d3c5ab83c7065e0db43498d7d0c0a077c57447618a4e1d8259ec027016202cc01481d5167a042c5a64b3d816600a40ea80b5016210a45c0842509722dfa59ccb730a5e2e12574c56916a1201e3a0875d812602443a9474b8e96199a3abc09301220b7416a475385b60b523a5c74b0e52203c04a809317122e542ac852f17351d2e2ac80b30052361c288472b96722d941098b86857b1cac15e855901262e2c04a8ba5175a14bc40742bd8b6617340478ae9016602c400b809300520af477481b716da1d2c5ac82248e97023c59e80931716083c5c6874b03ca2e3a15ec5b309d602cc0498029012207342898591057a303c3c842bd816600a40e68b7b002e3eec0498b8b03b60af46c48604857b024c5c5818d01222d840478b3d016602c41078c1503ee0af45a5472b9f8a1d8c3ae851b0a3202c4013875707d6201c085875316aa03f4395480781623ba40c1475d8166005c0148fc10eb91d8e403851b0ec53f163b080b3002e00a47e0c1cf16f6076c7ddc1b716d90a06018802f050137462a58dd09f6712447cec2e31cd13e162e8853f09161bb2566cf851f3a2b327d4c2f505ee1d027d3c8f313ea069c4a64fa58b4227827d0cdab0cad3e5630680709f0f130475e4d258a7a34927b7c5a90d01219655e845310c93cee2ae8d9c9e3f02d42514ee38b760ab229aced3075a14d42bd8f1e9da714fc1d6847d1f813aee2d6900e9c77152471d856c9cbf18ac66c856c9c5f059c0b08f3a9a9b0bd48058ef51abe0b6c71742cf859e38146a6429d8b420b9414e4973854a0aa40b789730209390617a83269c57095414a8ec699d315342714c899abe33a47a24c618a923a3a5c9c3e51c550b4e0b682d2851306fc14446418c822e4c5b846418c8207740ec8c768c8331840f18c8884c325444d481f3140506a60648233031600ec10581e304c219040d44e3b9e8a37ec6af4d458b4e125c6a24de5891e04ba6e5c5e30bce08aa022c04501491c8e23d83f309860d2c3fd83ad0e452fee1fa8bfa9b33124420e4d4b879e372a663c0c500e932e61298206987f16b40df8f6e86f70f541bd41d7987e31ec65b81d7192d30fe61f81e503b6321261fcc6d03be316a617cc090be52f561a387fa95c311646ab470b831a0f3c3854197834e2802024c049032d2b060f480788537074c0e7829b033920c61cc837480e700dc03947ad813220c21b1c01906c51e662d38a4c8f1b05c40844777811602245ea4363805e0d8a396c23304cd1c9e0cc824f03991bee0b181828dc72b6c560844915c11b161ed833906f900462788ed30c9e1b8c295400d9b320db4006801107f119fe2a58de48c57095c0e94621819218ac03a457d892e397a254c257165112662ac850c86671214389432d8d461b14256431785b60b540b08d9c858b015c19942c3990610c437687130cfe3902145c5991d750a1e2a58c4c831f13d42788cc681cf08d465c40e380b6188205dc093011e08943a540b98126093c06140b7873237ba02cc3170bd1004e00980bb05061e64032872d087e03f461e8c83056d004e05d85af05060a1c3cc80b9016e0164218857d0952125424c84970be60ba439680fd0e4e1e0422d878d0b3612041f887ad06121ddc14585d504e6199437d866b0d4638ec3ea80e701ca038c19682c50586048c0c780128f5b0a1c05b8f9f030515f62be872c8f43152c697457d81760a0c07e857c851717cc7cf82e90eee09cc145477185d23fa23a6c0c900e915f6033806500c60adc3a68b53185a078461f40bb8afa) (q (ReplayFast.packedGroup 6 0x2a59acea7040d0ce605f8167179a0f341e48bc717920ce41db4afb801e2f0a577c0c911b7004459941998472099a01ac199017a00d45e0469395de2f0a0ccc199073a2f420cccbb503323d845e38167033710a45e64199832206645de819b0d2605840b28bb705b22f0c15f8569177a2ee45df82250416236a349cafb176a02f43498b331a2e006c57a81cc8d272bec5da80bd17821a4c14c8ce495f70044599839d17a21a4c0b38191179a3d84578c429178d1a4e5dc81e7179d19f60b18574806b0a6401a452d879e0f2c5e38bc9073e348a1cec16502ce153c2fa43878ad22efa11fc05b048613c41fc86cb000e3e520edc069003e030c741823104aa092c5de8bbb177e063459a81c30c9e19f46f9852f0e69062668b8b328097007c0258bc303122bc45de404b846e09140254189846608fc025cbbf17a20f646eb4035839a00b4083401180222ed401a8bc70ace10945e5401180222bd403d403587420202008cbbb179e00d45e88da10102345c5dc837f0096076c0084063977200463498010806b2eec5e78569177e00d45e38063010236841ce86931f6a2bea01acbcf03be159c5e5807d178a0ca41c384f3046a345c6d0803517721a4c0c4852c87470dfc1c8837706622f12031c3e300c6024c12980c31a02059c5da8bcd08462f2c1d18d13003a3e4259ac01f09e613c45e38d7917a107e61e581f896432ed41508bc2963b08cc10582628d8b2f243628bc695ff10a457f4b15803e2f3a1c4c38909622f2a11dc23504762efc6e78bbc96270ce46854b1197820a645da4b0f976a2c2e7398bb6960313cc5e74aff82162ed257dcbbd17722efc112820b03ca238257cc16516b12bde1928bc095eb0a645e04af18e4e2bbe14a8bc095cf022c60c4ae583be2f3a39acd351791002e2788b0f0007000c0058734957701a45e7801f0aba387a007cbb50aea003a40fcbcf03b636845dc48098186186e1eb8e1088a7113c2298aba86cf20b444180e51291027e136809f15ca09b430d83670ace2cda1b3c26d0b3a186c159807b1602018c212842316262c740b383668c37167413682bb0c36159c58c461b80c6186c6df85830b0e2c041538425084605945898b1d06cf0f8440f421d865239f204fc59d04da0aec04f859d0b4208745908463163108761f5859f0b422c7c1af8ead1621027e10e8b3504322cec2cf85a106ce2b9c10e8b3504322cec04f8809076a2bda404c56915f608642c28af915de167c75b858304d214bc57886f315ea14342778eab10122c2c1f3881e95e3160c0b285f0813f09b430d8b3515fe08240628af1013d2bfe2ce85a105763a3457f8113021a2cf458c4af1843a09b458a859d05762bc258ac21d166a086459d859d04da0ed458a83bd05762c4258ac59d05762c52011c02313910d9e02b8366966b09b4595421d84da0874595c59d1e452c2e2cf859d16162a14488852514f92c3e12181e10c39207e2cf85e10a9639446e7808f1d71186e2ce826d05760084013861b1ca209b41f481828c372cac2cf8ccd160a00ec40f80d116020084013802d0b06161c2d08269041202fc07981331d0e05141538b0f15e20734062809b1612186c0ec82850c92304a40fcb2b04da167415d8aff0b3e33345828b35163209b42ce82bb15ce2c7c0f3881f021a2cf65808b3982c6363a40fc59f104a207c26a83a516212cde2ce8e9a95ff167415d8afe966b2cac2cf8ccd0b3a09b415d8b1f160a2bfc0f3811310312cae00c826d16692c862ce85a1164210cc21e89e8964316745908fa4961b0f8c1be4b0b961613c42798b2a96172c342778b0a966b345c5724b21886e27ea573cb3d166e2cd45928b21070e0e2c591856715cd2cd61bf8b34966f2cdc59e837f16720dd45734b3996960e4c1bf826d16712d2e59e837f0b3e16841af8b24967b167413682bb167a0e4458f4b3d84da2cdc572c59d05762b9259dc031003a387259cc59d0b420aec58c84bd08d12cde1bf8080966b167c2d0835e95d308fc742480b8b0231ec64b81d9173116062c081e103b62da22c0cc5b03ce2dda09dc13b0b0104c60b681308e5706540d946418c822ba4395880b0c822ba43958b6695d319040f281e703b62dd2405c1df16c5200e4e387f5890627023f7c54312c51f9600b80290f491f8e29f8f8e8c07131c2ac85b70c0614321ffc4c70ab2308c2db83ff0a191f2e1cc84e08f23165c6844751886e10f43f744998b1e162c24c440787e210dc203474799e63564677474598ce1d1c23e8744803f007c2cb80b10ea2060c0bf8c570f221f2c3f1875504221e6c39784530e2612543f647e398ae129a3e5c7cb0fca11e43f147cb88fa120c3fa479181621d440c18c571d691da604780931bf91d8622b8c388ea31d8400f87510a4a1e7a3b0c59f0a921d8462b87910ed208423d2c1b11e5d1e4616d8d108ed312d43f64761803e1d843838cf90e5d1d86058817d0a92123c2cf85e905ca3ad45f68755003e165c3a5c6ed0f1611f43cb401f803e1ec238cc3ad0a7e401c23743ff816e2d1a0f8c02b004e0ffa067c1f30515007e06780b500560df400f802b002e024438c8ee90ce607c43c8831b1f611c667d580cf016a00ac3d88d2b0f6e0df2301c0b500560fac69542d78b323aa2155c58d0b22143211ec4850e3107c617082db0421033e15580b30162) (ReplayFast.packedGroup 6 0xf1405780630042009c00580c301d22eec284825501722f445e18bbd03320bac02f40e9815e13ac031800d176a008400582850c0a037e5e18e83177901b60068bb50042009c005806c815f00bc6cb406d9bf62f0c6eb82851775018e1ea802f1a5600341bf80af0c5a184c0088b3300c62efc06f8575073601b45e240df95de2b045e740d9873e0e642ba8bcf0c4e2f12065c1dd02de001c0e040af801a2ed4017800b15da03645e180af015a05540318bb7177e004406e80df1666032c5dd81dd06fa13fc0ed8bd08197095428040af801a2ed406580ae81b300345da80cb02b602be07f801116660e7c2ba400383c2000c0e24063801a2ed4065802f0a020934124824b048e2f445dd8bc3177a34ac1cf8bcf09e2071c6be83a10c5e2ccc2ba8e1880bf009c005805f177e018c5dd8dd700be2efc0318bbb049200345da815b0116017411d802d078a0f841ed83e3015e369c5e68bc917a219e4360852f16d60a0c2ab84eb03a9018e0068bb502b6022c02e823b050a018c1e283e107c602bc5e68bd10cf22daa031c00d176a0a140ad823b005e018a02fc00d176a056c02e823b005e017c5dd828501b2018e031867705e103661e283e107c63a945e680e917a1017e02f8bb701be03740068bb502b601740168aed0a06036406083c507c20f8c0ea8ea5179a2f4414180e98cf62daa06ccaed00be2edc06e80df0a060a62031c6491b8a071a02fc735019600345da815b00be049411d808b01b2018c5dd828509362f3402e802f06fa13ac0fc8abb17a103661f083db179a11b45e44063847600345da815b00ba018c75286c1005e03645e8829909d634d45e4852f0aa1018e01783c500c60366284837c80c72f441e5873480bf00345da815b0116017411d86350c6e1844057805f1776018c24e406d9c362f3a031c25717a214b41e2800d005e2f3c6858d2b16660dfc2ba8ac080bf18e433d86550c6a19240c6828503ee070412e82ec801b00bc0068bd100c61294091800d17a2095c5dd805f04a62ef400c824d177e01b46bb82830cf901b60ee818880bf048c0068bd104ae2eec02f80d7176e09345df8aef07120304044823b005e19242fb868e80c7048c0068bd104ae2eec1298bbd049a2efc57782591786030406b8bb701b6036457684eb09fe2f1c5e781df0d3500360918063177e091c1248bbd177607ec323806d09d6181440f800d166501b60fd86470246018c5df82491776017c06b8bb704962f0c1238bbd057e063406c82d90712022411d86c50c3e0ebc5e384f501d2207c599806d10950ebe09180c1053300bc1be41fb81ae2edc0918063177e092c5e18247177a0afc1248bbb031a030411d802f0c8a07ec297850a80c7018c5dd8bc1053219f2031cae515de018c5e683d1075d02de03c837f1a55018e577823b005e00640168507079e0f2c3628bc7179213ac6f680b716260dfc5e28b33179e386c03186150cc21b841318dd30a55141e57783af91b60e2406b8bb7011208ec09180c1005e002c1d78bc709ea38340e243af86fa34ac275837f0c390e2609180c101ae2edc11d8021004e02a4056815902ae2f345e18d1f00223a1c12a8bd116662efc5dd81dd075e2f1c6a5837f071221a21d7c00b03b7076c5e741238042009c00580c302462f0c2838bbb01ae0ebc35f8bb707a62f241eb8bcd08da0f545e8851117760f545e384f5125d1afe0068b331af62f0234dc157047600bc57385f7878e142e1db8bc8894b2c345e34123875e048a24ec0270042002c1e280c2875f0084013800b1b39048e06b8bb702ae0ba406c80cb0042009c016800b17a217dc06183d507ae0f4c5e38bcd179211b4091869b075e142c5de412387ae2f341e98bc908da02ac31b86bf0246127409984a51a5917de5e885f701ae2edc044823b02ae141c5dd805f0d8a369c6be874d09e22f3a3a6c2e90a0e2eec06c80d7005a002c2858bbd1c1a071a362c3cf07961b122fbc00b0bee16ec08445f797a2035c5db815705d2141c5dd805f01b208ec017802d0a162ef40c682bf0e9a07ec2978bc91a4217da3a6c0890476191430f8693879e0f2c39a8bc68a17081c76b82008a0f2bd428345038a06142c2ca467d80160422283c02d039908ee11d8231005a073411d850717a20914349450787b208c4280c021004e002c061439d8a02141a1c3ced70d0e0b6211dcbbb0042090c5e8800b07b208ea1b6c15d02b22c3a19cc10517690a4e5e1815b176a055c585423f801604120b7c1dd0e99054e1268d9c8013193c6c286950c1a0db40048076806b040c5e0400d83c22f3a005c8db179e002c0648bbf073a15a45e8400b867200d45dd81e102a6002c5e384f30716003412081651785002e01a8bbb03c20ce40a98aed00162f240468afb02de0e7433e8bd102ca2f0c11f8bb51f2200bc1498bc0847f090414281c509d63a520b7c00b1792023401a8bbb03c2059c5e6833902a602fc11f8bd102de2f2c1c386271c522f121c3c0351776017c0a9860d070e3a720b7c035177607840b38bcd072605ba57dc00b1792023401a8bbb03c2059c5e6833906fe0e7c5e5867d02df01e43088e25178605bc2118bb4801700d45dd81e10672054c691837f073e0e645e2803d00162f4457d8387846a0e1a57dc67d006a2eec02f81531aea02245db816902d62bea005c1e10486))) (q (ReplayFast.packedGroup 6 0x145dd823500222ccc0ee8aef001600f4573800901bd00f60038bc7004a0036275837a8013003c0018005177608d40088b3303ba2bbc006800b0012071201acbc302be2f343338df0804b2f440038bc7001e000c0028bbb046a0044599837f073e02bc5e786ef09e21552010c0070041003e0038bc700d2000c0028bbb046a004459981dd15de002c1e28063004a003c2ba8bc31d062ef401a804b17a2343c5e2803d00e218345e78d8509e21812025c00b000e2f1c034803517a20f2c5e483c5000600145dd823515de004459981dd00c600940078bc31d062ef427586051a46361430680d8806b00d45e68003000a2eec11a8aef00222ccc0ee8063004a003c5e18007178e01a458a8d1e806b000c0028bbb046a2bbc0088b3303ba018c012800f1786001c5e3806900160f441e48bd1179209646c64025800e2f1c034800b0a5a2f440128bcd07922f241cf8d8d0aba39b2012c52d17a2001c5e3839f15763a52003c00d001600940568006804b00145dd8b0100222ccc00181dd046a2bbc0308bce800f04140018005177608d40088b3303ba2bbc00384eb179e01841e68d1d1799001e5da8003000a2eec11a801116660774577805b004a2f4427a83cf0f460fe40e286cb000e03f47ca4025800600145dd823500222ccc0ee8aef00162f3c1ec84f307161e8c37b85fb17922f3425a8025177a18146c2860d00f2386c2ba80a9178900966e680251a4100261428338800b001400180111666002401a823104ae2f441278bbd04aa2f0c025837f15de0044599800d0016015c02e860d0cb601e41338bc10616363c081857480bb1a142a9405784ae1a4c5e8404b80222ccc577837f0116016c006852f17920ec45e2803d00ea18345e08103176a056c36583cf004334d45e34009800a093c5de825717a2000c577801116662f3c0f480091772194c58e852f0cbe2f2430883b11c362f12004c003000a2f3c0088b3303d208c4060806715de00340c88009058a2f1470d86150cc2098c1048d6f076d00260c8800300222ccc0f48005049e2ef412b8bd1018202cc033800d179214bc0108e1b178a015c0198331178e0e2c489400580ce002c6c68bc9001200145e3403583d22f3a004c06700160f54004400580ce002c0028bcd07ae002658a80c2800b019c5e7800300222ccc005801f01860f645e884ef04720db437b4003977e2f3c006800b003e000c0028bbb016e0f545e384ef17a20f9409240058006007c00584f109e62f445e3824d0451000e0088b330006019c5dd81e10ebe000c002806900ce14442f68c22800b0044599806717760784032806b00162f0c1208009001d000e0088b3300162bb400181e117762f041248c9c8007032c5e8801f00222ccc005803500962eec288824301f6373c0618bbd000a092c0458605178619246c2860d00ba01e40318bb50aea056c142852d000501760088b3307220e4c5e28bcb1b2a14b47128bcc8097032c5e8801f00222ccc006800b1bae0f140748bc707a60f5c0258bc9179a01746b98bb902aa042c035405d80222ccc197805d0d2219e4046838b0492002c5768283017217fc03582a101562d62074c249003e03a201ac01f0016048c5dd80b704923aac5dc803502aa03fa01ac0111666003401a806a82bb06740e7415580222ccc01d800d001638845e483dd024b2f342148b1115fd048e0658bd1003e0044599800b048603ec6e780c3177a00143028d850c1a048c5e383cf00c1048e0088b3307460044599807900ea00f40318bc50aea0cc41cd837681f7090c00f80111666002c06083c501f6018407fc6f3178d01861c5806081f70044599806300d5032e005824d15da32745e040b982ba057c59040b78016375a057c1dd046a2bbc006800b0c22192403c80cb0aea0a0c085400f976a056c00740ab97860c2c177406b976a007c005806b000a1bcc5e380ab1c1e066a055caef15ee2efa004caf71b1d00165998aef177e02ac006800b01820934124824717a22eec5de84f103c218143278695000a2f1c1c5805d00120ca45e281050aea12f4054c3a507d90016599800500c7003411f400595de2efc0058bb517820c940028d8f0ae900165778bbf04922eec1258bc3050a07841268bd109e2091c5de86051b0a1834325862d015203fc002807706fe0e441ba8bc480bb0e2c73e40218016019c05c8bbd0c1a1a1400f80c304ae2f441e58ae8801b01745e3800d176a10945e58063179a00840138e1f0966030468d406d87ba346a031c00d176a0174578405f87ae12e202ec011166602bc2758063050600345da823b005e0084013805d17760a145e18bc100be02a40ae815501f62f345db83e1063639e47438bbd177e06340ee81c31b0a183405b405f80ba2eec013800d176a018c1428bc3047602bc275806d00222ccc02f80e980161bca02fc24b04a22efc5de8aef03ba2b9a02ec011166601b40318283001a2ed402e802d1b5e1c9c0e68bcf177e2ef412a8aef03d22f0c0ad805f1d4a0bac330872c80db01b4599802f1a1501b61e28063050600345da8021004e00b400580e900da15d42968bd11c7a2eec1428ddb178503a61e2802700162f3c0f481e1177e375c5dd406d80da02ac1e2802f016d01b601783c5001a2ed46958063073e2f2c5e78423179a01b45df81e90c2a19843068d850156) (q (ReplayFast.packedGroup 6 0x14a447b42998a46150c14c446d8b4a147c2e1442b898a3aea1e0c51f078110962708e53035e13a2030c061107d106e424889d01ca27a20aec59102b910562278a8a86c70d8c20e440b8b1a161c2c98b3487f316442c685931d4e31a2133c54304cd02ae13d80aa842b150410a43e388fa2fea1eec1671c1d00562698014875f0ebc33343a3817a0e8a1bdc39f06f5037e2c280de87b712bc4344073818a01ca1e7c26d0cfd02c60588f1e879700dc66341f98a9607e21e4c3ab1b350f16043877686030c0473b43bb8b3639121d9c53d1ff90ec6243840a875f3b7c81743a385f235821cbc0c91c4507e61708ab281eb07e407a43958a7a3c921c4c2db1aa90e0e13c84ce8677148c794433186620cec20e437b87aa37221bbc3990445014e0298d62843b0e0c10e415f82be189206fc5890b22037a1bac0ed01d630421b6c25503a5056e611815b0ccd0a662cb86ff1c7e1b4c2b887c8847f145c54141898312281c11f82990a923cca14cc23f0312281c3d387ab1d1e3da211fc23f13f20624503843d0b4e170438786c90afa27c2149c3ef0b1e3fbc202418993b606244f38fbf06da08fc4fc848305320a4c19687d486db06244f3859b047e27e44ed848305321452149c23f13f2276c24182990776395c4f84189852626f411f89f913b6120c14c85b10b96273425686c30d9a1a0c47c836d061e0ba414c86671abe280c2a7836b0a4206221b6c23f1f7a27e21a8c54b05390cf6175828a8673149c2d7836b098206fc27d42898b5a0a2215fc56d1ae60a86418851085271eac3d382bf13fe318450182931c76281c47c851f19ba26640df85490542226c7b58e5f13b6254c053809917c50a4e3d587a70542157c6048293140e320c6f18ef485271eac3d38299057e27fc6308a030b5608fc4fc829311f2147c2e0870f0d9212b215fc299047e27e47de823f13f20afc50383391846280c7a1870f0d920a4c2554339857e281c149823f13f2125416242bf91f20afc3d387ab1a9a0bc45018847057e0abc4cc81bf01fa0ce42d88f9f0d5e1e340e98c328673211c157899901fa0bc450181bf0a360afc2e48f9f0d5e1e340e98c34857f0afc178c6730636199a15fca030b560afc7748998857f26ac1398a0309823b442cc82a1113608fc4fc82bf0d661adc76489f0854308fc4fc8fbd05410bbe77e8f4285db156466e42a1847e27e417682ef140e0bd476882f10a763c0414e82a113cd0bc611f89f9052632ba177c2ed0f4e1eac17c82fb0b622022176c17505320a4c11f89f90f4e1eac1628a071abe402c72442c59a862d0215fc3f513e10aa62d98f1b1dba3bdc12b8ce483db147c0df81ec8543169c7bd4299847e27e421f8846852708fc566428b84e61bf2068c459020a034406d8c38850b11fc08f87e084cf121c72d40678b36019a131c0e51d65097e2608eba84b3167c773424f87b2001a123c44512b108fe11f82471906281a123c23f1a3a308c50183eb139a14741bd844106d6339a11fcd1d1846280c4ed83eb139a093c4f38459140e091c11f8343068e27fc27085a7097e16247f984f6847f093c4f38459140e211c68e8c2314060fac4e6851d06d6169c218823f1691093e42384311a3a308c50189db07d627341a28d3f06d61a9c34b88f900de14841cb424787d627342a489ff0a46276c1a38d1d1846280c26087c90dae1a642208394848712240728609080d09062d08e6e847f01bc47c423b9c0a0a6a11ccf01149908a62508e4c806b0b8401a42179f8e042a107c5990b3629920fdc46307d611920fcc441088a10dc42841f787662154531844310c5079e0df80fd0519077e0e9825505a1057615382a904aa05720edc25503a9071e1d688c70a6107162cd8e5482ab05542f941c38b5207062cb8dac83430b6c720419b887a2d020ccc433001506362c8827b04f20d5477641898b561ab436d842a82ab0c9c5c985f0824b04940aa891c82df0cf4695415b84aa380a0aac90b024a0d144874125982e242a091c7670b89040e2a481a081ff36e42f940fb83ce135403b8eeb06a103be058818081d31bfc2bb84d681a7034c09740df867a0de206cc4491c7d032e10b84d8817305cc33340b78a8614f454d40b38a7a0a2a057c9ed11e2252c66d89ee815b0bd480540ab92f2360417980d71d5e0ab2054c2eb1edd01e61a587fa80eb15dc67f4071997e32b415f8c5280cf1224033406b882a0b42034c4891159019e0728e5480cb00bc00e80ee80c7039444a406193be0394449405d9e9e219202bc09507ba3a5a002c00517de2f7c1058bea807b00f4436843310cd012e5d0804b17fa044c5a9404b8222043c59f403d887a10dc431403584da0c9a012c5b51ce60a9a010c3590836163c77640118a9a139a007c437001500362488419074a3662005c3f10696121c20240098b221624152400784b23a62002c005194e083c63b4005842608346354003801e001c5e38069000600145dd823500222ccc0ee8aef00b6002c1ea8009179e007c0618253177a022c006868f15ce18442758e1b1a1e2f12006c009000e2f1c03483d500162f3c00f80c304b20a4a004c025000e2f1c006802117922f440038bc707aa002c0348025001200d47418bbd0a5e00145dd800f000608d40088b3303ba097c302400980422f240468007178e0f5400780690006) (ReplayFast.packedGroup 6 0x1bbe7868fbf0dda1c1c67c89ce8dc33efc37b80670b420da437086a70bda1bba37bc8b71162169c2228a4d0a8622aa379c2df00d21bdc2dc82bd1f161abc09386f28def111450846f387e61892377cfbf0f32273a370c0670b420da4350896b0dc2151c52d46e19f7e1e6454046b1823e1ac2112c61d04491b6636786e51ebd1b3623f848b14ad1b2e0f98e308d8b1b14245848514b11b16457848311551b0e65c822a89fb0cbc27e46c1863a10fa35fc2f70e72193a35dc4a10be51ae62f98fad0be11ade1a1841e8d4f273c22288388d432a0422288568d273efc5408a6f14b6169c23e8a4c8d0b29d4222885289ab16c426a8f44825311e46a240679386019c09482f50eba1a4c6af80ad0d361a1415786670c56272407988ed111a20e44c689cb0a3603940df8c028d370bd43ae81750c891a4e09480671c5e04a4033869b0d260bd4333875d0d420684696828e8d430bd415b85b904ee36043f680ab1d5e12ba34dc12900ce1a6c17a86670d261a6415b469b85ea1d740d0860184d605e4324860101851a662dc89790fda02ac250812e8d2f152c688469382f61a4617a875d02ea1924762868f87ae17d225fc28f0c921802091c2f502463e7a199c5f10b1a12e2160c5a7038108f61998fa30479019e4e1806713920b044e04013802612fa27bc01309ed135600984d480a7004c029443f802610fa1aac01306a91a160098d4c86eb004c1ba424f8026093a114c013045105560098154831b004c0c640578026015a33fc0131821054e0098152800f004c003467d8026202233dc0130d7519e60098e528cef004c61746618026318232dc0131c7519660098f3a8cab004c6e6465380262afa327c0131811192e0098d9c8c93004c726431780260c5a217c013085d191e0098e4a8c8b004c724463b80263ec219bc013066d18e600987c68c6f004c74346358026394230ec0131c5918160098e468afb004c70f4409802637ea1f9c0131bbd0a3e0098d508187004c0614033802600ca121c01319e9019e03389c907e2270469c84471f7e3d9a107c54b075d048e7ec85f080cf0fcc0948067024603cc4e4835f1382189c31b848906960a3c17f86671f86090c60683f10c6a083c204428f8c6e12242d88fbf051e10c473043f38252019c091888c848729c41c08a82841f3c842be41238b3a27247a8806986d20052033c83900ce04a44e4848f05be1dd4034812310b6213c31d8858824727244e7844f1396145c2d2861d138101a600985b718461abc2508dde80cf2724033854314be090c455406780d2083c7df871d0dfe1aa438480670c0a22dc072840907e629d2033c0691f7e113c0918a4d069615cc03388aa8c6f039441c4635921a244a162c497058918be2198eb08c5b3efc52646278a8614f452e4625802616e472542eb85d60c3a30fceb10ae6293230ec2671e09184e7f182848c23081c65c82510be117b62a287ee80d311ec0344067889e019a10ac2151df111be262846e825304a44e044ed99b6069c12e8215842a1b62094c129138511be13985ad0d66384c3748d6c825304a44e482c1938a0d2c2a18610825304a452a8a5708f6296c52f8a5d0a7a169c3098525121108fe2928517122104a61078fbf025229bc5308a750a86121c37f86a5001d04a62f6820f08fa18742a1812914d21f4c53583ad098639640f989650c3e152c1d78a668253083c11f8c23092a0fcc1a5854308fa3efc09483ad0b7e11bc3ee86b9075e1bac2a5873f12e104a654381291a9108fe10783f31f7e189411f8a87150a130c1d6854308fa396416b87e3058213b4681423f8a863efc2df823e8c4b0fcc1a5854308fa3efc31283ad09861c8c3f88503092a1b3c36a854f0bde356c37285a31fbe14dc16086f88c4b3efc7c38a828a070eb4281461f9f7e3e8230ec47d0bda083c7df8a6515020fcc53f853f075a1f8c6828495184629f42d284c51b8e3c6230ac0130b723b2c6fd85ee8bdb28dc51c8a3314620d2c2a185ed1a910e061d6847d06960fcc641843107021a9c35086eb1ab611747a4846e8b7f130c1d683f30696121c7588d250fc63c0c2df8dc68c273efc21b8e3e8c233d446a446098b4a07020f5c51f03d5181653587bf150117fe03c85fb9e42002a2fbc2f50ccd17b621b8a308b930c7457c401380261e022c2c53f17a5004e1f580128afb146c77943c78a9a0a72073c3c701cd0c36175830d19dd15d60c485578a7e0702078c5d301e1155621e82c482d3150c0e0412d83c62dfa06bc12d01ae39ec0b48ddc8aa716942d488fc8aa316442c685930a263fe4155452f84a2102a296c273132914ae7578ce28a2b1e343908ef48a17397c0df8b82883f124420f45098b12162c22d8d40880f122407284068a0f132c0c884e28a071fc4280ce6b08b913fe0b98c1c89ef024478342158cb2085227ac087011a2f62168c2dd05a100f6593803c89af22e446188bb0775135612785f2899f120c43c406b80d60b6225fc0931b65000611a80c90002188225cc2f505b60b42257cdc3055912b625688810a2e21f2256c51b0a4a235a0c7ccd7031e325a21fc5f1172617ca212c97b14f610fc42d43558a9a10940d683548197151412e81a7019512ae2c685910a1d12962a28543128d071e1fa811f038d127628c84c117a9126e2f986c9092a35a21e0c3c11396))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2a187c5430a7a2ab211fcd690ee20c3a032c45300ca08fc00f82ff0b723cdc357823b089d114e032801f0c7e114c2af8561095a184c337851f148a2b7c2ea85e30a7e19a430288d28cd3169c334466f803e240449c893b0baa16942f1853f0cd2181443d46698916111452644ad8c7e019422985610abe16f400f85170a4a24f4413891f0cd2181425646698b2e3e14350445380ca19a422986930a3e29143378ade8d270194480893b0cdf175469485e28cd3019428b8525120624f42ea853d0c4d18fe032801f047e11bc76545dd8bba18fc49a8669153d18fe2de8453153e112431f86e28cd3145c2928935089224a22eec5dd2026114a0dac031003a06d2322ceaf1d46089a31fc51f124d04c62ea81308c4f145c292893519e2247a229c4531265184e412851f10dd17b62f689fd0a3e23d22f6c5171ef1178e553851f1239177628b8525126a120c48f45299152145c29284cf123d114e28f8ada867724d44fa405d80ba147c28b8453104908fe19d823f06761b84487452382f20a3a26cc481090e246a26ac47d118911ce294852311e911c62de846680cb0bb4032446f860e0c14227400d8b1e0dd4006444f87ce030a20ec437053e14947a6429f887a2492032c06507ce308c14f8667083305cc2514331860a030a155c5e50ad90a7e1f58064824b23ac29289b880cb156403284ab053e199a032c065024a16ec2de8c2308ce168400f818505561bcc28642ab8922163c1ba841880cb15642dd844f03960fa4092848d003e10741558ded06621814032441d8b76113c0e5841d02ca16ec2de82bb089e072c20e8163054d11ae288850f07c23bba227c5110a1e13346f641258b7a03d42328124883b007c061412586be16f415d8cc1024a149429489c887ef25d437643e580a610721edc437088a20f21b1c3710a210bbe1ea816e85a305cc06142cf8fda0f9466e42c588f20b12082c27705fe3cdc15684a11ce6041416c802d1db1098e13b82df1f160bfc73982ac847b0f9406141318ba2291a068c2b719a1033e2278262815b178c2b64067819e03447748067019e034409885b1015a04d4114cd1b1f3d04c611480cf1f8627240d981308453019c06882e1059e152c120822903f20f3c1d182070036028a114c067019e0344167854b05c209040fa89c9133e1664313823d1f8616843d08477197633340838229131a271441c8fb90d610b3e0338351019e06cc4e48fc306a204c628a894511da26344e28839031227040d380fd075a309a068c0cf0b62019c09886af05de0bfc79b8667059e0b44068823b05fe408211dc27702e205b41c382ac81a309dc17f85b10b4211642508d1501a20ab411d838685a304d425342cf84ee0d441688ed71d5e0a1e78e82ac845308a44564131819e0bbc14389c902620f6c4d785ed0b320b3c1b143db8ab2308c33380b90e520a5481184a2859f17b447682cf0fea16647df85dd12890d8e7df8a3511fe256c8088a3285df406c06742cf92d229dc2768a78850f019c09a80ce847b3efc52c8a7714da283453c847d075a0fd4237413180ce033c1a889c9026222344d789c70b323efc4e08fb90a8608f20facde918461ef41d740ff894603fa098c9c506a22234098899e826b16c45704131823e1b3422c83510f0a270441c84d507ea1254250813108e203447e181890d7a0eb431f8c55183e043c09a412185ea0b6c2dc87ed02423372067c0cf139d04861678d80819f048406780670dde0bd433381f5050e272437b86c51f7e165c37f87090cae272a143c48d071238bc0bd828599ee04bc0698362845322ac459889f116a204c43a83ad01fa06fc61841f58242033c17a86670dde019c2d08fbf050e11dc0fa8a6f14e2145c30441f580ce048406785a1050e11dc16d854b04820b144e340cf9392189c4e282291392165c0908fbf133e0bbc17b87ed19ba199c24a854f07b6188c067811f08fe1c5c38082851ab619a436a857b0afe11cc164808d03ea19bc0c441f58af61dac4b7896d03ea3b4c28b8ef307ee010c26c40cf82420f6c66e854f1f7e11ac44288af116a11e4067446b99ba15842af80670b421244171850502ea187432281b3003e00143b643db99ba15843f68c570af90bbe11482ef08f211f452c42ef939208a44cf82ef07b616a47df842514990f6e2cb8fbf12ae11ac38b8a0f14121b9439f42ef8242272403385a10f4211dc4c685a907b60bbc3d043db9f7e08fc0e042ef87b6308a114c9c5133e1bf403385a1024212343d089c905de08a43a1876d0fa21a4c3ec42ef933e272437e898d0b4e22341fa85971f7e184c13985971f7e1a9c4e584c105dd1a4e08f83f50d251bf60bd812084531fb41148cdc8ce316846a34475875a0fd408f867108e91bde1a884a68de70f840b746ef8c4e296c29f8a7e858b10f41624121824220e2370c51f14f9048609086cd139e272431386e0826f04dc23a46e18b323efc37686a08d27231c39f41218242200c370468583e63d7a235ca0d08f2282a090c6e1111a019c2d08693024201a4342847d088a297a090c9cf0d4e0484679899f0e0a198c19e89ae82431a4c03385a10de626344e780670b420da44a2899f024207cc23586a18e0e33e2235c66b0dce3d7c718854f1d960ba4163846b13891a4e35085db0d251b86370818500ce0d4437785ed1391) (q (ReplayFast.packedGroup 6 0xc5e3ae831681f700ec07d40d989020362180c0bd060102ce2e880b280eb175c03a432f88fa1c62187c47d0a690afe24383b2853b20b45a1883480d326c41b489d7128e01a45a189a0848711fc4e9423598460be42be422184163d7a10cc46319a1033e00085d50ade15e42e888a5147e033c426415b82b6232c23e88c082b711fc2458a9a820f115c12380e7820e36a41fe8c38801b22ec4c285d91176135426b4001801a00042a5829d02b5036e1ac8fb480bb08d4310402f8b42152c5f686f68047164c2c68ec70955003600080650b7a0d4c0ad805d005e008c00082e50ad206b400f83550b3e0f9c2a5800d067632e4110402f800201740d680650046007c1aa802f07ce0edc1f585bd0566036c0e8801906fe12b436280e70432345c1be84631986332c5cb8cd3192632ac19781e10e15039e1bf8fb500fa343c1d2880b1986332c6698c9309fa31e206dc1ad0b3e0fac2a5837f00ca13ac2638b471e5e1f2c03e83a50aa2090c06d8569073a04ec14f8cc319962e5c65a80e71925036e2a58065057d017601183eb01b601741f3815b0002003418787cf060616342d385f3092a1772256c0010783152c2b640db81b60002187c50f00ca165c54a81890782145c18789d913ca27bc2df89a88783275c29f84d886bb16a42d28a2a8683125c520433b860604aa010c59f05c21a5c010415b8046056c1f5818482b7019426f800082570b7401780190ca618ec0fe812b018500862498e68801b152c00f86350c9215b2000c00d0002008c1f58021094e0d7428789750676189c67885e28043008c1f5818500460fac0118001001a008419d843d02b5008600f8f8100420f9c2c48de30ced056e000815b031b38bc0bf415b8a1e14a44ba8e910d79003601183eb0002056c0c684ad00ca15cc36285a70b3e1524517861f001906362b98001117a029c36280650002169c2e287070046056c1f385bd06820acc349851f031a29341e085d1162e2bcc1de8aac8d2708e42e88af310fe238c04c8920801b1a4c0068a4c8ae7056c2cf85490ae628bc7ce8ed108ee00042d386c5047115ce0ad85490b3e15cc2498c4c8ae722f400085a70d8a15cc30fc51f047217b62ea85d1120915ce45e85a70d26063452644d9949a15cc2d485a51fa2136450c450f8baa17446d2869289ff12842fa44d99ece28aa1aec549003e12447c0835906ba163c26c8678831b187c4a385411559056e00085ec80433e041ac802109961bc47da4125944e112450e400d8c3e0632000c02300ca0494000800d07d6129a006c6e30ab216dc00f815b001a143a266c4cd142e121c50d44cd89061204509441d856e0c9a000c02307d61bcc09284a709d6008c1bf8065003e19842db85590cce056c27f83090376143c288824b099a107477d8d0b0b7a0acc0d98a7319262e5c65a892300011bce01186e3803e133e33382fb0dc50f46267891b090a21da0afc3d102bd0dc61b884a28dc70be42274125803e198409246e191762614448462d8c5a284c24588a28c5b122424388a0824b049431685251ee518b643985f7891623ba092c975024a17dc292894e8bef2364092c5f70c5a062409285d104ba1d243c8462d8dc21af42d4862c8bef17dc3708525088a210a370c445103117de35e86e11d2217542e885f712091b862d48525149a17542e885f7148d1af603288e70a4a265a353cf970c951a4e2ea85d11491187e2a3853f130d0636556818d14310f0635185970dda187c2e88ac48047008c1e0418d92ee293c0c68a3a8cdf062429f89c089bf16f41a9402389be008a239c47312c614fc4b744738a82151c52e40238046007c33084728363141c0d8461f880a187a334c0f30005137e00f8660880b15e42024353856e19a20c6c1f30e8d036e00f820e80cb036c032869306b2007c0c68fb508de0d4a206c59f09be103230ac5d50ba2257a205cb0d1bea17ba124ceaf04910f962dc84af0fd90d4e00f86610b721524205855f060a17cc1a9833582e2341a06dc065003e1b841f2833508de167c2dc84df003e06342ca83050cc217cc1a980db1b850d4e75182ac866b01942a4840b003e16e419a85f3060e192219ac01f060a0cd430983f2866b0f9403286e1003e198419a8fdd0a921b341a98fd908150d4e0328549081616f415d835287cb01942a4840b0abe0c1400f86610b7a3bb42c884cb0d9a1a4c35e846f07ca3bb2205c01f0c2a15b219ac305003e19842a485b90b3e0b3c17b87ed066a19bc35385951ade09dc20582e10d2e09b411587150d4119be00f866f02e2030a370c305003e019433085490b7a2b742c884cb0d9a1a4c1f386bd08de0f9235ec3050b720bdc3f680c30d7705c41564693803e019433083c087cb0aec35e4305860a15847654249839e0924113429f886e0a7a1aec01906ba1a4c1ab859f003e13842c7858907c913660758d98895b136425684810906147c48b44d98d761364243851f15411b360e787d71efd1b1621b843d0d751af626581cf00111aee55e851f1249072e2dd855d0396143a358c53f03111a9e2a48eed1bf2138a206c40d0b2906067cb81808d4334b41f6466f8a9216443374693803e13a4271835d0cf106562c881948cdf132c15687d71d5615b20cac19509c519a600f863f9ed6093c01a46138b720c1c35d44ad8902120c54744538a9e) (ReplayFast.packedGroup 6 0x3d9226fc5af0b5628b226bc4790906246214fc29f126e10cc49542a78636346c2f9422d890a08b20f6c5b9054e370c2f941db93062a4c04c88c883ab07540ed81ec8377188c0dd85f089ab184c32444cd8ae21202092c5a50b520492256c4871ecd0d264c08348868b12b41a28ac2869325fc2a38a8c868b0d141a48aaa895b0d1c1a48a9289571dbc0f987cc8903166479541c587e2071221dc5d30baa290a1c6c7510fe610cc40042b5931219741c682b4815b02b41278326884b152426584e6853b10944bd829c885b12346974111992604446164407880e13c42798cc8880f323c2778c9887c71704305828a867b0f3c65c8f6a825b04b439b8b6f03ba31d2096cc87025a317a17ecc570c7d0b2e05e817e8573140477c42b58cba2e7214ec43b088621b2133c1a70429098622284410e65090e7a985c281f303e42458242848f39fc33f867a845b169c21e8e3e83db095c2f841eb942a287a074c5c30e0e1c2436880e8838717540e141e78a9608b20ecc769018500362ed800c8233163465c82cb0be1041e2f385e5174503e6447847d112502a621b843d13c101762e885971e61003e0c4805d001e20ca034c5d10381003e02e800f0b5200042cb85c30e1220fc78080f11075003e007805d0b5200042cb85c303b21c1a007c00f0b7a0ad402e83db0b523edc03483c7108501a600085c30e0e1ad421887e70686107c07c8da907f620fc1da883b07c60eb42118c3a80bb1114007c18900ba003c000898b0b8e1c4434188e71b6224fa02ec00f00ba00042e387070b2e221c7c2898e80bb003c02e853f131d0176007805d0002041c1e384cd09b10176007800106a2265c2e387071322099c4c7400f80d2003c00085a90b821c1c2cb811900ba02a40ec80010b52170438381e70e221a0c38686510b2e07ac7c28db1128d07ae441873d111a097403781ed0cc222620f3c5d111b221cc2a085f7038502a647589af106e01bc2d485c10e1e18c47ab405d830a16a42e087070b7a0ae42cb805d015207664088f85107502a62de81ea80bb01740ec85490b3e16a42e087050cc61c1c2cb848d1c9e0bf47c2883b0b52170438786310152267c0378f5683b316a42e087070b2e21cc7c288ee80bb16a42e087050cc61c1c35184070efe20dc47585490b3e16a42468e4f133a09cc07e828d0cc2017208cc3eb030a01a600785490b3e16a400085c10e0e1c34382866b0ca21b7c331806917da041c0f381d902320a741f585bd057207ae23282468233003c1d9811883b3068c2cf854917da16a42de82b9000210b40ec826107660cf45a181eb135110b656485bd057223ac41b899d128609840f9807f135e01bc5c441e7801e0004034859f0a922fb408383eb1e5e16a42e087050cc61c3436f86510e0e19ac08c81e7067a09745a1829d133e26a403781ec867b10b4417833d12b910b626281bf187e13ec1b5895a83cf01a4007859f0a922fb400081071e5e04642d485c10e0e19ac0ecc8d9168623a208cc0010b521704382866311d620dc4ce89bb04e6079a083c59f06d101a600085a90b821c1c335800f0a92167c2de82b9020e28bc216806902320a740ec85490b3e28bc2de82b904c2119c26f4261959200043e28cad19761ecc13040698b7a0ae403481d888e303b4075867880d3003c06d85bd1e5e10b42a4859f020e28bc15c847118f204640348c931c0e074a238c00f01b611c20ecc00103b110b608380010ba212b45258eda83b316f410c41198fb623a2083c00f078e00042de82b9043103662488e6880d307640408b9680bb06fc4dd402f83ba0172007c5a90002165c2e0870701b212ac06c800f000216a42e087110d0600bc47a80691b62253a034c9e3000216a42e087050d5a152c172879f10860fc407e842d092a27b47cc89f5022e160c323402f81b2003c00085a90b821c1433187070cd61c242cb8481005e25d403484a681b3000400780d9020e000429e85d10dc23b6a083c5a90b821c1c3688ef90a7a17442d08185091a041c7c18baf1db611fc08c82eb9032069c41641198b5217043888683062216a42e0870f0c6203f408c81e311e1041e2d485c10ba214f438886830e0a198c17e8edb08fe0bac4d140d9801e00042d485c10e0a198c383866b020e036426a85bd03f6135a06cc5a9000214f42e885bd08c6137c42080d91079137e2de82b9048d135600a829d067a25047ad88e8820f000400785a90b821c1c38886830e0a198c3358351002a0a7419e89411b6223a2007c9b9000216a42e08707001e1a8c0838407911620dc20389b2820f00042d485c10e0e1b4426a85a109be12347c185a90b821c14331870d0dbe041c4d788eb106e267419c828b0e9226ea26fc00f114e000429e84d98ba23b6a007c0010b52170438386d1001e135226bcb3706d113564dc8ef911d6069c4a1400f8b5213544dc854b05ca00042e087070d4609044d8800f136513564dc80010b52174429e8a4b038112b62a0853f12c112ae44b8f8513ad091e6c98246820f16f415a8107106d1206421833d134d01a62d0806901e227b222bc36b19610bf64458811067a2222095c027025508ee17e823a87fb0bd435f43f98b0e0fe203ac56f00e904a621e81288767180c330439d811213d2165c2cb0a5d0d4e2e88e42804b0abc01240e98b3203a219dc05b0bf9))) (q (ReplayFast.packedGroup 6 0x73e08f82010b7a23dc26088e70b5207fc47488d9001212941088207039e06242a785c103e6173a100c5a70401081e2fa849f09420a3c155841c8403047c1008188839f08442de83db0aa217d40e7849f09421794147841c8403165c2e18f270e0e251c7c2888283ff16f4054411f8012047c4548975018d047e00485bd015207fc66e87ed0a9e12544a789d7112e06244d3811f13d907fe2de80090152253c4eb8f73112e06244cb89a703e609cc23a89ec81530bd4333875d0d3207fc25f80bf015107fe15b81a0839f090419182aa831710c435b410780ea13340e040d99df2062205dc2e3083902a6403852280ab0edc140833e80133cbc0c58009015202ec02a80d906b23eac08340d9815216f401e80a9001200042de82bb043101567da80d9017600246288add0a920d6c36681cf171a01520e7c3e70b220c1433c8101018502ee054897b0b7a002415d80a9000202ea054c0d90c2616e4004859f0b7a0c1471a8add1a0e02a20d5c3f30c8d062e004818501b20024309817c82c30c14061415d8e221a0c38786c91546294411f88c081530aec05440d78b720b7417f852b1f11033e2cb80cf0e0e17042b78fd6819f1a8c20240c79f7e0b02008c47303810026797801101b6002201fc58f08e23662004c03f001205ec3488c5106790026004831d018d002606380d9064a0022063c03f02f604cc00085bd08c600f418585491f6a31443668cbd193e31fc70b870317f100fe06c82f7007d02a62c7815c80ab0e9c287403f8022036c01f8055015100fe02a88bd01b2031c2638ef719d214ec01f80cf0f31031e06c82cf0fda16e42a48add18a20c142c886cd066a0ab2004c54915ba3144366800880ab0fac008c05512f6004202ac0d9002233741308550802303640088f2f18a20c9402a40bb88ce334202ac2f719ba1f5c0048adc80233cbc008403f8b7609dc1798d8112f21a1c06b8ee2802300447d9801100aa00fa050c1670c390156350854d0b3e10b201fc0d9007e062c2dc87ed059e06ec0b384a30fda059c1678cdd09660c1426a8081195202ea01fc0d9007e0b3c2dc82a6807f004419085490481004600882e3007e1534117854d0b3e1c5201fc0550022129c06c85bd08d2314410283050b721fb40e781670cfa020405d401180aa036401f854d05c2089c1178161014216247138010807f16f406c803f0316015422f80c6835309fc6e182a283170b6c1798326807f015406c803f04ee0b6c1798d8112f214a473982ad0b1213947ee82cb0401058662882cb040d031e6288205018d00fe2a485bd00aa11a41858c51040a00fc02884e8818f0c2c053803f81e6134c5ee836700062ffc6028c07007e062c11980c704ca197c32181aa814336040ff854d05b60bcc13b8249050d015616485490b3e14bc02a859f01b2139c2c484cb02c2081407983a30032028468981a88747015406c84e70b22132c18282f7039e145a0b0c0ab02c1015602a82c985c610aa02ac5490592014402a8d3d1fba036404185490b3e06a4102816182c231320d4c30b0b7a11945ee8367180e2d145ff81a918090b261708e27045d05864bc81611bc9080e1d18202824b09cc1644107892200442388f6281b3041c00782e301b21524083800f0b3e049438a81f8824b00047978107001e0b8c2158a951e0206242e88124885715242cf8116884b17442ab4107801e041c21b81f8820f041c21589d10dc23cbc7e880011292151c21241298b7a04a221bce271f6910ae2158437089611244c683eb132910de215898f031214fc083862d086d10ae2158f2f18a2074400785bd1e02062413681f90a7e364409488ee886f00041c2442b8002003c0838f2f18a2074421584370dc20e1221bcf2f0002112444a89d511e627dc7da81bf1c4e07e45f18099129910ae2d48001086e170438386a307d61144000800f020e1b8421b85a90b821c1c351870d0dbe0fac0c48f2f0a92167c26c842b0a5f0b8468844d993b234fc4e5442b8a9210ac2a787d50686139c2c485f11c6a0ff2228c8ed1a7e23ba083c0db020d0e1626c8188820f114400785bd020e07e41e7826d1d9e1c9c094c2b70709041e083800111e604a44784451820e14bc7808f2f000211442d28f75084914be2cb81071e0200042e387071eea3efc37644259f7e0702083c0db091a003c083831f85c20962083c0811e5e041c18f85bd19b20adc405431f820e123400780010b3e152405388d910e623bc04c831f17e9041e79780010b7a0adc040810700a214bc25e8cd0820f12342de82b7010239a4212810709ca074438d80df070a14d22a8c1790c9114d647688d911ee21cc477809906d62fc2297cbf518f632dc5cc821303c6205c22a88dc88a3272c22889f6880b10143764287850e3b5a294ceaf1f19129625288e10a8e2472096c1e1190d04062dc81008177023c09680ba833b3d2c0ce450f8126143a05dcbdd0175143e00f808f0a1d047e0f9811e8a2f16e42578f348a1f001432080ba89a300a401584d08a0315640b94331860e0cc2080c30702020ab227ec3d90d1d0d8e2b1836289af1b6477c437189ae24b20b9c5b7183a17c4286817306e10c3e3768665187d04960928eda823f047c18744f59cea39c412f4125824a0702219caa508662a4a245c48b119a11f4461448b891611fc54e44f1837e) (q (ReplayFast.packedGroup 6 0x12d464a8c9301020e842108c8e812b02540238c00812b324c03e8c8d01c2043c61681631a321bec772841f0192038c648809507a60a3c05640e3992601145f083bd082a345421940c981c2324c0878c2d1a32058c77280451ce60542022c26502220514600814902962c240228b77022600e4649837b191e03241f683d307b215ac6488c99192e32142778396819304440a28c01008a2ddc0868c2d0226324c59c815902c6023c0648153063a17d2064c111028a30040228b770226324c1bd8c8f074a32341948c9706fe0434616826516720564155813d1896055c0b18039011203340478c850276032419d80e31bb208c43258406808b0994088814518023b3c02283ab1926043c61682fd0df509960888145180212f46498113055904466f08b7704ca05fc25e8c930222044c13f8c0084cb37845bb8163185a043413242ad9bc22dda0acc2c90f19055e0b1818302b2055c64a8c8b05ee1e3213fc04d1a65099633a8c0084c31e840d94245992604440898dbd180108fe6de8c2c8467141c7ac420b8b7212bc77a41e3865e060a0e5c30309fd05c609580c3025e07f43a941199dfe0c1408c82cf0fda18440dd82ad02e2064c30e81f8839311cc6d541b787ae0b420cbc59904c9062e1fa827e828f125479a40ed91f6065c4aa40eb88ce3e0423140e99ade131c2d98f9319ca030412b8d2b1e35036617f85f080770ac42da82ba80673bb426483b4806300041c485bb06a2134c4ba8031006600ec0c485d101b211f40d340d981d2062c76d403b91a2251a019c4d3036602842de82bb18f500c60a380eb01da0e242d084d30b7a00cc208824500620aec01d83831e7a0e2406c83f9047d03666218188807716f426983890066104401882bb0b4203b40758245082612442ae83830a0a2cd40db80d918f632b465b8cd11732082c11981e30076110431040d981da345a018c0eb0b4200c2019c38909a616f401980d901420d440d940d98922105c1fd80ed0b420aec13081c9085e3eac08b83dd0ac900ce07580ed07121684269840f0ab203641c1831506ea00cc1b781ca862b3eac2598c228397103c1c485590b7a03b407585a1070600cc1ba81cb0a1a0dcc3028a9081b303640504245862a0912018c0a11d6e00c21c4c0b3001d0df6032810686cf2b5c51281bf12610cfe0d9859f0a920cfc5f68ac8867f129c564433d8a860d2c5d581a31ed60f3c0fc854f03de025c7af869d07850cd628d84c109f50cbe0b281671de90bce40b881d103620844118c3710510b2e1b6862b1abd09ee13d8d52859316e417b81a90fd909862c582608557323c1e68c94805702d4015837d003e024c40687dd08ae0a9e255880e854b005c0148c570f4900fe1ac803f09c10a8e22d8d648503288c3eb8d5e84ff125c1974279898a0cba06fc0df1ae21382132c59b13c5035e42e80d6834f23c40d3894a83db00b413c81ec804b09dc179802512f1098e22c8d6484c3163c2c9897284931464124425f87e212b2124c3f1086a2f5a115c61d045508962dc8224848f16646bf424584ee091a11fcab11dfe0a92116cf2d0311089617f8ce2843307bc1ca405385c60bd43e78db51f3e08f42f8403180a600c478a40b3818e16f426980a103363adc13680b2840f152c557420189a6066e0d980a081b33dac0d940c7818e066c063898f0b5200340d180d90b85066e29288ee81b31c1c36880d8818f00042a180c682bb3dd40e040c7801a068c07c8106801b00340048f73001200341008065018e169c56981c0818f003400481fe801b0574063800d1eea2754815818882bb080400680c7014214f42dc8aa3033610f40ae400d801a12342d082010012086411280650312174410342259f0625d210cc0c70402056c03289a10baa081e07c82c0801b16f400680c713a206242e8853d0775056e29e8188818f081c10082ff018e150c03285a71d96056c10c85c30a9e130c1dc8e36818f150c1008065018d08660ad85a70fcd081e1008ed101f2150c03282c08403028400740e98b2e03a42b8856f1d7907fe35889d683b3175424041cf8c7208920e3c4b50be9070e2af869a833f146c12f4119833e0462080c27b020105a628485ca82bf08d4333413788fe04da094c24502bd048617b83e4823f04844bc411d8b72098a07dc24b0b910186099806081530e4407d40a18002028408e82cf060a02a40ba81d8823b000405085bd015209b462b80b381760bec3248f6a815705d432440a98152002400080a1094e3b444ba8d5d058102a6000817b014302a40fc80ab0fda0b3c18280a0815702a41e781f9023a047c1e88129015607bc7b5854f0ab202cc2f6855302d22482094c00911ea047e054826d03f236441e787270251047662b85511ed502ae17a81fd1c5e13f430e40a98012047c08e80a905da25d405581c307a217b430488f6838725d41768f751da207fc304895081570bb43f685b912f208ec055812e8153047466e854f023e16f400480a912ea062426181c3039e2ebc0d388ef11e2071c47441cf89ae0ae40f989a1075a268a0e1c9471106252c0e38940823b002408f81cf023a3dd410084a511d2070c47341ff834e041a08ec9750312174408e88f3045a21ca08ec189071204742d38f27129a38cc4a541cf840207fc47482070cce073a103c8e70b520ba440c844507c5) (ReplayFast.packedGroup 6 0x21142a581f4812b16c4200804b012a2112094c0d50b62210c2a18119107a0d2c02584dd108a1b5c3db86a90332210208cc0d5106a175440c88430a86045c6f58833108a09cc2d681bf1cea091c36786630db60a342138334822303542d8811101d2035408c8135108104664218347106a17542a184831a4d045e16782a304c60fb206ac8430a86212405081a30312130c2d38cfe80a70b8439780d50b723e2413b8cdd004a20640c481ef00a6153c424852509ae068c00640d5906602cc42485b11032035403c83470223172c41c40d58a4e320c22d883880f30bd46af854f0a86016602c8559108901660cf8e711de5012e260854305c2121c1a580790d9e1b5436d804b106a0bd42f8854f00b220cc0cf881880b33e2410c81888097175471c403b956e138a015c277050d002625e84b50976045c0158009049e167c2a4805905d200ec3bf87b1003e169c34040098a9212ec2cf811700560164004856d04363a22015c1190a92179c1f583e91baa00242cf807f005605ec0bc832305fa31342b68ac901aa1d04061825702762b1c10b82f30c9a012a06ac2fd158e3f1c0c887d7054a1962015c00907d601fc08c8549007600ac10d856d1e6a003c119813b11f500ae06a83eb05ce00ec0bb83b31e6a17d4007802b0c91035600485e707d601fc08c83e90e4a00ec2a4859f17da3e0c704817d021213dc0b182d91ee2164c06a800f1872012c08880e282332ea401dc5490b3e12f425d8d151aae2ecc01d40098012152425e8e6482270b9c7344009801215242b484b509c616242f740098012044c19081178b3e1524688411380123cbc0bc81a1022615442b0855f0e8232a416441138a92167c0e384bb00b100262a4856d0012157c2b081130f621812089c54902fa12840b28e630be5044643087ad1029043e203818e821b28141b589148213064c1b240fb81da2c12074c2eb1085038e20d866881c3068c1be40d9831200043f340cd9d7e171c174849b0e1d03260df801c818b131c2708e290551025641e80951086206441c852707e210d441d82bf031102b66448843107a20fc0c48381107502a60568d5f05ea02a2056c83d08f620fa054ccdd106a0ba42cc883304e636dc0c4409d8002170c38386e70312130c29e87e7001e16e42e8882d1eba02a42a7809d0a6e07cc06c8834813b062400087e70b861c1c41685d1013a3d72054c4c30a7a14c404ec3b91075026e00085bd0e5e0aec04d8f2f18f6210c10782ea81371cbc04a820f03650256397866080ef3efc1614073865e363a034c0690b6a17540cb87f90b9a355c54a82af086201cc03b825f13c101de54a85d503120b0c4d98381136901ce2ea89f5058626e2034c54303fd016e2d2824309f1013e0008068809b09b42a582e105ee0b3c3f685b9060a059c08c822a808316cc797804101d1011600082c08083355c2a48f2f168e131c1ad839b0362144a01cc3af059500ce0e985b71d8d007600e804d00660e6464640338136324c00e837f008a300402d8b7700723754648803316120cac2018c970152316c020860f00e601dc0628be10276013c04e4041808a300404d8c93080600cc02d8b771baa3244195801d00720dfc64b80a918b61a24314834d077a2f8438f8133027a0254020409b803a0e7c026401d803a01340568c8d00b62ddc1c7837b1925007602680c91a5600740228c0100b62ddc01c80331612026c0398be11d021c54062409b9baa324404d80ad191a0cac0228c0100b62ddc01c860f0d120d3c2698066813701340648d2b003a02b46468dd519222c241de809b17c103261ea804c815b20c4026405b8ace01341d083d500b630b40b18df680b7324c02683a10846029464a404d80b6058c0568109097a0132056c05b02c602b41648108815b323c6498421192a12d437d805b985a323c214805a814b12d4434409d843e1c5204dce810446028c7508116812b0334625405b9a3a3252026c2c903050116022823f096a12f464a84231925011664b804d17c2025409980ad191a016c1bf8045006602946478329013a324c1e48b7700e61bd430682090d1639f464c856901363212052c39f0149013604a804d1d02053c584814c813b10c4022809c818b2ddc019807700e604ec4058d8b17c102b602d8045074a0296649809d9a2a00f204ac04501e5016e02d804503ee324a02dc461008b011411183ed10d20f6402d8f4508cd016e64a8c8f0842324a022c0451baa324402d8c93191a00cc68a809517c20ef442f843d10c102560268e0106a2029202dcdd508b6325c64880330002218443883ad10d501161bb805b074e104c64b8001006634540228569027620aa02dc37708260fb41ec8045992e3454288840700022812019c09516ee091425e803302fe378c0b18c95185a01141cf8756808b12f43508033812a2ddc64b803307220e2c6468831191d00ce01984bd013a0dec64c8c97003e01145f0809516ee031402d8087161214442038911027603ec6458129192a0f74135857c813b0f641f64033808a2f8404a8b77006e0dfc1cf83a5192e007c1f380330ad2001c642813b191608dc3108209013708341098c81067e316a019cc8d191e325c1bf8133008a2f8404a8b77006e031464c821d0d1a1a5430c8617013a026c1e583bd041216046488033036a0ed204ac567012a)))) (q (q (ReplayFast.packedGroup 6 0xc9a072c0e5004903ce31b843e81d316e416e8f8b05fe3e2479b816d002617c2070c4450049036628d84f081ab09a42b0856c818b06240008ef8815b002410340a981c2003204cc47d0131029e2d384de813b16e4082409b82f63eb204cc53f077d025e2cd82c2812b09f4514406980320f6413682e1025638543614063800600ec0288059056e0bf202cc0510076018c001803b04da152c170879b00d20d5400c8f6b07ce016412c812b1c2a372c1298ca480d300ec034854f19b901a6420805113f601a44fb85a500ca271c22a85c10e0e1b9c0c489eb13aa01ee262858480d30bb401d4063812a27d202cc03b0f36193a028c84100a2020402889c711e601bc02889c7000600ec479805913ee14842a58ee90a16265202cc051138e000c01d88f30ce600940378de90ace3dac2ad82af132a152c6c980c501fa27d42938b5a80a3000c01d854b1dd226540128d9313aa03f41f3805113ee37a46f580c5031210c454a89e113ea17ec19e4051932a23cc001803b04da152c27581bf1cbe30d4615851b03ca07a44fa8c21169a06bc68b403b800600ec4fb879b041d00ee001879b09d600ec02888f30a42146c4e389f5009f152c0d686cd009d014601d901b13f6147c479403b807601cc641404f860a0d54080844e807727ec2cb85a500762a542e1870713aa06242e8853f0dd9010629f8c468077000c1a8889513f6165c479846d0e0e27547c281888007062402789fb000627dc01d89a500b201442cc804113e901663cd80590cc227d202cc94d11e6013c4fd85b30b9a0abc4db825d09a6099c29389c71bd601a44ea4051800627dc479804f13f6265402889e11bd601044e3802513ea3e9c0d9806f0a4e03f45b8807b1851014601d89a50a5a26540c4800313ee253402789fb0b6617441f885af008227d426186b30cda1ba403b403b800627dc02889f5168e0d0c02789fb0a92131c01d879b1e5e37a421885b3129a06242a085d10b3a2b1c3958d6f066e10341f78a951d622782028c4a7000627dc0c4894d112a275404c84d3009e27ec6f4843111e6233c0d98051138e37ac4f0802500c60ec2028c3470a4e2f7c0288c7c800713ac0c4894d11e6026c4e3852100b2152404b89a503e6000c1ab837906d632c40818204812f152447989c70a42129c04e405991e6026c4e38521031227d47d38059012d026e4798189013627d47d380590a36025e79680971349026e02789fb02d2000e54a89e10b3623cc2a4804f13f616c404d84a70006271c290809d938e25344ea8895013213ac06f836b014e2fda001c94d13aa225404c804f13f6172c01289e101e6018c05380028137013c4fd8c8308621e6c32d85610a9e1ca42d888f303121314275894d0a8217442ce89a503e614cc37486eb0d4a1b742d5809b138e172c4f083f10faa0a4c37c8343053609c42968fb5158e11bc105409b8b56148478840798476128a02cc94d03e6134c262804f13f623cc7d3851b19b613b426b86cf136e153c33186db00b233744ca404f929a06242a085d10002013c04d89f70b4a0572027c94d013a026c4fb8079009e11dc04d89f70b4a25340c48001094e13142e189a50e0e1c440f986e70d0614cc2a78f9d136e003c76582e91f9a23ca027c09b13ee1694027818880f301e44fa409d8a8e275204dc09b13ea0e24032809b13ea25344798fa705da199c4db82ff04ba269410a818881371e6c3304097894e3dd204ac9d513f601943cd818919ba153c055800d03460ae41d689ea80f33e9c6d140778d0a328c58d40599d7634ec14440538836031c6b5404b99d63e6201fc549007d009602c8843009621240128053108220ec24188370a86166403b405980b201e43978661108a21242d28009108220ec2418425031101e602c88490e5e1984422851f10310166004872f0cb6153c0c48661108a131441d8841031620fa029c02500b1012e2de80530b7a0e2402582ed1089016602c884519be1564056405980b220e479c804a80b320ec24e86d50e1a02542ce8079105a0da402c8188812b195c42440798a3220ec24e80790dae1a7c36786e5068e20fc0c485b10a861cbc39f8503075a20d42a78aa90d5e072c0d5881080f320ec2418487108220f409a8052804b134c40c8079108a146c012407980f220e439784ce80f3134c40c8527004b009441d40598a7a01642d8872f0a963bc41d7883b107221141a3849d0dae1a7c1df883e80b3204423f883e80a72124025809b1089012e424804b0312130c29e80010b4a33fc0d180d9013a20ec006834b06a220f2025c8490b4a0624261853d0712000467f865703461c1c3738cdd0a9e14cc0f78d81106a1a141e7882c804b210c04a82db004a212405980a11f1233740d181ef0a9e135c0c44025812a0bd440c88430a8600946af88330a9e012c074805300f20d1c41c8deb09ea2112029c2f51abe153c01288330a8620f41a580588097014c025883c812b210c2a180d5012a068c07482e1009620f40548839068e37442a581f908ee07d404b884507861ee424e40a9809620f42d885ca809716c4397804b041e211204ac0d5106a210c2a18095023204a441e882d069602a426e854f0d9e1b943428188812b03544218839068e044441e835f012a06cc63e41119086150c41c834709ba1b3c36d80d51032044408b88330672) (q (ReplayFast.packedGroup 6 0x273c034800901d60ad2041c4b90b1a08a203fc549001201c4787807f05ea0cca017c0e1005d01fe77685890bde17c466e8211001206dc038c0bd01820be42b08ec480d301fc04184e680bf06cc006405b8c963daa020c0410bf100ee5c6850e807302e4611402b8b62308c2ac846a8027000c1bf802b0026128401d401389a6000c02d8ef50e52004c15886130071016e001837f00b604d47cb405b80060dfc01d8f17026a0fb201dc05f190500e61488295060a0dfc2d8859d00720bbc2ac851080730dfc2d8859d005638d406181f1027500ae1f688691e2d004e001837f0026029477a401399061674001837f0626004c2a584b7040d004e64182fb055e0bd41748003034e00ac009805f1845004e05b900500260d1c54c402b8d9e198c01289930516268a009c4db200a2b52005c2af05ee01c2001c0130006019c005854b13e627b40c481a70b623bc42e589df00c6274c80e81988017004c001806713e60f9c2d88ef100163ba411485150e820ebc01c89ed004a264c47880d913dd002e2d885cb1de22a546ab843113a627b44ef803b065a002a001c02b138a1e5c02d8009000616242d88eed1f0225f45678ad91f363df41a1862f1571000e3cb805b13e600242e58a95136a000c78089df1f7e025a02dc009025615240278e5f2036281449882b301922892015c9c500d20f9c1fe80090d7216c44f94013938a016c01580131f3a11dc0348a53006f3b4407085a7047100be76882388027016c01580e107ce01a41fe80131eea00bc2fa85a7092a00da017c05b005603842a483e700d20ff400681090e3e004c0958001005e1ae201bca9f00c500be2b485890b723bb425483a5074e327c6598cbd17f22ec41068037005d021e1f3806907fa124c7c085890d7101a62a483e7063e315c7b581ad0c9e01a41aa402b8026021c4f680b30b720bdc18282ed012a0b84136804d0056152c32240958152252a043c087011733740e1808d0141004e0bd800d0012022c00980b3011b01340d9408b801227b2044c0090b42123413040138012004c043c0b313d9016e02d807980f21e5c4e989ed1da2198400489ef1aba1694000857480f3268c00085d513a6150c26985a70b86070438387eb01f21b441a88031015d016e043805b1f7e019c4b38a570012151c6788a6c80b7016c00782ff0b72002479a83e700f1016e007806505fe0af41828ecb0cce25d42af805b152e2b4c56885a50382120c7b986051595016e17f8ecb0a9e199c0328fbf031227bc26185a500b607040de811d01f1021e00785bd0576035a038c5b10be607b414081a880af015c0ee81e9193d015e0968cbc806b16e419388070c0200d42dc85b70b62040c00e805700da02cc19384950bea093440385890abe192427b8e2f040603840008cd100e203ac1a089a480db0d9c24b809480af16c403688fb0b6e16e42d88103003a01b401a8057010b06fc4cd406d8b6e16e4081803500ae007403681bf00c607ac2aa406d80c60dc42aa40578b6216dc5028003058a27ba02accd509e63312009c61319ba1fb40098d8080a3002476a404b9f5e05c2020c1890082012c0008e5d0dd21c240c3404180960104185800f0112023404580510e0e19ac37380550f4601b417482ff0312131429b853f00ad01b602a87a300a21c1c373804b00820c2c007818908a60234045806c80ab0214330879c80830154025877d010e02cc3dd85a9008202aa043c04b00820194043877c80ab0104025808500aa002402580890eb238cc3ad40cb80ca061a055c0010b85021e17680e118361e8a02ac66108da1e8a020c77d00aa1c1c35a86e7010e022404587f7100a1fa467d857b0081021e025808703461b4406240878142012a02ac0550e0e1ad42cf8549189a11dc044808d19c21e5202ac70700aa1b9c046808b19ba0bb42a781890f4601b6262853880af0b1c3e140558cd602240458773024a1de2028c04b0002061a025c04b0e76022404680870f2a0fd409b404b8f5e012c02880ab094e02ac2ce85b101960f7c03680571dea3b840dd8055060e18741e2405781963c4c02b406d8b6202ac0dd80cb01ca01b41ef85b10b3a021c0458ef51dc205ac1848be505224022065c0ab0b620224046808b019606ec62740cb8156032c072c59d0282050c3d485e8819716c40468087011606ec5f340ab9d9a04441ce82e5027e3742028c48f1cce012c1f580510efa1e0c3b2808700121e746f487a309821464065874e80a310c422c805105be1e3c3bc83f10baa00243ce84ad0f1101463d482cc8097012c3d78c8308b21e3c028817b0e750146028863d0d4a1ed401240518912022404380aa809701443d78795004a0234774804b0ee502ae072813880a301443ff40a98002018c2a28fb70b8e1c1c38886d10cd61b9c34180a902662a5424180ab00621bdc4d089d91cea0c344c7802506223a2c1748ecb0a9e041a055c0ab149504ce7db8545070902a62a280c71eea02a2083c18904420312055c0b300ca33742a78107031203842e387070dce3d7c34281ef1b0222243bd80aa820f041c0d181330019041e09980c700ca1514083848500c505160ba80c2827b3704117413b89a21652089c493022504ae263850082530adc0aa411982ce08f208bcce7193607845d341118296399a082cde11b4208ba081c36d19b2) (ReplayFast.packedGroup 6 0x3efc00e80cb0e0e19bc376406d939e0e24065870709a6165c7df86ef10061bb202ec18900da01ec02880cb0e0e2a5402e407b80f201ec02ac05100aa009a03dc05101961c1c03c806d152a165c041807900da016c0428063089201ea042c021000201b402d89e113660384066408391aa174479f86ec80f70084028800100b2225c06689b880f30144042808305ca032c38386e700ca008402d830501d201ac1ff8f350bde038417483070a9e19f462e825b0c0e1e2c4dd818900f601e2042c08301961c1c0368a950b2e03a4768808503fe1bb2042c0cb0e0e165c0ad86ec8107165c0368a9501961c1c253802707ee1854054813080db01b402880cb0e0e020c182805b1c6a002417281e70c09020e0418065001203844ba87eb0b2e1bb40678ad306963f3a041c0650012165c36883490fd61bb42e98577156a000c5ea8a8880db014406587070b2e00240418745057a1d54036408380a20c1402d8e350c26030a036c6ed001a068c06587070da203140ff405b8b6216e402885b7140a01b401a805b0fbe28040c4824907d6273a036c0090069016e2d8805b13d100d601a805b8b720146010800e809713042628ae2806b00d42d885b913d2012c028801d140101462d888fb0b6e2814260851b0bfe2772025c5b111f616dc50289dd006e2804260851b0bfd00d62d8803c805b06740ea401985ea1d7416d803502f600647cf85f10602046200cc03502f6002c010805105ea009471782db0b16163425c8d37025e0064051802d0836038c02d84fd0095016e0108ad90916076c21c81c4805b04bc01680d30482123461c87611bc60a142fa854d1ff500d600582f505b6016c3f68f9f006a063202dce2f05b6016c66e86551f11016e00582f505b6063404d85f1006b00d405d400b8b62002c7cf8c8309660cbc091400b8e520bc400587410636357c197864880a715842be402180a6008401b805380a605d40cd806d00b6020c042808705f2186c749864f1d6e073a043c4fd0d8d0216041805b00a60b8c2de82f50eba04a2041c05b00da038400085a30166170438286ad00c6265c4f68f99004900d6192803480db05ec029405b8116014e029806d0106016c1bf8003010a02cc1ae800101c2170403187070d6a225c76489a680a701b4000805b06fe000c070808501660d740068089016616f402985c10e0e1a8c3fe89e2810b020c046800c8107066c17a82db09fa38bc025405b83363dac2a580d505c2079c2a8805a80fb0bd418b8e2f0ca901b6176866705ea1d0411a404f806e01b4263858900aa00842e682b10012013a036c021001206141e3800900423ddc03682b11a2a0e947f5406d80123ddc2da8f47074a355a02ac0090042061200ec02100d6308c03680210566003c03581ad00123cbc6748a0503a21624264801d08160152035c16700120f5c251406985ba00242a680d500d216442c48be90c3601c403585f30606113c353406b85ba002403540718ada17c420485ee80d303a42a680d5035a07347bb80690ab20a82034c54d01d203540d681cd0042406c034406d997601a6159800f00d101ae16984a280d30074502808511f5006e7a08cb90036028c09e405b98ae3e5c02d4021804200242cf87a10a9a19c4043820680430084004807118ae01a427e814480d3315c004807105f6113c056405786a200ba027c3511e8e3eac02740498ba6382a01fd01b056500de024802f001200dc2d88d57074a407a01bc09500d20f9c024803f1a1a009c0538037012e00240178a9500ae0a7c47d8001165e08e202bc06b0002281401e811709de13cc6508b7f0ad2015a035c03d01a101a601780690012111c22f806b0002273a035c06911da012401b8097005e01aa034c03f004e00bc2a4800906fe037c80f844708be0dfc15b8cd119860004034810c80d70d845f940698002148450240498a9213a42708ac70b12186c0848195004e00bc004804900d2044c03685f300d605b416c406d8a9213a4761804909c216240178009004e186c03481130d5e093c0364069894e1ae40b280fe809315242748ec309c216240048069001201c42a484e909c2162430d8ec3089e059c33b40378a9201f427085890b3e13a4270858f0091009e0138009005e3d1c2a48195060a320c0418097089e0c1c080820a804f02542dc8549012e065401383070d763cd2013c037004e00ee2dc861b02c1009e04b8017004e3b0c689803b15b900de004859f012e00dc253811f0576089201bc009005e00f401b406d84de15b201bc037001227ec7cd802f0b7206ec050843b1e122a540364037801200bc54a80368143007c1c682a71965025e2a48507007e1b3204ac009005e118a041c03f0a9200a40138ec30d9a13a456e83a900771644090803a80db11bc0a38712807f1f94330402f80da036c761806d005e002401f818480ff15a42f884190bdd01b6004806d0c360fb2036c5b7005e16e400785891f0200242a4835709c60de42db85b1140a16e41598cbb021e00742f5805580da0152017c54900fe162427185b70b72002401783590b622b1c7cb810b10d235c423382b7053a333c61e8429198501fe01783590012152403480b507fa1ae2034c6c10ada1584353402f80fe157c1fe80090d721524338800900e23c3c03f855f01062d1c2c485a30b623e0474a8f75005e))) (q (ReplayFast.packedGroup 6 0x3a4003400f800a0024009830300320b74034800f0f9e1bdc093869104e2163413b819705aa17c40f7854f2036062400185d300b2000402580a700a63c2c7af400f80320b740098303017e002400d8f97001e15a403f85f50b1a0b4a007c04705ba152c181847700d200142b68f410a9e07bc00e8ef5001d00762a780050bd6172c007c05903123c34025800f06a5006e00480190926011a00cc0130012129c71781848027004c00c86af001200d437b818480270024009844f0032006c2a5879307e615a401285f48037004c00484a7089e0602008c12f19ee03740084013802e367c009401780d20b740f340138126024403a826f002e00a428781b9009e0122008cd4f0025002e008800b203500460228011003a00da008c00500b2000478685430022015c00d801f002a00c402080430baa0c3a008c0010a86001402c84c10012018c00a80410906146c0ec40058cce00147d4815e800b156400887630782001200fc009152a0d440284005804200a400b81b9003e023c0498011000a00bc0398de8804300442db8667007206cc011867300ae00b422786af04aa09440eb8c65031200840f9802a805b029461140238cce16dc6118559005a008c159829508d500b6237803e802300e42ac800900220c640c140118092004433385590012083c01682f707fa05cc7aa8362805b199c1d7824b173d00463338c230812002405a83ec801300b40228003005a002400080110a9e156402c8189075a117437486d3093a00f2008c18900c2000c016800907d60004008834700ae136c36b869f013101860018189075a018401285f080c3000c23e802d0b6e0fac02c800900021f040084025804a059400d8182804b006c0338dfe80373dac170826d0a9600947a0801b03fa01f2012c2e1004a05d40a586551b9500060008a0080bf0004037404b8002012a02ec00113f501660008a0480af000407640558002237a029c00112f9014600088be809300043d8404580022772021c001137d010600089ac806300044cd402f80021dba015c001120d008600088e4802b000447d400f80023b52006c5b905fe3cd411d866704ee3b5c0348e0500da04ba000c01500ba00041a8805101961c242cb800312ea03c400789d68003005402885b9060a00043098e35001a3adc06140018002016402840018002005602e805700a9000602e801501c201440108001001e0d444dc800f0b72033444b401580a2032c384805d0b2e000c024802f12e9003e1c480cb0e12018400780211361003e02e830b001e00ac000805d002a0d442d3800d01c2068c67e8a3c801f00541a8800e8057017400a85d5031214f41a880f900890056100802b00f20054269859700621d544ba874a80630e24065870909a6165c4ba805300be134c4ba805d006210041c485b901961c14356806500f21b9c33586d113b23bcc6d1894703121e1c02180a9034a01dc36580e10c4a15fc13a832b092a359c020405f8712032c38480151342134c4ba805e80f31c1c065838880c3150c02fc59700a5005600a800e80a703c4001402b89a6017a011c5b10ce600ac3338c230ab2095414a8053004612641f0806080eb0bd43a9406f8cce17cc2f88a05092a153c13c402d897a320a003c007005900ce003803280db001c13d4023800e008a033c00706d10186003816e80a7001c7154025800e17a2009c0070b29000e00980530005004e0098003804a27cc03c805713da000c4f980610a3a16942e187070da212744e94061804a27cc03c8061004a27cc03c805713d9018601889ee807b0fac0084025804a00f40014047800e3e0a01ec04713e6115403089ed007a019400680f913a6068c03a829880c30024033404780ce224c030845913be1ed43558633008e01b2030cb910886224c033899301fa018422c80e7001237a44f689ef0a323112030c9df00c204543da406d93be0184226811a80cf019c0c2403d80ce00f40638a2080cf019c01089f280cf004c029c04f13d9011e03788f0801f003c17f8f351d9616e411d855f001a128c17f8667060a3a8c04e403d8506003a003c0071b42020400383ab008e014c03d808b0b3a168420d803d0b3a302a029c07b000e01b42cf85e10b3a177c58380ed1bc208ba023c007008e177c03685e100a608bc03d859f0b3a019a040c081000d01ee045800700da167c2f0859d0bbe04140cd82ba80a73784003c07b0b06001c1f580b10106014c2f84083800e01ec1f583d7083101ee042807b010e2baa03dc00700f6020c0438def1645021e00384b101ed020e2d0859f0b3a004402e834480f700442cf85a106be1cc4003859d0962117a003c089000e021c2cf85a106be0044041807a800f16742d081fb012a02340038b2d012e2cc2003c06d0bbe15b41f3801f000d025e2118b02812b01b42ef856d0116023414b8ec11bcd02362c185f2811702142ce85a103f62c62044c59d0b4207ea043c59d0b4202140fd8aea810b16742d0803d07d603d2041c393071e2c9203dcb2307222cb2036c59d1b7601b40008b1e80db16742cf806d013e03b2036c09f0b3e06cc0368325165501b62cf859d036603ea033c0ed15f90046008804f00cd00460088066802b038400a40118012200c4e7806d0b2e3efc00881c9019500464e780011f7e26342d4801080db273c03689c90b2e) (q (ReplayFast.packedGroup 3 0x3a7c2e64005801e00240068a95000a01640c4800100ae0044796400f801a000c003800b0b72186c007818900a60124198805f0089003e003800b001201340f1400d801e001c00585b90012186c02683510019003e0078001000a0164001800900ae017423c822d0023146c00a400f800e002c1828ee904dd003607780f2800f0014004800f000e00342dc802705fe09dc79b8387094e08ec008400d801e001400686af03a50036007800519da163400685e503bd003600780051cbd001e007854b01aa001c2c585b90065001e003854b01aa005c16e800f000a01c4006856919da2ca41134007801e001400486f700b6) (ReplayFast.packedGroup 2 0x7001600042dc8d571dd201ca000c0030012018c23c8005000e015400681890002003c7814005831200340008005000600242a5856d0a9e018c23c82d7001f0eb4022400d8092001c005806b1e6a0c1c01d4005800e002c2dc8005009e01ac30d8f3500920cc2002c00700160c142dc800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23055 : (runProg 6 (evenMask 217) (s23055,get4 s23055 0) p23055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u117 117),(R (R Z5406 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,(R Z7097 u28 28),Z2136,Z2136⟩,Z3323⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4919 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1282 u90 90),Z5696,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2360 62),(R Z7568 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3616⟩,⟨⟨Z531,(R Z5109 u84 84),Z531,Z531⟩,⟨(R u127 Z1594 127),(R Z6194 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2652,Z3840⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z5273 u117 117),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1820,Z6815,Z1820,Z1820⟩,(R u57 Z2948 57),(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R Z5482 u109 109),Z1119,Z1119⟩,⟨(R u43 Z2194 43),Z7202,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3385⟩,⟨⟨(R Z294 u72 72),(R Z4955 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1384,(R Z5733 u102 102),Z1384,Z1384⟩,⟨(R u127 Z2437 127),Z7629,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3707⟩,⟨⟨Z620,(R (R (R Z5144 u84 84) u102 102) u117 117),Z620,Z620⟩,⟨(R u80 Z1644 80),Z6602,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2676,Z3878⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1851 104),Z6859,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R Z5560 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2250 43),Z7274,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3489⟩,⟨⟨(R u71 Z332 71),(R (R Z5008 u102 102) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1464,Z5774,Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R Z7744 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z686,(R (R Z5194 u26 26) u90 90),Z686,Z686⟩,⟨(R u65 Z1704 65),Z6740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2781 62),Z4068⟩,⟨⟨Z938,(R (R (R Z5352 u26 26) u90 90) u102 102),Z938,Z938⟩,⟨Z1949,(R Z6891 u28 28),Z1949,Z1949⟩,(R Z3092 u64 64),Z4376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4857 u76 76) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,(R Z5664 u109 109),Z1203,Z1203⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7499 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3550⟩,⟨⟨Z440,(R Z5067 u84 84),Z440,Z440⟩,⟨(R u126 Z1541 126),Z5855,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u116 116),Z7819,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3799⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5236 u102 102),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1760 u102 102),Z6772,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4172 u84 84)⟩,⟨⟨Z980,(R (R Z5375 u26 26) u90 90),Z980,Z980⟩,⟨(R u71 Z2021 71),(R Z6961 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3206 126),(R (R Z4522 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4694 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5443 u102 102),Z1076,Z1076⟩,⟨Z2161,(R Z7133 u28 28),Z2161,Z2161⟩,Z3337⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4938 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5709 u102 102) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),(R Z7586 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3633⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5127 u84 84) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1600,(R Z6410 u28 28),Z1600,Z1600⟩,Z2658,Z3860⟩,⟨⟨(R u1 Z814 1),(R Z5308 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z6819 u28 28),Z1827,Z1827⟩,(R u121 Z2955 121),(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,Z5492,Z1125,Z1125⟩,⟨(R u43 Z2207 43),(R Z7213 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3413⟩,⟨⟨(R u7 Z304 7),Z4984,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,(R (R Z5739 u102 102) u117 117),Z1391,Z1391⟩,⟨(R (R Z2476 u16 16) u40 40),(R Z7646 u28 28),(R (R Z2476 u16 16) u40 40),(R (R Z2476 u16 16) u40 40)⟩,Z3713⟩,⟨⟨Z631,(R Z5152 u84 84),Z631,Z631⟩,⟨(R u1 Z1663 1),(R Z6646 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2686,(R Z3976 u76 76)⟩,⟨⟨(R Z885 u26 26),(R (R Z5335 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1859,Z6866,Z1859,Z1859⟩,(R u57 Z3022 57),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),(R Z5577 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z7309,Z2254,Z2254⟩,Z3501⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),(R Z5784 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),(R Z7753 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨(R u80 Z692 80),(R (R Z5198 u26 26) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1726,(R Z6746 u116 116),Z1726,Z1726⟩,(R u126 (R u120 Z2809 120) 126),(R Z4108 u117 117)⟩,⟨⟨Z958,(R (R Z5357 u26 26) u90 90),Z958,Z958⟩,⟨(R u7 Z1992 7),Z6895,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3107,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5668 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2294 u76 76),Z7508,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3589⟩,⟨⟨Z462,(R (R (R Z5074 u26 26) u84 84) u90 90),Z462,Z462⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨(R Z2612 u116 116),(R Z7830 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3805⟩,⟨⟨(R u71 Z742 71),Z5251,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u102 102),(R Z6796 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 (R u104 Z2914 104) 120),Z4200⟩,⟨⟨Z989,(R (R Z5380 u26 26) u90 90),Z989,Z989⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6978,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4531 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1086,Z5452,Z1086,Z1086⟩,⟨Z2171,Z7154,Z2171,Z2171⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4942 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1368,(R (R Z5713 u102 102) u117 117),Z1368,Z1368⟩,⟨(R u126 Z2393 126),(R Z7591 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨Z555,(R Z5133 u84 84),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6538 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2662 u116 116),Z3864⟩,⟨⟨(R u65 Z840 65),(R (R Z5317 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z6835,Z1834,Z1834⟩,(R u121 Z2962 121),(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4782 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5522,Z1129,Z1129⟩,⟨Z2242,Z7221,Z2242,Z2242⟩,Z3437⟩,⟨⟨(R u71 Z324 71),Z4996,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5748 u102 102) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2485 104),(R Z7671 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3719⟩,⟨⟨(R Z649 u109 109),(R (R Z5170 u84 84) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1689 65),(R Z6702 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2740,(R Z4002 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5341 u26 26) u90 90) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6879 u116 116),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4839 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R (R Z5604 u102 102) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z7358 u28 28),Z2259,Z2259⟩,Z3512⟩,⟨⟨(R u65 Z415 65),Z5040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u125 125),(R Z5823 u109 109),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2556 u117 117),(R (R Z7764 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨Z703,(R (R Z5203 u26 26) u90 90),Z703,Z703⟩,⟨Z1736,Z6753,Z1736,Z1736⟩,(R Z2848 u56 56),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4472 u102 102)⟩⟩,⟨⟨⟨Z162,(R (R Z4899 u76 76) u117 117),Z162,Z162⟩,⟨Z1235,(R Z5682 u109 109),Z1235,Z1235⟩,⟨Z2318,Z7515,Z2318,Z2318⟩,Z3595⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1579 u63 63),(R Z6062 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2620,Z3823⟩,⟨⟨(R u71 Z749 71),Z5256,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z6804 u116 116),Z1797,Z1797⟩,(R u57 Z2939 57),(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z1030,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1030,Z1030⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6994 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5459 u102 102),Z1103,Z1103⟩,⟨Z2185,(R Z7170 u116 116),Z2185,Z2185⟩,Z3373⟩,⟨⟨Z267,(R (R Z4947 u26 26) u90 90),Z267,Z267⟩,⟨Z1375,(R (R Z5727 u102 102) u109 109),Z1375,Z1375⟩,⟨(R u43 Z2408 43),(R Z7596 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3658⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5140 u84 84) u102 102) u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1637,(R Z6554 u28 28),Z1637,Z1637⟩,Z2669,Z3874⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1845 104),(R (R Z6846 u28 28) u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z5530,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2246 43),(R Z7250 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3447⟩,⟨⟨(R u71 Z328 71),(R Z5002 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5766 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u80 Z2493 80),Z7714,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3738⟩,⟨⟨(R Z677 u30 30),(R Z5178 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2745,(R Z4032 u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5346 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1929,Z6887,Z1929,Z1929⟩,(R u127 (R u121 Z3057 121) 127),(R Z4340 u109 109)⟩⟩,⟨⟨⟨Z88,(R Z4844 u76 76),Z88,Z88⟩,⟨(R u71 Z1175 71),(R Z5656 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,Z7490,Z2280,Z2280⟩,Z3534⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),(R (R Z5833 u109 109) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2582,Z7799,Z2582,Z2582⟩,Z3783⟩,⟨⟨(R u7 Z720 7),Z5212,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,Z6760,Z1752,Z1752⟩,(R u127 (R u120 Z2856 120) 127),(R (R Z4159 u84 84) u109 109)⟩,⟨⟨Z973,(R (R (R Z5368 u26 26) u90 90) u102 102),Z973,Z973⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6926,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u62 Z3182 62),(R Z4500 u117 117)⟩⟩,⟨⟨⟨Z166,(R Z4914 u84 84),Z166,Z166⟩,⟨(R u121 Z1276 121),(R Z5689 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),(R Z7527 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3610⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u127 Z1588 127),(R Z6094 u116 116),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2635,Z3833⟩,⟨⟨(R u80 Z794 80),(R (R Z5264 u102 102) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1815 u107 107),Z6809,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2943 57),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z1046,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1046,Z1046⟩,⟨(R u57 Z2102 57),(R Z7032 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3317,(R (R Z4634 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4676,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2151,(R Z7105 u116 116),Z2151,Z2151⟩,Z3326⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4921 u26 26) u90 90),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1341,(R Z5698 u117 117),Z1341,Z1341⟩,⟨(R u62 Z2362 62),Z7572,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3619⟩,⟨⟨(R Z540 u76 76),(R Z5110 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 Z1595 127),(R Z6226 u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2655,Z3854⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z5275,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1821,(R Z6816 u116 116),Z1821,Z1821⟩,(R u121 Z2949 121),(R (R Z4267 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R (R Z5484 u109 109) u117 117),Z1121,Z1121⟩,⟨(R u43 Z2196 43),Z7203,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3386⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4956,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1388,(R (R Z5734 u102 102) u117 117),Z1388,Z1388⟩,⟨(R (R Z2449 u107 107) u109 109),Z7637,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3708⟩,⟨⟨Z621,(R (R Z5146 u84 84) u102 102),Z621,Z621⟩,⟨(R u80 Z1646 80),Z6614,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2680,Z3879⟩,⟨⟨Z864,(R (R (R Z5332 u26 26) u90 90) u109 109),Z864,Z864⟩,⟨Z1853,(R Z6861 u116 116),Z1853,Z1853⟩,Z3018,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R Z5564 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2251 43),(R Z7276 u116 116),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3491⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5010 u102 102),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1469 u30 30),Z5777,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),(R Z7750 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3758⟩,⟨⟨Z687,(R (R Z5195 u26 26) u90 90),Z687,Z687⟩,⟨Z1712,Z6741,Z1712,Z1712⟩,(R u62 Z2789 62),Z4076⟩,⟨⟨Z940,(R (R Z5353 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1950 u40 40),Z6892,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R Z3093 u28 28) u64 64),(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u56 56),Z5665,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7501,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3572⟩,⟨⟨Z444,(R (R Z5069 u84 84) u117 117),Z444,Z444⟩,⟨(R u126 Z1542 126),(R Z5858 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2608 u116 116),(R Z7821 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3800⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5247 u102 102),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1761 u102 102),Z6793,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u127 Z2868 127),(R Z4184 u84 84)⟩,⟨⟨Z982,(R (R Z5376 u26 26) u90 90),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z6969 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3207 126),(R (R Z4524 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4696 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R Z5446 u109 109),Z1077,Z1077⟩,⟨Z2162,Z7145,Z2162,Z2162⟩,Z3339⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4939 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5710 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2368 62),(R Z7588 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3642⟩,⟨⟨(R Z545 u107 107),(R Z5128 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,Z6422,Z1606,Z1606⟩,Z2659,Z3861⟩,⟨⟨(R u1 Z817 1),(R (R Z5314 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z6822,Z1828,Z1828⟩,(R u121 Z2956 121),(R (R (R Z4272 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4766 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,Z5494,Z1126,Z1126⟩,⟨(R u43 Z2210 43),Z7216,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3422⟩,⟨⟨(R u7 Z306 7),(R Z4991 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1392,(R Z5741 u102 102),Z1392,Z1392⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7648 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3715⟩,⟨⟨Z637,(R Z5155 u84 84),Z637,Z637⟩,⟨(R u1 Z1666 1),Z6650,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2689 u56 56),(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 Z1862 104),(R Z6867 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 (R u43 Z3032 43) 57),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4821 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R (R Z5600 u102 102) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R Z7322 u28 28),Z2256,Z2256⟩,Z3503⟩,⟨⟨Z387,(R (R Z5032 u109 109) u117 117),Z387,Z387⟩,⟨Z1484,(R Z5817 u109 109),Z1484,Z1484⟩,⟨(R u121 Z2542 121),(R Z7755 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1729,Z6748,Z1729,Z1729⟩,(R u126 (R u120 Z2813 120) 126),(R Z4124 u84 84)⟩,⟨⟨Z961,(R (R Z5358 u26 26) u90 90),Z961,Z961⟩,⟨(R u7 Z1993 7),Z6897,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3118 u116 116) u128 128),(R Z4408 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4881 u76 76) u109 109),Z141,Z141⟩,⟨(R u120 Z1217 120),Z5670,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2304,(R Z7510 u116 116),Z2304,Z2304⟩,Z3591⟩,⟨⟨Z473,(R (R (R Z5075 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨Z1554,Z6014,Z1554,Z1554⟩,Z2613,Z3806⟩,⟨⟨(R u71 Z745 71),Z5252,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1773 43),Z6797,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 (R u104 Z2920 104) 120),Z4205⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6980 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u127 Z3254 127),(R Z4558 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4739 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5454 u102 102),Z1088,Z1088⟩,⟨Z2177,Z7155,Z2177,Z2177⟩,Z3355⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1370,(R Z5715 u102 102),Z1370,Z1370⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z7593 u28 28),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3649⟩,⟨⟨Z561,(R (R Z5134 u84 84) u117 117),Z561,Z561⟩,⟨Z1633,(R Z6542 u28 28),Z1633,Z1633⟩,(R Z2663 u116 116),Z3866⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,(R Z6837 u116 116),Z1838,Z1838⟩,(R u121 Z2963 121),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R Z5524 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2243 43),Z7223,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3439⟩,⟨⟨(R u71 Z325 71),Z4997,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5761 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2487 80),(R Z7683 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3733⟩,⟨⟨Z652,(R Z5172 u84 84),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2741,(R Z4004 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5342 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6881 u116 116),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R u121 Z3046 121),Z4316⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4841 u76 76) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R Z5625 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,(R (R Z7360 u28 28) u116 116),Z2261,Z2261⟩,Z3519⟩,⟨⟨(R u65 Z418 65),Z5042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u125 125),(R (R Z5824 u109 109) u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,(R Z7765 u28 28),Z2560,Z2560⟩,Z3778⟩,⟨⟨Z705,(R (R (R Z5204 u26 26) u90 90) u117 117),Z705,Z705⟩,⟨Z1740,(R Z6754 u28 28),Z1740,Z1740⟩,(R (R Z2849 u56 56) u63 63),(R Z4132 u84 84)⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z5365 u26 26) u90 90) u102 102) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6918,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u62 (R u57 Z3130 57) 62),Z4476⟩⟩,⟨⟨⟨Z163,(R (R (R Z4905 u26 26) u84 84) u90 90),Z163,Z163⟩,⟨(R u57 Z1248 57),(R (R Z5683 u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z7516,Z2319,Z2319⟩,Z3596⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1580,(R Z6063 u28 28),Z1580,Z1580⟩,Z2623,Z3824⟩,⟨⟨(R u71 Z751 71),(R Z5258 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1803,Z6806,Z1803,Z1803⟩,(R u57 Z2940 57),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z1032,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z6997 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4753 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z5466,Z1113,Z1113⟩,⟨Z2186,Z7175,Z2186,Z2186⟩,Z3375⟩,⟨⟨Z268,(R (R (R Z4948 u26 26) u90 90) u117 117),Z268,Z268⟩,⟨Z1376,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1376,Z1376⟩,⟨(R u43 Z2412 43),Z7614,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3666⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5141 u84 84) u102 102),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1638 80),(R Z6555 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2670,Z3875⟩,⟨⟨(R u65 Z851 65),(R (R Z5325 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R Z6847 u28 28),Z1846,Z1846⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5537 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2247 43),(R Z7251 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3451⟩,⟨⟨(R u71 Z329 71),(R (R Z5004 u102 102) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5768,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z7716 u116 116),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z3739⟩,⟨⟨(R u80 Z679 80),(R (R Z5179 u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1700 65),Z6720,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2772,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1930,Z6888,Z1930,Z1930⟩,(R u121 Z3059 121),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z5657 u102 102),Z1182,Z1182⟩,⟨Z2282,(R Z7491 u28 28),Z2282,Z2282⟩,Z3545⟩,⟨⟨(R u65 Z428 65),(R Z5059 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),Z5838,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2585,(R Z7801 u116 116),Z2585,Z2585⟩,Z3784⟩,⟨⟨(R u7 Z722 7),Z5223,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z6762 u116 116),Z1754,Z1754⟩,(R u120 Z2857 120),(R Z4163 u84 84)⟩,⟨⟨Z974,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z974,Z974⟩,⟨(R u71 Z2016 71),Z6948,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3191 62),Z4506⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4915 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z5691,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2354 62),(R (R Z7529 u28 28) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3611⟩,⟨⟨Z499,(R (R (R Z5086 u26 26) u84 84) u90 90),Z499,Z499⟩,⟨(R u127 Z1589 127),Z6098,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2637,Z3835⟩,⟨⟨(R u80 Z800 80),(R Z5266 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1816 u107 107),Z6811,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2945 57),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1049,(R (R Z5401 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z7037,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4679 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1074 u117 117),(R (R Z5410 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2157,Z7114,Z2157,Z2157⟩,Z3328⟩,⟨⟨Z194,Z4925,Z194,Z194⟩,⟨Z1358,Z5700,Z1358,Z1358⟩,⟨(R u62 Z2364 62),(R Z7578 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3620⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5111 u84 84) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u127 Z1597 127),(R Z6362 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2656,Z3858⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5299 u117 117),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1822,Z6817,Z1822,Z1822⟩,(R u121 Z2951 121),(R (R Z4268 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4762 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R Z5486 u109 109),Z1123,Z1123⟩,⟨(R u43 Z2198 43),Z7204,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3388⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4975 u117 117),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1389,(R Z5736 u102 102),Z1389,Z1389⟩,⟨Z2454,Z7639,Z2454,Z2454⟩,Z3710⟩,⟨⟨Z625,(R Z5150 u84 84),Z625,Z625⟩,⟨(R u80 Z1649 80),(R Z6622 u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2681,Z3881⟩,⟨⟨Z871,(R (R Z5333 u26 26) u90 90),Z871,Z871⟩,⟨(R u104 Z1855 104),Z6863,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u57 Z3020 57),(R (R Z4296 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5572,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2252 43),(R Z7288 u116 116),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3498⟩,⟨⟨(R u7 Z335 7),(R Z5013 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R Z5779 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),(R Z7751 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩,⟨⟨(R u80 Z689 80),(R (R Z5196 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1723,Z6744,Z1723,Z1723⟩,(R u62 Z2790 62),(R Z4080 u102 102)⟩,⟨⟨Z942,(R (R (R Z5355 u26 26) u90 90) u109 109),Z942,Z942⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,(R (R Z3094 u28 28) u64 64),(R Z4380 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1206 u56 56),Z5666,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7502 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3574⟩,⟨⟨Z453,(R Z5071 u84 84),Z453,Z453⟩,⟨(R u126 Z1546 126),(R Z5990 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u116 116),Z7827,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3801⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5248,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1762,Z6794,Z1762,Z1762⟩,(R u120 (R u104 Z2907 104) 120),(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z983,(R (R Z5377 u26 26) u90 90),Z983,Z983⟩,⟨(R u71 Z2023 71),(R Z6972 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3208 126),(R Z4528 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,Z5447,Z1079,Z1079⟩,⟨Z2164,Z7146,Z2164,Z2164⟩,Z3351⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4940 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5711 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7589 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨Z548,(R (R Z5130 u84 84) u109 109),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6446,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2660 u116 116),Z3862⟩,⟨⟨(R u1 Z823 1),(R (R Z5315 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R Z6829 u28 28),Z1832,Z1832⟩,(R u121 Z2957 121),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5501,Z1127,Z1127⟩,⟨(R u43 Z2212 43),(R Z7217 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3427⟩,⟨⟨(R u7 Z315 7),(R Z4994 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1393,(R (R Z5743 u102 102) u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R Z7650 u28 28) u116 116),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3716⟩,⟨⟨Z646,(R (R Z5165 u84 84) u109 109),Z646,Z646⟩,⟨(R u1 Z1669 1),(R Z6694 u116 116),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2690,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨Z897,(R (R Z5338 u26 26) u90 90),Z897,Z897⟩,⟨Z1879,Z6868,Z1879,Z1879⟩,(R u57 Z3033 57),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4822 u76 76) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z5601 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,(R Z7333 u28 28),Z2257,Z2257⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5034 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5819 u109 109) u117 117),Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764⟩,⟨⟨Z695,(R (R Z5201 u26 26) u90 90),Z695,Z695⟩,⟨Z1734,Z6751,Z1734,Z1734⟩,(R u126 Z2816 126),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3119 u116 116) u128 128),Z4416⟩⟩,⟨⟨⟨Z158,(R Z4887 u76 76),Z158,Z158⟩,⟨(R u120 Z1223 120),(R Z5680 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,(R Z7512 u28 28),Z2310,Z2310⟩,Z3593⟩,⟨⟨Z484,(R (R (R Z5076 u26 26) u84 84) u90 90),Z484,Z484⟩,⟨Z1574,Z6030,Z1574,Z1574⟩,Z2618,Z3818⟩,⟨⟨(R u71 Z746 71),Z5253,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z6799,Z1788,Z1788⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4208⟩,⟨⟨(R Z995 u28 28),(R (R (R Z5391 u26 26) u90 90) u109 109),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z6988,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,(R u127 Z3257 127),(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4749 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1098 u30 30),(R (R Z5456 u102 102) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2180,(R Z7156 u116 116),Z2180,Z2180⟩,Z3357⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4945 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R (R Z5725 u102 102) u109 109),Z1372,Z1372⟩,⟨Z2401,(R Z7594 u28 28),Z2401,Z2401⟩,Z3651⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5136 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1634,(R Z6546 u28 28),Z1634,Z1634⟩,(R Z2664 u116 116),Z3868⟩,⟨⟨(R u65 Z845 65),(R (R Z5320 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u40 40),(R Z6842 u28 28),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4785 u26 26) u76 76) u90 90),Z35,Z35⟩,⟨(R u7 Z1135 7),Z5525,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2244 43),(R Z7225 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3445⟩,⟨⟨(R u71 Z326 71),(R Z4998 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5762 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u104 (R u80 Z2489 80) 104),(R Z7693 u28 28),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3735⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5173 u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),Z6717,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2743,(R Z4012 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5344 u26 26) u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6884,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,(R u121 Z3048 121),(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4842 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R Z5653 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,Z7384,Z2262,Z2262⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R Z5043 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u125 125),(R (R Z5828 u109 109) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2576,(R (R Z7766 u28 28) u116 116),Z2576,Z2576⟩,Z3780⟩,⟨⟨(R u7 Z716 7),(R (R Z5206 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z6757,Z1741,Z1741⟩,(R (R Z2850 u56 56) u63 63),(R Z4136 u84 84)⟩,⟨⟨Z969,(R (R (R Z5366 u26 26) u90 90) u102 102),Z969,Z969⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6920,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u62 (R u57 Z3131 57) 62),Z4486⟩⟩,⟨⟨⟨Z164,(R Z4909 u84 84),Z164,Z164⟩,⟨(R u57 Z1254 57),(R Z5685 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,Z7518,Z2320,Z2320⟩,Z3608⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 Z1583 127),Z6074,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2632,Z3825⟩,⟨⟨(R u80 Z787 80),(R Z5262 u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1813 u107 107),Z6807,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2941 57),(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z1041,(R (R Z5397 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6999 u28 28) u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4754 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5468,Z1114,Z1114⟩,⟨Z2187,(R Z7178 u28 28),Z2187,Z2187⟩,Z3382⟩,⟨⟨Z269,(R (R Z4950 u26 26) u90 90),Z269,Z269⟩,⟨Z1377,(R (R Z5730 u102 102) u109 109),Z1377,Z1377⟩,⟨(R Z2425 u63 63),(R Z7616 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3671⟩,⟨⟨Z599,(R (R Z5142 u84 84) u102 102),Z599,Z599⟩,⟨(R u80 Z1640 80),(R Z6558 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2674,Z3876⟩,⟨⟨(R u65 Z853 65),(R (R Z5327 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,Z6849,Z1848,Z1848⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R (R Z5538 u102 102) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2248 43),(R Z7253 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3454⟩,⟨⟨(R u71 Z330 71),(R Z5005 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,Z5769,Z1447,Z1447⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z7728 u116 116),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3741⟩,⟨⟨(R u80 Z680 80),(R (R Z5183 u84 84) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2777 62),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨Z917,(R (R (R Z5348 u26 26) u90 90) u117 117),Z917,Z917⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,Z3071,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4849 u76 76) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,(R (R Z5659 u102 102) u117 117),Z1193,Z1193⟩,⟨Z2285,Z7492,Z2285,Z2285⟩,Z3546⟩,⟨⟨(R u65 Z430 65),(R Z5061 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),Z5845,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2586,Z7812,Z2586,Z2586⟩,Z3787⟩,⟨⟨(R u7 Z723 7),Z5230,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z6763,Z1758,Z1758⟩,(R u120 Z2858 120),(R Z4168 u84 84)⟩,⟨⟨Z976,(R (R (R Z5371 u26 26) u90 90) u102 102),Z976,Z976⟩,⟨(R u71 Z2018 71),Z6955,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4508⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4916 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u121 Z1279 121),Z5693,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2356 62),(R Z7544 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3613⟩,⟨⟨(R u43 Z503 43),(R Z5097 u84 84),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1591,Z6114,Z1591,Z1591⟩,Z2638,Z3837⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R Z5269 u109 109),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R Z1817 u107 107),Z6812,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2946 57),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z1051,(R (R Z5403 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u121 Z2119 121),(R Z7043 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2159,Z7124,Z2159,Z2159⟩,Z3333⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4937 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5703 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2365 62),Z7584,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3632⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5113 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u127 Z1598 127),Z6386,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2657,Z3859⟩,⟨⟨Z811,(R Z5303 u117 117),Z811,Z811⟩,⟨Z1826,Z6818,Z1826,Z1826⟩,(R u121 Z2953 121),(R (R (R Z4269 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4763 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,Z5489,Z1124,Z1124⟩,⟨(R u43 Z2204 43),Z7209,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3390⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4980 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1390,(R Z5738 u102 102),Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7641 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3712⟩,⟨⟨Z628,(R Z5151 u84 84),Z628,Z628⟩,⟨(R Z1654 u128 128),Z6638,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2682,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨Z877,(R (R Z5334 u26 26) u90 90),Z877,Z877⟩,⟨(R u104 Z1857 104),Z6865,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 (R u43 Z3021 43) 57),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),(R Z5573 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,Z7308,Z2253,Z2253⟩,Z3500⟩,⟨⟨(R u7 Z337 7),Z5014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),Z5781,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2535 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1724,Z6745,Z1724,Z1724⟩,(R u62 Z2792 62),(R Z4092 u109 109)⟩,⟨⟨Z943,(R (R Z5356 u26 26) u90 90),Z943,Z943⟩,⟨(R u7 Z1990 7),Z6894,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3097 u28 28) u64 64),(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1207 u56 56),Z5667,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7503,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3579⟩,⟨⟨Z455,(R (R (R Z5073 u26 26) u84 84) u90 90),Z455,Z455⟩,⟨(R Z1547 u90 90),Z5998,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,(R Z7828 u116 116),Z2611,Z2611⟩,Z3803⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5250 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1763 u102 102),Z6795,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 Z2908 120),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z986,(R (R (R Z5378 u26 26) u90 90) u117 117),Z986,Z986⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6976,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u126 Z3209 126),(R Z4530 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4716 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R Z5450 u117 117),Z1082,Z1082⟩,⟨Z2166,Z7148,Z2166,Z2166⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1366 u28 28),(R Z5712 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2390 126),(R Z7590 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨Z550,(R Z5132 u84 84),Z550,Z550⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2661 u116 116),Z3863⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,Z6832,Z1833,Z1833⟩,(R u121 Z2961 121),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4779 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z5504 u117 117),Z1128,Z1128⟩,⟨(R u43 Z2213 43),Z7220,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3428⟩,⟨⟨(R u7 Z317 7),Z4995,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1427,(R Z5745 u102 102),Z1427,Z1427⟩,⟨(R u104 Z2482 104),Z7654,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3718⟩,⟨⟨(R Z647 u109 109),(R (R Z5167 u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1672 1),(R Z6695 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2735,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z909,(R (R Z5340 u26 26) u90 90),Z909,Z909⟩,⟨Z1897,Z6878,Z1897,Z1897⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4838 u76 76) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z5603 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z7337,Z2258,Z2258⟩,Z3506⟩,⟨⟨(R u1 Z398 1),Z5036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R Z5821 u109 109),Z1490,Z1490⟩,⟨(R u121 Z2548 121),(R Z7763 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨Z696,(R (R Z5202 u26 26) u90 90),Z696,Z696⟩,⟨Z1735,Z6752,Z1735,Z1735⟩,Z2825,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R Z5361 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6899 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u128 128),(R Z4470 u102 102)⟩⟩,⟨⟨⟨Z161,(R Z4889 u76 76),Z161,Z161⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5681 u109 109),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2316,Z7513,Z2316,Z2316⟩,Z3594⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1578 u63 63),Z6054,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2619,Z3821⟩,⟨⟨(R u71 Z748 71),(R Z5254 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,Z6802,Z1794,Z1794⟩,(R u57 Z2938 57),Z4248⟩,⟨⟨Z1023,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1023,Z1023⟩,⟨Z2083,(R Z6990 u116 116),Z2083,Z2083⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4751 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R Z5457 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2183,(R Z7168 u116 116),Z2183,Z2183⟩,Z3359⟩,⟨⟨Z247,(R (R Z4946 u26 26) u90 90),Z247,Z247⟩,⟨Z1373,(R (R Z5726 u102 102) u109 109),Z1373,Z1373⟩,⟨(R u43 Z2402 43),(R (R Z7595 u28 28) u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3656⟩,⟨⟨(R Z570 u28 28),(R (R Z5138 u84 84) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u80 Z1635 80),(R Z6547 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2668,Z3873⟩,⟨⟨(R u65 Z847 65),(R (R Z5321 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1842,(R Z6844 u28 28),Z1842,Z1842⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5526,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2245 43),Z7232,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3446⟩,⟨⟨(R u71 Z327 71),Z5000,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5764 u109 109) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2491 104),(R (R Z7695 u28 28) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3737⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5176 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),Z6718,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2744,(R Z4022 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5345 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6885,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u127 (R u121 Z3055 121) 127),Z4332⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4843 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R (R Z5655 u102 102) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2279,Z7489,Z2279,Z2279⟩,Z3525⟩,⟨⟨(R u65 Z424 65),Z5049,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u125 125),(R Z5830 u109 109),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,(R (R Z7768 u28 28) u116 116),Z2581,Z2581⟩,Z3782⟩,⟨⟨(R u7 Z719 7),Z5210,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z6758,Z1746,Z1746⟩,(R Z2851 u63 63),(R Z4144 u84 84)⟩,⟨⟨Z971,(R (R (R Z5367 u26 26) u90 90) u102 102),Z971,Z971⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6922 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u62 Z3181 62),Z4490⟩⟩,⟨⟨⟨Z165,(R (R Z4910 u84 84) u102 102),Z165,Z165⟩,⟨(R u121 Z1274 121),Z5688,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2348,(R Z7520 u116 116),Z2348,Z2348⟩,Z3609⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 Z1586 127),Z6078,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2634,Z3830⟩,⟨⟨(R u80 Z788 80),(R Z5263 u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1814,(R Z6808 u28 28),Z1814,Z1814⟩,(R u57 Z2942 57),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z1044,(R (R Z5398 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u57 Z2100 57),(R Z7020 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4756 u76 76) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,(R Z5481 u109 109),Z1118,Z1118⟩,⟨Z2188,Z7182,Z2188,Z2188⟩,Z3384⟩,⟨⟨Z270,Z4954,Z270,Z270⟩,⟨Z1378,(R Z5732 u102 102),Z1378,Z1378⟩,⟨(R u127 Z2435 127),(R Z7628 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3677⟩,⟨⟨Z609,(R (R Z5143 u84 84) u102 102),Z609,Z609⟩,⟨Z1643,(R (R Z6562 u28 28) u116 116),Z1643,Z1643⟩,Z2675,Z3877⟩,⟨⟨(R u65 Z854 65),(R (R Z5328 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1849 104),Z6856,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z5547 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2249 43),(R (R Z7255 u28 28) u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3458⟩,⟨⟨(R u71 Z331 71),(R Z5006 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨Z2507,(R (R Z7739 u28 28) u116 116),Z2507,Z2507⟩,Z3754⟩,⟨⟨(R u80 Z682 80),(R (R Z5193 u26 26) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1703 65),(R Z6738 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2780 62),Z4064⟩,⟨⟨Z926,(R (R Z5350 u26 26) u90 90),Z926,Z926⟩,⟨(R Z1945 u40 40),Z6890,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3079,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4852 u76 76) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1194,(R Z5661 u102 102),Z1194,Z1194⟩,⟨(R Z2289 u107 107),Z7497,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3547⟩,⟨⟨(R u65 Z431 65),(R (R Z5062 u84 84) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),(R Z5853 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2596,(R Z7813 u116 116),Z2596,Z2596⟩,Z3789⟩,⟨⟨(R u7 Z725 7),(R Z5231 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u102 102),Z6766,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4170 u84 84)⟩,⟨⟨Z977,(R (R (R Z5374 u26 26) u90 90) u109 109),Z977,Z977⟩,⟨(R u71 Z2019 71),(R Z6957 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126),(R Z4514 u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4917 u84 84) u117 117),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u121 Z1280 121),(R Z5694 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2358 62),(R Z7562 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3615⟩,⟨⟨Z514,(R Z5103 u84 84),Z514,Z514⟩,⟨(R u127 Z1592 127),(R Z6130 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2651,Z3839⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z5271,(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1818,Z6814,Z1818,Z1818⟩,(R u57 Z2947 57),(R (R Z4264 u26 26) u90 90)⟩,⟨⟨Z1054,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨(R (R Z2131 u107 107) u109 109),Z7091,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3322,Z4667⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23055 ok23055)
