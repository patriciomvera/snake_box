import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s33111 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 999900283486847014) (lf 90117)) (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1026937269984608340) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288167) (lf 855758703373565960) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1138699) (lf 954848888546885643) (lf 114361558220880) (lf 1138699)) (node (lf 10847144912193109417990) (lf 126458467762266) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077023300) (lf 134704671129620) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 125351036878859) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1116992771199516724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 134703463465030) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 972878684649324680) (lf 6862963500321660567580) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559979) (lf 8412580091001303466042) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587295) (lf 5903633718300100444168) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 972885281986871322) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3162479) (lf 1044953871946678310) (lf 1204359)) (node (lf 1319071) (lf 14630469684) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 9371972930014716657754) (lf 13624713411) (lf 13624713411)) (node (lf 1621361843598311496) (lf 999917873659625480) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 774698310208405636) (lf 1138740) (lf 1044953873557291070) (lf 774698310208405636)) (node (lf 11745452195) (lf 1035922479140732972) (lf 11745452195) (lf 11745452195)) (node (lf 12249052440094292082700) (lf 134700241633302) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8523800631) (lf 972886380558991372) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1026922978950807610) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 126450682888244) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 118760410144836) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 7231844335302459260950) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 1116978477548339228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 981886979388653626) (lf 12685107357) (lf 12685107357)) (node (lf 122060556337312) (lf 6051252706886319079432) (lf 122060556337312) (lf 122060556337312)) (node (lf 3522871) (lf 882806692772347936) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7305766433879904206896) (lf 2483134469)) (node (lf 3422904355) (lf 116560715481146) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291503) (lf 972858892767887372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302673) (lf 15301640199) (lf 118760544256070) (lf 1302673)) (node (lf 97318390292621) (lf 9371783753541599313964) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1103503965234642976) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456441) (lf 972862191839690772) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 981901276328181844) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578646) (lf 7822257256844736544822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 134705074339934) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 1044936278686892054) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 8412553052910864777244) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 954868679890862144) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 7453223270889304653832) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3441023) (lf 891820490707484740) (lf 73735)) (node (lf 10773132750418740527108) (lf 704584) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 1103489670241091596) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007715) (lf 7305631306099873546252) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 94563771711499) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 101166210785318) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 7231916391796985692180) (lf 2089087) (lf 2089087))) (node (node (lf 12416376969) (lf 1117018059967332363) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 1035927976699035702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 972854494452875272) (lf 1810651) (lf 1810651)) (node (lf 3309861) (lf 6125039693076896153626) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 1116978477548503068) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 1117009263874179144) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474179749) (lf 7453277314084833198088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 7674737337554715590692) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 7305766428382346068006) (lf 155659)) (node (lf 1318945) (lf 11543429164) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 9371927890719907987540) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108013067185963206) (lf 972885280778911752) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 614411) (lf 1026906483658555399) (lf 127555697754216) (lf 614411)) (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 134700107415572) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 958549) (lf 882806691430170636) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 837769590141796363) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 102260353220660) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406084) (lf 134705074077790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 999917874464931860) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 102260353335354) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967087321) (lf 828744803935240200) (lf 14967087321) (lf 14967087321)) (node (lf 3260721) (lf 7305649331493499338784) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3342703) (lf 972874287944171562) (lf 1335435)) (node (lf 106113677893777) (lf 17046683700) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 134700510175258) (lf 14161600707) (lf 14161600707)) (node (lf 16712016101) (lf 5682263784414951669772) (lf 16712016101) (lf 16712016101))) (node (node (lf 253969) (lf 12885426187) (lf 7674755369545411149892) (lf 253969)) (node (lf 1417261) (lf 7084369473998944649260) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103492969715548186) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 972891878117212172) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801122323) (lf 954868679756480523) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 1026937269984591924) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1103496271203270726) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8560009908611962896406) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 819740898920677404) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 8412697184591615311930) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 7305766425083811184672) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7674737344151785357360) (lf 4630814725)) (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 125357547602052) (lf 134704671031304) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503584176538181550126) (lf 5903633720499123699724) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 15436144742) (lf 999917878491463760) (lf 1433739)) (node (lf 97318390243469) (lf 9150449846254446313516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 792723702222815268) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521802424) (lf 7305631310497920057364) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 134705744560232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 7674728322658879438870) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638229) (lf 864776895194464284) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691372719) (lf 9371900858127027437632) (lf 106115691372719) (lf 106115691372719)) (node (lf 59930430971973) (lf 7010510420318724866056) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293511) (lf 972874287541518372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 100064618266635) (lf 999906881764573252) (lf 1122439)) (node (lf 125905692565637) (lf 16643981384) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457663250566) (lf 1103509461450686476) (lf 126457663250566) (lf 126457663250566)) (node (lf 811059) (lf 828752500785184780) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1144008871808516140) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1103490771497566246) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 891813891221798932) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416458901) (lf 10469408796) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 8412670160794827784246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 6051198663690790535176) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 7674566195271317061658) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588483047582) (lf 126450683002952) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099005867796758692) (lf 882806691161735176) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391829) (lf 1044953871812460580) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 7674728331454972461094) (lf 548883)) (node (lf 1297054836638056464) (lf 136350985551916) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 869299194036617376) (lf 1026940568519524438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108013067185733798) (lf 7674737322161552801800) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 882809987951788094) (lf 1663115)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 134702523662358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 1044936278015803404) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 864793387331960843) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 105557948629044) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834291348) (lf 134704671473726) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 819740897712701468) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 1116994970222919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967054497) (lf 972859992011096072) (lf 14967054497) (lf 14967054497)) (node (lf 3424565) (lf 7674593220167616217120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3424627) (lf 972886382572257322) (lf 1597603)) (node (lf 1319057) (lf 116560447045686) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 1103466580228128776) (lf 1613893) (lf 1613893)) (node (lf 1851562) (lf 6272559594774731063308) (lf 1851562) (lf 1851562))) (node (node (lf 253963) (lf 589835) (lf 999917877686157380) (lf 253963)) (node (lf 24741897609229) (lf 9371765739143089799212) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1103472079396962336) (lf 7449747535) (lf 7449747535)) (node (lf 17114783927) (lf 7231799298206673846292) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537312403) (lf 1026926274868150283) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703188) (lf 136347495612468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 134703462858822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7305658333195195957270) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 9371981919621785370682) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 7453205256490795139080) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 8560172043696106668064) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 12013887651) (lf 116561118134336) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 1704112) (lf 7231817308207136849932) (lf 1704112) (lf 1704112))) (node (node (lf 1695879) (lf 16643981323) (lf 127557845237864) (lf 1695879)) (node (lf 792728653582860428) (lf 981879282807144492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712335) (lf 1103486373316771876) (lf 1712335) (lf 1712335)) (node (lf 1007675) (lf 7674584206371291693076) (lf 1007675) (lf 1007675))) (node (node (lf 100615985488019) (lf 125353654517846) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 5903588682303826657288) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522845) (lf 7674737329858134196246) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 8412580074508629049372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200686117023) (lf 8412697187890150195264) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076773038304280644) (lf 7674593206973476683784) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457353) (lf 909828290805055524) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 774704900767711243) (lf 118760544862278) (lf 1122313)) (node (lf 125355399856260) (lf 136353669906516) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 1103472078591655956) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 7231871351402665394188) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 105557411659787) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 1103503965637296166) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114579134) (lf 7305793440084505690132) (lf 17114579134) (lf 17114579134))) (node (node (lf 14564139157) (lf 10469572636) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 8412697182392592056374) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 7010429355525432049672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 972868789312208922) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1144000075715493916) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 1035947767908483144) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 7674638259462424887334) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 972886382303821862) (lf 1138821)) (node (lf 1297071879269613584) (lf 12885426228) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5570601027) (lf 1144039658134208598) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498697) (lf 972891877848776712) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 11543085067) (lf 8560181067388035842110) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 94562832252972) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436383245) (lf 1103496267982045206) (lf 5436383245) (lf 5436383245)) (node (lf 8121147479) (lf 7674728317161321299980) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 981886979388424203) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 116553870278708) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 891820486613844036) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 6051252714582900473878) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 954848888547082268) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 8412670162993851039802) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832771233) (lf 5903651732698609958920) (lf 14832771233) (lf 14832771233)) (node (lf 3359031) (lf 7231916398394055458848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 891813893100847152) (lf 1409359877)) (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 5704851525) (lf 1103475376321282056) (lf 5704851525) (lf 5704851525)) (node (lf 893029) (lf 7231790286609372577804) (lf 893029) (lf 893029))) (node (node (lf 647215) (lf 704519) (lf 972888583474593862) (lf 647215)) (node (lf 11068532859376786292748) (lf 837764094462738476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 6125012668180596998164) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295408773) (lf 126453166161992) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 1117018059967332404) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584816600607743361050) (lf 134704671621200) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 882806692101259286) (lf 3277079) (lf 3277079))) (node (node (lf 10478164980977407000588) (lf 837755297430192156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705591) (lf 981890277923422272) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 720650714552205320) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 891800694532128800) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 891817192172601406) (lf 11074183301)) (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 1103472078054785036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007735) (lf 972862191302819852) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 837764092583575563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1144008871808401452) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 134704671260708) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 7305658332095684329492) (lf 2007261) (lf 2007261))) (node (node (lf 12416376981) (lf 1026940568519524363) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 954863182198407222) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 828739306377019400) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 891795196973989910) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 85767678918684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551866543) (lf 9372062987713613070400) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304034852) (lf 7453250292487068925960) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391821) (lf 7231979450987862016036) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188989884648439812) (lf 864776894657298443) (lf 1044946176573243466) (lf 1188989884648439812)) (node (lf 56628540203047) (lf 15435874390) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 1103489670777962516) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 747674511339733004) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 9060401204) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 9372062976718496792620) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 1103489672657010736) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 8560172037099036901396) (lf 3227907) (lf 3227907))) (node (node (lf 14564139145) (lf 125354795368476) (lf 14564139145) (lf 14564139145)) (node (lf 11585104751532957909034) (lf 9372062982216054931510) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070927) (lf 972858892499451912) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 891813891624452122) (lf 3326251) (lf 3326251))) (node (node (lf 14966595743) (lf 9371981903129110954012) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 1144039658134208584) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214755541699262988326) (lf 7453340364479616499720) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 891813892429758502) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 1044936279760633894) (lf 155653)) (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 1117009263874195540) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608413863) (lf 7305793433487435923464) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 106507) (lf 85770967367708) (lf 122060287705182) (lf 106507)) (node (lf 88859811120685952352403462) (lf 136354072559706) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532526851584983048) (lf 118757188919316) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1108019663920054450) (lf 7674638245168773726220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 126452897726516) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842879504) (lf 1144014369366392884) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237829) (lf 134704134553680) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 891794097462362132) (lf 3318163) (lf 3318163))) (node (node (lf 972878685320429704) (lf 774704902646890524) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105016045559963) (lf 8486367067296275890234) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612367) (lf 6051207670890045292552) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 7674737332057157451802) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3244399) (lf 8560289140584953397286) (lf 1335431)) (node (lf 12953329823) (lf 15301640244) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 9372063002007264231514) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 1044953869933412360) (lf 15638257893) (lf 15638257893))) (node (node (lf 774704907479523466) (lf 12214919222) (lf 7453376426261984362564) (lf 774704907479523466)) (node (lf 12550791339) (lf 1116987273641361452) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285802479628) (lf 1103469879971020826) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7986798679) (lf 8560181039900245147660) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1116994970222805003) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 136347495497780) (lf 12282388643) (lf 12282388643)) (node (lf 1777877) (lf 1103503967650562116) (lf 1777877) (lf 1777877)) (node (lf 3162383) (lf 7305631311597431685142) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 1144000075715215388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 1026922976333447226) (lf 12953559213) (lf 12953559213)) (node (lf 122060287901856) (lf 6125039683181291503624) (lf 122060287901856) (lf 122060287901856)) (node (lf 3359035) (lf 891813892027105312) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 11208532131) (lf 12482953274) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1103490769484300296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648386740300070958) (lf 8191020978444014092300) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1433745) (lf 15301640203) (lf 8560289158177139441734) (lf 1433745)) (node (lf 103915460059301) (lf 7822284272944942678060) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 1103509462792863776) (lf 14966989007) (lf 14966989007)) (node (lf 136904835801273) (lf 693635713857699860) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256632915856606773254) (lf 1026937269984591879) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 837769592020877366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 134705745428584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 972881983183503382) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 8486340029205837201436) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405487) (lf 8043735284817523802176) (lf 106115691405487) (lf 106115691405487)) (node (lf 59930430972003) (lf 972867688592605192) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211591) (lf 972868789983297572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3506559) (lf 909834889216999492) (lf 188423)) (node (lf 10773348923200854310916) (lf 14630469704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113263053914246) (lf 1103490769752735756) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007699) (lf 7674566187574735667212) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 9371900847131911159852) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 134702523793446) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 7305703368091958116372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563860617) (lf 1117019160485757030) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 1116992771199664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 5534689829625983565832) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 7010483408616565243930) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 1144000075715379228) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751548590) (lf 1144030862041055304) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1099005867797004484) (lf 972874285662470152) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293521) (lf 972886382169604132) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 972881984257245222) (lf 286731)) (node (lf 35736342749213) (lf 119858310889516) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305118384) (lf 9150611997831264501844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108013067185963174) (lf 8191237149027105013768) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1155211) (lf 1026906483658555403) (lf 7305793463174249873470) (lf 1155211)) (node (lf 1035927981061849222) (lf 139653278580836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198019) (lf 1103472078725873686) (lf 13893198019) (lf 13893198019)) (node (lf 958517) (lf 891813890684928012) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 954863182198259723) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1026922976333217844) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 134705745166440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 1044953870738718740) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 981886979388538938) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967087313) (lf 7231799291609604079624) (lf 14967087313) (lf 14967087313)) (node (lf 3309873) (lf 828753601639006240) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1044936280029069354) (lf 1597579)) (node (lf 10805813393) (lf 102266795671606) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 1103458883646619656) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093924) (lf 5903624713299868942348) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385041) (lf 12886040640) (lf 972891881875308612) (lf 385041)) (node (lf 26941055131685) (lf 819749695013699628) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103496268250480666) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 999917873928060940) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 105558888153099) (lf 46732801187861) (lf 46732801187861)) (node (lf 837769598262853778) (lf 1117009263874179124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52233044189267) (lf 134704671539270) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293455) (lf 972867689532129302) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 7010483398720960593928) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 7305793446681575456800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 972886382974910512) (lf 9463472261)) (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 1103503963624030216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638077617) (lf 7231799293808627335180) (lf 15638077617) (lf 15638077617))) (node (node (lf 1695883) (lf 15435874315) (lf 1044953874765250640) (lf 1695883)) (node (lf 103915728511117) (lf 9371810775139363586092) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1103478676735262756) (lf 1712209) (lf 1712209)) (node (lf 1121530463204868280) (lf 7674566191972782178324) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10671546515) (lf 1117009263874179083) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 864791188845625398) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 5460866824533992112136) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 972885281718435862) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 7822284264148849655836) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372703) (lf 981890277923536960) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930430971941) (lf 7231871349203642138632) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342663) (lf 855785095276511268) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 116557292929035) (lf 1044942878038360132) (lf 1237127)) (node (lf 94569074278532) (lf 17046683720) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 134699570544652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 972867688861040652) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1144008871808172043) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8412697176895033917484) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1103492970520854566) (lf 14698569875) (lf 14698569875)) (node (lf 17114775774) (lf 936849887495585812) (lf 17114775774) (lf 17114775774))) (node (node (lf 14563942549) (lf 100066027552796) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 9371900852629469298742) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 6124985639985762959368) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 972865490777276442) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 9371900838335818137628) (lf 6375596059) (lf 6375596059)) (node (lf 9371806279240076607646) (lf 136347495612488) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 118758262554660) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 972885282792177702) (lf 548899)) (node (lf 1297071879269629980) (lf 139649520484396) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 869298094524989600) (lf 1117012562409111638) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108012517094375590) (lf 972886380290555912) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 1116978477548142603) (lf 7674737351848366751806) (lf 1155085)) (node (lf 32438747504683) (lf 819749693805723692) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436432453) (lf 1103486372377247766) (lf 5436432453) (lf 5436432453)) (node (lf 2023543) (lf 7231979437793722482700) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 102259413696523) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 105558888153140) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 1103509464806129726) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 7305604289999667413014) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 837755296490618908) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 1144016568389795898) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14966988961) (lf 8191029983444245594120) (lf 14966988961) (lf 14966988961)) (node (lf 3473717) (lf 972868789714862112) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 1044953872215113770) (lf 7158066364012550996100)) (node (lf 1581217) (lf 12214517814) (lf 1581217) (lf 1581217)) (node (lf 4899512387) (lf 1103469878763061256) (lf 4899512387) (lf 4899512387)) (node (lf 1654954) (lf 6493920523659648335884) (lf 1654954) (lf 1654954))) (node (node (lf 385035) (lf 1138760) (lf 1044953873959944260) (lf 385035)) (node (lf 26941055082509) (lf 7084387488397454164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 134702523744288) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 116553870278667) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 139646433148980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961290) (lf 1103496271471706186) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 972868789043773462) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 8486322014807327686684) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823350956087) (lf 9372062984415078187066) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876195) (lf 7674566185375712411656) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 882793495277371424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 999917876343980080) (lf 10000375941)) (node (lf 15235113123) (lf 12885606464) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1103464381473275916) (lf 47834058006599) (lf 47834058006599)) (node (lf 15570960560) (lf 7305604284502109274124) (lf 15570960560) (lf 15570960560))) (node (node (lf 1433759) (lf 17046683659) (lf 1044957166723465310) (lf 1433759)) (node (lf 846773498580123788) (lf 1026915279751938092) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712273) (lf 1103489671851704356) (lf 1712273) (lf 1712273)) (node (lf 1007725) (lf 972867689397911572) (lf 1007725) (lf 1007725))) (node (node (lf 819742003734659206) (lf 126452897726550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 8486367065097252634678) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 6051162634893771505672) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 972886381230080022) (lf 3178785) (lf 3178785))) (node (node (lf 8117288054694580748428) (lf 9150449837458353291292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911309487) (lf 9371927879724791709760) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076773038304280612) (lf 972868788104249352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490121) (lf 118759605174308) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1188959098322862084) (lf 85765396856839) (lf 999907981276201030) (lf 1188959098322862084)) (node (lf 1026915284114751620) (lf 139652204838996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 1103473178103300116) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007251) (lf 7305658327697637818380) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 4832264203) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 9371972904725949218860) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879364) (lf 134701315375142) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371))) (node (node (lf 12416458889) (lf 116558702215196) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451407) (lf 7231790284410349322248) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 972874286870429722) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 8412697168098940895260) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 1117012562409111624) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365639) (lf 101164197462024) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 972874287675736102) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 8191246172719034187814) (lf 1204357)) (node (lf 106113677910173) (lf 589876) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 1144040757645852758) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 8191291192222633558024) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 11543863340) (lf 972888582937722942) (lf 95118293049477)) (node (lf 11745468587) (lf 954857684640104492) (lf 11745468587) (lf 11745468587)) (node (lf 6241787917) (lf 134704671146006) (lf 6241787917) (lf 6241787917)) (node (lf 8121147447) (lf 972885281047347212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 981886982677020730) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 5771952180) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 1103492972534120516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 6125039690877872898070) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 981870486713958428) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 8486457139288823463994) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564335777) (lf 7453178234893030866952) (lf 14564335777) (lf 14564335777)) (node (lf 3408183) (lf 7305703374689027883040) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 936849889374634032) (lf 2483101701)) (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (node (lf 6778593349) (lf 1103478674856214536) (lf 6778593349) (lf 6778593349)) (node (lf 7315693613) (lf 7305577262904345001996) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 1106006) (lf 972891882009526342) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 8043618180232095678508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 1103492970118201376) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7231817312605183361044) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670533) (lf 116557292945492) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1144039658134208564) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 1103503968455868496) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 891813891356016662) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 7822257242551085383708) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 1026926274868215872) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 6272631650169745866760) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 972891879459389472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 936853188446388286) (lf 13221666949)) (node (lf 29140078338053) (lf 136352327729216) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 1103473177566429196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 693631315811188748) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 864785690750451723) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1103503965503078436) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 7674593213570546450452) (lf 2007229) (lf 2007229))) (node (node (lf 14563860629) (lf 1026940571136852058) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322663) (lf 100061330079798) (lf 135802505322663) (lf 135802505322663)) (node (lf 761941) (lf 7231754255613330292744) (lf 761941) (lf 761941)) (node (lf 3293473) (lf 972891878788300822) (lf 3293473) (lf 3293473))) (node (node (lf 8117414157133615890572) (lf 981870486714122268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200551866527) (lf 981901273039798344) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474425541) (lf 972870987127537672) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457357) (lf 7674728330355460833316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188989885118226438) (lf 85766739034123) (lf 118761215950928) (lf 1188989885118226438)) (node (lf 10846928735012479320070) (lf 16643981398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1103490770289606676) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 972870987395973132) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 5771788299) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 100060390408244) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509764628) (lf 1103503966308384816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3252619) (lf 7674737328758622568468) (lf 3252619) (lf 3252619))) (node (node (lf 828750302433935496) (lf 126454307012636) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11585104751532957909018) (lf 864793387868880954) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587355) (lf 8191020976244990836744) (lf 17114587355) (lf 17114587355)) (node (lf 3391789) (lf 972881983451938842) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 9372062967922403770396) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 1117019159478976584) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 7674701293364533772296) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 909828290939273254) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 101166210727974) (lf 286725)) (node (lf 14966841503) (lf 11543314476) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171361) (lf 8412697198885266473044) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 7453367386077380771848) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 85767678558219) (lf 127557845844072) (lf 221195)) (node (lf 127005875298467) (lf 139652607492186) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532530700077023240) (lf 1103503964429336596) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 991349) (lf 972874285930905612) (lf 991349) (lf 991349))) (node (node (lf 7674638256168252833928) (lf 136347495333899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 102259413696564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 16443441336) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 972891878654083092) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320413320) (lf 7822194192156302082076) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916399648939) (lf 9150449853951027707962) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699612319) (lf 6124994647185017716744) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 972886381498515482) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3285391) (lf 999890384124100646) (lf 1597575)) (node (lf 12953329821) (lf 15435874356) (lf 12953329821) (lf 12953329821)) (node (lf 15235326147) (lf 9371981942711529554020) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 118756383506440) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774704907278172292) (lf 12214255627) (lf 972886384317087812) (lf 774704907278172292)) (node (lf 12550758563) (lf 1144008871808237612) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285399777292) (lf 134702523695130) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7986798647) (lf 891789699415851020) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1144016568389681163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 139646433034292) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1103509465208782916) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 972865490508840982) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 6863008536317934354460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 1116994970223034426) (lf 12953559197) (lf 12953559197)) (node (lf 120960776274080) (lf 6272613635771236352008) (lf 120960776274080) (lf 120960776274080)) (node (lf 3391803) (lf 936849888300892192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 972885283463266352) (lf 2483200005)) (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (node (lf 125358554259650) (lf 1103492968507588616) (lf 125358554259650) (lf 125358554259650)) (node (lf 1648378493358686254) (lf 8559955859918876213260) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 15301959780) (lf 999907976310145094) (lf 1695889)) (node (lf 95119232770189) (lf 864785692227010604) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 134700912721952) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521933528) (lf 6125039689778361270292) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256777031044682629126) (lf 1026937272333533268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503480342) (lf 8412553067204515938358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 1103509466953613406) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405471) (lf 8412670166292385923136) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264581) (lf 6494001586253917896712) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227975) (lf 972870989006585892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3539327) (lf 936856486981271620) (lf 319495)) (node (lf 10773348927598900822020) (lf 15301640264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 1103496267310956556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007667) (lf 972865489837752332) (lf 1007667) (lf 1007667))) (node (node (lf 2214731785) (lf 1026915279751708683) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1026915279752052780) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 101166210834470) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 972874286467776532) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139159) (lf 1144050653250650123) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 1144014369366540342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 5682263782215928414216) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7231844337501482516506) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 8043735265026314502172) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751548574) (lf 119852807929928) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1099005867797004452) (lf 792708308590264328) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342673) (lf 972891879727824932) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 8560145025396877279270) (lf 548875)) (node (lf 35736342732817) (lf 125355869110316) (lf 35736342732817) (lf 35736342732817)) (node (lf 869299194305118368) (lf 9371972926716181774420) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1044962122311188646) (lf 8560172030501967134728) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1269899) (lf 1026906486276390940) (lf 7674728344649111994430) (lf 1269899)) (node (lf 1035927981531652230) (lf 136354877866086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698537163) (lf 1103473178237517846) (lf 14698537163) (lf 14698537163)) (node (lf 2040053) (lf 936849886958714892) (lf 2040053) (lf 2040053))) (node (node (lf 3422724115) (lf 981884780365135883) (lf 3422724115) (lf 3422724115)) (node (lf 12953460911) (lf 1116994970222805044) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 1103489673596534846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 8560289130689348747284) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 8486276978811053899804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 1026922976333332538) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967087265) (lf 7305586267904576503816) (lf 14967087265) (lf 14967087265)) (node (lf 3375413) (lf 7231871362397781671968) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3359091) (lf 972885283060613162) (lf 1335443)) (node (lf 12953329821) (lf 105565330604086) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 15235375275) (lf 6051198665889813790732) (lf 15235375275) (lf 15235375275))) (node (node (lf 647185) (lf 589831) (lf 8191291225207982391364) (lf 647185)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 134704671178778) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 1044953870201847820) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122309) (lf 981890277923356683) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 1144030862041055284) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 1103503967784779846) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 8191093041535610290198) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521691) (lf 819740899860201500) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356244535) (lf 8486529196882861523002) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 7231844327605877866504) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 7674728328156437577760) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 8191246178216592326704) (lf 10000343173)) (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 1103509461182251016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1900752) (lf 972859992279531532) (lf 1900752) (lf 1900752))) (node (node (lf 1302663) (lf 15436177510) (lf 118761215344720) (lf 1302663)) (node (lf 103915460010125) (lf 954857684640268332) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 134702523777060) (lf 5436465225) (lf 5436465225)) (node (lf 1040507) (lf 972865490374623252) (lf 1040507) (lf 1040507))) (node (node (lf 12282159251) (lf 1144030862041055243) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867162) (lf 5534653800828964536328) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473693) (lf 8191237156723686408214) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 864776896133988380) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117047) (lf 1026926274868330560) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731139018789) (lf 7305658325498614562824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408201) (lf 882806693040783396) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 10470088732) (lf 107764488454212) (lf 1368199)) (node (lf 125355869642914) (lf 125358553464916) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 1103466581033435156) (lf 44535120453701) (lf 44535120453701)) (node (lf 111830139851395718072385586) (lf 828753600296828940) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 100059182432267) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9371927868729675431980) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 1103496269055787046) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114775742) (lf 1044936278552674324) (lf 17114775742) (lf 17114775742))) (node (node (lf 12416360585) (lf 102265050841116) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 1026920777310191670) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 828753601236353050) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 1026906483659030556) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 139646433149000) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 936849886690279432) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 828755801064947750) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 8191237165519779430438) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 12214255668) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 1144034160575987798) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 1144000075715018763) (lf 972886383914434622) (lf 3020136461)) (node (lf 90067113590792198824411146) (lf 837764092583641132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436432397) (lf 1103489670912180246) (lf 5436432397) (lf 5436432397)) (node (lf 8523817079) (lf 7305766414088694906892) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 954865381221548043) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1026926274868150324) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 134702925987902) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 972862191973908502) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 864776894657495068) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 954865381355978810) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832836817) (lf 8559964864919107715080) (lf 14832836817) (lf 14832836817)) (node (lf 3506485) (lf 7305676353091263610912) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3506547) (lf 855785096081817648) (lf 1089541)) (node (lf 12953329809) (lf 119858981978166) (lf 12953329809) (lf 12953329809)) (node (lf 46734143692867) (lf 1103472077786349576) (lf 46734143692867) (lf 46734143692867)) (node (lf 15168258218) (lf 828743704692031500) (lf 15168258218) (lf 15168258218))) (node (node (lf 385055) (lf 14228185172) (lf 118760410038340) (lf 385055)) (node (lf 59926672416805) (lf 837764093523214380) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 1103486373048336416) (lf 6375989323) (lf 6375989323)) (node (lf 1144050661371723958) (lf 7674521155976508391444) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117108525670547) (lf 125353386082376) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461588500) (lf 1026940568519524404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961242) (lf 1103503968053215306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8191102048734865047574) (lf 3211543) (lf 3211543))) (node (node (lf 10477894764999764770828) (lf 9371765730346996776988) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956063) (lf 954868679756546112) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 972865489569316872) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 7674737335355692335136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 1044953872617766960) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1103466580496564236) (lf 56630151028807) (lf 56630151028807)) (node (lf 15570960560) (lf 7453178237092054122508) (lf 15570960560) (lf 15570960560))) (node (node (lf 1695903) (lf 94561490010123) (lf 1695903) (lf 1695903)) (node (lf 846771849111306380) (lf 1035922479140896812) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1103492970386636836) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 828753600833699860) (lf 893021) (lf 893021))) (node (node (lf 10805764245) (lf 136347495612427) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 9150449851752004452406) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869909) (lf 6272523563778688778248) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 8191246163922941165590) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939732) (lf 9371810766343270563868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911309471) (lf 9371972915721065496640) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678058756990325784612) (lf 6494019600652427411464) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195211) (lf 1044936279626416164) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 85765396856843) (lf 1044943977549987910) (lf 9740205138888510980100)) (node (lf 125355869642884) (lf 14630469718) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 134702523645972) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 972868788372684812) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 116553870114823) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879316) (lf 134704671309866) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3187075) (lf 972885281584218132) (lf 3187075) (lf 3187075))) (node (node (lf 14563942537) (lf 10469687324) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 9371972910223507357750) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 7305577260705321746440) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 792718204194914330) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 1035953265466703944) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365607) (lf 7231979435594699227144) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408215) (lf 855785095410728998) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 972891879862042662) (lf 1335429)) (node (lf 10805829789) (lf 14227767348) (lf 10805829789) (lf 10805829789)) (node (lf 97322144410151951708749891) (lf 8486529214475047567450) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738633) (lf 8560226073697495678984) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6346382602072256233604) (lf 1105972) (lf 972891881472655422) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 94563771777068) (lf 11611234467) (lf 11611234467)) (node (lf 7315529741) (lf 1103503964563554326) (lf 7315529741) (lf 7315529741)) (node (lf 8523800679) (lf 8560172032700990390284) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1026922976333217799) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 119852807815220) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672278) (lf 1103496271069052996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 6493974572352735019030) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 1026906483658752028) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 9150539925943575281722) (lf 12953559227) (lf 12953559227)) (node (lf 122060556402896) (lf 972862191034384392) (lf 122060556402896) (lf 122060556402896)) (node (lf 3424567) (lf 7674638256163890004000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 1044936280431722544) (lf 4630585349)) (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 134702523547656) (lf 55531042054213) (lf 55531042054213)) (node (lf 892973) (lf 7453151215494289850380) (lf 892973) (lf 892973))) (node (node (lf 1187979) (lf 704523) (lf 999917877820375110) (lf 1187979)) (node (lf 97318390292645) (lf 8412553061706957799468) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1103496268653133856) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 7305604288900155785236) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954848892909928580) (lf 116554004594699) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 1144050653250650164) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350219) (lf 1103509466014089296) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 936849887629803542) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638235) (lf 837755298369716252) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251527134608588390430) (lf 1116998268757803072) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859779) (lf 6493992579054663139336) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 1044953871544025120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 118760007991358) (lf 13221798021)) (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 792710508083281932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974931) (lf 6125039685380314759180) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 954857684640038923) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 1103509463061299236) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 972868788909555732) (lf 1810621) (lf 1810621))) (node (node (lf 12416458903) (lf 1117012562409111563) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322647) (lf 981884780365283382) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820701) (lf 7453115184498247565320) (lf 6241820701) (lf 6241820701)) (node (lf 3326241) (lf 1044953870872936470) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 1026906483658915868) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 1026937269984591944) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474425509) (lf 7010555456314998652936) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490125) (lf 972885282657959972) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9731907717) (lf 954848888546885639) (lf 999913478834339920) (lf 9731907717)) (node (lf 10847144907794593103878) (lf 17046683734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1103492969312894996) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859795) (lf 828759097855049740) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 119852807651339) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 954863182198259764) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 134702926594110) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 972886381095862292) (lf 3260675) (lf 3260675))) (node (node (lf 972865490509791368) (lf 136349911810076) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957843482) (lf 7822284280641524072506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070879) (lf 8559955857719852957704) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 8191210137324945391642) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 11543150636) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1144040757645852744) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 972881982243979272) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 936849888703545382) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7231979452087373643814) (lf 548869)) (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 9150566961834990714964) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805189808295) (lf 7674728314962298044424) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 981870486713761803) (lf 1044957171689521246) (lf 352267)) (node (lf 819750800901554310) (lf 126459138850916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1103509461987557396) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 855785093665898508) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 139646432870411) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430800) (lf 954865381221548084) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 14497022075) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 8560226080294565445652) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 774704903586414620) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 954865381221662778) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144036915530023070) (lf 6493929528659879837704) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244337) (lf 972891879056736282) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7305703380186586021930) (lf 1204363)) (node (lf 1319069) (lf 16643981364) (lf 1319069) (lf 1319069)) (node (lf 13624729795) (lf 9372063008604333998182) (lf 13624729795) (lf 13624729795)) (node (lf 16712016103) (lf 5534689831825006821388) (lf 16712016103) (lf 16712016103))) (node (node (lf 139275) (lf 12482723851) (lf 891820485741428804) (lf 139275)) (node (lf 6862972516324592599178) (lf 6863008545114027376684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285802430476) (lf 1103489671180615706) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986667575) (lf 8560199054298754662412) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 105557948629003) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 981901273039798324) (lf 12550824099) (lf 12550824099)) (node (lf 2040025) (lf 134703328641092) (lf 2040025) (lf 2040025)) (node (lf 3244303) (lf 8191075027137100775446) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1144016568389910586) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1044936279357980704) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8191237171017337569328) (lf 4630683653)) (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 1103496267042521096) (lf 116561454579844) (lf 116561454579844)) (node (lf 1648386740299874350) (lf 666609718046916620) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302667) (lf 15435874311) (lf 999917878088810570) (lf 1302667)) (node (lf 103915728511141) (lf 8412580083304722071596) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1103473179177041956) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521933496) (lf 7231844334202947633172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256777044239291965446) (lf 1026937269984591883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091763) (lf 8486340043499488362550) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 134705073471582) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 7305793441184017317910) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 9371783744745506291740) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117051) (lf 8486457142587358347328) (lf 140200686117051) (lf 140200686117051)) (node (lf 59930162520133) (lf 828753600028393480) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260743) (lf 7674638258362913259556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 1105931) (lf 118760410644548) (lf 581639)) (node (lf 125905692565667) (lf 15435874376) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 134704671064076) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 720652913575460876) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1116987273641639980) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1103489671985922086) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 855785094202769428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805747849) (lf 94568469331996) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 8043735279319965663286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810645) (lf 5903624711100845686792) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 7305631313796454940698) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 8412670146501176623132) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751483038) (lf 125351037157448) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099004218327990436) (lf 855785093397463048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375445) (lf 999917875538673700) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 7305793449980110340134) (lf 286739)) (node (lf 10625612834976808796176) (lf 126455380754476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305052832) (lf 9372062998708729348180) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076843046387410583718) (lf 882780301137838088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 1035913685262712860) (lf 972885284402790462) (lf 1400971)) (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 1103478675795738646) (lf 14698504387) (lf 14698504387)) (node (lf 2007269) (lf 118759604977676) (lf 2007269) (lf 2007269))) (node (node (lf 5570207763) (lf 1026920777309929483) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1144016568389681204) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1103496270666399806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 5903651740395191353366) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 9150359765465805717532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1035930175722291258) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054545) (lf 7674521149379438624776) (lf 14967054545) (lf 14967054545)) (node (lf 3391797) (lf 7305658338692754096160) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7674737340853250474026) (lf 1597587)) (node (lf 12953329809) (lf 12214403126) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1103464381204840456) (lf 15235375299) (lf 15235375299)) (node (lf 1851594) (lf 6124985642184786214924) (lf 1851594) (lf 1851594))) (node (node (lf 90119) (lf 1105992) (lf 8560226106682844512324) (lf 90119)) (node (lf 59926672416811) (lf 8412535047308448284716) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 1103509462390210586) (lf 6376005711) (lf 6376005711)) (node (lf 17114783975) (lf 1044912086746726412) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981046450943836164) (lf 1026926274868150279) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 125351037157428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905947) (lf 1103509465343000646) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 828753600967917590) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 8043600157037493141532) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 9371972912422530613306) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 7305631303900850290696) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 972885282389524512) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 972891880533131312) (lf 11074084997)) (node (lf 15235080355) (lf 12885491776) (lf 15235080355) (lf 15235080355)) (node (lf 125358554259588) (lf 134699302109192) (lf 125358554259588) (lf 125358554259588)) (node (lf 1900720) (lf 6125012663782550487052) (lf 1900720) (lf 1900720))) (node (node (lf 1433735) (lf 16644104312) (lf 1044957173837004894) (lf 1433735)) (node (lf 846773498580123812) (lf 94563771940908) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513254010252492816) (lf 101166076616740) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007707) (lf 720657311621971988) (lf 1007707) (lf 1007707))) (node (node (lf 12282224791) (lf 125351037157387) (lf 12282224791) (lf 12282224791)) (node (lf 135802505339063) (lf 864791189785149494) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253801626) (lf 5682227753418909384712) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 882787997719232534) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 8043645193033766928412) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117039) (lf 1144019866924793920) (lf 140200686117039) (lf 140200686117039)) (node (lf 59930162274341) (lf 7453232278088559411208) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424585) (lf 891813892295540772) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 10469212171) (lf 936857586492899398) (lf 1630343)) (node (lf 1026915284114751620) (lf 126458065109076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1103469879568367636) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023669) (lf 7010510422517748121612) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 102258474123275) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 8486529189186280128556) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 134704671277094) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 7305766418486741418004) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14563844233) (lf 105563585773596) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 1144014369366655030) (lf 16711622839) (lf 16711622839)) (node (lf 52232909938767) (lf 828743704423596040) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1116978477548617756) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1026940568519524424) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 118759604944904) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 828759099599880230) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 7674737338654227218470) (lf 1106053)) (node (lf 1297071879269629968) (lf 12482723892) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 1117018059967332438) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 909801898902110216) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 8191246185913173721150) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 864785690750517292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5033730061) (lf 1103490770423824406) (lf 5033730061) (lf 5033730061)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 102260353220619) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1035933474257109044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 8191048005539336503318) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 85766739230748) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 8043735281518988918842) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832836769) (lf 675614718278418440) (lf 14832836769) (lf 14832836769)) (node (lf 3522869) (lf 828759099197227040) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3539315) (lf 882806693846089776) (lf 872488965)) (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 1103473177297993736) (lf 55530236715075) (lf 55530236715075)) (node (lf 15168258218) (lf 7010429357724455305228) (lf 15168258218) (lf 15168258218))) (node (node (lf 647199) (lf 14227767307) (lf 8560289157077627813956) (lf 647199)) (node (lf 11068262641749675245580) (lf 7822257251347178405932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 1103489671583268896) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 972859992816402452) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 125353654517832) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1035953265466703924) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1103509465611436106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 972874286601994262) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875817996) (lf 7084387479601361141788) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 34638576148527) (lf 105558888218688) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 8191075019440519381000) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 972886381901168672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 882809992917844030) (lf 13221601413)) (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1103469879031496716) (lf 56630687899719) (lf 56630687899719)) (node (lf 958515) (lf 7674539165976971395084) (lf 958515) (lf 958515))) (node (node (lf 1695919) (lf 819749693805658123) (lf 1695919) (lf 1695919)) (node (lf 846773498580074636) (lf 1116987273641525292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 1103496268921569316) (lf 5839167571) (lf 5839167571)) (node (lf 1711434936395595868) (lf 7231871355800711905300) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10134659209) (lf 139646433148939) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 9371810780636921724982) (lf 105015642841239) (lf 105015642841239)) (node (lf 761947) (lf 6493884492663606050824) (lf 761947) (lf 761947)) (node (lf 3244321) (lf 8560181045397803286550) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 954848888547246108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200551866551) (lf 9371981922920320254016) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076771388835266596) (lf 7231889363602151653384) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 101166076510244) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 837755296490422283) (lf 108864000081990) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 15301640278) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259986953) (lf 1103486372243030036) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 8560036924712169029644) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 116553870114827) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 9371981911925203976236) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 134701583810602) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 8191237155624174780436) (lf 3195139) (lf 3195139))) (node (node (lf 14564139169) (lf 119857237147676) (lf 14564139169) (lf 14564139169)) (node (lf 34638576050203) (lf 9371981917422762115126) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 7674512142180183867400) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 882806692369694746) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 9371972895929856196636) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 1117018059967332424) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 7305766411889671651336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 882806693175001126) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 999917875672891430) (lf 1597573)) (node (lf 12953329823) (lf 704564) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 9150612001129799385178) (lf 13356277955) (lf 13356277955)) (node (lf 1621353597059760200) (lf 936823496666382344) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 702640716170477700) (lf 425995) (lf 999917877283504190) (lf 702640716170477700)) (node (lf 12550774955) (lf 1026915279751774252) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285802479684) (lf 1103509462121775126) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8523800663) (lf 7674737324360576057356) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 125351037042740) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 134704671522884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 9371900854828492554298) (lf 12685107373) (lf 12685107373)) (node (lf 122060556402848) (lf 693629116787933192) (lf 122060556402848) (lf 122060556402848)) (node (lf 3473719) (lf 972874287273082912) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 7231979457584931782704) (lf 1409392645)) (node (lf 3422871587) (lf 12482838586) (lf 3422871587) (lf 3422871587)) (node (lf 6778691653) (lf 1103486371437723656) (lf 6778691653) (lf 6778691653)) (node (lf 69826438291535) (lf 7674512144379207122956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 14630469643) (lf 1044953874094161990) (lf 1187975)) (node (lf 103915728511147) (lf 9150422824656682041388) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 134704671227936) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144808) (lf 7674539170375017906196) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 837769591081353270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733439179) (lf 134704133947472) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162395) (lf 118759605059606) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682651) (lf 8043618171436002656284) (lf 121506840682651) (lf 121506840682651)) (node (lf 96114251522628260181950494) (lf 1144019866924679232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859747) (lf 828752500516749320) (lf 1859747) (lf 1859747)) (node (lf 3457347) (lf 118757994119200) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1105927) (lf 3408255) (lf 104465953570878) (lf 1105927)) (node (lf 55528894275589) (lf 14227767368) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 134702523580428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 7231844329804901122060) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 94567060389932) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8486457131592242069548) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 134701181157412) (lf 5839151123) (lf 5839151123)) (node (lf 16376365244) (lf 7674611227969055965204) (lf 16376365244) (lf 16376365244))) (node (node (lf 14563942551) (lf 1144034160575987723) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 1026920777310076982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761885) (lf 7674476113383164837896) (lf 761885) (lf 761885)) (node (lf 3195173) (lf 8560289131788860375062) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 1035913683047874588) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 1035944469373550664) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 7231916385199915925512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 8560172045895129923620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79174032212100) (lf 954848891969896476) (lf 1044949475108126800) (lf 79174032212100)) (node (lf 10847144912192639614982) (lf 125358956118106) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1103496267847827476) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 125351036878855) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 1026920777309929524) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330785989) (lf 134703329247300) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 8191246162823429537812) (lf 3285391) (lf 3285391))) (node (node (lf 972878685320429716) (lf 139648446742556) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104749883086422042) (lf 864793388808405050) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587343) (lf 666607519023661064) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 7674728324857902694426) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 1144050653250650184) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288199) (lf 8191210127429340741640) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473755) (lf 118759605190694) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p33111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a91ac3ef041d48ce19d86fea4631f04387470380c202243819218a45f1d043e1522d80da180c23451a1a34202ea3eac7c310961f52391c08f05de036203bc06101761c8c424870f00ee0014904522b862603628d1c0bb23460512914c06d05e20362911c1e9010a488a909c0612425489e2618586a44b0cec3b5522382220cec8e252218bee1922395c0bb0e56487e40388270c9148763898772a43312ac030841b2431486e030921988ea116a90ad2150175485e07b82d6a42b1c9c3898076a427001c03a472d8e5a02ea1dfc6e3077d48460308144a41f0cdc14346fb88ee018437d520d8e4602ea905c62304d9482613a827c905f2144417866c94570ebc5155207883e1414223520580c200ec03952038622103a900c7130f0d47fe07282dd0ed547f6030803d08fa01d28fdc3ef060d462637186488ed701848d888070ed609ec0078005231146c603087170e7646c28d0d1a105011ebe41287aea3f30aa418b51f7a34a1d0a8c9c0150176464c37b4777900e1dda3e5c7b30f9547d602a82c523e7091413547258e4a02ea882c0bb099e441439143f5a3b60fd28f8c0f5062d47be8e3820ea3db0c441695199848646628f5c06101ba025c03a91e98e261c7a8f3c11102850a561bb8294a2ef01b48bb51e585e60f9a8f1c0870529475634291d4a3c30ebc1f851df90be1e9642887a48eeb20943ba446380de130420f84628e431ddc4038720a3bb03d41648316a36b022c07a82c92369476e41f87b8a3b30bc414346bb8d76475e36b883d10a2213a384c7090fdd45de1789176a3ab1a5435d515190be1fee42887fa8f4745443d1483f908220fa8e9c72b01751fa642887e8a3a31a2c18e8330a2ab0fc48aa87a2a39f0c7419751cd83fa0faa8e5c61721d1472618f83b906f5216e42e885b22c11c160788704a3871a2c18e91c28ee30a5c05d91930ee11dbe424876e8ecf20e43b351c78eae1c4e41c8712a37b01948de51c580c602ec8d18148a3870cbc8a4837aa38321743d151ad8d160cbc8af86ba8143022c050471da35a1c728dfc771235b46b418151bd807201ca8bdc84b0e3943b68bd83028e1b19b436b90ed10591b9e38686e6a377174c8c0c66d230220328dac05501391d960438065047a46d414b87652373212c3b851a1a3421d9a8cfc22d08251d8e03291b48e0b022c025809c8e071f2c05d87050e591bd63b1876b0dea1c0c38787c9233d1f1639380ba8df702ec39187270dea1bec38787c5233f467c03b51b790721f128dac23d04f946ce20d851708bd46c60398003028546be0279106a35b212c3c251ab812246a625f80d8a34f468c05d46ff8dfe02ea8d2c8390e6d468e39b91a190721c9a37fc6ff0e511e2e381878aa33f001c22d473390921cca8cec063231d466e031803b01ca45e603980bb22f21c3a8ccc2f900da0d2c1434739904a1d1237fc6ff0e72050a04fc08b013d46168c28762a32f079c0a1519590921d8a3a0c84b0e811f0642487c0a327212c392519188020f9a0d0c08d0341463e05d87230dea46363a98210a3171ce44128768a313050c03991878e664616424870ea3071d54397c84b0e5d460642e882ca2ff1c0c3b542758ed602ec381872a84db09b400e8274834b023408d81a4a2fb0c048bdc0bb0f0645e64248722a2ef090c14351758d322ba28b9c06f083e119a8b8c01f22df00c4135516d80a243ea8b5c6e50e1b216c386884d909a1b5a872c08d03491e8634a90e487cb13242ce43e387ca034c1f1470b8e161e828a4d1490f450936126824f0d0545a6354852522cf1a341b886c88e131c2442251658d221b7a8b1c6970c361ae28b0c695229944fe89f87a2a2bf20f43c7c8510f1d1c1e41f87070f720fc28aec2fb07e1456e35184570a354566265865086db1ab4346836d0d9144f6346913ca2af443401951558e1a1ed28a9c6a10dcd454638687b507e5453e3da879990ba1e628a6c6cd0dcd1e463c883f30e0e1ee28a5c85b229321743c651478662443e36b910f0f211af634286bc906320c433647eb90821faa3fcc7f910ba1d1a8a2c6a90dd9450e400880b0f51450642e87f8a27f217441d513d8c4e1b1289dc0ff062d44e611685a4a26f1c1c3ce8340a26b14d433687fd108220c23f3c51b0fce1fce42e87f2a26721043c85131862a0c3406c512f85ee0a9a2f1c68f0bc544b635083b3067d44ae34484d709e544a600d802f088d449e74d82b32089449612282c3054d448e1e38394a207109c88151219c3211cc709511f86061d8c4248782a23b0e7c1cc511b87461b7a88cc06f08c5445e3e39115904a1ce2889c5fb0bfe1a0a065c0cb01a200ca888c6d71022443e4208852a21b091c1248682a21701bc26284628d971a3436551098d1a1aa4364407f80d203ec03f510780d201fa882c8490fbd440e04884c5092144062cc86dea1ff162c36f50f78122108487b50fd89821196037841f08c943ee03480fd00fd43e603484c108c943de25f8490a1eb130423150f38dae0fc442788510f6d43c61d386dea1df14cc36b87f921db217442650eb84960a9a874c6850d76174c41e880f90a2203a873c6d70efe20ac42a50e58d761b94871c83b21c3217442d50df8246067a86ec6850d361af286dc4e509ce00ca86cc6d1063e0eb41bc50d784960bd414746b98d0a1ae286ac4570901) (ReplayFast.packedGroup 6 0x4b9e0f9822b258d26960fc810113494b96031851710a6445c0a452e3807e018c06f92e110961ccc38d52e18362025a1ddc2df07de0eea96fc68f04e14b7601e80e708fa01d296dc5b90c5d4b6616f83ef23a61ec41dd52d78ad2076a96ac03d08e24b4e22d92d1a46201d2967d04b259b11c482252cb811a15fc2bd80d90042067a964c1fb02360672963c54521bd4a2604b928904214b1607d92c380a2441a960c3ef03c647ba95fc1ed0676050a95ec11703e606ec0ce52bb80ae0282926c5bf24994ae616586dea56f15ac36f52b58d621baa215c42b08521a0a959d18504f94ac619d91e7231609ea0e6c1cd013d101e20386de8ffb20943fe8532a55f08e4902918504f54ab6257880aa55701ac10080d8a553100c36f52a78e321f9426752a580a60282951c3fd07c14636399918ca54316cc2f1523d80d648f294fc5a90bad4a7617387c4a537005c04f5299840a0f8294bc053013d4a561f4832107314a4e1d382d4878b0f1406c49b785e608144db52918b7218d2947c41508b14a3608a8152a51701742235289a2f61d52943c55b0dad4a16264846aa507132423452818b6618d28e3d1c7042149fe20f927d89924462020c2b1008149ee01b8072a4f30c741bc5277866e0f82903c05b240d49d6197878f0f6e0fc237ec145222a1bf2939c41f223149c619b8372a4df00c4224526d8d1a1b7a935c517029119b63d5866ca4d3069c09e51f7828a47dc0c65267804609aa932c37507c1498e2f5846aa4c3015404f525f8e021e3292ec41508b5496e260846a838f071c04f52598096027a0e5c1cb0139495e88885d6a4ab03cc050471d85b61c72929c5e10895490e3fb882ca44703dc04f521b86ea0fb41f052118e2601ca907c0f70141483620f844a8e4348740394041808208ec04b8721052d482606483e0a3ff1b5c3dd83f2a3f710942118682a3d70aa404e51c980e6461c8cb51c3834e027a8dfc33f23671e643c651a185b60aac11d871da37e0a5a1b3c71d012d0d7e1af867b06cd1c9e0368726a31312f48c4519d83d646728cdc0652411454e03291a08dcf1b34373470389661c0a37ac0670de921760f0919a852b021c14a4859895e133a42bc2df23f52156174922290a712d48d94851810647aa3d0c6cd0f41212e0f09242909301bc907484183c2484241cc1e123fd20de256921a8ecb0b8c3b248318da2470a415c6d1239120a602c826a904f1b348a9407380c201ca03cc06100f101d6030807480f7018403d453b8d9e14ea29bc6cf0a6d14ce36785328bab1a1c2ea45d78d0e175a0c5c085031509ee032827a852f021c14b418d810a06320c7c085031d116e033845a812f020c04b445980ce116222fc06708bd1176033845c84ff019413f428380ca0a0a13ec06504f90a0603282808293018c0a4414580c605120a3c063028d050e031814286671a2c19943318d160cc219ac68b066913de34484f689f71a2427d44f98d1213e227ac68909e90cbe345832e8533021c14c4489811212221bcc6d106f114e636785388a6b1b3c29a437f8da20dfa1bec6d106f90dee368837a8d7f1a1435f44f38d1213ca372c6cd0dc9176634385d88ba31a1c2e845d38d0e174a412c84110611f3e42087ce8f3b21043ce481190822042410c851106d1f6642887d88ef721443bd474990a21d2237cc8390df11cc641c87309017212490646f390921bca3dec84910411eee3de87ba8f571ef43d547978f7a1e5a3c0c7bd0f011d463de87509003202c40047f790161fda3f7c80b0fdd1f7640587dc8fa7202c3e9474f90161d3a20ec82b0839206e415881a8fb720ac3ed47d190561f42409c82b10251c0642e87008f671ecc41448098f6620223f2c7b30fc9201e4038826903f201c40f4761900e1d82402c82510091d6641287588def212c37b475f90961d7a36bc8590dad213e42b86d6906f213c36b483590aa1b5a419c8530dad19b641b866c905b20d433647bf906619b2380c82d0cd910763df841c802b1c0400a46fd8dfa005237cc6f900291bde37b80148de71bcc00a51ef81ca01848f751978222018c8cb524f83be493a916c4c12459476603691d8a39f1a2c8e7512f811e44ba892c08f224943d603790f48923024424840a5811602922f2c68f0bc90a1e0368286851f01b4147428b80da0a2a144c06d05110a36036828c854f023c15350eb811e43aa362c68d0d89142e348850a82a701ac0a9409d81160272051c08b014517a634785e88bcf1a3c2f345118d221442286c6910a19142634885088a1f1a4428746c78d1a1b1a364c68d0d91437e04690de833f02340cf419d811a06720d1c08d0345119e037846688d301bc234513d8d5644f2885c427221501fe027807ea4a303f48d750d780da435a8f7d1ef00e5493e042810b0352062a926c5bd0065492e3c9877f90561dfa8dec0e72379074e1d182ce83a3074c36e81d0a493012c0789106a3cf07a4032833b23cd11ae037846a8eeb46943d647458eea1d12923d1b10f63201c3d852458dba102a3ebc7b30fad1cfe424873e84eb09d414152438212050a920c02f089948fe04681ff136d48f60fa80d8a477090c1385239829a0492394c0c1018a161a05dc7290175483e08184c101b126de08189a58986036239bc9a5076626da393c0610176018439388390e6e483c0a152378552)) (q (ReplayFast.packedGroup 6 0x523e23a847b20c1523603780691c4211d485e548ba40a1c3c13c880aa4eb0c6c93a52d5882a4b52a44d25f065d521ea00832ea1a701bc0348e250bee384a866d2010605431603790bb0bee4332829d0cf0c96414a861c0691c414096141918b029137fe03580691b260cec6ff5023a186408c80d85ed2049430e86990c30bde4312869c5f10bee434aa42c3b3104e520e1f894818f762192a3fc56503320752a3ec457117551ee15e8316a8f3159436f5477a7da4742a3ac06d00d60f5c1908368a8e701bc03686108c1f01bc03685b10c1d51c600b802304e151be06880250a821242a36c7150f8e11d490984588777078c1dd546b85ba466a37ac6f504f951a6190839f0729519e11c946585d609f2a31c603277951862dc8608a8bf1084248545d8d621bb2a2dc2e101c21f122a2c54521c951661268286a8af14c40c743bf83e20bb41df545583ce04440a4545380c607bc8e95451885e1a0aa27c547220551361718282823f047c0a951f783ce04440d491f6a89717dca23c23d04fa511c3b65449852e1de4a23c7b30c894fee9fd8644a88b110c02c85e6a887070c9b15441822e43929b9c39d26e550fe036828900520362a1ec83d101e174289ac5590d9e0c7c0c491348ff31fe40db543b873a1b7aa1cc6af0dd550de34b86b8a85b18e4a16543589ca1122a19d40106614fc632e865f27e150c62b485a0a85f1ac41e686eea85b10ec30e85d0a57b138c2c9859b0a9a4af49a5542b83ee4e42952d2a503a9127e30c85a90c72174424f87dd10294d5e2f285e300ba4d5aa14c5b3053618c2a13c63d012a129e41a87db094d490600d9240a84b0ecc1f954238a464d2aa10c05701494a46048808f252141b68368df308e241da9fcc68b27f1507e6e38ff708e23fe2a0ec83322660cbaa0dc5250d914ace9598074a05740ac74882ad207950661d594178d5e1bb2a0ac5270d91504e1198412905b20b43f784f2a823156c980540f874a503634892b6a81702440479280a80f02440479406a8131e5c42386bca80f18e494088e6a80b022c00c808f005209c416a54038ba650064098792a7ff0c6c19853f5874a022c04693f4a7fb158436f53fb900e474a9add35b0dad4fe688791cea7ef20f43c791cea7eb15a411681d6a7e7136427a53eb812202342b193eaa7e313d49f7c33127db1e5c3f853eb89c615429f3c019005209aa8f6d1ed27cd4fa62b68826a7cf0e8c0458019011e00a488d92df05a94f9641a88130ba14ba625992e8a7c70b5400c802904e147b636e808b011e47b29f0c6d110414f7e048808f0c654f7634d93dca26f44dc43053dba7b60d029e8c79727a14f761a086bd27b71c2c42353d9811602342b4822703ad395e0d881a91cad4f5e4128860a7ab4d3c27953d38dba104a9e8c8470d7139960d78e64a79f0bd41258288a79b11f49e5c5cd14c94f268c38142a78f0bc49de53c594da10ec52f53c3909a47041bc53c184a2094c34153bf810e0b6c8e953bd84860a229ddd20f074e027a3eac4b30836117c3ea8488a773019411c86f2a76f03fc2048316a76b12dc20d85f708bd4ece2fb845ca76304448d153af811212d440553ad85d207c43e253ab81c203ac6a853a981ea0b0405053a783fa0e3c0ce53a58d3a1b929d1c0ff03ee03629d0c0ff03f203629cfc2ef057a4e7612282a6a0733e8c81c905903ee0bcc20083e090b7216c41d539ba72203640468398a7331a6c35c4935887e10e449a5397892a124c71c52d1a5a211628a8d1510a694e562488636868b04040798e3e867b0cf432f83448317079c088818aa7270bcc18b51e9855a46f48f48096a723023c17b80d8a71f0be4143538d8212044471451a380c6468a90ed21d23c54e2e1569389847a478a9c3c05d270b1784138538380ba00ca9c0c23b0562478a9bfc2db04760aac14b537d897617b422d537b803a441a9bcc1fb0236054a9aec4c526b9469e0f091a7028d4dde0fe838f05ee0f829bac38f225d4dce1e0832107254dc61dc90dd21c645329b7c413136e16929b6c5a90ba54dae26b84f4a37716a48dd53698a4e15a42cf53678ace14229b2c6ad0c521b1a9b1c11703394d1e31c9346a6c3138c284535f8a424d2a9aec42708d54d6e3a881b8889f1a348784445888a007c227535980ae4d5e2108446a6ab1b1433b85e4a6a718a4985535186361e5c197534f8fde213a9a6c2090b3d4d2e2b184e30a15199e3f4880f0ba2199c27953498ab64d1e21f84a4a68b15c429d534389c6143a9a0c3af06f94cfe34786dea67b0c6c1d98340a6771e9c89991d0a6730a7c88e5337a65613d299ac3a10dbd4cce2d9862ea66319d436f532f845a1032996c56503321532995c7ef2653211435e53278d2a1af2992c2f707cd4c8e41e86bca64316dc2da8032a4570c2c915531f873e1b7a97cc55525f14c768ed83f2a63708ac10e80d8a63304dc2855317825606e298ac3ab07e54c4e3388630a6230a7c318530f82e20752986c6d70cb21af2985c5b30bc94c26426831d23820dfa983c29f07254c161888650a6070c741bf5301a3ae1af297fc6e907294bf641f86bca5f7130c26980d8a5f3136429c51cd85ee0e3c8e652f780ca1f248db917f25eb1f14005827ca5e7022425b880aa5e3022c07980d8a5df006c13552ed80ae027a975c05904e14ba620d847725a5) (ReplayFast.packedGroup 6 0x141e28390b10b1642aa0e7c60f04c211d413a8df1039e1156861907a839f09d46f8860f04c2434c23880cf019a01b40358fbf039e3ebc8338f4b20264b3407281e110720b749128337211e0fdc1f08383070242d47c0902d097617dc0428339847a466a0e7c2751be2183c13090d31f7e11dc06780cd00de01b403581cf29663ef48108f5d20aa03940f0883905ba489419b90a107ee0f841c090d1206612eca2541cf84ea37c4307826121a63efc036806b004611547928f371e6652dc16e8f2b0672073c72682b3112d0ce6035806d1e6608e407280cd00be0e7ca218f15010a077c902870f232a0ce4405445584ea37c43078fbf00da009400b802308aa3fcc7cf94b701ca07847e4803b0472481438787110e2a1dbc3af87590422085c1f68f7105523dce13185c108913dc60d3806d1fe6073c1d48e8506ea06ac7b9838920520b8c9c0445584ea37c43078fbf00da008c07384551f2652dc0f08fc3007601cc38a87590422085c1f683ef20163fac1cf8383039e3dc40d58e749fd7033c066806d28860f847b8833723913efe2c98169210511566f8860f04c20b7401280170892188c2f088c910ce11542fb8fbf10ba3faa869c4710dbe432677b8d1e84c309d46f8860f04c201bc83890bb08f6434c852426184ea37c430790c900de162c2c98fb71a56039413090bf0dbe193c037802304ca3f8c01d806f00da4064039870f232a43042f794668ec70b8c3b14265858e20a2130c60f1be201bc86485931f6e039413090a5007a01cc035806f1ea6164c7db81e101ca01b480c80d1019e033402f80250e1e1c543ac821707da192c82582dd10720fbc19b909507d215ec86092f3092242e2130c6151be201ac0378f5304ea183c86485931f6e039403690190996008c21894b709023f8c3e6803b04724814407878f0e221d7c325904b107209949ff82b504c1432603790bca0a7414c864460f9be209d403780690c1e384c6dd80691c3211b48698e08a97b216c8ea50d38a0e430e0b485a49b7701a46f7460f9be2430c03580690b26060c13a8df10c1e430a6dac39f0339183e2c9858b00de01b4035806900be384c6248d911ba636d40f094c51ac2020c06f860f1c1211bc711864b1bc6434c71282dd09764fea307c0690b163124a628d6100da374c01280170892183c711862321a62322307c58b298e164c0348db500da374c624806f1c26033430a85f11b76446c1cf83a7288636740d5888f0c1e44f435983729b7701a462480cf017e532c6dd83172979532e30a94c985f6193aa63c06918921b7aa62c0bf002e258a0e7c0bf002e073aa61c76704f952f60348de2a9471aa43624dbb80d243fc2018de29aa7033c034802305520a9c6dd8d5305563552a4bd3d127fd36ee15682b31b753bde01280170d221a3c2254507804a005c28384469da305a42cf4df184ea01a477b8ed10b1e05c46f84ed184ea3bdc768949702e2148c23680691dbe37a2a4bc2751dee01a4a5e4f09833225161908394926b24d421d89449da33bdc76882749def09d477b847108f610c403794970b1e3c22a4bc06f02e252ba77bc27500de3bdc2c781710a463b7ca479064a08f50248e84fa581ca01ac7a48fdb03c23b6a786cfa508ea3e8a785cfab08ea3eb2784c17120e53bde2918ef69dff192c8234ef79dbe05c48344edf804a005c2234edba38e4812768c06f00d205c46f54eb58cbe0cc26bfc83d1af71e3c9ff4d7180de01b480c4d6fa17611fc85f427584ea01bc6b78efb00de3bf44a994909adf01a403782751dfe01ac6b74963a7761b7a13ac27508ea11dc4b18f0b1e0e163c786496384ea11c4a5a8475017e01b40358025002e258c6b88eb51db63bcc78285910b123b2c07281e10a46494c2258ed10dbe170401d8239240a1c4438a875f0eb2098c10882170552069c1f6809d075238fc0d582b11d7e0e2476f4d7180d601a46b7c58f0b2605f24b1cf091dee254e01280170a33148c22345158a8e517a27bc06900da35ac1758d7e84eb01a46b782751ace05dc6bc427580d201b46b58d7b00d6358c6168d6f00de017c0128017041207840be85890b1e149c2918d772922525c256847308da03b422592530bb635a436f82391afe17dc17584f70c261abc35994a31ae20cec434827489ef258c4a489530a2a146427b94c18e121ae2a5fc46f1c0d1f4e3e98844a97b05c46f6433988aa09f2132c23905ba00ec072883900e60ce43878711066246543af826504fa52ee2d485d0a9730ba491250c5a18a09f2a5bc5e125d518463c783348c1b184433b860ca96b009400b86910d1e112c63c54b3a0e211dc84254b1a96211f42389074a963418423b906aa95f41bca56c47120c9494e012801724a5073e0e7809ca5371784a384f67817e4a6a729ce531ece06bc7304e53836206a472954ab8e66050aa54c8671015529e1658316a34f0cec17491a6a8e71abca3954a5875e4582a51c0cf019a528a395c06d00d2374c02f8e2521a60bac39554a387ee0fa2a50c83d293f1e3c1974d999aa2359c6a581ab1ac93546a4f8d51035e3662a4fc1b10352353aa4ec25d0c761762a4dc2eb1be55266a478deaa92f01bc0348d7d08e635d2969c013000a4b4aa3fc3a128fd104e1d18311082552560f0880aa92301bca48949388ea11ec778549180de01a46ba846d1ae5))) (q (q (ReplayFast.packedGroup 6 0x1ac28c8f23021201b47c787d3019a00848de82dd0e1e1dbc39992bf1f5235ac0d38daf1cc2394c9d3819d1f2a0dd49c54daf828e1f4c28c806f1ad6069c0368f8f237a1c5c3c582dd01ce02fc00b9237013935ae037806b1e4604240368f8f237a1c443978039025e13bc76f84391f5514663e9806f00d635ac28c8daf03c23d4423d8f4712a63d4a6d7c7d3028e039401c8ef09b1f13bc09748918ad21b7a3fbc759042114666b587d3028e039406680bf00de01b40358021002e069c0d881a90a32405c7a88e9f1f06078404e819d05520dd43fb91b505823f84817920504720b8c90e47f7804203340ce837500d601bc7a8806d202e41243fb91bd244a1c3c849876f274e4e248174519828e069c3e9847b036214640378f671d2e318c7508dbb0dbd1fde037802105ba0ba41719041274e409a28ccd6b0fa6051c03780bf002e1b742d287f71122069c0d48d8f08f6146404f8e529b1f01bc74f8d8f1f0522466b587d3028e039401c806f00d622447a881e11de122463e981471ad61b742d287f701ca00e4037806b08f6146403987150eb208440f081df1e2514660378025002e363c28c8e968fef35ac36e85a10ada16943e98147024e03340128021002e024c0d887f70742074487285471b5e11ec28c806f092a428a3fbc5230a4e21fc441889109ae1a6428d87f7265136d606780cd07060f826d9c147024e01ac034817a9b5f01b40379017019e02fc01183a1074e0e94153902f1b5e0c5c8244daf8362039401c91e89b1f033405f8021002e07146da809c9ad735ac0f0806b00de07947aa814700d2049c2c7817c9b1349c49714d79819e02fca534d6b9af235aa6bec595298935e63e9814701ca00e46bad2110ead35ce00b92669adb033c05f92a9062d35ae3e9814701ca033c06680bf00de00841088217034e06c41f68d6b1ca606746b6839f07063a541f783171d0135b606681a7004201bc0a38d6b1ca6067c2b081b100de318c36f4d6b834e3d9a6b4c087047a1bda6b3c6e107d11f4e034806f0fa6384a6b1d34b088d1cc63988742837b033401081bd070606726afc025002e159c22347d38a4601a40378025002e111c70184391169120e35c87d3090531ee0378069107336b46d9846d1b5d0b360378069059a380c70884791c290b361668e0d08da387227bc46d1ba1073e6af846d1ab5051e41c8f711af201bc0348147039e13dc6d781691ae913de03484f71ae605a46d644f780d213dc2cd81711acd13de236806909ee05a46d941cf828e20e47b88d7900de01a46f58de91b5211b42cd8dec828f31ec41c8f711af2073c037806903ca051c61e8deb1bd212e423684151bda16546b18d69298a35626b4c06900be020c06f949b0e59358e034806f1bd601ac6c4851709721f2c22f85f71be5051e41c8d7900de01a40a381711ae9051e6bc8f711072051c2ca817109ed354e03580691b16237e2368d8e859b11cca5f41479ee220e46bc82cd039e31ec0a386de89ef01a4a488d76859b01a40b88c2c828f01ac03482cd028e05c46b142cd80d211bc6b441478a2e12e40f2806911be0b346a986dd0db601a402f801700461b0c0b88d4b09ee09ac04180df223602ec1b99115066e051a166c01700460b3413548df8a2e15b410486dd0b4212e40f280bf002e35ac9dd88de9ad701a46a9c1711af9237e10486dd0b42237c325806902e235b246fc0eb05ba354c46f4d6982e235ca46fc0cd00d2008446f83a7073e3acc0ce8d4b1aca020c9d84d5380d2354c1d08eb31ad20acc6a54c7b907235e403680691b8e05c46b548399af201bc0368eb110723fe40b88ed890733b8401e847d1d6235e40e7806f1f7e166c7e181e510723ba463d8eb38042005c291813c98f703940d38ef0907301bc41c81711e0120e6072859500de01ac0b88c7b1d661b7c41c8ee31de2069c7814ee398f64aa41fb8ee31e723bba781c06f017e005c04e8e3b00d63acc78180e507523bc491281ab1dde0e0c75e483980de01ac7598f0318f6039406780cd22360e7c3258ee31072489419b83e11ddd3f0e0378ec902e23e8a7dfcee108f63ac46bc806f20de05c477d4f39867620e2778d1c700e53b867588f711af201bc83081711de13b5e2bb88090e793ac60e78d791ee211c423a8fbf1d6205c47704eb180d63ac428b8ed69dc311c47b881cf00d6225c79c4ed7897201b4035805f296a3bcc7588ed703de165432594c51dc238e40418df09f7f11dc2388f711af201bca5881711df13ef6035806903ca07bc6c04f81819e02fc95492b9062d3c0e036806f1db20bac7814f7192a635e279fc0cd004243941d0819e9da31e5c19a4dbb804a005c28184469af336ec0128021002e15a42b38447027a35e2711c6990d7935e603780691af23bf42388ef49b77073c2b6806b1b76388c7688eb69c47073c44b81cf1b7615b47114f158d72457c1984e2380de3b4477e4df181ce0b7440591a30e1e000c0394dbb80de073c0359071112e3cfa202c6df080a167a44bc5171175183e0378dbb20e2099623a907a84c309841324507a14a11f485f44559a5209d623d8d1684cb01bc03491211c45098623a84772195073e13a8df10c1e098423a84710a0e073c22a847508e2141c86484770dbe3efc036802304ca192c7f48fbd204200ec07280730e1e465486885f728cd) (ReplayFast.packedGroup 6 0x78407280bf002e073443488838a323bfc85b41cd9dee0732433c1e101ca15bc0de8471028e0984084806d0b1e148c43388830a3233c40e690149107039405f801710d346943ab91c30421219e130858f03c2051c08481bd00da3b7c73890150362463428c456f837a051c130856f03951f4e0f080e5021246f416e870f0e261ccc8ca884108ae114c97a472f85523622307c7e909e515be23a847102ee03440668025004215bc2b08d5f0ad216240cf84911f5a42b47bf90a90a2e14c48fb456f8a4611c423a872f08ee05dc2b7860f0fa63b7c7d690af0dbe219c6bc94711d3206c47d24867819e02fc36f8623062e0e9c43388690256220c22b888e90d324ec22b894890cf23e422b89028fa700e405f806d004a005c7ce905120863fc407281e10896494c2e08fc7240a08e47788711034e06c43af8e8323d6098a307c36b0c1d1cbe77b8d1c8c1f0fb401c88a3116a22ec44e8141025621b48f783a5197a1b7a2b7c52308ee11d4238856f1dbe42ba2b7c0e7007201cc387852308ea11c40bb806d00be15bc94d8867117640447d6845305ba52522b7c0e7007201cc38791950e6604240368edf08ea11c48088fad1fb60b74420823908ae09f2130c147039606f4093806d00d601a42b7847108ea43243078261203a42ac6af817d044e1cbc82791bd05ba1c3c8ca929b1fca08e4862472f819e03340108f810dbe4edc754839f033a3e1c0d7886c8c1f051c093806b00d2183c0be472b836206a472c460f8c1e164c2b781bd08e2225c858460f828e049c2c981bd0ade11c486481091ac6073444b81bd08ee11d40a3803900da433c80f8eab218e414c041841b237a1c3c9dc929b1fcd15be0a3812700d601a40be81cb037a051c034856f1c3211b42568e090fa6357c65c872b0e5e07b43078dfc8e5f0424034805f02861bfc39a808300021cbc6c78d608e5701a462480e301de35847c08de28c1f072c307834f00d215bc70c80cd004207bc0f3872b291a3674a3a857b21c91cae03481bd0ade38642368e09028e049c06880cd03de523476f934b0b0d183e65c8069037a15bc70c846d1c12357c0e58147021212b430780cf019a02fc43483e107d2089c4b186e10b3a4b2c6f18d9d03ce1caa65cc069037a15bc70c846d1c12357c0e58147021212b4307806d1ba6033c06680bf066e0cec6fe83e107d21b842ce822725963674042896303ce1cac6f1496380d206f42b78e1908da38246af81cb028e0424256860f019e02fc18b839f298d1cae077872a8fa701b40348dd305d63892307c06d00d2374c02f840907fe378c6fe82dd01de0cec0f686ff06d621a22b7c1bd028e042406680bf00d2008400b85931c4207bc25c85170a321cf41138809110615dc294819f1b3a06bc04f8d60839701a40e5856f0c1e37b40de846d12a637a20e6c0bf002e4eec6af86de839706f4037847508ee1f4c07281cb296641fc2cd8fa683971f4c07280e701ba06f423a8471039640ec81b8e7d039a3e5a0e5c64b0fa6039406e81bd08ea02fc03780170c1e52bc6818e8d1e1a36ec36f82cb03951d863b082628fa7051c01c80730e1e1ccc0de8475028e01ac6d9856f0c1e3cf408485910a3241f22b7cdb30b3601a40a3812700d6060228cc1ef0a0f145c0a241bd80de1f4c28c85070ade06f4a478962837b15bc3e9806f0a0e14640de907508fe258e2cd906e837b15bc03785070fa6146400b80230b3641bc07481bd0e1e48149c28fce837b141c3e9814700d601bc79d81090a3215bc2cd906f01d2164483981ef095e258c1d585971a02082405f80170e661cfc0a18337197240e41ba86df037a0e841cf8f79013a062c0d78e8a997301bc0368ff900be0b74a54496380d601bc79d806d1ff2017c1af905905d20cec43486fe8adf051c035850700d2049c0c045078a321f4c0a3806f0a0e32e48258cb90ade14640a387d30072258c0848d6f1ae246f4388872f1b1f02fc0128017013e111c0d38d8e9adf258c093806f1c2235bc6b180e700de01b402f901921720b748de870f0b2637cc85e4d63804a005c6b190f69c2300e40378d71237a1c443af929b1fc63a8411c8025002e0acc7b94df383de4eba4b1c06f00d63d4a0e6cef7017e005c0e689629b5f0acc04b4cb982ee14622b7c5190fa6051c037856f02ee36ba2edc43d214915be2c9859900de176c2cd84050add176e0bb8d2a8adf141c03780cf019a01b4035805f02ee4b3c0738d2b1ea6406408491bd05ba1c3c399873f257e42548808593037a42f47c281eb010a465c4058145066e15bc1f08375031d141e03785071dee32e432584548a0f01bc0938025002e176c0bb8d6f0a0e440422384490b32142c33e85e5058e35ca2edc64b02ee03440378025002e36bc22384492696176c248862e9b5f429423d90ba9ad719f43184cb980de3bdc697872188fa345a28cc7d3028e01bc28c8fa31ad63e6c39080bf002e027c0378cb90ad23e02390c06f00d63c8c084806d1f1e00e402f8025002e398404180dd0e4236bc38f8097055235cc7c4920504721c4437b872f086604bc7d584ef088d36be0378e6101ba00e4908472180de398406e806b1e4601b47c78039034e394c3908fa903da52e2390c021019a06741ba80cf017e01bc1fe93a71f2a47e4036806f1f1e08f417180dd0e42478a6b5c14700de)) (q (ReplayFast.packedGroup 6 0x19c4294851806e21423d0c6850f41220e02e88829adf07fc0684d6d8766209a6b4c0f72775212e031884a9acf0e74891454583fe15120e6c5fd0399225e17b88969ac718f4a034d5f83fe4b1a6aec2f521d5356e2fb86f49aaf021404393029aab04dc2874d538d9a1b3c4af4d5184ba0aea6a7c22d28613536121828699e319e436243cd879a517265cc2f1051931ee016801b04e1309e121828a92c74a340c2495381ee028a37ad2d30de9252611e944c9277016409e472b8e5639947b549358ace142a481c6a30d321a7c61348f9820603fc2d148cf8d6616c430448bb963e2f7409589dc8a8b048c2a248b581e24962441c2bd0bc20914137486b8ac2138c2a648698246152487243e787ce4ad41f0486792ce25e412e89688fa715a487843f7853e0b3a1c1c225074a10320e6c6770ce219f412681cb85e20a2204ec057013906f631c85d0828f1a5c2d4943d0d7101ae18d870c80bf17dca32402580be00940de814700d601b40e58f3308ee3d742388f4b25363cac11c84751eb6192c79b82dd237a21ac38741cb80d601a46c840cf836236ba02fc025039606f40a387d310ce11c402f84f700d63bdc64a405f88ee11c42c7859b019e0334036806b00be02d4054886903be078c0f28f5f1e9a3c5c7a28f3525360e0c1fb83e1039a3cb2434c0a9016a01ac06780cd00da3c8478d8f291e4e4a6c0f581f11e323c3c78f838307ee0f840e6c337255d017e23b84710072163c2cd806b00da017c4348f211e363ca479381cd0c9612e47248f1d0106037416e917890ff1c3c039486988e221a405f806b002e4eec4a98e4a90d3039401c81b11de1219e3e9806b00d2009461784f710ce21a46a6806b00d200943e981bd0b36163c6c98fbd097236040a3803f01be06c443f8d9511060aa4944488380d20094035806d1b0a06f42f884b91ae6360c11c919b05d6365a43fc06900d601b46c2805f0c96361c16e872522f636bc04b8d83055235ca435d19528fa09f23e9c1bd004a254c0358d5308e211d47a4460f8aaa1364279456f907a155426c860e859b08e4a354261876652f2012c26112a60092162d17f04f9073e15f831681a3151c0cf40258ade09840e58147037a073c3e982c502ee21ac44182cd0212163c29180d1126a009434784f6804b02fc00b93bb004903460f0806d00d2372c6ef8e0b05ba03ac28b84b923450096068802509220fdc36d893510fe16cc6da8549069e0d1c3414883821202fc0368069002e30cc6d18da705ba13dc2c78db703de12e428b91a327764eaa27bc5950dbd0b36084806900be0b3420a8883017202dc05684bb09ee22d445d88a31b7122ee0348de4916b01a470048a387de085a166c10900da01a402f8dcb1b5a377c6fa82dd03c203ac1f788a2858b06f4130856f0fa621ac0e781cb02ee051c084806d00d2017c16282cd0966106c4418dcb1b5a377c6fa82dd03c203ac9194883821201b4034805f008e220c6d18da71b560b740f692bf06761bfc39a93ab0dee35a411c8da523ea3682441c047021201b4034805f03c2220c6ee8dc5257e0cec17487350dfe1bdc6b480df047237546ab91f51b79220e0f0810900da01a402f80eb110637241f782df114713dc10b488381d60784084805f05ba1bfc44e85170b1e37fa166c06d00d2017c6d88dcf1bc237e40f080eb05ba0cec37f84bb1c2d0b160de82610ade1f4c43581cf039605dc0a38109019e01b4034805f0046220c6d88dcf1c0a37840f08415008e03ac16e82cd0e8245ec37b8d69047237646e082c526ea0a9c6cd83750352062a162c2a9058a4b846ae489787024492441c1cb037a09842b787d3039e051c05f80170966220c9dd886b02ee042403680690b1e148c44b8dcb1bbe382c16e85171b5a22760f080eb2345225e36e80cd0042005c011893510fe3cfc1c1854b033a19f41d3888f84d6179a43fc12700d235440e8843910fd220e130856f0fa6165429186df00d21a3c49a8c4090d7220c03485231afa21ac21c8c40910721a40428089010601a46158d4f1aba51bc36f4869810a020c04380cf019a01a4010802310ce353c6aa8389054e0e9c0ce4867817e005c9dd47d3839e1942166c735059a1c92397c33726ed13de3ab8753234a202c166c4530289073e2b78261039605dc0de81470fa631ec16686c309ee01a436d86dd080635e46b6872f039d13de0de80690ade051c0e582610fa6219c25d84f70bee05dc63d81e10212005c4348e0701da220c04380831bae4ea46ad488385d6033c066806900be1bfc396833706761ecc6fa886d8c920ff46b34869837a01a42b78147039609843e98867097613dc2fb810908da105462386df10d2145c28c911708bd21a60de846d0ade098403485891c35219e70f846d1c1d13de036806909ee372a3e9c59500d2192c3e981770dbe01a43e98d6d019a01a401083a705960e7c0ce8d5110d91f4e626846f188115be3e981bd08e209840e5817700da15bc4a98f8c8adf1f4c2b781bd08ee11c413081cb02ee219c4a9864b1f61219e13089530fa606f423b8471028e09840e5817702123ec47cc86c3237a0b7438787330f7a233c28c92bf297a3ecc25d92208fa715bc0de847708e2051c130805f10ce1f4c0728109004a005c2c7852310d2111c0f08109110646943ab821103623a743258e7e90d3) (q (ReplayFast.packedGroup 6 0x15bc8b1534f875e0de25bec32b23f52d365be83b916992d261d983af16914d165ca8571172d2e8626b8ba0a66f1e74430532b8ad249b2994d0791d22125483f4e61a39e0ebc7305323a7ee47528a5d14b1ce14c7635a8682a62b1a6453e530f89d6153260dc69718354c3634294109e9316cc98843c59c1e2cb21e1c3c307893d1e2b4911a865b0cb427c4d8b9e92362c23a8f46a0c3097483053098d6a4f02980c0c301820fa297ec2270b494bd626884d327354b9617983e8a5c30ecc1f852d389b2135c5e552cd8a4e1b12965c52722794b1e12e8a06a57b21847385127a24e3f7295cc1710b494ad626885a4a307460c42652b1a9021b92603c5570ab6301a0c8c3a107b606441ca529b87b21bb294ac57f0de14a262b686ea9aab10c46aa5053a0a6174a2ebc63b0bad1d763f2875ca4bf1a1c92f485b8d2a216a2ebc68704ba20cc4089133066a0cbc09386690bae143a93ac4870a6549c618d86a11049499e30b918126d9497e12e90aca4b350e432789b70c99495617090ec9f3b1a6c7ce46c78d56189c3635253a7da13e291cc0bb100a15da919c31b2911454634f84db0ae245448a6522184ba284a90ec56d0dcd48460c381d4a2bb1aac313915c8baf10c42eb51f79ada452e8a58f4aa3d704dc8f4c5250a151e0612e949d05761e0440b51cb8a4a528a8e1c12709f546f635e90e30dc946d63428da6a307450429a41d9a196015c0ec516f80ba457e8b78446a2bb0dbc3635159805a00c4276514982ee4c3a8a3c2ff05fa02ea891c439225542be18d90aea24315b429951178fb61fb2875c56d2871439e0c381d0a1a710e4995860ea19f10e430750cb83aa49540ec50c9803a00c422350c78cba3daa856d0ad0f2e0cbc332865f26013776335865f1bb9431618d869b067d430e1948392a17b1a5434d869716ed42e63428da4872f0e541cb808f065142de046808f072d0ca61938329006542c617492aea15f1a2c8a350ad908e4c32854c12f2306084273ec4d50cd639f2851c6991ded420e73883b3290539f673e850ea0fb095c8d64eb189b63ac27d2c6cf1f4941868ea9055a1d220f4334949ea0a7197ca43505181ea1942825c25d142141263429300a083097450546bb8d0a1aea81dc0d5033d40e633f8392a06f049c0dc50338ac6138c284934b205f1084813c05b089140862d886230bc5407e885860c87a70c841e98392a03b158c271805d00b2143a1fac64d07ea194280ac3b321e5402e34588208e0f1c1c35c4ff185f619427f5c2fb1e193f9e190839a9fc30ecc93a4fdb8c7620827e3c6dd0ad2067c1cc4fc389b2135c6094fbf84ba280a7dec8070f911c3614386128b8b17143864fad8f2e3e627d5c639087e3daa7d4c22728613e9626c8f6a9f3b0c6c41793228ccf10fc3334f998cbe0cba7cbc66f0ce21822778c19f1de20e5a7cac68b28393e369f784fa9e2f3c5c40a4f89803a47627c3c6890ab620d2708c4d71c213e0e10493149f0316a434b91ca9eff0c6c35287009ef30eac8ae4f73a8020cd27b8c36f26c93dae34493d49ecf0974771cee321b93d7e19a83310cd6197c27c85cd0d713d7602a80a49eab0bec3294f4d84ba3d2e18d832e9e8b10b4a284ed19da21b5a447c031003e223a79fc09509493cf608183169e770bec8ac4f39874206642a686730dbd3cd69a886d69e670e7419083c107293cb6119859e9e570c5c7864f27a1ce0aea447c42f0842223a791c4470bcd3c862af89e89397157c4e54f1d8c2e50da78dc4bf0b3938569f88e149e33007c04f4e0b8766382a78bc7ef09f536ee3338dba9d9f1e6419f4ec39d863b3c0d58e469e2716c431185e49e1b12fc3284f038f2a1e5c3f786d70cc613e2780c639028d3bfe1eb86b10ddd3bde34593009de3067c94a4eef9dc64752774d1110ba53b8e18d94a09dc305dc1b24edfa3a20cc418d8b449db3186c5434eb583122772759c2bf0ca13ac62b885329d571a7c2b886e69d3f04cc91c4e9981aa0fa274bc69525f93a361d98dd49d0706249814e818d324c0273fc02d21c939f6093833087eb185417d83f50d7139c635083b30dc9399691586509cc3452493c4e59875e475489f92789c971fbc40a4e49a3a2457c8ea4e218d5e184a70fc31b24be4ffa70ed14b0dc9386e1b18e1783f6046c0cf4e158d7a36be41e878f0fd236ba708d3ed09e9383ea5086be9c171e449ff4e07904220cc41e91331d6a1ae2702d34f09f1380635486ea9bff1874a5e4ddf89ae377a6fcc01f04e137ce33786de9bb3135c6ec496392c6060a6f2d3032292473a42dc85b0d79378621e912a9bbf04ac6ec4ddda98213ca6ecc699266d35fe6bf90dc9bab4c7486e4dcf84d2179a6e4cc8518ee1b8c6444dc58d0a1a245954dc183e603626dec6cd104236ee41e91d49b6f20f435c4db5825613ec9f683349b671aa43774db1822e04f26d7c4f50cd60cc26d6c6d1261136ae344812b26b5369e3668695260136968eb86be9b470dcc6824da18abe509a6cec6a126e1366e06f92889b2b080c0a941478c2e051a067c0eb019d364e074946c9b23020ca2d449f8876127a6c7c065275936260f792e49b0f0ba4958470381d21c0a6c2c1eb28ad360e2b392bc9b03089c9b44d7d89764eca6bcc2f3274535ce01f92e09ae3136c9a2429585ca0a5242cc0ed10b1215e075885690a7) (ReplayFast.packedGroup 6 0x39262b08e48a38716ec88c516f831214d28b1c4d31cd5448e92c9416a21f04ac8e850e78ab6448a86ad1310ca140a602d84469f8b148c49a4fa585e61942796c57f0dd539ae1e883cf01b139862918f2c9c9315ec2d04e1da6e60f0415e840e9abb18c46ae86129bbb19e433d81249b5b03c405045b58b6a11042f14da78bd217942da84469b4b15547d24d558e821c4262ec3a5045a4b5a60dc4d909f1303e2b6859e97b3138c27390e48b6f16dc13385e496f30e9c99f4b2b857a4eb258bcb7917b1010602083a715ef15a499f4af58b6e4fb20cac033032a0e5a481c90318352ba62109332958704dc11385230b3e07442a2850a95730ebc70e91ce954b51d43284aa18ada4d341f94a978ab6155c593404180821a3c24d93ee952b1a2c8e78557221d29262b687b58a46167a32bc31d2911126e1d0889080830104a288657078b04dca11404180821a3c44883a10b66126c2188c0f0bc6179c30a82570f6a0f14552831d1581126e2d98a4922de126c2f14a498bca126e30a8a9109361ed66e28a4d0da218f46d2855b14e5126e5718af70ab650dc41e87e922562ba2020c04128da514432b84e31aaa01049ad94510cae1a3c44883a109361ed451382570b66296c7308a4a8f6b16cc2f384411422289c2338a5b14960c7473083af14d22a3434e8a9507e21edc3da87a521c22924a444a9585662b0c22b8a7a949345340c38a438ada21aa24dc04128a2195c2d9849b0bce4074a3e449b808216cc221947d00821104a28868f11220e849ad946d0cae16cc2f28615152a2a5c24d8a17075e2a8224dc8910c2a0e8434a86bd108e1eec54b883d0f1e439c23388430fa21a145248a3f0c7a369c24d8a42952f119c34a86bd10861f443428a97162e2c4431e8da71626126e86a845709362b0a550c6950d7a20ec870883d0f4a45842b6863110d60a440c3837c952f2ae451e4a958d2a1af442387bb1076438442187d1152e2bd45508a99152a0ebc9c49161041215b454e85a10996435257aca9720522802561c5231d412a5e5598a97157339243e7c1272845195e347889107423172020c5b30082178c2f386150d1e22441d082571b8a1b342d9945126b6195c3e79163157237145618fc516552b0e31e91cf0f2e4a1c5384ab995c210e456b47cf95721f3c50e843914351f3e3e78ac2958b10e45884ab9a3aa20f43c78ac508722a648e78ab48caf37141d08657144e292c8e7879514e21fbc53d855b2255195e1d086571586527c3e7d1d5107a1e3c8e794868caf475441e87e907422b146d691c315710106218868f112216cca36945126b6512c8b793d50bca39ac9998615090e37141d081a71bba1f3c52d8a27149601042ad8a7080830ebc366863d10661b5c427865722661eac3ee82fd05fe473c93c804109491f3e5518abf15922b5c18e8af5044e07440c38547291216843d384cb15ce1f3c86a4ddd87424c9c41e88470f1e1eec55c8ddd1586526ca4fc55b1439526ea4390e7875e473c72c82ab07e13776561855b14a12b0e31e8dbc95734c9c42387bb107a1fa43d283a11586526c2ad8ddd09e6135c55c938929120824873549b95362adc814d0291cb136b62ad8ac5953636b455b4ac39586156c8958ac497571b3c3688baaa92b408478985b1088651f2a48c2ab24f139868148e60a91b18f4419541d852249e29f7c5b30c464ccc3188d5d203d40a614886309f93023404783989f8b10e45914e7f9cfe0a9a735c5b32666179c02d8e6a9d0b0244a0e4e7b840a0e52735d3ef1e450ac673590291d0a0ac47e44e6b9cd60aac1598e7a9cd739ac1568fc4954f0ecc1d78aa6a9130ebc1bd54878ab62902a41c61b151d4c3e0cb930ea8af035ca2b547da3e618c2a3ac2ef0c61516e2d98f13273e18c2a25c68f0dbe16cc1d0944b2666223c7918631003a332617782a698bb516c9ea465787e243cc3db86890cae332462e87a5173a0ac41bc546da8da15949ea53698b6617949b4947180ba178aa37c6230c9d516ea25945aa8db51442b2945b275a0bbc18b80c523e6007ca32c4912665516e2d985e7266618c421082ef0922515e0628316a8a31a3ca26c3a511214f5699993d51e1a4ccaa25d39f2759509e0fe90e4a5df00b4977541d884200caa08c4211e1a1242a03c6851b794fbe21085e6a7db00740188f22a7b704240a253d5911e12429ddc31105ad4ee61c5931ca7670e9499f53b1885a12429d6c5b30c614eae2b5933e8f231e4419753a380aa4e6e2d985e68a5f1e94417852f06f537163458dc4a7170be4144535ba6b616cc2f391f50c614cf6350933c96f32ecc1d68b78a7130ebc1f94e0f891e4cca2b7ce0f0add46ce7a591b326794e162fb8a8ca7031a549ed9326a6e3053c1034b558d660c943414b4996922d5252ec3af167d28b601c8074945728ec52683ad14b922be4578a2b14594da62d9863523e617929add35b26664d6495d80f30ad6483c9b2c5230b490c961918324a41f015c90751bd8406060a192c325006522be1d983b91479009601288ae9be31a548de4b8580ca37c25aacb8507722d528efc3af229a477c1be535b874e1a3c99992b726b14d462b8915aa2c72e7421c8b90981f2ffc21c8c0e9c1f2efc21c8bc8878b383c1e28439164936b618e8e0e97a71a2c6d64b43875e0ecc5a1456f97b22f5c5df8bc917a6))))) (q (q (q (ReplayFast.packedGroup 6 0x560e34683731a15560606a9272aaff1a3c3488445192949ee88a871524f655fc164957719a600ec03980e5044232da93dd1150e2a037493d557f8d1e1a44abec44518c1327e617847d193d55ee23c83132a1a34e40bc8d02aaeb007c87a4479aaea11e423d95799a8631340bc8d0aaaef015c90655758d1e1a442228d2508fe310468f817919fd55ce34786910889191e17386468023004422c511da23a07f41c955718442167a0e7c68d0c9a073c87f4bcf9516186453541cf8c9a073c2c786c4880704840ce41cf8cee18c4326858f0d9619dcab584d30c9e100c0e74a5d876629725e4cb6b173e0eb45e44ba7974e2dbc1d68bce9f7f28647df8a56aadf18f415d556d8d163682ab5d4750c9d4d5e9ab84448a7b14f4a7e530da94638042c7864ca4671a6c9194f5f82563d7a89fc69926193b0686e913f21b11cae3958ec092371b3c368891aa527022c04792929283156c2ab8940aa2354446b6556985ca1bfa7e4c39d1f91450e8a18538a5230a1c3054ebd8cf619fc30448b3a81622ca72ec1af1cb9394e7298ebc9fcf023c04683d71fcd48be0d582109b0b00ac00c8448918b214c9178d8491674a4446688c50c3222ca759ceb30c61559e018802f065555961cf82c105e60e640fe80d8aac7558c2ac85551375558e4df855d172d373e2218dceaac30a7c1cf83f705aa03d404f52b1875e4ac49c4555fa79e07343184d759aea086264bcc4d1a7a11d46974c8f991e325c64a80e925a95576138955b853a0b4aaacd201060d323e64c864b191d08fe11c823f065d332e66b864b199509fe11c827eaaaf1a6c9e88f4a903b17e440e833caaab18e482955538cd20cba40ec70b103955460d88866aa9f1a3c0278271048a09b436d924900fe0b4a918d231295d475e8eb8f1caa6718eca99554d845a167a8c0d1810ba1552e11c954985ba09f2aa3c1ed27b555162d493e4aa8703a46c9554182562782a9fc6d9044208142cf553989a654e2906c68f0d224832727d31b01b207fc727553d943604ac4b8553b888a3102a9cc2310b4954de65c864eaa6b026416b52b78d220e9c95b553384ba414aa98c6830c260934a98526f803a49baa98c2f906aa0a1aa2cc2f9069651626ddc4390ab618e430e8dbaaa5f131c96d4e7b83fe39eaa96c6af0c1554ae030806300ce363274fc06101ce0b6c05d4301860248120cdc4e30642066c74f50618d2a18ec83055298d22158c36f55278a461442854c10903c242a2a92c5610ad2067aa91c6dd05a536b60258dacaa43016c28447e7a256135c3f3551f87720c7c1bc551d8b7218c288fc2b301c2447aa8dc78706053df60ef81e503c63df2727c6db0db207525ebc1b10352393a5c1c2e905012d4e5eb8b8307722d4a6adc4bb1ab5546606e8074aa2f078c076872caa2b13042345155a1b20eb48aa5513887606f2a88d4812849543e2ce81010b3d3d96344855d1041397e29086c49947397c65181b118a9397e0d781a918ad394672881af0352397a728ce5103623d9275ecebd1c753ae675c8e2eaa1b43d4a85c01f220d3b067208ec103563b32762cebb03563b1a75ecec903563af275cceb903563b12a84ca892096289aa83c03b00e91e263ac8788aa0b0a3414483530499540e01b8096aa0304440c654ff874a075a9e0d3c1054d14562638514a9fb131ca2f54fb8a52067aa7cc425089153de9e0912e8603480418051658ace4592a7ac3f90dbd3c460f18f10a9e700dc03a54f18d361a645ad54ef8ace148c0c2859f02fa142c1b594ed8406047a9b2c56726c953ae0ce94e78036539aa74c31f06f509ce2ef8272a9cf00bc2244b7d806200bc5be54e5a2da1692a71c2db060d53861d3932aa9bf092c17a8286a9bb040c88354dba5ee116c009c00d0026466aa6cc1cd278e179a7decfbd0c890d0e03180650685535e8d286f909ba4f6aa6ac5610af6153282ac52318193c6e2bc8f1b0a95414e82a865b20a5415682a86b8a9a704ac2ae8e14a9a3039c86680748e131c247114f9d8d163e72139c05d04e5533e02e860b050a09aa9ebd3d7229953362638490a9973c3431754c787961042a62c48f0a95530628983409b7b1a142af8dbca4070e8c90154bf80ba3a128d9c6a1236552de2988f6ca96b17dc2f79074a26f1a8489b8826a35307cc0468101235146460fb9190a42b018490a489b811e022c168889aa96700e408581a901ca06346aa8074a963023c17a80d8a95f12cc20d8458a953042c0ef818c84a70a9c129862ea94f046c6b743fb87f61b7a935c1ef24d5528607b84bf013e007c24847cd8fd21f32823c699208d527e2dc9310a65b18e48244d7b9af6217a97fc67b0cf2066499683a125fd526e33d86790a9a1b741ca451d8212137c28e548b83320e841ca53198ad64c62a43c12b27fd51f618e837aa8db0e94a3c54518aba13eaa25ce71266e44b2a1bc5172001505618f83ad067d4fbe188864ea60f0e7c9835039a6220a7c81c40cf807e033a8f5c56b23d50fde1cf83f69ae7037c6b9530f8aca4c3a5d5c6cd17554d862b19360a7db1ab41b7941480d71a2c03553d580ca522a8c4c2ed2311469e03291a68dff018c37f52d983c64b628cec08523393b6e0728edaa5a307849ed4d9388f600f403a48419b2611d488a88410022000c9684fdb8d0e3f6a184c30f061203629adc5571065) (ReplayFast.packedGroup 6 0x328403a870f0fee335cab9859319be334c66d8497097a335425f923d191607bc40582ed05d6334466381f700da4e423fbd58718b212643fb4ca18d1e1a4417d8bcf199611ec6504ca580a604f2643c691190d31c602b868f0d2231c20a5c14b0d1e1a446498ca1888a334a64cc05b027931c6210844c8fef55cc669414bab0e0c44185814b0fee31c462c8c93857a4c4a638c0b50d1e1a341548c71179e11ec3158cd7057a5472647c4971a6531c6638849919ad31c63488851034e06c449d849918fd1fde6588cbd23ba126462b414baae6192c338866f02961824260868f2232442c018801f04e2334c66a93130582125c62c414b8ce2052c23cd3cf0c61071e6748a66829719c4325957302960af4318414b8d1e1a4466e8cdf198e334c2f78a87087e29ba08ac68f0db60c4c915872301164f8a05ac68f18f602d40a5817119b211e40a580b5026205a400d8313022a039406e809f18ad0456188868d02960dcc19b80b502e2045c08a8479007632b48e48c9a829702d423c801b0626052c07280dd1966071c62f414b88f21a3c63d8ccd02960084013922b095200bc00d869109a2340c2258cff18e211ec953414b81aa02d408a8117194a1a3c63d8ccd005a0c2c0a582051a12323c3fb8cfe991f1a3c34892408fef11e40108027061600b405a81150d1e31ec6668117194a052c6bc8cb301ca3244083802f18e21c3c38a87330fee14640d58d0118be11ac160951c98e3541c6c98bcf0c96340a3fbc1e70fed052e648866f0cea0d8c67e828719c608e46c340b588f201c43478c7b020e19d43468673062202d40ee814b024a07cc0bd8373066e324c6388c8b196200e40a180e5191e44543258715179e01d2649c30b005a02d433a8673029604940fe866f06221a3423c807103e605ec1b98369051217ac19b81ff020e00ec647864b179e324c38780789927077439987bd0286328464991891939323e05a86750ce6052c09281f303fe323636c85a084ff180c32640b599de11e43478c7b016a057c0b2811b196632946668c750352077c76d40b58d1e31ec23c8cef0042009c91584d11a7200bc00d80b519ae12a434786910896334c23d92a71b2502d633a8673024a0c44083868f08f233bc1858021004e48ac2688d39095200bc00d802d0d2200ec64c844b016a2f3c9538074816b12a4347868d05f618ac64680b504eb1c3c90240b58d1a1a3c31585eb0c2a12a439987bd04fe323c05a84c50c0633ac2498ce6816b17ac338866f0e1a0cdc0a180b503de07b432494bd19e611d413a4cf38d1a29a2647c5eb1a4e33cc96a86031a6109fe8ca8733257e09fca338763066e34549bb8cf6991b17ac6508c95191e364c301870f191a4654a334c9988f233bc01080272456134469c802f00363264770870f09520184347868d0d22112c68e93cd1a7a18ac69f85eb25aa34a426284c90c0634cc69d8ced03de0bac9d74ee1a40a11e269cc0e901ca32f40bb8d0299df11e4038868f18f6041c1888cd90076368c19b814d0302326c6778143222a1c5403c8479005e006c3478691179e112c3258d1f08f634e2677c337016a02a40f692af1a220d2c6774da38d1a368a23cc01b0626441c23c4ce999d217bc2f88d3099d333cc2f68ce888f3006c23c8c470c962f3c626868f18f630d4017869108964f2c62044798d221a3c920847924f6132c188864d1882313c258954f029a30bc083868f0d1a18ac2f58ee11886105422d87c7222a1464625859118913b860a6866f0cea3b82a9ec177189111e693d83110036553c0a6802f0d1e19bc33a868d0d2211e4225862b188211b46218ee19892180c770527b8622006caa7814d185e0cdc3478c7b186a041c017868d0d2230cc93d8479089618ac0f08143188217ac627873b08da45fc6218603186e0bac11c8282a4f70c4ca9e927aaa9f1a341b98c3caa7b04c4017801b0d1e1a44226809f18821264615527b8d1e0c44189801b005e00840138691061649ec2268c41092612646228c2b098e393c04f527b985a30cc62588590fc2469400d927b220e30f293dc68d06e60cdc0a6884b185e05e464d4cbb892a06c465d414f8cde19d40a78368990f54f452f4bcf862211e46438bcf24f619c433786750db61824ab98d251a2e11dc68f8c4102f249240b1836525234f3c9e382d4a4f71a341b995831a0233fc681847722da30f25e7cc870ce219bc346830b062249ec5e7837319fe483487e801d252149ee64384790d1e1a4464fc4451a392f3e33895852af6321c5e7846318812f3e19b8c8708c6442c6308d1b179e327c18588b3109213046438313255607f4abf927b2b02465c6534bcf993e0c2c6438bcf08c6349a5e7c66f0dda03740418061116621240ee868f0d2212dcaa7872d0f66111468f8d0d0b1e348c8c486e3179d553e17684631a19327e643868f0d2211146924c878ce20c44154954f00e211f46a19583066e56340b2817102ee327c6438cc325c65614634558daa9e11f4685558b897a2172ac4c4c1029e44640158848aa9f19c433786750db60c44ac48c4d2b06553c924957b0c120b549e78d4302f2058c1b255898d1a0c44237958906e63404abd8c3cab1311bc338866f0cea1b6cac48c431a5605e4aa7924902c618241b293cf05a95626abd95871856442c24b8c44ab0f19c4ac2c2c10c61)) (q (ReplayFast.packedGroup 6 0x494471f4c7198b631be6a58c6d9c82318e0bc8e3498b703bc62cc2eb18af11d46ad4c3f85561d9261cc2dd00ca4fea618c00100164aca03bc089095601da615d10b1c792f3e03d8d4a976348947134b77969238d25a9ce3502ca39025a4c15d1c56077c9bc8e28968f058471a4b178bee105425d845e95970e041d3912e95670e9c04c81da9563142c98c936295532aa4704847521552aa623684711c312a9e53983af14811fde5a98bb1075a2dda39acb7517aa0eb45d746f786ca2d441dc8b8086cb0ecc1d78b4485932d4c1d983af168d0b061608aa915660ee456542c1954e2ac41d68ac0852b2d2458b41c7a1ba2dd20e0ccd719a6126462c416b81ca083a08ac39f223902d607591a0802f005c05a8115186654f400b81151879052e315864c822b02d408a817302f232fa08ac0b5196605d468240b5802e0c4c18880b5066e553c0e383110d1a02d419b837318ea0aa408a8c5f002e553c0a58c9102c6368a0a5c1b1007e07846cd4115862202d419b801702d502d6104801706220aa41b2806d0dee2f3c62b954f188e30bc07681e1016a05ec616834b25c604244258c3f18561cd416082c9237230e461a823b02960a5425484af186204540ff8c4a816b005c62b8bcf185e1bdc6238365016a1b6c18587f704fe4a4414481c1006212a423547f78cde19d45e78311002e315caa787f702e20d8c61786f7188e02d462184ad03820d9400b8c5718561bdc623806d041232341028115098e125462241c183c203b434882c1194a070461c8c31010e044437f82e7189d315e1b28c570db6316ca6f924905a9316e1b287f702f22f3c37b806d041219bc33a831306160d8c883801d05123234102952f0229315e0278c52979f1fdc00b816318b51bde3fb8365002e19c4337830b0622192c37b8bcf0c120a340b1835118792f3e62b95892a9d1bde3258bcf0fee0d9403680170d1e19bc33a831306160c4415486f7098204540638c630dda31b4aba94dd241a553c6268c4f186a30fc62083630b9a05c45fc8c2d0dc6321c7278c4a98db46bc8ee8c53185e30ac02c92e31859318e00b83112aea5374aa7834b18791bde3258bcf0fee0d9403680170ce219bc33a86db06260c2c30493c725224f3c144828d0116007411b86f706c626dc8838c4d189e30bc6218c4b0bda145c5f446f782f205c46178c432a5630d461c8c2d008a021c084884b0e6a1bdc20a841b188231c462247f79a0a005c3fb8c4898c3442c31747f782da32040b6868d06220d941b9834b06a20aa464d87f71a22212c16082c90e6a33d466c91b904760b9414b4c57a1ea007ca6e4c538d1e48ea1b2c01706ca314c62b8c5b82ca30f262bc0171891314e1b2816302c234121b2d587002e0aa41b28c53185e30ac9718c2d02e23122629d58706ca05b40bc82a90fef319c64d92e319010d9600b866f0cea0c4c18882a906ca553c62f8c9125c631d40e3c04d220d05ae924954e829f042437f414b810e55a200bd587029600ec1888c5b002e03a403a870f0e66053c62f868d06e6071c19b8c5118ce05dc0b28c571096314a0a7c0170932053c188831318b60aa442881a7002e03a40a5803b00ea126438786db04ae0b5403080b50d2205ac3fb813d02e2016c68f47f7802e12643478691088a31e20b5c1a7010606c40d7816b1976328c6b793a7198232d425781f110160bb4662416b8d1e1a440b58445194d05ae04793a703e6318c0cf414f8d1e1a442228cfe802f316c36d814b04ae0b5405a869106260c2c154814f02d631b409e801700b6318406e885129e61c3c3fb93a718de192c63e81ab198631cc65b4c7d994e31cc6574c6f997a06ac65547f781ba020c0308c6f1a1e32f43fb81e3035632ac6b78d3f1a760bb463bc4bd101531be06e808300c2192c637849718e634dc6618d491a2612fc0d582ed03c61c8c657880b03fe12f46a24c738d1e4f32637c0831a1a349c65b81e305da06ac4058ca7097a48fc6914c618d1e3194630864b279a31a2636c1a710a2317c0e3c17118cd05ae0b5816902aa31b40e381a710a2319a0e3c691027a005c02d81c698db19bc33a836329be324462f8cfd19c6037419d90b0838f1b640fb939109a231942ce84c70fed053e62d86db0296095c16a8061016a19bc33a830b0552053c63f8c510106037442894f31912069c38781c718de164c3758c85097a31f463681eb10160bb41758c7718e607dc8c8806d25e931f633785930dd64e9c6e48a6a838f069c04181ab18da4e9c63b81e305da202c97984bd18fa35bc642414f98b61b6c0a5825705aa02d436c831306220aa46478c93029e076c643414f86221a341b9864b011e19c433786db061605dc0a788490c124a440e38d42829f192c36c86710cde1b6c33981f903e607dc2a6814f252218bc88186089927317c42881a7190d323e0478c6510a2069c0d881af197a32ac9d381f3033e340c631c6d90cde19d4346867306e605dc0ae83691e3648a262dc14b0d1e1a343488bcf0c9618ac2f58c5b18ca34fc6318ced0c06322e6948c6b88e2327a631c0dd191509d68ca827498b71a343478bcf0c56052c074847518b611d423d868f0d2212542228d1b2216345a62dc5eb18d6318c3018c5b191748148c294668fef323c68e414b9926561c0a580610db60c4c18582d518b2023c04180dd006e) (ReplayFast.packedGroup 6 0x11d428384bb00ce0b9c043880b0e1e1e0c10385f71c5e4f1ca838e2c840f021c17384bb00ce141c39687cb10161c3c23a82068f07019c283872d0f96202c38784750bd6081e9098836827f0b9c14b40cda2fe252205ccc6f019a02e471f813f1c76035423d8d32819b02e471f80cd027e32f2066ce4118c6033471580b91c7e141c5d88e4300f6077638c87e510b1033605c8e3f0a0e033471781dd03ea07cc0fb82071c4d141e07480ed1921109e235935d083e08069cb8e3c827f02e471f80cd1c5e01940ee813f1c4e08040fd820303ea38dc7148e431c560ba404280ed084e352c23a8cd6884f04fc5a38e2682a311b4947413f817238fc25680cd1c5e077409f8e2b01da054428b8e43040a07fc103ce371c524e34174833b084d054605c8e3f027e38ac25680ed108231ba09fc0b91c7e12b40668e2f18fa07cc0fc81f71a9638a47218e3701d2145c42a40b998de0334717806503ba02e4722813f1c6e07dc0fe82051c5638a472180e5010a054471d82070c96118c7198e3905ba00f48bc4151827e38dc0fe8e29010a081472182011c4e02e472280cd1c5e077425c8517170a34c209fc0b91c8a34c409f8e2703ea38ac07281fb1c5202141018e43019a38bc174806503ba215c7238c770f0504fe0668e2f017239140ee94b901ce34c205cc0cd1c5e02e40728e2b03ea07cc0fb8e271c5238dc19d813f1b0e1cec88a800522fe1c540a885eb170502e605c80cd1c5e077468a8e3b0be211dca6d82e91c6e141c8c3807a9a2b442c71e8089019a38bc05c81dd1a2a391a699d2731c7102e605c8e469763033471781dd0406081471394b91c6d02e605680b9019a38bc0ee84bd1c86080c1028bb11c6d346e07580e719233244715450783ba08040fe82051c4e4e342838e42991f0b84183478581ce48120a8c07300f203a423e84771c7e38e487e8e3a827f07d40f98c8f1c4d033609f80cd1a961e1469940cd819a04fc0fa8e2b01ca01841018e43040238dc0ee80730e260544a6f8e31198a081e25e8e4682a31e1409f40cd827e034c06680c718a200ec01e8e2d1c72090c14482870d660d640a88cb0827f31b4713813f044238aa09fce471a9603940ee8cbb027e34dc000800300761bfc71682e105ce081c7198d1b1c6134de09f80e503ba34dc0398009279134de03081dd01ca04fc8e491791c520bb40fe8e369a67034c14380c126f534c63258e329a1b1bec7194cbb897612dc65d4d098a2e117209fc3370182034c14394df048638c4716808705ce04fc686937b1a9504fe19b94df1c620b9c04380d3050e090c716801d051a03048838d4b027e217472284bb0c0638ea37dc64b1c7d109e04286fe849b0034718845f0bd64f3a103c13f1c8a352c07280d30486518c9de8e3b0bd6391c25d92d5270e38e209fce471a96039471b81dd01a634c409f8e2903fe390c371824d1c66081c42b83370f0e353438983bda40a38b2126cd4b01ca04fc71481ff1a62390c25e824d066e45dc716885d049f537c0438e30849b38dc72186e3097a03940ee91b1100e46242f586f1278e234c42e8e2c840f03941f79247077904fe69881dd1a96021409f8e3b0bda12ec37d413f841204fc0c38207010a34c406a8d4b18a2109c018824f0486092c716846b0c0e217412684b71a1238f2213cd311a9634cc25b8e3d084e035488c4d33822202140ee80d30e4d34c60698d4b01560b9c17682e11c6238dc719824b040207f47138e291a3638b401d91c91a530cdc1434d1ba2ee0f549cf4d1580c20bac2f78d13a33621fe405800510fd344625484c11c7e11fc07484ce9a1f03a490a4d0d83ee0814715958b1c8534262a1939498c7318c6a54cfd85ce391a67bc20102a533d6a6f8e3099e7542c87c4cef88fa11ac20f8e3899db17bc72346498bd633b471f82f51c62021c1788e331c8e018c16c93bf1016201c3a986490dc6390c2c988a31c5533b617a8e31010e0bc47198e4700c60b6407784b127f5003e0f68063067633ac3e291c50ece003c1414ceb8012002c8124ce985f231c47174ce78506462ca2a4cdf85a20aac5024cdd85b621a2180c2db05560c0490d91e299b7145c6514cd7895e441266ad2a31c691f1e71a91991c5905163e387c9222a45fc0a2800f04f933463258e4480d301a407d80d899970dd40d3819c998f078c16f880a998b021c17287c49987057471a4cb5996a38ea65ec4ab197730ac71d4cb58976391a658d1fb270532be0f68cad9c6a0d447134cab85c2391a653ce3301de0b849e78303055638c2651c1531c4d32860748074993f03bc2674c9388ea324663e8d4a90d30aac181478586a238d2182c2db010e4dfc155877923721ecc3c287250c8e0ed418248239f12441a216c2e7289109fe7238e43097a0bbc18b82bd053e09fc7168e2f05d61914411876728cd09fe9e782ef062e0afc33e867918a2324c71f827f085914fe1a58e34885b0bbc18b82bf085a314436f853f10d203542484869a79e19e471d80671c8e12c42f5806d192221a471b8e2905da02140f486450f6638d4396951701d238ac0b98d4a9937442c71d4c938c961b7c304853f2205324639193252a5e1baa647d1971c51190e37086431c8d0ce60438338991b38c4644d3771c51321e0f28c858b1e390a63fc28122a64654000887e98fb05cc71a4c7398e2))) (q (q (ReplayFast.packedGroup 6 0x93671b824d001638ec0838b531c4e063c935873d0f9646940a28e2f03de145c02f8e290242018c3eb802d238a33140068e3108be0bd42f5828f1c8e0d8c35886e312ad09360058e3b020e2d4c713818f24d61cf43e591a5028a38bc0f7851700c61f5c1dd91c5198a09321ddc05f1c52048c6288d1b1c660bc4a8285eb0395063e0a28e2f0f5a38cc68d833716a6389c0f7802d05161924143414596a6389c0c7833b028a38da0c7c7871c66002c71d8e470bee0eec5a98e2703de145c3eb8107039633ac8e24145828a38ac3c38e33001638ec02f8e2916a6389c3eb810700360cdc71a83fd26ee38c4043818f01b603948838d4a831f07bc28b91a2828b1e1c719800b1c76391c2fb83bb16a6389c0f7851700be38a43eb80b9028a021c0538ceb1c62003c19b8e371c6a0ff41c783e0828b1e1c719800b1c76391c2fb83bb16a6389c05c8145031e072c19b833b19aa38da1ddc00b1c762d4c713810705de0bcc7188e3706760eec93541459c8e1e1c719800b1c762d4c713810706ea05141798e3706760efc3ba926a828b002c71d8e470bee2d4c71381ef0a2e017c71487d70042063c2838e3f235238f40a288528f0f391c68d8b531c4e07bc0058e3b0a2e1f5c321c5f70025063e5a98e270fae07bc0058e3b0a2e041c8d14013a5ee004c22f405f9c8e063c7178b531c4e079c0058e3b0fae17dc25d805f0f0e38cc68d86430676339c71b478780be002c71d818f1c5e2d4c71382ef05e638c471b823d067631dc3218e431c8214fe283858f1c7d017e0058e3b031e38bc2fb8b531c4e041c0108027017214fc02f80db0a0e346c0e580d91c7e38cc19d84c3097e38dc71a8e431c7a0ff493288c480bf002c71d84bb031e38bc5a98e2703ce021403187d723a645fc3c38e3318e6017c43f8d4a8f0f2d4c713818f1c5e190c71a833b1c6e002c71d84bb03ce1f5c042806323a6201c29f85f7017221b2321c00b0f0e38ea29fc00b1c7612ec0c78e2f0bee2d4c71381e7010a1f5c08383370dfe072e0058e3b16a6389c0838021004e02e406d850701b238fc26184bf1c86362471e418f805a063c29f8d1b039638ca29fc18f0a7e00b469c86428a7f002c65a418f805a063c17c83e98a7e0a1a0c7c3e91c8a063c2838d1b1a19063e71b83e91c8a17f40c7800b1c76391c3c3c4bb0c872d4c713808503ce0dde08387d70dfd063e0058e3b1c8e12ec5a98e2703ce021403187d7020e00bc01683370f5a38cc68d828729be1c9406b8e310e820ddc0c7852927290fa60c3800b16a618546ee8ebd0c1219f40924299898238fa005cb531c4e00bc00581ef24fa390a005c2991c5e009c5a98e270f5e0cec71b87d70f6217ac68a8ce7066e02e471a800b1c660ff44248e3f0a0e0fa403183391c624ddc714808523a6201c321400b8fae346c68a87b10bd60ce47188b531c4e1ebc19d8e37066e391c61c800b010a0fb4644400b9a3630e4183800b29861e1a673c2f305ee38cc7188d1b06710a6668a87af066e2d4c7138063005a4764a6f82871c6638c417c8d1b1c6e07b414c93bf075a1e2ca714cd796a6389c0108027017226dc0818e3724520cec7174bb18926513c71e47b1805e119a3d7cd110992390c5a98e27095207bc2608e3f0a0e041c3eb84c51c7a022437f43bba316252214cc08716a6389c3eb8107017207b41dd8e33053238bc17887ad0dfe2ec472347ad85e200b4694429996a6389c0f6808700c61f5c19d82990952132405d8e431c8e1ebc1df43bb96a6389c0f6808700c61f5c0178cd71c7a339c717833b0f6234dc3d687c5077612ac25a8e2b1c7e164c72147b1895213249df8e430f62391a673cd311c52048c0908b531c4e07b4031802d18a2181467380d70952132414793bf1c86391c19b87b18f620efa673cc511a6238a409081230c0a339a66bcd311c52048c090802f18a2131469d8cd71c5d34ee262829996a6389c3eb802f047a0cec69b8773053134de3b39263129134c65a98e2703da041c698818f0a5234dc26484c51c8614c471e4d378fae2d4c71381ed00c634dc9df88071c8e339c2f586449a730cdc1454d379c8e12dc8818e3c9a632d4c71381ed010e018c3eb8739017634562548d11805e4462673c02f08d5335e302846a98e7346c2fb82cd18e638b2303ce3d0bd64d72244c4890e59181630286070d051f5e72387d705b200b414382ed1c6e14fc3eb4cbd9b12389a3ebcca31c5d12263eb848899470bac7234b498dd619dc317434d83e22d241a68e36992300c4233428383ca335a13ac5ef05d609f43b687e51a21008e01680b9194612c428385eb00c6008c13a8e2f049638c404382e727f509d60118507046e00a405c82eb0506021c0448e311c7a0bbc12284c51c5a01a46a5827504f90a0e17580630962141c11b80b90f8a474c3b3880705060cec71a8e3705e621b2011c029004607bc0f081ed1c8638ac71b84c91af131de17585170bee339a5d8c4b1097612dc71f8e3b1c7a024442443bda77a0ef25c1c1ed00c6141c5d88c770e1e1c4c399814300122e0a63bc50718a2364c71c91fb00ea11d423f8e3b1c8a180c2334bb183da018c28380010006050c8d28b839c8e2d1e25882ed0f89215e71b81ed1c4e078c0ae8e2a90ab1db48ca87cb0e1e116c0038078840f081c3c1c1ef03ca389c6618e2a840f) (ReplayFast.packedGroup 6 0x5243258e471c7e093471781cd2522041c300862304ea38f42638e43040e38c413f800d0d0509d62498e39088a140c720424d85d631b46a5850718ad052618880ca820f537c8bb82d48197004c0118e451c8e31b46a5864b1c7e11d42839457095201840a48e2f019638b471a840907fa38ac71b810703c6537c71895070e2633120a4cc6d1a9611d425482eb1c6a10241fe8e2b1c6e078c3818e3d098e390c42c86e3243e1f8a065d20b278d02b662880cb015a515a065c2a9004612a46288e470dbe0afc1638e311c5a08ec21640ada55238d203cc01319a101de23a8ca08047004c72280230df5017e0f281ef1c56057c71340239c8e008c71785f71c7617ac9ae824c8047004c72286fb0bd6004c72293cf1c6202e472382f1287e017c71d8c6d1a9607341038e43098e18d2009cc6d1a9622cc00985eb004638bc0a4805f1c7617b4723405f85e231b46a581450531008e676801380262324009806f00da185430640139c8e22cc30a8c6d1a9602e405680131c5e183403b872301b238c402f82f3010e1d8c71b8767232a1c3c03d8c6d1a9611f471c927f1976363c7214013815a391c459861518da352c05c9229004638ec75e8477019638fc25f84c31c7a390c20d80130f961c6413a91771c5a00ec03c427598da352c20d80130f961c6423b88b30d660d6403c40cb98da352c23b88b30016314428383bf1c5a45dc12186b3196238e41a8803d0f961c64650402389520bc4459800b0172212426484c508c238fc7218e3d04ea00d40658285004509d60448c6d1a960bc445980b9109238fc23f850700c2314465084930e2e1c643898e39103e1f9430f88590b8238ac2228e4109fa18140af8e2703de48545a382e71c6e38c4200835507160f82056c8b318da352c05c82751c5e052417893c71c5a02b41df8e3b1092051471f43bf98da352c23b803b0952002c05c92e900ea38f438784c70f82390c22e8d09077732b466d42759c8e22cc6368d4b01720bac03b872301b238c402f8763232a1c3c13a8e3b09760efa13acc6d1a9633bc1dd407785d622cc6368d4b0172035c25480ad077e38ec42484c9098a38fc7218e3d08fe01dc13a81eb03e208f47148e371c620e3c9cf82391c590efe23b86f4815b31b40568d4a86b331b46a5800b18a2000c01e803b1c7238b48bb824319620cdc1ac8cbc877731b45e743b581fa33ca1bbc2e10f890d46256846d24b90ce67178c711c8d05160a284c5049b38f424991731c7105160a280b9287d072e2648426829302e491481459972040c71f81239c6a041e19b835106960d4c1a48e27170638da066d3a71c5102b60728e2b00d339040bb8e3480bf352c68d8e33015a0bc41778e471c5e38c42f7876300be38ec23b885480bf352c0728e2b1986389c68d8e3305e238bc1798e370676391c2f782ef1c621d8c8ca870f0ed244542838e3f0152050c001807908fa118c71c40218c063244144401388ee4df2007c0b900da52c471887170f161c3c3de80611166036491482f91c66391c71b8d1b096e4bcc64783b50c8d00361a48e34801700bc0058e3b00be38a400684a9097212cc0078e42801b0034723400f828a38f2006c00d1c86003c091824d00be38a40058e3b16a6389c3eb81070042009c05c80131c6648fc71f80cd1c5607844208d4b00d2131c71e808923450336007800d1c86008402f8e29002638cc91f8e3f049a072c71787d7001638ec2fb8c931f7a35f2009c00b1c76072c71785f7001a390c0078123049a2d4c71387d70042009c00981e11c5631f44d28d4b18b638fa007c24d039638bc0058e3b16a6389c3eb8339019a391c2fb800f1c6e0bcc17b8e331c6233a43b18e3f0eda1f2c9da8b171c7a43dc71c40cd81ae09340e58e2f001a390c0058e3b16a6389c08380a90a0e346c71f8e3319ae0bbc0a48e471c621cec2fb80cc8673391c02f8e29001a390c2a38e3d0a5209340e58e2f001638ec2fb87d4849b00347218e410a7e2d4c7138e41001a390c12681e10b2238aa126c1cb1c5e002c71d83bb1c6e093417982f71c6638c47238087047a17dca35424d849a0ddc723424d96a6389c1268337077638dc0058e3b1c82018c3eb87c50e260efc0e58e2f00be38a45a98e2700c61f5c0168339233638c411c838f26ea4ddc716939f05520fb48be8e32877f115c03d8c6287772d4c71381cb1c5e0cec126ce47049a2d4c71387d7020e1bfc1bbc00b1c76072c71785f7001a390c02f8e290042009c05c80870112232c7188e3d098e151c06c87290c5a3882126c1cb1c5e0034721805f1c52002c71d80b901ae093404380891c6238f42a38e470b0e18b42fb8e21119509365a983771c4d072e0e582f51c62021c3eb82f11c66346c5a98e2700c60be471b81ed10161d4c1268e2b07de07b410b424d801a390c2c88e40839731bc5a98e27001a390c09187d7020e00b40e5872703da38dc01683e883970034721805f1c5200bc0448e3d031f131c0a2c5470921048e01080270172036c28380d9098638fa006c02d028a38bc0c782f91a520514717818f05f22d4c71381ef001638ec28b805f1c52048c09087d7020e00b4628926b0e7a1f2c0e591c5010e02240068e311c7a117c2f5828f0c5a0d6c34141cb805a072a0c7c1451c5e00b471b818f049a346c71982f10397072c1b1c5eb0511)) (q (ReplayFast.packedGroup 6 0xc04718827d16a6389c03b937727aa079c7144013800e036c0378e3300260fb4aac8005800e036c6368d4b00e601e40008004802701bc719800d16a6389c0038c6d1a9601dc00281e11c560d1403c870f232a02dc0098e3a816f001c5a98e2703c238ac1a281ef1c86079c71480c5017e02f400580b7176238e205bc05d083e00cc11b827d0bd6119203cc00716a6389c0f08e2b068a07bc72180db18da352c6c9807b1c72324c93f8e3a800b01bc7198b531c4e001c06d80c518da352c030880b0f8a45e45c2870f0ece001403d827d08ae17ac2348e3a80ef2d4c713800701b631b46a58087010a02c47188e290e5e1daa037c00d16a6389c00380db18da352c07f8e2b03c21dac71a833707fa00840438085191900865a98e27000e03fc71581e1020638fc06d80c518da352c030880b22f21c3c01e807b1c7211d49398e3a801b001c06d8c6d1a962d4c7138e3703da0034a5c8e2e801b00346368d4b004200ec716805f8486001c061828680432d4c7138e3703da31b46a58061000e036c8bc800d16a6389c71b80211c5e0cec4524021849e00365a98e271c6e07b400380db017e31b46a5800b066e00347178021010e02240048e311c7a092c02f8e39297e38b40a191872409017e010800900020cdc5a98e2703da001c06d8c6d1a96017c71981031c7e11ec9e4807480bf00840428e29011238f40438e3100122d4c71381ed066e2d4c71394ab18da352c00380c518a21c3c96e8e45279e38d42fe86b306921a0c2a493b080430cdc5a98e2703da001c06d8c6d1a96018440587c50ea646940108b531c4e07b400380db18da352c030800b017238fc1a281031c5638cc8cb83ef25b238a4665816a8047090c658402198da048c6a5400d96a6389c71b81ed000e036c63694b91a95001e0108e3b0046001c26487831c85001e0108e3b001a001c717802300be389c0f68e37017201bc9c88e3105ba346c03b870f0e2e46543c58763060621a42f582a91c5a45c4235405f80be38fc0108e3b001a001c71782dd001602e40a9833700ee1c3c8ca82810bd6109a03bc05f1c7e008471d8c6d1a96550c699402380be38fc01180211c7600340038e2f05ba31b46a58d1b00ee38e401e847b242a30c4044860680ef008471d841f004238ec88c80211c76131471e808908ce17ac03b405f804238ec03c805e80db0784715405f9c8e008471d84c1017201bc02f806d272238c40038e2f0046003416e944680bf017c71e808900ee008471d80798bd6545203bc023001a001c71782dd18da352c68d80611a2501b671b81f103c6390c2c98e2a80bf008464d4023804238ec72384b71855008601080b716a6008a010c0211c7e017c7208c871c56057c71381ef0b22390a02fc0071c5e017c00682dd18da352c68d800b0172008c0a9833718fd017e2fb8e468047391c00680071c5e389c0108e3f05ba346c25d86430a2e32147204021801a001c19c401398b6391a003c00d000e3fc2007c7170f163372003c00705ea38c40068d1b001e4684716400f800e391c0098e4518da352c17a806d0016090c00794bf1c7211f4a8e935d14ce17b471d400f848600346368d4b000e0bd416c80d7019201b40058e3d001e4b7471c805d0066109431b4013802648b471d4013800e0bd47188e47002612ec17c8e37001a346c6368d4b00c200841828e2c8043090c9c3401398da352c71c84710026001c17a8e31001a0bec0108c2719be38b2010cc6d1a9638e4238803d000e391c25d82f51c62021c17c8e3705b2003468d8c6d1a9632bc90a4013800e0bd4a8e400780da02e40038e3f235638f401080131c7500860038e3f00da02e426080d9005622cc722860324b5004e0038e3f00da02e424380131c86130ca588632802700347208e4700be0b8420d84b30112346c6368d4b00c2002c05c87c5236e004c42983bb08bd004e1708d1b18da352c03092f30e1e17ac1de4007800e00342658f54800f00340108e3b002617ac72382e10046346c6368d4b00ee00d4003803d007620dc71c8e2d0f921784121878b246e09ba011c4ad18da352c23a8d1b254d004e0108e3b001a0bec6368d4b277a38b401d80770e2e1e2c6538e46801b31b46a58e330026391400680791c7e008c71782f10c060512011c0791c7e141c719800d00de008c05c8e35020e1c8c06584a9099213147168e431c7a391c11c808928ce0bac8bf81492335041e71a80791c7e141c719800d00de008c0098e4518da352c03080b91c62021c17187630ece45fc09f810701b212a426491d31c8605261a694531c4d041e0488107119904fe71880870a0e31b46a5806105e6391c71b8857168d041e2fd8636819701e471f8e33001a01bc0098e4501721c8c44184c5040101e603c8e32801b004c722864b001a38ec05c8e3f020e38c40479229019638ba083ce3b004631b46a58e3f020e38f490c87c922fe04fc0e68e2f05c625240a48703066e2ddc71341cd8522041c00981cd1c8904fe14881071c7a38ec71f80131c8a04fc71781cd839a18da09fc02318da352c90c87c3237208f417187031c6a391c42b813f05e647e20a4c4ad18da352c28380611c6a0ff471b8857067633143b38948820f003405c8091245238bc71f8e3b0197093472340ad85de51ea006ce3b0046004c7228c6d1a96314405686dd0196) (q (ReplayFast.packedGroup 6 0x2f3e269865097630f9c3784b858d9a1b445d94b8388ae394a5bbc63917a52dbe11e82e3052d271e3c38d5513a916fe2df829d0c6107a60f481e703c207b47b141e9938e077c0f48f1e938f3c447874835873e0a7c16944038d1615740958ed0824b13ac092438d83fa0e3420147378e6e20d44e34b538b7a16fc3e54b4fa7ee1ae25a3d0dd21c639c258bc1e503de3ca2578d22114512bae2af855b13ad1136028844c95970bdc3184ac38ab63c82554cd6b0a99275601c80e500e526d604382db0f89269e2ad843f1e2e05aa3e6c6390c7a2bc2240d12b0f9a12022e9c6190ba5269614c861292930e9c4be435b86b60fca3d1c3ad0f4620da481c17d220e03ec07e904e919b1a6c78a48c98d0a381a462ca5d1725180630e86390c01220e1d7886890ff35ec6b6486d85ba03bc866954287cb1b7426083e490d30fcc8ed91d490bb0a249e782f105a1215e017801f0279214e148951c8e6f1cdc41ac83510a6275242ad1291931214e1dc89a6909308246074841875e1b3442686e72382197ca444837875a53a241ac3af075a26d2416d0e127490ffe1ff932685cb0ba41728fec90471c44039473583524e2237bc6f70e691f8e08e8cf68faf0adc2a8451b89b615c428d47d58d361a545b747cb826604e4019464383be190a230c63908c11f260ef94b28f8f021c74f47c381ce01ea3dec23329dd1d8e36687628e771ceca0b47b18aba4c5a3d7c56723d1054625681508f5b03ec41142738b7254b2124c24904e5074e18881d28f1700dca8c4787835252a2393c6b70e4d06960fd81a48f0703dc976452f8da214ba3c0c6891d011dd6344882c832b0e840ca47718d1642b23b6c6891e051dae2ae8daa8ed315a45614767874638723b1c68b24e11d1631d87808e7b18ec6a8473ba8e64962397c5611f8d1c9e34a89028e070e8c9dd46fb8aca3ce237ac61d1db1199e76b93da872f0e741cb464981e64bb2323c05922ad190e06f922e8c6f0ab4a81462d80c607b48e9460780ae10842244367871e030406194271cfe045c55940e181c20d9a065caa901964292302d49920dd180634288330d76204432d942c86f719ac1bd45fd8f3a0cfa2fdc6bb0d721984a1e45d38b52544a13dc3a504f5160e26d915a8a931a7c1d791e1290245322a0d3ed02a514fe2b3852127da047c946850a870715a41d2936f070514d629193188a0f15640c491828a0715a489c446589b24fcc29a8127242111862ad866688bb15a4aa6442d8d56459a213c3ad29d206a46ea44098d0e18642d486392222544a200c5671cc10ffe8ed93888197032c85d40cd874603321fdc12b28a10fa62d2916d02f90efe06c858316910ef61d085650332432a1ddc6870d122f721bbc0870ee10956152825486670c7419943638a421b2a1b0c57122dd0d6e8a7833e86b31a6c35d43558da20c7c417432d8fd21a2c196882e869b1a2c41a86d710261e5c1a643518c760974407878f069b554c2e943498b4e18c21a2d3f7264d0ce6aae826c860b493431a430183c2084217ac6af1e590b5630b869723590ade0ce81a303fe152a14cc42b22310a0658f843f163109fe9e2827f0872299213fc43f278909f62ae8db484f70dac9974275875a0ee45df426f897e1242127c3a32a510936029922284972d0c5a742438c7a18e4575423b8d5e1aa431542298c4e448a103c6d12091080614f839f05a90736314935300ba4a820e5c68b21e505ae21f81bc8293198487441458ace16920a1c69914e904fe2ae89da82470e7420641078dba1032066c3110815032e554847b1c2503261d2839d033902fe99994f90c5d02e6796953901b102de2ae812b28ee13ea03cc63d012a157c7934077856e492c197406f891e18ba036d4df22061832034c0eb21d9017ea8f882b052e1d140c6402389ae10fc2ad84f280430e84a0640138cfe19dc1b0400b81d60dda004c3a5081d001e07692ac800b015c7424003800a0cdc0048e2f000633f467a400580060014001800719fa38c2003c0211c6e00247178b531c4e31b46a58069000e036c00580b90496004c71491c9006a00ec71682bd04d5008600182ed1c8d004e1c793a726ea43942b28ab2801b0dcc361817c8013328c0014005995638ca001c0031976391a001cb531c4e000c036800300f21c5c3c5870f0f822d4c71381e71c5200340028e2f00120084719800b00260d541ad805f1c76008c716806f1c62092c9d3937515960b5a037c00701b63372011c007068a030c05f80bd0016314412180231c720d8c1a8405f800e0d145a98e2703de390c0f38e2918a2072c97386048027001c00180790e1e1dbc5a98e2703ce38a400680051c5e00240108e3301b6030c6368d4b001602e402f8e3100261f1a02fd3a704524dda009c23b0601000e00680051c5e00245a98e27000e036c6368d4b00c245e4001803b0dfe38b419b805e80132d4c713800701b6030c6368d4b001602e46288087011202140588001001238c471e8e2900e6092c1c793a70e1e4dd487287330a82050c55983fb24ed00160068b531c4e001c06d80c318da352c00580b9002638b411c80050e1e1c543b791950eb209ec19b8e3500de38cc1808e3100ee0fb41ff8e2b03c205ac42e81a7010a033203bcc6d1a9602e40098e2d0472001c06d80c3001a0014387919504f60cdc3b7806f1c66) (ReplayFast.packedGroup 6 0x142a558c56709c62ac26dac4e329a936ae4dc8559171532c665882d09b4b4f7c6944da3a84e43946c9c5810ddd36266c48a1a9af72e446bd88309b1f04dc2b582270a46076c2d2920f190d362612e8a049b0f2cfc55a8f67160935ee6bd8b229afb559c14c49a58cfa1a044d24d7b84ba2b5a3b4c56b0ed214d409b8523044e321c2d2859f00ae15146554d79a52a0de211ac23501b105ae0b58a5e814703d40514c71870233a2012c02518e113ae01284ea96a700945a94647804a191a3e5c0250f950e5e0128396870700941c14305804a0c1205cc025017135be01291aa800b00940024cb1804a32c26b5c025297d3576012956496ab00945aa4d5b804a4c826aac02521850c2601283089a5300947354cef804a46a25f2c02521a9065601281949567009474243c3804a0f0a192c02506490ca60128328936f0094a154723804a1c8a3f8c02527411fb601293908fd700949154781804a4bc22e4c0252635171e01292fa88cb00944db43bb804a48fa1bcc0252261036601280d8806700940194281804a436a0c8c29f050105ae0c885272946185489e837914ca18e4700857b02d6135c26c8be482d7157421f83bb09f21fb43f888130f2e05aca5d866906622c821ddc12b14350de61bc819112e21a3424d419183220eec4f08b230aba33bc5f583791a1a135c27c87f10f2e4ffc6428b628777064423283bb19be156c31c8821106620f489987eb0b8e3d7c0118b1a8b8f008c4ec428199d21baa0c8c46506f217242ad81911f8618e46868cdf1ed50646012837907424f642e4855b0ad2089c66f8281093619d4337819125363cb406c8e15024e2acc31c87810b8d0a0658e82811a51100e31d84028b9315ec97f86ea88cb17245fb8379074215a42ad822717ce2c7c70a8e23024e20f4a3f88910fd21fec5f7866f2512119245dc57b1dfd100e12e84028b9327742ae85c88b8f2b3c92f8b1a86f3171c1bc83bfa7be0efc45d4d5192a641440514d4da5b616e4676d10b0c2522ee01293df0af61bc48b18d4c877f009406b80c501aa0efa2e4cbf717ce22ec6ec45c786f217162bd8ced1a121bc433c86b10c624ddca6a45c38d32135c18f85c70b8a170c2e487748b8f1a6426b86bb0d7220f43f483550b8e44aa6a6c2331c91352e7b5865d209135262308db68cdb16a43364229804a08a4a0b80c7241119b618f86a50cda20da6a2c52725f90dee2ac884d23820624a1c94170ada0eac1bd8cdc8a0f43ac2834d3fa5b618aa69dc5b91ab904fe2aa813e9a73442c6ae4bdf8ada141a58cc0251e5a4bec732481585ee094c68a94f686f32f7c1dd837917b62f742ab8639170e380467482910d521bb41d58815063a2c6240accdf27850de65ef83bb102a0de25fac0f503ad205621f86390d52314c98686ed1c0218541d58ce905222fd469c880d102a470493c8b1c9a7310fc31c94bb14cd2fd65c58b8f2976205640a87ef0c1d1ff61b7910886f3314c2ad8bf517de3804674829106f21a8c5f343799c0215b435486ed07562e3426c8cdf1a721ff41bc85a70f5218bc40092749a730c7458f4ce98c6633a43184c53804a50e4a0b82050d5e16e496d951d2a5e440c68a8491272238846ae9531003e0c4c62986db242e194269bc64f1a6e19323fec8250ffa1e9c24383791a670a44319470d8b724b6ca9791030e1a1242698c62b0c9d336e30b8a668e1b00c43864bdf8776337c5ef8bef17b618e42ad88330fd6008c5f24bdf94ca18e42ab8d330776337c6988be10dae1eac69c8bdf28724b6ca0b951d0ada121c1d5829119b619ac1bc4d3999be475a698cd3114c92d26012864d0c9e4f7c5a4862f136e19dc3764d37804a1ac4a2e89b70dd534ce5c68b8b170e34c621f8d298c72369268dc189012a06e268ac6790a861baa689c12b1276000a648c39f1921337e3668cdf14d5344622194450a1d02960529421274534365f0843f17ed33ae01284eb298a00ca66fcceb19be342633b8cec99bf33ac66f8cfd8ac215ec378863119da0e046f94cf5932e09744ee4cf3804a4932677d54117c133b62bd86ea877f12341df4ceb8d9e298a674c5bd2999339e14893ac99bf1b4451f4ab18af65354ab88ab099bb15648c14cdb8d9e43ba66bc38f03413356238901099a318e46534219874a467a109c56d08b902a610c80a90425332e2388fb499871f4c0504cbd8ac64d0a65dce5f0a4219e449a4cb987423c2265ac3ab291511662568458995f14a42484cad8d1e4402655c1d51ad20742653c6cf26b5233618d88cc8e131c242ae912a8b8b17147b54ca38c725512650c56d0de1326e7e78fc10bee3f5a649c5670b3930e661c8f4287330a941cc4c91a6624ce2647c4e321bd32363418391278132265348a890c322a323b6c76d066219943358e04990f15ac2884c858d6231f263fc6290a4a4d5263ec3d70dd931de88592da98e731cc0d781ab1d9531ce00181a91cc531c60468dc098df0a0421c8b2889db15842b384ec98db3a440d88fa698c743d43264bb9939206245dc4c5b8106022472a45438a86131c9d84c579f66126473349f593f627d42b889ee98a306248a847d58d321f5261cd09f0a2e4252618c4db178513ae27584e9006530ae3768586896312c42674271809e09c2613c5a503f2167249dc93b1932179a607c36f0d5a506a5e9c05504e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ea0a2c523046605125afccbd29d621aa5aed2a529fd2d6627185630fae045c2a84b558cfa152a5a7c55b0abe155c4f24b4ba082288259fc69109c61a0a58fc69105022d5256ac3dd01b11196232864c95a3088406c44c98c1a182c26491c28c130b3c5e982d28b772b4435986150b7631dc3044ad18c2a1acc6319460959f54842854ab5a27616924eec6470a1d276e10280d893af15c4a5249b99f0651fa4d4c3210782386c79941238782048a49bc55918a120ae2ae8dde832f15742aa89f2824b065c09248098d9a45aa3bcc3cb01b11dde1cf90388b87157c4c143ff8abe155c4ed4349863641f2171c2fb25c109d609f8a68835b47fc42486e6827f2d3c0d68a2f159e04fc993883d10761e941718349077253a452e818915a209d21a4cb8d0692093c6c343498ace4c9c41e869119be36ac7ed911b15690b8e4dc8d9d0ada1002157c6390dad04fe5678a2f035a2d3c15782e3264e20f43d2951f052220ac0c48187063e20ec3cc869b07720cfc6ce8df1097a4f740f7856d0d0a0ffc09f85610a9a13541a48354827f1a1466f813f17b63f6c2e18b6f0aee20243bc43ff8f1e2f74a438b1e85c72d3c0d68a2f159e0abc993883d0f1e2e1ca438b04855f4c9c41e869b13ae277415789d719be260c2ad8fda855f4fbc30a8d48835b2d3c0d68acf055e05ac11d932710b620f441d856d0f4a0ffc52e94e91772216c2b6856705c50ffe2b38b7b05c73a34291934c855f05ac11d8b65167e2d2c42d83ff0ada0824103c5230ace167a0d6cb4f040e1a6c0b5823b19be26a4993885b1be220f441d8847097a1e943cc87bb15aa0c7c415951f27020d0c19f81e7047a0b8c1578b591d1a24dc1f8820d035a4efc7ed8777052d2d663428cdf13922ed42ae85c3176d0abe99388470f76216c6f884bd107a337c5ee89dd17763d9474683f1055e08341bb4ad599be2e345c389b90c723d924d4c68502d6337c5c98bf917c6278c2ae85c317d9081e0b58b6516be2cfc4d48b590d2a157431c820695a30ee4993883d0f4a2c741a28f6724f2095c56a8ad0969f1da45678a6514be4c9c41e87e90046298256ac29103a52b3e0b58a6a926f0c7c86e8d9d168e0ffc9ee883d108e12f43d287bb2a3e52248f082db126d29761dc90e12382209c2b694e9030e21aa49bc0eb23392316a6f901e801308b4004483185220d221c1c22d27ea0e0c22e4213842652f213aceb517dd04fe09f89d70aba15645ed423b84762d2c11d827516f508ee46283ad14ba2d92114cced25b505ae0b5823b22d208a240ac2d3221a2f4a114c23b02d6149411486a90ace4f7c49c466d902a1bb2114c16b0ace08a4348876907521b7a114c16b0476303c0b5823b14ca08a435486910a4a4d849a58b7d02721122114cc0f256e08a451f897114c606243438cdf149e28bc5308a6709b619b2283c6a90dda380410293df0dda33a417b8b18847705ac1bd82d504762e445fb837b02d60f345f58b630a0e27846da8831126e2fcc4efc57b0de124dea0b8bfb0b521a9c34384db194244d2418cb230d22159c88d83ab1af5141e1bd940f02d508ee0b5837b04760b561ce9164847708ec31c823b06f624dc28383cd02d62b3c56a86910ace446c58d89df063e097416a883117e12c6e3578afb8b7234e496d483189c615eca6a86f1030e0eac41849df93be2c7256ad4f115f62d7412e857b28722d8430b8b4e959f1a442b3911b15a2277e2bd84008a0f0dec1e68937047605ac5ef85670d220dec88d8acf15aa0c7c9ef89df0312141c26d8b1b04ba0b545f488308a0f05ac2b3868506f6337c28384010a462ac42bf8b5b8c560de432749df8d0a337c4cb89d919ea136c91982d50b4e37244ef4ad5a9e21a1466f8afb13522d6c18e825d09b6141c5b085a924cd2b3ea78868519be2a644c18acf1556136c2838ad50b52185c7bf883b0d7124de0b5869106f6159c88d823b156a2c1412e8937171615eca1c942f171e2cfc5c4c31b05a924de582816b17121a441bd8567223608ec26d8ab504ba1a1466f83cd167e0c6c91982d50b4e37245c7423b971a24dc342837b02d6159c5f3869917be277411984010a4615b42c0857f0af616941e68bef09a6171c5af84db1b4a44d437685a7047655aa5efc76902d52c862b385231f8a19e449c437b86f629a249ccab116410dee49c863906f624e45ef839f1bb1363ea0b862a97bf45940b5493986f605ac53286910ace4c7c54a8a1b12e22f7c2af85670a462ac449c86af282e4a6c1eb80b91166370249cc5670a462ac4348931f19be2b5449c85d70cf22c825efccdf0c2e1a5c2af86ba96434a6c05c4ab18b0255c254ac3a11b1d0dee5278a650c722f7c532816b0d0a337c3b4852315622a542af8821107a3c7451f8b2127f20974568837b15a92a5666f8997130626e467a8a9513b52c8666f8b2097bf05ac95b8a6517be32c62af897097bf337c3428821107a1b5c3cb816b0a462ac495b8f1d12e228fc5ef812723a22c8658e837b16412f7e0b585231562159c95b869119be3f1428884d50cf21a042738f2d17be0eac8ff90f304120bec2cf85a50b02134c3c1926f1b0a1fb46584dd98c7a2b4a5f4d41917d12f7e66f94170dde2e3c5ef8bf08ff31fe429c4815902a33a26dac187031236d45f94dc9a5b61abc69c4dc199be53c435d4db78502) (ReplayFast.packedGroup 6 0x34246e04e4f85223b025d0c4d91741328e21f8ca29c93034c1534abb8d9e1b4455d4e4385023f12686d51d2872505c14d8e4297932f2468641a181aa0682723c68724ad38fe71f86ec8007394476280029c772d243368e3b1c8b19dc3184e438b020f82411d42721ca07fc37845bd8c6218cc2de84908ebf1d7c4114e41aac2014c1004e3fa5321baa71ed4fd0c5d38dea7e86f08813157c2044cf38c7238da182c033091e0c12037cdd3011e33cc037803287cf533424886f101aa0f9a71cc65b1c4d2b6e71c855d0ab22b6a71dc64f0c9a3324018826e8cdb19b43754e39930a15544c44b59a0662d6271bc63d15e5308e36686cf184538ce35e883d101e20fc4198e3319bd332e3439544907320e4785847b199538d62ad8faa9c571cdc5a0824b0e120a524e5cbfb1c56272a6cbcf4f1eb211c46cb4e33a09246d43678661285a3082718d5150c9938be237905687cb0f942344963a37a258a716d0a108de4252714c6590bf536a66d48e291f4136e67d98fb908e236e26ecc10501b12e9e0cc856509d2123c2a84b7f81ae3a625a1c5ef0bda4022372cdad02ea076a125c24b174d17f635086e50bfa2182125c24b07722d0c5bf4b4d8c722d32605c6391bb12f2621d843918152d3631e8adc96832f245a683af07662d02715c3b3135538a62388fa29c4f1a1c7744e218d9e1b445d44df5891e1f5a6f4cdf51bd211c423d90929beb42346fa8475211537ee7298d9908e239440018dfb03563aea70ed4931de611c477d4dfb9d8e11c476448c5a5b62314a8e4df7890e127a6f6c55f1fb537a66fb846d1bf53636a6f93ac9b1737b46e348df9b1637a446f8d8c9c37159c88d4e199c3217bc2f890769c333fe42f690049c2b12647484e13aa3a4eb43154265a0e209946f74ded9ff211d47fe4dd38c6218cc0488cf29ba347649c7840e9b97370c7f284751fc533566e88dd2860f039c183920100e517fe66a8dca853317fc14c4dd1a02611c480c4dcda80e29ca6e5cdd11b9611b46e64cd599aa11ec23a900e99ab335480b421781ca085a6f4c47b08e23d42302c6051bd252b46f64e11a50638026f4d48f08da37a2704d077200a17c48444e0788721202702c55f13090ec62af83b0964f157c4e0499b964e266c2aa8998964f15742ac8b26990f04dc6434197832e30142ac89e6911b4fac446855912b537ce0b58b248e6b195c39a91d0935f157c2ab89ae9373156c4dc4ddf897a46726eed2491b8d372694987eb2a6a03621d8c557133505061d88141068137063578bd397a61a0a618d2d3186136d61d08768990f089c2b483a703b6026c29a8523286a321a6d5c63d0ab610e458f4cfd88ce10a42844b8f8ac22e3a644cd0919f912c637a8c8881df03bc258451b8d3e146a31bc0dd0c6d052632c8148842b03b410a4bd38cf62f4a66bc1fd19ad35162b48d4497f305ac5fc4c5b810a316a3f1c3570fc5369e08994d69b430b7488f4d9d80c245e26c9c6cd27ad35d60728d749abb022c6ae41498da60522663c0eb198d001e0f280069b0f1a2c7bf421583ca08526bdc6d127f1355685b8d549a9710e4873860f1821269633c89a497a71a045e994d49a731a0c8fd8501205130c66188bc09a6f157c4fb4cf58742076a0c9c0c103252eee2af8bba99db157c2ab897699b7157c2ad8998997304ac9b54ca18d321a6c5b64c63a39e3d2c5a24c518d0239ea3fbc7eb057a0452164c2c90fed2f5e75c8bd71cba3d825fdc55f0ab627aa4e5c55b13952fde2ad855f13cd2e3e1118b8e9357156c2af89aa8b6f156c2db4bf38abe259a5f8c55f13612fbe2af897897db157c4b44bb997720b3a5f3c55d02563e325accb5926952f4e2bd838d0ddd1ed60f987b49777155c4f94b67876629aa58fc9731a9527763c68799225926e62ab8b6692e7198c27947d78ac21f5a444d10f025638422d8c39f022a0b3c16986750fa64982142c88b1112463a034d0dd108e1eec5a384bd1d1a4b840f28068815b26e405641318b6222cc30a85e30c160a1409845df829a1ac42b383df0a4602e22ddc68f0bbe2eea2dad2850dd50f7602a805903b505361ee945c826311042da4125829a04c409245b78abe25ca2dac5b108862c7a135c561171d02b62dd88b30c2a02b42b385b513ba09ac2db8bb785021f2c7e2426b8c2a09ac3264407880e16825c7c57d0b41277600d844313ba2eda2f4c3a922c909ae35b85bb0082132c30a80ad0ace09ac5c786cd17a610c42f492ef13b92f4e3428bed12e2368450249dd8c2a16d434788b30bc619f433b89dc84d7185435990211e2616c4a6740ad8c2a193430a864f09a609ac2dd8b9117ce02b49d6426b8b7618541358bd297db1a1430d8a0f1b4225ea5e9c6150b7616cc5e94beb8abe25ea5f4c4d309a24aaa135c031003e09ac6d34be78b762f8e30a930a97bf18f454e4bdd8c7a260a5edc63d15312f4e2f1928b0bc92eee27e8682977349841694bb7916618542f485e50886356a5c8c61527dd2e3ea418a6a87bf1ac41ef8d92868b4c9c42387bb107a1e941d78345292247825aec5670d2204dc11385230ed2321c2d283a1263e483c0ed4617824e185a4dcc8b30c2a34da30bc9b91971086e5458617151d064e10d83a50aca064c5ae4b8d80620a9a2ddc5bb0deb1bd466d86f514c9094e129863296f705fc0c18b61809a)) (q (ReplayFast.packedGroup 6 0x8d63ae88588327064ca3683790ce208d222ec9f713562cea1facdad02da3172051c6b70266028c31584b10ad20e940d3823307ea0fb422e864904fe3f7c7d88e0d007635d222ec3a50a0611746a190fe88170e741bc83c30815028e35b813307ea18ac05186b7026618ac258823304fe13d229ec08d0122153a27dc01d051513d68358fdf1f6242cc74e886702e206c477c40a38146254c32a43f5826611121f3c72911f1092e2ad843907cd04ce789813282730364118817c826704cc1258139273616cc358868f029a4eb4376862f0dd60f5c29e854316f24f02125c24b0271088e54a8768827304e4111939b0882110ca058bb7053a4eb2111c13904460fd42f444f38d9e2bb21fac1330272088c9cd8e7f28164e6c2208443033600cc15293ac87cf1a141f3883d0d72196486343e78fd225ca09cc13307ea04e411184f3273605342e283e689e73a649cd44a1a94a21249c443f584464e6c09c8e99086216cc3938be30d6e1ae441e883b0f4a1fa43f985830dba12847358b4f09ea0fd42d094fd0c6a0a442b784f289431c9c5f186b9107a1fa43ec87a5273644a421881391d32088c9d6829109e6156c25044f394a229045398be313bd128627984fb2256135433589c9139a1f5c2438291057e4d3c1bf865113e206bc26584a0939b26f44d58b0893932c4c4d589cc8b071c9c5f186b910761fcc41e87e90f4a088c9cd81391d3210c42d9868f0d6e4ff43188b4f052213d42b789c90b06277e72c8a1c8b072e549a28b871736160c5cb49c9973e2cb46048e8313d515be279860f225619ac5d0934f18290fd610483f489eb15bc61884f517822f0c5e39351176926ce0c4934089eb13cc27a8ac5025610e44e449838a8618ba1fdcd150c5d04e61118139273643241fd413982724e6c111868f1cfe4eb41c093fc87f70ea42d9868f1cca18bc9fe9410827304cca2e85b717c61c9c35c883d0fd24e6c218813907f618f474043fb93060fec5034139827218f454d912b15391d7e1d2836b233d1b969b98f33279e385c1af464982de1b921a7c36b28250d1e119836b082108d6246862e84474e6c9858133046a0dac111423582661a3ca26834706d60d3a111c68f0ace16cca05875f1cd62a941118e3d080d088ea658649044608d23afc56728761d7c32584070c5e2e3c2638be48ebf532c3248d830ca11926a638411079203642698144869f1a3c9cd8af522521d7c732834f225e4eb21a7c23308210d1e2d9939b0d1e1c0c32480570826480c7918347069e47ea3afd43b1e66048c11195248cc7501c514424b8d6e0102099c1330d6e2bdc1d283a727363a3c020413397c604cc3318af504964e6c4d985b7280e1d7c53949b38266198c125939b15d22aca4d5c12b27e236bc35c46639356198c7898be3273610c44ef883d0d72197c34b8be71365277e3f483fb12d526ae331813313562bd4125939b15d22a4c31e91b50ebe2c0a331cbe30d36198c35c883d0fd204cc4ef8cdb04964e6c2188ae922562f7a331c13313be336c34d8be30d7220f43f4939b086213cc33190b895d30c4438187830ca11d7e2d993ad0ebe18bc1888cc919120f1c71b49df97c61a6c35c883d0f1e521c3f4897521ce25c23eac12b24a6521a280d3e1160d04e658f9407165904ce28081330ace03ec96191070a461f52099c50104964f7c0a287bd0c9604e40998d5b0bc9272e6bc89af8b021bc23eac1390a21140612586b728164e6c2208443028a2edc8b687bd0a023c4c347875f26124eb23afc5b32996502c3288bcf1cd634a44ef449d8d7220f43c789af0d75098e1d5927884ab445c79f424b893a1adc12a8ae927363a641f182a90862502c5f185c10faa3ad442a83731b1a1ae441e87e9049637d4028805704c5092e4e58b412256092a131cfcb1fea3b9c02282391bce3a1c13180dd0ebd37d689490c9088e13ac6fa423b849608ec22b82c8893b2ba49cd82551d322eac35b83e308622f8c3ea8eb506e64ccc7158b4f21ee4d64743905b093a1aea75ad3ad273611042d982551b9e0a74a058bb69d3f1b7416b4e99aac2015c1004ae98b8a09549d6829f04aa4e6c9d6829b07cf2ba41f34ab58abe12921f3c3e72665095678982548583192ca3a8ab484ab4e6c2188be304aa3a3c85e86b9107a1fa41608e818b6e2c7c6e64ab38c7a281a182c305156613ac1c485508583095431e89fd140e534c4b34255a8164e6c22084430582095419483a92a510b069cd8443088216cca05868f04aa1a0433d83290c5e124406b93c10c61095635b8e992736110c2d9940b0d1e0b0412a828126390b0635b8e9927360dcc2d9868f1d020b0274cd39b1d1f171473f49af935e4ffc1d8497392e62082742c2b31d411cde2af8f3e85830f8c9cd94211d1e417416080950e6d3a0627e931c84ab363412a496f8abe25ba73fd3331cd61944a2b945e9cd743dc9994b278c7a2aba52ecbbb164e2fdc52e8bf0957b18f455e4e678d2a1b3435d8e618c723982732ccc92759398e30a88c49cc318f4506466783de199a036d51d00da4b6a72ed3ad26660a9c06b945e9c8b34ec88192da91370884ab8820307d10ac604582b11135261e0b994e4930b1abc6a64983930a261c87389828dd31ba458c4191853e39140c84e55822a067a728c291090e4a02185c0c306160bdc5dc4dc189c6) (ReplayFast.packedGroup 6 0x54cc2c2814706420d3c4c4898d0d6608922c2c65b015a54cc21d85c30d22154c98f44f38abe18e405689a30762475441e880f09e6051c2e885b90b4e1acc59f44f38876265a109c65b027e02b409982130f7a196c0568639069e17ec2188583024e32f4a99940709e625ca109c6630cb504fe32d813f0426157c2ab85b70d6225dc1f5c69109c634245e94213827e18e432d80ad0b0904fe109865b015a18e447c905304b20fac154813f0abe156c439887d111218e443e855f0cb602b435f883d101e17444bf88311cb122262af843108760ffc65e8127208e276243ec55f12d921ce5fd89bb10fa220434a8e59075e220c38382db052e52f43d080eb237212f40f28724827f18e405694070bf6160c21881270cc632f45d5813e8cc718e405685fb087e37322c2c00902661adc2fd843b06f5084e1f588f90cb602b4099858512d2198c1d883df22ca15ec10946638cb602b450b86d111cd16161548639015a259c2c2855f10ea21cc4d191d5075e220c42394bd0f421eec25e81e523c203ac92a45858c7202b433143eb80120ea432d83eb12de1ac4444865b015a54cc31c85850bf610fc503496f815a18e4a99896f0da22fcc4b9d533280e45d435d496f930236f456043eb80120ea432d80ad07d61ac444489698c72336c2fd843f14390fae05683eb0d2228a431c94070aa61b7a1f5c63919b6501c1f585fa92cf264c6de8b0e91f3002432d8a3d0da202b44b788e78c7242e2464c14d16321baa444c6912a5219b2429c5eb0c552126a4f8d0c8ff35474a6f89848cb704cc00486390cb6187452787f399621adc1e78a2f0c2a29ac36687cf8d0a20843db94c925c1196e3f9865b0b6e157c2ab896b12ee1a6c3e794968cb718e4a0385fb0876196c66f83588cb7002409986b70cb51fce0998bed0f7b18e42fd843b280e37ca32dc37b16c917ee34285fb0cb619649f246018c0210ec714475f8c7a262a2dcc55f133d16c609585828b0b156c7024583919219643328f148adf148c9b0916d12c506b636681ac8a7b1a2c70f45038d9e3372280c687230102e655880b889eb018c6d3449d818216c21fcc5590ff10a0e076828287a3157444443cb8a7a33aa1b3c36719ad0eee07a8d5c842721aca218b5e832710ec0a340a388e2347a004c13300120c3405193f50ad20e9435b821303261b7c1e58b1b0cde0f447968b5a861b18545a4864f06220c3418a864d1ade0f4437686f10cf619bc1dd85851ace38ea1e7c8b30c2a1cec25840a38012028c099824d8d6e084e8f68311260a4fbc5e784d11a52363a051c009079a002427a93df0012028c1e7849d049a1404109800902661adc2db850304ba0fe2281ca011412259c4448a06814704cc9ef80090d6e028a280d3df0426002428083cf093a285434d8d491439140635b8009049a04cc1e544f585ea505c6d28315179d127620081450b02171a051c0a30de10fe61e58b1b1a620ff42b743cb96361bb4378866f0af618ac71d424d8d6e002409981928427002409986b727be064c1098b1b049a459469883f9139509360998bf703a625e453b888914d908664d88b6911122db20e9c9c113562e620c9d3df078e1bc4a0b80a38afe16045ad400980122e44051413fa62a1aea004c0a3027e3d1c338822d07460c440e992030012532c14d83cb1b9104fe09f81930432028c16a8bfb149a25fc539888914f908a62ad824c8327028c0c98228869f0a7cab08e991c82006c65e93110cfe395499c424d8c72402a114c0a30e0622d48f681d306220e8c09986b704660d3c90194df05ee1944327824d17d218ac0be85b90b2a1b7c337822887d710fc596413f827e28a2091c36b02450866051831107ed04fe0518b91027d00267a385690746086400483f7059e0bdc8e683eb229254fa09fc0a3042604fc0c9c1d306220e8c0c9800907560bdc1e594bd1b9215b42688d4e827f04fc16ac6911c3504fe18883a3069e336c188813307ee475441e86850c7214046dd813e842704cc51141938ad208b41d181d32406104c1d591cd2292084a051c0a303260b5424e80ad2a66284a24ec2d5145111860a48e390d750b560c980a305aa1184056940f20c218e46de896688c30b54a0780a3032627f405691d5107a1b346f6896885ab028c09980ad08c1064e0998a8b014604cc16a8193281e02b43de419389ea064a112c5b9167d064e24e88e70d660dac112875f0246064c722449d893a1acc34892db0ace50ec8858d3a893b262c2af80ad153e26ac56e42d581460b54a07849c85ab04cc05182d509eb02b434a86cd0c7a2fbc35d449d815a04cc3de43f5878209ea16ac6b70c562b4c57780ad15ca38c422b836b20e9028e0518e63026613d42c183f51cc2475416a849d107a20ec218880f1cce297428185d889eb11845398a13151628ec514843f09ea1f5ea00949c88c3398436691d5107a1ef43eb906108c228723ebc9fd140e156c80547bd94da156c733475d9b7e11c47e7449d8ace1a54366852326c21444093849c87eb148c1fa472990a60aea324d4070ab62a6a051c1330d6e12c4051458394262a2ca998a28814704cc0518a8b151e28ec5149221171115be3158fd48a9f3b7c59d40a3814604cc73091d51076148c1fa82d51cce29745f58f810a07157c43343f5826e0e0c1fa87bc89eb284c5458f4d1451))) (q (q (ReplayFast.packedGroup 6 0x1b4456045338d0e156c651450386424c1a279c4d70d461dd2253c4d10ca10f5e19083d7260d12863588c7d0cd90f2e34391ba853b0a741e5445d95962fa2213c61507f7231425843eb81fe00921e5c565261e0f2a051c0a31a550c360188df8832b0c340ca43d183360f3c00483a50ad208b43e983dd0b7e4b7a1e7c5c106f50eb6a998ab686f709b40044365846610042b7814486c310c42ea43599cee17dc751434fa13217dc8064273aa3a537c13943498b52361a186c2a51aa9066e2e0819a860b10f430742e38d9a0a163678a8484c34db4416880c83a71a6c1a4806c833701b412b81d3033618e4829861d0fe5066e0cd863900da095c7c08e631449066e31c806d04ae11842af8cdb03360a144d141d383a6187452781d300da18549f7826c83a7074c2af863900da095c23041d38d6e074c130861d06f60c344bf426184c201b412b955484c3074c4ca89a3061a074c4d189910d3618e413082858d2201b412b8f8108c2267c6e083b084c335244cc41d3833618744b8419b80da095c31c91d5107a203c2ec843b20a6265a09fc57122a206a4a88406d84c204fc099806d17ee2eec0cd8d370d620faa0cdc13f026601b42af888904c202b44f686990d722fdc1428691111a2eec0cd93fc80db04cc09f8261015a01b4a0382e3060a1a6435d86cf0da20d3c2c1882b024e0d640e9895b0bbe30120e9c6b1015a04fc09988bb07d6074a1acd4070b624154439434f96762cd445d8b0a860b02b4a0386851832254459786b10b0616e4093812b1802148ca1182310ace24d428886eb1822169426a84310ada1b3c28184cb035e129a171c0ad280e27b44fb86990d761b3c36889f311762702130c261060a0024099813f05c60d3c415855f194201b41b083590c2a22cc1b285c50e762fe430d90a30d9e30721b2c68520aa303410d92db206638ca1acc133001204fc1ac88310d9e049c1b293df0b8a30145908e2086cb16c482a887c86c3328435b8b750b8a2dc436783cf0d750d3e2af8133027e3284004806d1832171460886cf1ded0c1617182610abe04cc004813f194201b459d85c5166a1b3c82442e384c2157c099813f111201b436682e321461b34a0386150f9e2db2171c6cd280e18543e78afe84c304cc09f8889133a26c41308133027e2eec5fb9423024e35fa130c13f026626c44f68ca100da46d44fb82e313820c1413089f6860b04fc09983590d9e32244f942e386361a143688d7b075a072c89f8821215e01148ff80eb0f3642a41a042618d6e0f3a10cc67d07f501b6036813304321614279806d015a475441e87fb04321b5431e813f026616146b18ae50ebe4594291819b0486136c2b88533090e18bc33e8b531269066e291856709c6066c9b08acf24de0c1210cc133027e01b410c82610c7a02b436a813f001204cc17185e9069e089459d8c19063a1a6478a86b9024e20f4a118fc50f4a1fec61084d50cfa062429c837f090e0a4431a434f844a27da171c0ad0daa04fc099875f044a1172130cabd044a2eba10cc69500da02b435c88470f7620ec87086d50c7a0864130856705c6148c25042e3826604fc5d182e30ae22ea42918b5885c704fc09989210d2a1ae441e87fb0daa148c5ac8ba909b614cc243862f0cfa2d4c7e242859076438441e87a5133a27b44e0865713ae52940c38a4313e5098634a806d015a1ae442387bb1076438436a863d043204fc09981d3075e220ca5291e10f42079407582e1097a0a142d38b2f165231bc3844219815a04fc004813313a22f345638b15044a16145ea8b81063a1a6478a86b907a2049c41e8bc50ff6508c7e28bd109aa0d82036c219026604fc444863d0ace01b41a78a9f155e2b9429182610c2a302c30d8aef1afe4b6c3268127206643dc28842619ac6233409394231642090c679857104c101b621382e30c2a04cc277813f0d6e0f3c82a821b16b201b2171c427026604fc32d836505c5169e41e88470f1e1e943dd873486cb0d9430a90dd108e1eec2a7d4c907e10b8e5b682e31c45109e0998009027e328432d86d50d7220f43d287fb0e3a21a40048133027e328435c883d0f4a1e3c2a785c50b4e20dc2138189119a2cd22d3c78f19421b4c3428b0b17522e8c76f831b09b6049c4178fc50b4e0fea434caff16da2dd45a285c5063a2dc426d81890a720dfc2438d328e3b159c099836510d252f41048a4885c7211c3dd883d0f4a1e3c57f8735168908f67278630843304cc09f86d50c7a22243af865b047a0eec30a8ca104320b8c35b86bd107a1e3c3d283cf0a9f2ebc213854e85c7086465086bd108e193c3dd82e2847b1d7c099813f0daa0eec65086b9108e1eec41d8799107a1e9410c81d3075a4364a0a83f307e208f4106871c88bb117460641d383a62c2a10ccaff04322d123afc13f02661d7c5a68a9f10562b92444c009026604fc52b487d86b2160c367812710e74d2c6104831827e04cc4668bf10b051ef619082128b63501c60685b11675198ea698b688cb704fc099897887770eec2e1c67f26210dee1bd8bbe8b730f7c35886eb28ba15fc56a458586420eee100956126724c1c1fb83bb003607f40cf9525262215e42468b5489e7321467942258d620f7c9ef88c884274c1c7bc83f6828f0bec383413f827e196c642865b027e0c8431c80ad0426157c2ab85b709e6) (ReplayFast.packedGroup 6 0x7cc0df840b0c5e12342d843138dae3eb435d42898d420cfc99b8826845f02b483041a18a4a44f20c0d4fd21ee1672082d2030bc2192c20793ad224a09140698829033a37ea066c0cd0f6a18a40998a6881d31eec3cb87ab0e6903362bd87b50c52010431186150122178408280cd16462c9434a80e9132e157c66f8bdb0d7503363da862914d21a2c08287b50bba178412b8cdf0af618a402086230c2a033441e878f03420cd423c812700ee32f45758313104204ac0c041a18f6a17842bd86290082188c3478267073e0a249fe897728d2000a074c26904ce0e7c98382890652123c07441818c7a2b32082ca3f020a095c2bd87b50c52188c30a91cf0f2e211c0668a68820b15ec3da8629008218543478b23164a265c2af940717b604141d192030dbe166498241058f6a188c2ee857b164a18a459186150082265c2af8b05280e2f6c23c868f1622220c1048181275a256c2b0829123ea15ec3da800304ae01dc314804112ee51a430a8623019a20f43c781a10f4a041458e8b11160a26cc4cb41058af61ed430a86230006033441e87fb0f1e18a402083ff00ee25dca348257090e0cbc8e781050cd644845c541a1964a473c5c941058af61ed43148041000601dc4bb868f1656047c2698104823f047c0c0c6df0586384a08fcf0d0122548c14d818081d3000c03b87b50af618a4020897701221a3c074811f275a50a416186df0b3243fc2698181a6e20362066c6b923aa033208fc07716561942074c091000601dc134848b0649033634b8bfc80ef000c447826f299a124403b80c501ae19441b5831680ef16cc31880d70af61ed4314804106be385c03b939d054e2bd42918c9280ef26044a240038af61ed431480410c464d7430a81a1023e095c2f085dd045e03348b88f5d04de124406b80c5095246bc318829123e64e7402c8981072a0c6400180770c0a2aac54c8eef15b101de9ae860507fe0c4c7f5863d012a501c03b8b2480070dd4020868f06e61944a1d93b70aa6000c0c08de880070c4c0018bd70da6394c6cc954301d24b5438785f70e7e126472d8ec3249e315a189cbdd280e278a0c0c5ff019637ec0b288df067625aa066c7b50c5203340c08372819b0aa43da811f0bc215ec311935d019a0c4c8d78f49165620ac27e4313819a1ed4314857b0082188c34780c301820314248802f052a559c35a8f44852b0e7c14f8ef0845f1ed408f85e10af6188c9ae8629072e0314248888f05520c4c11780cd080a49443bb829509fb415c7fa90591bce40d401e82dd08e25342202c629019a0aa40208405116a3d2414a905720b6126474344058c0a2d8c5ff8bbd076621b2117c373045e480a1cbc7b5023e17742f082570af6068431480410c464d748d79261072e45c4137849101ae18c414891f3273a01644c083950632101432882fb276e13f43e7897c880b308c20244fd95ae2c8c4f0809500ed10163028ad716461a2c2ef4397823e1ed48d785e10c464d74314818106e60e5c3028a68872f1ed42bd862900824984347864b106a4eb4a149125052a13dc82e418186220e8c9018cad0ca1047e2bd87b50c520104311935d02664e6ca2f90f7018a4b0c976811f1d321c0c1b9829512de417c7fa90591bce3a1c0718c58823f4e6c2bd87b50c52517c06292c3275a16cc311868f072e39741288af5023e1ad469c411fa8be0354a7e931d09fa13fc08f8181080a0dca1cbd39b0af61ed4314804128be031497680d708420684311935d072e016c78681330c52188c18b823312d1260606280d7073a3caa1cbc0c501ae0e5c79541a18c520104311868f12ee16cc9cd945f08424eb406b80d50342437c35a8c8c92ef17744bb81a1005e3d240d141a189224c440d04977a2e24bbc81d849087d715842a383eb0b411ed63da864c8a9327144f789fb0a92274a3dac4bf0b664a844bb945f0ac2134c9ab956b10d61ed46b74977812216cc4bb956b0b8d01ee072807a92ef12fc950857d28bd25ce52d8a4b075e2a422bdd3ad12e616cc4b386ed0d521bc4358868f12ee19444c083730b1615ec88d91712999260632886ed0d621bc42c7859312c525de15e91710af653324b9c5b30de2131c2f3857b28bd25be7fe906f270a42024b4ca8d14d225f45c18a7a92cf256c2f3916d258a19424add25100fe1942436cde720ae416c81a886d1fe92546033808909661f12490c2391b42552247cc6271189239e3598afa88c302b423040218ad200841368041267e225c1d2917126661bc42e294cc804309b431488c900424a840e6915e91934e7c32748bb9cf6161a446c6231189222612e929e90fb35f488c48738d163b42434c1371b6a089c96b4831826e549a416c0c301820f82008c7330f82145c25c80110a3116d601e80752a8603947c841f783ee07e46d9442b885616d2415c8af145520366ed903108e240b23f9ccf10a191f3e6cc86d308ea394a3afce8b1ab211c4744475d80c2019c6f5473b897a12ec839471da5061baa233c46720e11c263ae8fcc8dcb02b43d042d3a64a479416946d398e63da46398e571d7d196e2d9893a85134f3c14494d901862ee21c9d3cf27160e4a140c5670a462edc14084410a1117a62ae8cb884ab18f42ae90e7087209522efc07913c116e63458a228b631b9435989a88b0b04ac538458395c204ac4c7456f8d9a)) (q (ReplayFast.packedGroup 6 0x371c7f78f8b0f8e0fbc3ac8216806f000406881a7071a3fd409080c1033a0e447f68097200207c408b8ffd095e036c01b8fef01f6371c03085b1198900de00080d1034e0484060819d07223fb4043838d1fea0b9404b900103e2036c01b8dc701f23e2c07788a2806f045c7fe8097200212bc23980371a1d034623980d11cda04747c580f91b8e3ffc0d5815f1e5e0854a8080ff1ed90856141874281ff03fc7f780f91b8e11cc39288508357025c800800103d607bc0f88f6d1e5e3fd41ab9378823b025c80081e501b60844077c0972002045c7fe84730469034608b8ffd012e4004257800108e603c407a80f31b8e3fbc7c5806101a21f8c7fa83ef042a17343a940d181e63e2c07880db1e5e0c043ab87130e2d025e0008473022e036c0778f8b0646025c7fb811d1b8e16d438a87590422034473680971fee101408b861f1ff9034604b8ff7022e03bc7c58ffd0182034427f411d812e0d7c7fb4097800203bc7c58323022e3ff406d811d1b8e03ec07880511fde39b40418fff24fe3fe403384ad035618840b78ed503a200fc39280970e361ce4405462181de3e2c08e8dc700a203c47368fff035611cc4b841ab834e06ac0d88f6d1daa14146d84515892a10847fd432383c607847fa87e31e5d03460d880d084a31f247b6411d81de3e2c08e8f2f03c201c40308001022e3ff406d927f1ff212b428a80f51fde188438989b51fda09441918089010a3fec7b6812100090c8e03880ef1f1649fc7fc851501ea3fbc030811d1e5e078408b8ffd095a18843898298823b01c403080ef1f16000423981171ffa036c06087e3023a054c7fa8323048e3b5401c927f00ea3fe438784ad0a2a03d40028fef1ff60224663424782b63ffa077c0ef1fee02f406280c30fe23fbc06087811cda03e46e380010cf61a0423981171ffa338c3c5870f0ede12547fd8421031e3db41238851035e3b5408c805b0066191c1288fc126fe3fb2123c001018602f415482b3055a3f047f6824700ba0ca415340ef818a030c060878101dd1c96000867f0cf61a040618ce305520ab46468fec8e2f371c310c47300f5187e24986ba81a3034476a400180023ffa1afc0f101df03bc7364001822e3ff430f8e6d0002001e24c8ff68003188407c8f8b01f63fbc30f8e6d022e3ff40038ff90002036c0628051092a3fec210818f088e3db428281df1daa0d7c80246218002187c08b80bd018a030c28a8f8b0fe2194228ace6d1b8e045c7fe85b10eae12647fb8643092a3db428a8ffa8c3f11cc07880f51b8e3fbc3e181171ffa001c7fc84ad08e6036c95345cd87560fbc6638411124d10160788dc71ff211cc06d803d00ea1c643f281171ffa12b423980db099d0a660059004800f000423981171ffa0314671927f1fee001c80187251cda03c407a8dc71fde4b7438b8493103e3fec9ae85eb0c3e18842e680ad03363f0404c840481df045c24c8ffc800f0a649414001a002001c7fc800101de39b20aac1551e5d16c6239828281df40140778fef01f6371c07f8f8b08e6045c7fe88590fc20a0e389878a81df020c03381171ffa11cc17080ef05061f847c5871301f216c2000d001022e3ff4257847301b6133c0798f8b01e2371c08b8ffd08e6036c3b68000800f001c39a8e6d0edb03d43b64735a002001c39a8dc701f61db67f7873985c2401239ac1171ffa12bc23980db254e11cc3c54007822e3ff480084af0e4a39b407880f501e63fbc39a8dc71f16045c7fe847301b6000603087e10fbe1c4c003800100e91cd62398117193e3ff2392c1171ffa1c4624a86bba2163fea239cfff08e6031435d92731fed1b4e0d8918d25a11aee08b8ffd08f6371c0788637893239b227fc4931ff511ce08b8ffd01b6362c7fc80fb01e203e403384ad08da11cc7f78e6d1f163fdc801808309fe45ec80282e10e4a07842efc1631e5d13fe02884951ff6108427f84470a0a3b5227fc449019e17847e0411789fe4012068c1a703563db408b80d08b0700440ad8f2e89ff03f46e380f71cda00dc06d84ff0bbe507c03a85df1ff212ec31b900102063fbc17080fd1b8e018407b8e6d010604047c580db0e1e160c40581df1ed9177e27f8ff701ee177c736463782023e2c0f280f71cda03f46e384bd02063fbc27f8ff700c2364438985b1283e177e88585dd892e3fea2d8c78b1b8d160e388917b0e1e13fc7fb81031fde0b8407e8dc700c203dc736808302023e2c06d8583198e202c7fa81e11e5e125c7fd8547294e06940d38637071f0e3c7f64583897612dc7fc944f1ff513fe7ff84631ff212ec0818fef05c203f407b8e6d01b613fc0418dc7006e367227fc1011f16079427ec58f20010a760cc8c9081370e9c16b82cf01360a72261c6ab0d8902de6018ba5016e2cc2254c7ed18551236887878d2282470497c8e512605122e2b39526881f1a243b6440b81aa15fc5d84405804254721ffc6cd20290fd6072918e87834ecc31543978bc211121c9cb67145d0d7e0d7810b010a019c25d82e101761ce4657818c864b130c4ed4315810e4a72091c5831545004e192937305463ccc1ce83c100260d7c18a802502450d7e3288cef081d0c961fa8013078212341924013873a4dcc152832125b60e4c1e0862f06d6004a192c36b0b6106fe1b5839d267e16cc1908fc91e660f04922840d062a) (q (ReplayFast.packedGroup 6 0x25c23e807a812f00e403882d900423fdc01b8209000202ac7fc84c121ea00ac06c809702f502ae05580111ff612d422892d51c3201ea04bc0111ff607eca5b818c809702ac0108ed500723fdc02380111ff6012c79780971b8e03447fc941f0315034616c8001098243d401592ab1fea0bb4802409780960442045c1631ffd012e0108ed525a2025c6e3804b0115025e88a8715015600e47fb91fd00f7025c80140398412008401c916d02f500e60088ffb006e12d40f2808900423b548b68dc70072039406e8f6d00f614a40d28d9d200a0bb4173838f1fe901ee2318ff900f645b46e380d12006025c0088ffb083645b46e380e500c200dc25a81e50112122204bd00505c2025a068c47701a103766e380211daa00447fd80370a62271a03dc07b1ffe03fc06e803703ca008476a803901ca471c03a40ff841203fc530407b80423b540d381b10f0639b201bcfff200201ec01b84fd000e362c045d2491cd900de800858f00423b5480081191b8e00e407280750e2600dc03d8ff9000e39b402b808b1e5e07840a8408ba00200dc0038e6d00ae022c530807b1ff200447fd84b30836008476a81191b8e00e407280750e1e1f0422d86a30e26019c0448ce319c233940a881df0646078c7b68ff502364de41ae900523f617cc01982370de6043408792430a3905460088ffb0966019c04482991fde401418a93a91fd904660b3803681c7037c0728ddd1cd900de7fb8011006e3fea03dc0111ff649fc7fb80378b1e010a008d10b006e39b403d8f8b000e00447ff40dd82c6371a01bc07b1f1606bc7fb81571ffa03b401b84c5098e3fe4800815108da079410881a7116a046201bc0e3006e3ffc67180dd1b8e22d46d683a70b121b7a06ec1571ffa06bc7fb95430e2a1d642568067006e01ec7c580ed0122008476a800101ba036416c81c31eda151c0c78587005e007c21781ab1045070e04281df03520fd201bc07b1f16055c7fe80ed035e3fdc80081e502a208440d388b51b8e11ec01b415181c606bc7fb87570e26550c6e391b7200204740a8407b9ffe166c7fe80e31ffe01ec7ff81c3035e3fdc0dd8dc72a861c3c39985190b2240020e1c0211daa042403d41bb82ea3ffa0d7c1af1cda001c0abcfff2216055a0d7c0570002027c95d8421256e111a0d5d311014106360108ed503ea07ec1288f8a831748c403a41838ace1112071d10b1ff1001e7fe800701c6059e00092c281c73ff40718dc702ce1e2c38c84950fca3fec8858ff9095a133a0b3cffd0e22362a0abc0110b363e2a07fcf2f0042118c0bf8ff90b1e50da025c1e100423b5406f86d280233fe40008ce302ae00446e3858f200203fc736804b01421f4c45a401182ae3fe40108ed5000201c407281670e1e1c543ac8183034e06c473694a10f06254c2a3941f2002004479781fb25924de46b7829f073e0f4a0c1c58f0422079480041678042275476a41579ff208240108ed51eda042c0d481df02ae371c01c80e502ce1d5c3aa87130e8201d40c6815f283d059e1048ff902ae371c07280211daa3db40ef81a90421055e7b680210002163c800859502ae39b40258cab013d057e29490f682b703ac91a40ff82b603fc7c5415b810612e403380211daa00040f280df0362463c10882d90eae35bc8d281fb1e5e145c9ed415780423b5401f80830972019c08581eb035e3ffc2cd8f8b01be190c6cd918f0eaa0aa416c8741031a493c2948375052609bc5c68fec82ab3cbc090c1090a31047628b81118bbe3ffa077c495088e015c73640dd80423b5410181f903fe3cbc7c58f6d03520c02029d36710ad010e2498ffc80433ffc0218021240e3fda010c0211cda014c2ee40978c963fba029d10b008500860008021252d010e0298ffd00863fdc28280431fee008400092ed2052145473640538042014c7fb850510a9014e2cd8f8b0b1e40040b78dc701ca3fe4238803d00ea160c387404381de008667180211cda00040298cc28043025c7b681c300423fdc2b48fff0a0a010a04bc0dd1f16025c6e380211fee190c3ab8713234a1e2c08e8fff0a0a163c814900102b6107c7978ff90222146208ed43124fe362a06ec097034e06ec10e822d1eda055406e80ff8b363ffa06ecdc701ba01840418ffd023a03fc25684ab0d763fe208ecffd1b8e1c3c24a878b1ff6442c6c540ff83ce1ccc39f880b232e062c16c83b7066e0dd41f08ff4812f00847fb800102de055c0b380fe80874cfc22240218042037406f80971b8d00867ff82471e5e05bc02181a71b8e12647fe859b1f1607841808d9b0eae1c4c8fe90030c9600847f74119806e371a077c00101dd045e18d89dd27fd03fe961818281df4a5c31b402185520ab41598fed00423f02068c4631ff1025e0b38f8a80f7057c7974001800239b40788dc7012e40040688f8b022e3ff4239803783ba01ea000c1171ffa12647fb8001022e3ff40628495006d034606080c3018a1e047368001022e3ff424c84951fee00dea2f8ffa8003045c7fe852901a200dc7b680ef1cda06bc76a800100b6001a000c0010a52034401b8f6d01de39b40d78ed50232025c435926881df025c0008529006e21ac7b680d1034e03cc7c581a91daa0464652403781a2069c08b8ffd012e40042578001018204841c6819d1fea0e440f88fed006e39b407880f501e6) (ReplayFast.packedGroup 6 0xd604f868f01ba4ff429480a5000a51bc02387270d0a16cc001805b00ba178c0e680410c2a11e4027805900aa095c05b803500360074a6584692816132c26993ad2666225c06680e30b1e03bc0b286b9107a210c3e880ff07da0e741a382a7020a1ad419580d305b21a0c06484d503d204440728d971b7202a43aa87412a023dd41838d9e81cb07a408580e50be6115c4d68355137903967b7848520363e3c79880e51bbd042e08585f7021904464e1899f264627e2086c485060e3e6a085c0a90eb6201c08586450bee47bc242410b897a12ec84b904d2582121207fc3a906e60e241c2949b06d103be20883a9071236a4a0f875d20da1d7c6fd8f7d05d61cec04180df231d038e2b0859f02fa06142be80d902a60a8c1b583a881bb16cc0018005003e532ca324047813e000c0e6800528de2a342d9805b00ba178c05280410c2a013c02c8055016e007c00d94cb08d21a3c9d693330ca2124426593fd203a225c06e80471bf60e2408283a8808f2b0c4f489ef008e381a052c05b0006007c2d9800529961a3c9d69333092215ec44b93fc813f16cc00294cb013e4eb432884d30b2626dc378409f8b66000c05b81cd000a532ca05868f00820294269859b0b26166488093ad2ae208cc06c82a30751016e0028651000616cc2f3805700b60734002946f026600742f280b70036532c234868f1cd64eb42b093fd01c6027c1e085c50081027e4be809f071239240ce40e38d1e16cc2f38e6b27fa4eb42698003039a001405b94cb2816164c4db86f10082038c1518ad081c708cc1d440b7800a000c13485b30bce015c168829b0266073416b894908621a3c3e98dcf158651bc54685e50c2a007c8148f490036532c234940b014a132c26980d92666088405b809f274e033422b848114e1027e04f8e52800716cc4b3800281bb2b5c4f0809517c203746898b22804b157ca464003800a000c01285950ca102960028650804b1a3c36f80050b66532c9d693330ca2029434786df275a009416191f2804b000c2d98e0f0a463c8a001c5b3000a532c001807701de0094a8789b7275901de2cc8650804b000c00285b32996502c34786df01de543c2ce93ad00ee00940718e0f0a9a21ac27582451e45038e99980e3275901de002946f01de16749d693cf2666000ca14807728524eb41518e0f1b06111c07f40ef800600142c986508007001400185a5275a4ccc269859f0b66532ca0580ef091e15f406c9429054203fc140844681ff16cc8f985e681df4ccc9d6868f0dbe038e2d980a59cd612442f382c3111d000e052800528de16cca6585690ac2159c9d693330ca22f3c9e794a10922162c0178003281616cc22e865b02f9000ea0885e70c521a3c8b88977023e000a002d3330b661a3c0028311111e029431486232abe038c9d6801d00363324009839d28764ff42768077078e4ee2071d3330622223c2d9940b0d1e188c325955f01c63c8c2b394f5080e01dc263857d06f1001699985b328ea0014052864b275a038c2f38421088e459415f913b26c9038e9d68b2b23e502963da9332800b16cc002947126150016999910b000a03bc347849b039a006c2d994750c46192caaf93ad12ce4c44052913b28ae0c5c07180db0ac24ff41f582c10b420e041c2856d0a8603343418d110d261ad449d83370f9e03fc2f086051bd217fc41c816503c6084446f8757234a479c4258e1d1ac903fe09985e7151a2b0c4f789e90862011c3f340efa6661714071819128ad001600e93330b6651d434780ef1cca4eb43e982bf000a4ff420580e281df16cc2f38b2b1cc900160e6801b003a4ccc2d982fb0d1e35ac002805100b6110c2f281330c9639949d682bf27fa1b7c07194fd0346035416980cd01de03fc3e7859704ca05744b98c3881ff27d42a440ef93de304c5988c03174a062424640e38b661244a2f888f1656179a06ec01b005e4bbc79140d191924eb2055d45b28dd027e5468a7b08ae29a204bca1513fe097451b408b95e22a2a03dd509199901d633a83870dbd012e2de8b7f0eed011e4f7845713c1010e883801b009a33dc0bf4039875e1b9201bc565053900869b688170f2e0cbc332834c802306cc41940078ad201b2000c001296a3822000c00103763e2a000c0211daa000401b81e500723ff400380ed1cda010c7fb92ed034e08443ab91a500223fe40238154802300e47fe80071cda010c7fb800125da015c05083a700223fec20f80ef27561122023c0391ff2011c0458d8a808f00447fd841b0e2646dc01c8ffd01da008476a8459012e28b46e3404380223fec021803980f6012c0088ffb00723fdc0108ed5008e00dc0f284971cda027c7fc80e312a246dc389843900ea52bc04b8dc6813f000467190f5003e027c6b4889080f7008476a80391fee011c01b80111ff602ac7b6810b035214c403d812e81573ffc01c8ff700223fec67184971cda034407280eb1b8e3fbc27b82cb015503467ff80d11e5e058c7ff85950096008476a80391fee011c0088ffb006e12d40f2856d0112371c03083f50f8a069c3898e1700ea152ca0f84e921e9034602580211daa00e47fb804700223fec01b84b503ca022400081092152125c8d181a71cda145c7fc8f1921e902ae0e2870480f71cc43c3404b8002012c03d8dc7012e54347fc4097823a00da03dc0391fee))))) (q (q (q (ReplayFast.packedGroup 6 0x2140448d711002218c40187ab0ae2136c2ac80790466021c1cf8245022235b4123d3ed121108761cf8916842b08cc495404b842a200410e804a842b07140548247110d012e11981c50f52085414f804a84c72dfc2de4247810a02246b88884843b4fb403c41c581a6091c0e28925073e087403c4247838a02a412380d31129091e0e28079048e034c9af812704c5091e06981c5010a020c4a682470f521d3c141c7b1120d091e0e28246850302240418639087e3e1c3ed8ab484eb1a1c15741c580f21a340548233010a020c0e288790ac24c7c48888f11aae1ea43a787b112524d7c093855f0371071603c81c5073e08762b0926c838b1b3403c80a9038a21dc001891f12264b2c20488ca838b021404393410f521d3c3d3881104ea1e9c4088079043a4b2c0e288f284eb01e405482750006222c96581c510f509d604280830f62000c03c80a90a4e2d6445b421d8006240210ac0a9046602140438877268221e203cc21d12ba034c4b286cd0006258434380a91126021c482821511d2097403c4215920a08544a58691043a25742b0800312c202a44498085010e4c7c491855f16ed085610e895d01a62594366800312c202a44498085010624143b582150c7623a210ec0a91126021404185290ab209d44018751037206dc093820904fa08744a5427d8ace4d94291848b1f8a1e0c87b859f1abe316a13ac0850112255426d826b8aae14e2054c0a911a1099673785f71d29098e10b890684a34be44a342479aae241a122c9111aae23c2120c7dd0f5102a6a7082330152227a11ac83711d902a629380a9265507162e988ca8153020c04383a127da1da46c0856d048208d448a8913038a1aac05486c5123e185421e874484830214044808711b6237447088d911ae355c35387a923be200447592f901a6238a0e2c3a11226245c042808311960f9422b8ea1038a3e1211ac085010e379412e8003118508ce468822d8a4e010a10ec7b11209085e99d8d5681c7232c04180e3042e39cc2f68e7881c7232c04180e2842f020c2f785f11d4907ae0cc8565074a02040428089010650ec37d86751952315426381eb01ea03dc3284215810a020c3d8876b0e8e47046ab89230c723d244b0420d8c3a026a105cb33165a008e711883d0fd2008a101c5f7124107ee1e4877883f3205416741f598ea1b7a028c51100a236da0f8c4e3244d07ae1e1839483d31f5c7a641e79fc63f742368fe480870dc40214107a18242d42388e2480870db4119810712c6042c884836d0085041e11986cb0b3e168c32593d28087158408393d307ce010a0eec6870b710736001826c83971b5482941c381b23e9437641bfa4fa38020ddc0c1258506be3cb9552835351f40d491d083574b3c6f141a5863646fc9ff40d18c5203420d1c65f033b02b435c418f8d16072c6bd86d705f6095c3d5941d059d06167b98184831b080c0be92c30a22143436e8c50831719cc4d2415b83c6056a0c2c63b111105ee31e873682cf034c6d1415d81a6141a0abc555183505562b58830807700ec6ce408f811e0ac20a3c5810dd104c6359813082830e9c6e4413f8aba1f52097c3b31bfd048e35381408217149c9f685a50b3e258c87d8b7b00363652066c3710a4e0e0a04dc09b023e29aa04dca1b019a026c9f68d81145e15b499583a5074e293c50291f704ba048a066c11f14d603345278971013622b44588cdf27da28bc1c98a1b0216297c09594871c16045c3c6878f0416083487087b7104e39c41f884bd05d643b420181228217286c08f80cd149e026c9f68393145e149c53585670216382c9ff82090f1a167c87093e88217026c9f68a2f019a293c08f83930a4e29ac4b881272696298c5308559027d033604d85271436047c535809b19be0db4517831b0d420dc421686cb14c2299c30a862914ca08cc06684131b120f2c26b84db14be0d9453140cd800618e4532409b94d2033412b813314ca362453480cd04ae04cc532863902d629ac036810b149e1a14097811d1076211c41f90e10f76051c51f94a523c2329c2b682fb0136298a0a3ca69019a095c099816b14d6042c097811d108e1eec3de8a4e825f29a40668257026605ac53586950216293c1c98275293e0fdc2588146819b286c53480cd2aaa048e0018a64819b29a430a80ad145e3d2c3c787b707f6185453480ad0216293c09183ab072603345a441238216153c527410b94d2286c0048257024629940978a3f239e1e348e08155015a28bc0858a6b19ce547a0aaca1b2646555c53583cd145d05463428312825f048c532868f14d2286c00482570d0a337c0df8f49145e50ec50285530c7a3cd2091ca691436002412b85c107a205ac0568a6b2646004c51f411f800605aa08ec0ad23a9046e1938608823331ec0cf40d181a24c2a088c18922864d02055d49f0155043618c868281ff03fc327410ba75a4ccc14882630af5041636786d70f562104a4493410ae609041bb40ffa8ea3cf2077c25700d9039677586c31e09038e1ac8eae81bb34bc2388d2481a70efc2e240c996fa409a05bc55b1bc2392c2e940a98c4a130a052c01307a1027e5518ae10246103a02dc12b081d016637787e30d05015618d84f2808f10e413e40359e7a1932002c581029a171a001c5b328160014a65800300b6015402780dd013e00d4552826b1bb1) (ReplayFast.packedGroup 6 0x672052c0d3010701bc3ec8749010a020c05280ab006e3d2405789010f62222a055c7d90f4a02ac05780b2815701bc02e804b0156232c34b86bc814b022404287fb25f213bc02e878f009602a44af8f4b023a2432037c77b00de0294079406f80de22dc12b804b0266022404287fb25f2095c3ec87a500961a1403680af0ab6239405989590c7a0e842b28199104230a436f40f380ba1e3c02588d51e960cbc0d188d681c723bc7a58908810f1e943c78085010e197c1bf832f11dd01be02e8b5d009600241f6916500060ea4037804b033604740ce8c8500f31a644ab406f9c46253a02ec0e300f2017403786910ef6012c041808711aa126c00189010c7603bc15d40e380f201bc053c39f22c901e602e807881031e946ab88a680bb1e946ab88a700de1fec3c7877b020a01740408257066a0cbc093866b197a0294042808904d6238a040c05d020a012c037883f0ff61e3c3bd86850106021c099806d0ad639f404080a70e7a334447140818742020465e8199174e04ec09a8329073200ca02ec105009601bc348805d093601b202ec4310f1e1dec04082570492017419a832f1e96049c18c8111021a110409280e301423d74079856b07420ef40ec819506ce18c2071c04b015a178404480831d4e3ab4748910b119e038c1a985ba824b029446b411180961e3c19786691e961dec4078083010e1cf42ea80ad11ad043605288e4820b01bc1cf95290012211c3dd810504ae170c10941058f1e3d2441f87fb065e3d2c33580a700961a14aaa8639015a329c48640a7810a0224135895880f31e940048085010e23bc9a0883706fa241c47683ab28b901be42387bb0fb21dec02580890106021c03c80a70ab601bc082813311ca18f415c8f3b0945041604480850ff64be43d2878f0ef61d24004808304ae029447188d51e96355c3d8833511ae236430b887080df022404287fb014e4be43d2810504ae01ba082c04b026601b44ac8037016501be3d2878f00de04147a58d57121e3d2448441058f4a0024043890111da43647a488ee80df01bc3fd87a5001202040428087120202a434785b304d2099c7a484eb11de4d04483837f0d620432037c0a7011202143fd92f90f4a1e3c3a480831aae1ec4197831900de25640598037111501be13482671e9202c443b812500dd029e3d2877b0096251c0998257014a237447b8d571e922452052c083010e55ba03cc7d9015e22da009c00907da0a7c3bb803704c50026004804b00f2047400988d280f3002402590dd1149004e1e688a8801322a441e800300121e940098691049e158c03c943b016501e63d2877b0106021c053807880271e943a48013014a041448a8d5711ed04163ec80af8112020c31c9348814b02940254013810a020c48080b3128e1ec40f5888a801320f43fd804b010a022400480b100260f441288958801320f43d2800904ae1e3ca07810500260f3405980af22c9041602583d1121e3d2c48040b39202355c48f40b18ff61e940428089015202cc6ab80b0815f012c05687a50ef6020c04383a300f21cf431d8907015e501a059c7fb0f4a24546ab80a88013002402540b1a5f22462054c085011223dc97c88fc80f3012c05288d91aae2352025c04b046622a2025c04b1132020c04380b10166082403c874d0efe000c46180a78e7a227a03cc8a5014e02140418079116e1ec444f407980f2149c05380a9010a020c2b3859f0ada227c08288bf04fa156481b4105a6be034c093887f11a502ce0538079010a020c05981b7036a15642ae8127117e4d7c45b40b3816222943a591330166095c7a5889e81671d2c89980b1114a029c03c889f290e3d3445b8c7f118502c603c8f710162227c12e88c28163227c02580b104da01e4053804b015202240418c0f06de45746678fd11cd24d7430387050e1224cc2018a6481633dc403c40a7815221ba025c1c50152029c057804b0162221c2aa8880816315642ae893e815f23f42ac8874809701e402586a9014e154c375856d038a1a3405480af263e21dc2ac8918815f01e40548233010a02246ab82170f52049c40087af09aa14ec443892d03661e8c05940a780f2012c35481c50d1a02a40428089010602bc2b3931f0dd615b405388030a6e221c47e89191aae085c3d481270e9e06dc104827c814f02bc03c868d0ace4c7c0e280a9046602143a887ab048a029c6ab883727da23b2053c085010621dc0db81b90412029a057c085011202bc3a58747226645040588079038a02a444388fd127e04ac9ff80b3a7da2432057c1c50152021404180b3015e221c47e87b1127d02ce0548233010a020c43c88f10f6224a2057c0a910de021404480af01634be429c84db127902be03c93ed116e200c3d5804b038a021404180870f6223b486c819111dd012e0e280a9010a0224041804b12be2254057894d25f2200c3a88282815f012c0548895038a257c2ac80850112020c4ab84db0a720fe440182090ea206e4053c12704f9012e00181c5117e01e402581c51aa61a340888215129e156415480a7015e02c405980850112020c34386390502213c08287dd043a129436f843b0ace24ca088c55900f21a3411980850112020c6b887ff0fb60a4c36f8567022224c49a38928822302140448d711002218c2b884db0ab2021c0888d6d22a20eac3bb82468527)) (q (ReplayFast.packedGroup 6 0x27404981c12a1201b40888122829b0374885868f0d1a34fa088c6d90db6089c95c92d681bb026c347869101ba044422284548223037404d868f0d2211d463540dd8c96026c3478691088a01c405080dc81eb347c23e8d42814302843908c42814311bc23b8c40813b044404d868f0d220274632847b2af90276347868d0c561a4404e80a12aee09fc68e40a181361a3c3488c8a813b03d404d868f0ce219bc36d869108ea028422a8613013a015c1788227089647c40188d0107fa09ec6e840a181ea02846a8801f24fa3ea2088c09b029a34f46349249192e3134abb811082d719c46308f96829b185432641418db60dac03d830f061207ec10f840c80f71a3c346826d00f5048e6858d0308fe30f2088c47b1a4903a6074827481df0ecc3cd87b710be44b409183f11ada39c417580eb0aea050a04cc8210dae217c08c406b8d0e1b5c3cb882110be1e6c34e85a900d639c49ff83b3267a35b48ff83ff021e190431f85130221016e2ae805a80ab03bc631400580aa008c0b5819d107a00140a683df00463cb40018569074e05043e99405002e172406c83dd01320ce20b5cf2d0ad2034c0db86ed0dd616f42c09377095208ac4168bcf07422fd2002c0d30d0a00144a08fe71236358c4104005829a0f7c0118f2d00aa15a406986eb0b9203640028c850ca2128407a86db03ad051e56d899b2a66065a08fc5af0b5a1d8400a405580da01540e640b78c2a2d2203cc17900f1015606980230dda3cb49ef86eb0b02051c67480c30fd9008e33786770d62015405b802303d61f4c0cd81b700062c5457f823d1615008e00180b700aa064c357811f14f2008c59b411f8cee18bc24386310522015405b811f036e064c35886930cde05ac0fb849b1a922c5457f8ec1161507de0cd899d165e095454f411f8c3605aa05bc0550326000c35486af151a2cc459c80b71645015600180550d621a4c337811f03d61f4c0cd806d04ae5024631411f8006015406986b1023e083c0fb8ee3164d083e35880d300aa047c31c81f6823f000c02a81930d2619bc12b806d0936156c06986bd107a1fa408f825d15764cb20fbc7711dc626e202ac0030d52034c60386af0cee18bc9ae86b10c62435c0fb8a8d032605ac5e4844508ae403c68c90a70bea02dc02a41ff8b5201aa0fbc6a914f501565b98055182d064e00186a914e2034c3548dc50d621a4c33786bd107a20fc3c7819316d22ca46028f4b03ee329a0c9c6b10d261af441e80d30d5e19bc0cd856921e205ac5a6861d03260d4454b86008327064c56f41f784ae2d3400390f100d9047e6a5811e83d719dc98841818ace148c0c09366836f000c0db41d783ae51040ed41b7849a0dea068c629036e3d2406841d98c9e1bb423286ea838b492438141199ce235b425e83b306361eec3cb870b07e20fcc7a5912d01d6079408c4151815a05420dccb43069d06561d08194836f1ed49b440bb83c60b7c0ad8759017500d601a864e836b4e4c32741a3833a20f405686851042501c142419d815a1afa0ccc163173105be136806c82c70eb4583415182a2196433291ac8013002437e414f8012053a01dc009007501a60048068828700248c7413b801218b2005c009001504d60048d9c8267002491c4125801213d2090c00923250476004914682330024166411180122272086c009234d0416004945281e7002437f40e38012468a06fc0090e5902ee00480ba819f00243e240bd8012474a00ac009002902ce00486f88163002487640af817a4b0a054c0030c55021e2bf84a8810b0574057808716960212043c6a90d1a505c31386c705e6021ca2c834b23964564143408595020574505863b0dc202140548a210b5202ac9b68a35102e1e5c8e78c85148902be3708085015e05745a580b11c22170413680cf01663f8a067c15d0b821b84986826d1696021405780b11c221b0c7e780b388ae29d2058ca81015f189c35486c52872163c32940ab8c760974a018f4a8153186454040a583fa07fc6d940898d5207dc2c085a30d864b32043c6a92872189c2644085823e2a12041c6b9107a1e3c8e789bf00fa2e5a040c1191e6501f6095833502864f4203cc07900fa03f4924910b265101f683a9085001201e403e80fd20fe12b403380f91f4e03ec81e80db24923a440b1816f1e823bb40f080811ae61c6c40582e12111020681e8e9105520acc81591f31fa901e600492491d22441c8d7804d1faa3bb403c9087010641d425c80810e3e1d5c842816302ea3d0458b8fa718da042428b80df019e35cc10791a3207a0aa41f682d9062d020e883801f0106446203cc07920fe163c8424083a58641ac9248e9100f241fc25f849720f102068d2908502c604847a04079a58641ac9248e1480df556c138405d8b0a289a025c4cb093d004e34492868013012c004883d0026067434c88bc80272294004883d21ba012a004c06f00ba012c004801307ae047403c819c8027020c12b806f0012012c03680370322004a004c7a5001202140438081046a23ba043c05d0f4a012c0ce869911f6355c48b408380ba012c043808300de1e3c1cf808922ca23dc7a5890a811301bc02e878f00960f5c08e819d1f32241a043c0870f4a1e3c004808501c620dc6ab88ec810702940418089010a1fec97c84ef00de1e3c05880a907ae3d2c4864087810e) (q (ReplayFast.packedGroup 6 0x2cec1d990dd1baa216c6f8884703ca12f43dd92e101d60b840a14069800a01a405b883d1076211c3f490e10f3202c45b48dab155d02c63f48005016230346d58af2816335fc771804506361a6c1a187bb0d9a3a345a383b310b64e0408c92e1225a12f417081e50bea09dc07580cf024a3e72034c00505520e9c05886f7016e20f441d88470f1e1e9487087990f76318c1f8825705f60b3c1489279168a24745d78119218a216c13c806881630aa400280b7107a20ec42390e10f321eec01b8b691286303418d933d02324b847388e8d1ada44b40f782790c7e021607580b0806f1fa401b8084816f4c9c0e340478a46226c245400786f6005c7a38017074602dc1e881b701360b5436f93fd000e010412b80cd0d2a011c86989e6808f005c1d186df000e095c16a80b707a21adc04d804716d2109caab40cd93ee011c60640b787a2288a042d0cf008101ae00184b08083021452a8041019a01aa042ca210246044402080b7010a2a1403581a7169603d48a58fe123ee46cc07581e5097a0b840318142824704d42a98122826b02dc0208085150a044404c8639016d0266366868b0131048e020844f00d5044602093ed146904168f586810a4a15ac6da82270ed2360495a88ba820701f47a640f586360ecc3c840b7816e01060358041150a2a0c06fcb5d0009010603586e101be010453f40df802e01ac3e98a0b14422a0c106953281bb019c2fc40a39c8e06bc13a40a19f2a19a40418e46813b005c24d40838876026a03ec3b30f1a1e3c87087b7154235b2035c00314fe2884050808300fa2a0c9f68527010a28d489e8a8505c62a04676806a810701f4041863901e9020e068863914fd020621e809a80fb02740518081033a020c0028a8501ba169c00188470f7602b403e81970396051cab182570f7901f60518083000a068c06e8003014602b404e808300da095c03e86391809037600180a3033a20f404e8083000a2a1436689f304522792040c19d107a1fa404e80830102273c52885e91795028e00180a2813b0274041899b000a03740cd40838106066c0ce80ad107a01b412b80df076218e423040df8f1e203c308832f024e19a41b0848a816b211c3dd883d0f4a4e248f080b5269d020e04e80df0006159c00b80a3033a20f43c7806d0abe095c0a891cf04864c7c04140f58006307a076c017263d037e00189f2816f034453f409980d60262050c08114a9020e0018ba88103037c04080b7150602840db8a850006282c1178a7e810302840418f33016e2a0c036876703e6000c04040838106037e0018b35016e2a0c0db80a10762037631c81a2810702dc541806d04ae06dc5428695014202b416a8082816f4fb4050c0030142028e0cd8a7e814308b4541409d80062cd204ac0170dbd01c619b819b00da095c0388b151e961e5c4238e23179901c6038800500da05bc0699165058e0b0c25385bc80e302540388337033601b412b85eb1676086caab409580e20274050861500da0254a8e82bd0c9d02560368257066e066c03880a313ee02740508af319e602543be91331e962cea04ac0950e51028e04e8615066e01c413980a19166185419b819b184a02dc0ec864f0c9a19dc17d8103097e18c4391829122aa2eb41ed89ae813b074c19b807103362cec3fc8b3680e301c430a86b709620cdc462407180e20ecc34d86b90f4252f441d88470f321eec1f882e1097a0ecca1281e5012703ac32287b3100e037c0828065067901c635b85eb00e20bec698407187661a6c38385eb0de90186075804983ca02c201dc44504fe40fa00bc03b00e203f4928803b002e1b6434786db2492441c16b804d012605e40b9804919b2319c0308cbe8127005c36d82d700761b643478d05199a07d462f8175196601860ed9550809300ec0bc816d190100ee038803b0b1e012201dc68f0d22024c04d803b00c2111405140618076026c04980710d1e19bc348844501ea48b46a6951480931a3c348844504fe347a01dc68f0d221114038809d0142024c01d868f0d2209fa01dc03b097a349a01dc177196e01842688d2703ca005c67c80e70d1e0b8401d804919a501860bb8cb703ca005c67c80611a2e12e4693800b234a059464a851702e24f6c63c40a1813a024c0508c9d02ca3502050cd4102ee33040f0801719f6351c17080e7013655cc691803d08e204d469684b7221634d204ec07101261a3c34884450136134467f847101423402049cc491896024c0388c2f01ba310c28b809c81bb1344050cc7708d1027662184b900ce005c61d868f0d1a1a442cd809b088a30cc0508c4103ca313420a8c4f001646dc429845e812730f40b28c4880f711d404d4071802e1942024c30d2231005e038868f0d1a005c31584b12af1005e0b5861500e2026c34786710cde1a34348864b002e09b403d861308a2442c0498c4f188e30d461b8c45096e542403282eb047200140458c49187a1a540b2817702e2120c6178c33185a105c024810901da078409040938d1e09b434680fb258a4924883801f22320704a2b837b2a1101ee347816b002e192c1788603012603ec3d6831706f60dac03d40938d1e01c404d8691188e310c236953a80e303749ef868f0ce219bc038864b21ea54542608031002e182c17891d91e7a0dec0a04071802e1a44346809b029a01c4347844504da) (ReplayFast.packedGroup 6 0x3de0028bb281cf001455f40df800a2e72067c005167902f600289c48177001452540b9800a27ea05ac00515cd02c60028a7a815b001455140a7800a2842052c0051341023e0028a268113001452d407f800a27ba039c00514e101c630c809a80df0014001843f151101b6271804080ab0a6c2de405381d602ea021d24900fe01ba003ccb5008100160018043000a25e45118007033a20f43c7806d04ae09b419a91cf0256291c0538a6c8087001c00280031446010c52b8005033a20f43c78111013a291c8e7831d016a02c45454043800604441bd4005800a0154038806d0086014a038c19d107a203c056808880b332f40204053800a0154002811100a6095c0568149033a20f434286392aaa0162029c071000a01b41d3812280874adc002c3cf000900e62a58040800b023c052819d015a001403980b100720d442b7805314021e3c2e08685063a473c05a8b5d008502c606986b10269010e67980431041014e02980058b8220f40ce800480a7037c01c85c1000a01cc05695330ade08a45ae8a508073088c31c820b007229446dd809a80731b34039868500721edc3dc87bb104220fc009819d160e014c57e4039814a02b401c8648814b1704002403980e602b40ce9407107a20ec2ad880f21c2058c47a94a523c200e444184bd05fe0bf40f280bd0136201c2e98644811f066c0ce883d101e02b4036808984ae18e4043c0830bb101ce04e85c102dd01c60ce883f00e1016666d882080a73a5c1d987a710c2014ca7491610a5a0102029c3b30aa61e9c43094e92a3e45840c382910ada2aa2021c55b15c500f6345884c806f0e9404a402f801e25fc09f84d714f9006e83490630a623dda007c5270d52010c88494a3001e1ff400d802f0846109401e916d006e014c2b485670b16326402c800c80a7003c3fe801b00561aa449c80ce806f00dc01ec00f0ffa006c015803d0d52033c700858d127100f601e800e8037003c00d80d1088900f6068816a80370344007809b204e0574021800f044644242b389871c02160429f91450756006c0b880d300821b3c1f482090b26372c7df81dd1cc233b48ff402789b61a8c0ff400fa28a003c00dc6a9227a1c72007c0271c0216042bf800f09a61fb2007c0272946192c0b8808f0d52162c05c809b0036041c01394a30c9605c402981ab02ba0be466a800f01a228340418e031bae17dc3b2400f81ce003c238803d101a3f8c039870f0ede4dfa007c0e7101a3f74007878480a7006c0d581710d52014c07b8e01010e022440682ab1fb902260448471101a0aac7f140899b860aac6ed40538356014c6e182b31ac1014e89384711d0a3f8a01bc5931c01009e9f6801b2946442435480891c023514065857f24fa0504015802f228a014c2a083d90271006ea5186a900364fb438e91451c020bd40588140803744240b9910900860574354802721f605b407e92490032006c05281d1228a3804192803725360ea2052c0d30d520294a92816719ea067a013c5a302ea009c2bf910901121aa40e180fb179d05d62d29109011254942b4815d1b5a05c404d816d0e56034443381e682e30574068826c8197032c04d408781a61604043416b83061692029ce010afe38440df860324e6062c029415184ba061200bc01703f1032600b80c8829b005c8784059802e01620a3c0170855050600b887c826f005c2504135802e19b2097c01727f9048e00b94788233005ca264111802e1f4a067c01716f902de00b94f6812f005c27b4069802e50ea02bc017223500de00b90fe804b005c34140078006001601b80690136009430e8007012e049c02b80b7000a033a05bc19b034e18748ea883b108e43843dd8dbb016e4b84466812f076639c41708a9b11ea0fcc25e82ff03ca050a002c0050136187434d86b9107a1e3c9ff8d491659025e04b8055802e015204bc61d012e033e05b861d0c72092a05bc00515fa2dac8308aac812f066c11380050c3a1a6c35c883d1076211c40787a50f321eec31c843b1e02544c2ec8669012e02dc020947f168206641f8833f187e4362066d1e105564d3a05bc61d0876155c2fd40b1802e442c93e842922260e2c319407180821a146684069804a066c03483c500e10056162801480e3026c012800714a201a40698071012f18746a440718d2a1a6c5ab40698136009430e8007008200dc0028a51060a1fbc42291d527322d5a01bc025033604dc01b4057802e009402ac7d3033500de012819b0ad2148c29a8869044e05546da93d9190e19f43038057241e075431a8e430b460a942a24025800e00940388b50804b005c01b806901622bfc2b38b6d1c4620f43c780250fa64c7c02a4025802e2db4711883f004a126c57f8e23107a1e3c04b8c62804b2abc06980410d9e1a14012406980d202c6003807180e22d7401b406980d200dc3428b75155e1b340588b6d1c4620fc2b380b7004b00944d840b7802e4cd2058caff068a2d12034c007006e01a403889b115fe2dd40538b450b4e4c9a034d2b7006f001c04d803700e226c43318afe806f00140d3806914a224bc5a88b1517aa0c6c05b8d7f107a20ec094812d0f1e1e943f48799006e1bdc5c090c510b637c49c082eb047e07bc0584037816e20f43f480371b562b1a058c0b10c1e15c421a8008816336ac02f4069834e001403488ff15fe)))) (q (q (ReplayFast.packedGroup 6 0x274026816f036a1b3405040478046006c04e816f000a041c0c2804680af00dc044404b8dae1eac4199133035247fa023c6cd009a028201ec03d02de02c4366804d000a1a1c0098eab020a01b42eb808e807b1b340b78037009a00143438013024602d48ff869f04121b9c2b68206806f008c0348037073a06da01bc03d00ae239c02b80130ace011c01e80032a3a4b6c01b8193084e0a44243806f00ee0cd40678141015a04fc052804b2a3e09040bd4077800600143c98813010d01a602b80130ace01a4051804d000601dc26d8047007a4b6c57d8193090e1acc03f83350f1a450475885390172062407b40a396ba004a03fc0cf028204fc05283b9126d01de02b80b50026159c03b806902c501de0ae8003000a097402383330f2a1d3c03b804d1a3601fa03bd40f002501ce6f79067030241c2037c01305aa00f4a4a816e80bb020c665405b820a04d201ec003007901060368076807b12c401e801305aa05ba01ec01305aa064c0118197000a16a4a078145009a389a009c08f0026015c01181390d9a02a400180470326046402e401380e6023c0378023015200f43cb804101be1b3400940418da2004a01ec0230272022402d86d106ea01bc6e280a9075e02f40268821007a213c36b87b723821fbc32b8187008204ac06680a2808313e40ab84d50cba03fc90e8040817b000c00286d1034e473c12e801301470c743dd87ab2712478432b934f01d6077c16d83030f12084202dc003000a01bc01180a901be016c2b4809d029a039c00186cd000a097404fc55b0145016e366804d00de02a402d80a3017a097400d809e81bf03dc02d809d0171033601180b9017a037c18e80cc80df01bc03941b781fe025208dc11b0299037e8e780df066904d615b8134833f03fc076414986361a841ad41458d9e05c408280688263409c284411183e653ea06fc0bd0256037a05dc031017502460488134814f029c2cf40bb80660a946e940a7a56a04da00dc01b0eed01760268872808f011c08c822d00ba0522023c127004610040a28fc5008e07c2035c615033e01aa03ac10500ea04d203bc105007101ae03580050262008c09c86cd099610c403b8b5d014d01de044808f0ace008c09c86cd01da02ec0888077009a03a2098c4cb0862015c01181390d9a503c053406b80d604c444641b5804604e2053c0a7011e55b40a441af8c7202620d5c06d020a142a035c61500d6067e1b18cbb02d2067c10341a3947201c451b419f8c2a073a0cec4bf195d012e001804a8137114c04d419b8866026a0ccc46d01350646266809a830311c404d417588f6026a0a5c4370135051e23e809a826f14a42c340418a9a010209ac551008104be2bc80408237159402041058ac6010207fc561008103be068926e81ab0f1408240478ace011a004c063001102a631c8003000901362af814880870ecc3db80ef07e500068b690fb009a122c8b6801900860ed4000864b24a2149c92480d10152026c06a845704fe429206aca87141e29bc21e912681534fb400c80430002026c30a80d10152034430a80d514ee18540118a7d0d9a14ca06ac0d1140e28c453685a90156287203cc55b101100ee22b809a80034fb4021803b000208b400c86c50cee03fa017ca73147600bc5144001876a03f40bc910709f60002021d13d02f21b1a01dc22d01fa296400c8023151e4fb451c83b3076a45b404d8527036a010a00cc01927de03f48d7803b2492080201dc01927da45b406880fd0046441c00f804d21ea193c3d6803b0fe6035201dc60d07c601e40bc803b1c320b2206ac7ad0c1a0f8c069809b008738b4847403b813601e40bc8e2f20b100669f680d10046189c32590fb24a24924021801d0032013474f885d01da149c028916d076a034c1f1803a81a7026c11d8b410bb61bda01dd24904fe00ec8488fd9200e422c1018e92816f023c0688a228153283c51c8a8714de289421e81e8812f19f44c140559f461b0c7db404b81060012011c0d3001e01540118f2d0096086437685bd00ae0f1c05b405581a601042ab800f000600148b2804b07460e7409a8c53013619dc0cb814b0c5e132c6fb404b81a601042ab8003000a025c112884900aa065c33b80230c5e459404d848700963aca04bc0d3000604dc04b80230dd61bb409a8ce907b20e2c152870d051e051c0cb826d03260dcc64d409781a6459404b86eb0dda31c409a409781a6086433b81810c5d01560698191044a38fc796805480ef059c8b2401b853e006c03b839f01da000c167809718f61cba04bc39f023501de00d829f0939006e1cf812f00824594001805700ee03541ea81fd040a0dcc04b8175088a006a04bc39f025e02740018491061a0eea03bc097073e02741858076812f000c1cf83db012e50143f540979e5a4594011407780ae0e7c097809d00060a5463d83ba80af0c4404b920300ee015a04bc3110ca204441d191ed062213442698bb905ee26dc5f483a302224fbc09782d5012e010c054817d25b6215c13740438746000c02181c4800b0014544405d800a017204fc005013d065e0028a8c83270014a84418b800a25ca0c2c005209505d60028bc882e300145c2416f800a1f320b3c0051291058e0028ba482bb00145984149800a25f20a0c005161904fe0028b00827300145484123800a2b22083c00515f1) (ReplayFast.packedGroup 6 0x40bb803c807316a401c825904be03ac01f825d06361a84024806500ce0d0c3cf881b00e217e2024c0eb009200e201fc1e506361a8434586cd097a39c442f88610f1e20bc3ce93ff267a04943ab8300807316a41d9831b0d421a2c8fb8d6d051244dc6c9951104b2097412f8038800b16a41d9831b0d42097c12e82590d16095c4338005290a35b414491371b26544401cc85f04f20784075878f27fe0494a8d40058b520ecc01c800507e100e618d86a10d161b343db87b9105e1e7499e851312e900161d9831b0d420cdc34586e105f60fdc056896d000a39c42fe92b110be09e40f2878f0f4a0d54297805f021e4ffa002c00105f60b842df80e10516194432780052a2a0284023878304c900de00080750ace142c27385110356033c9bc8111191e06ec0be4033805e01f2000c02f00010066095800e800300e4019809f0cf200f4a8a805501ca00fc01b803b000600040398183088a167c04a850b03922fac00c403780ae023c01b8033007a545402a8003000201cc0c18a331412287c0818a76807f00cc01e951520e100e601985930b16042a019c03d0006012c01c809f0cf200dc0198fd300aa015c074803f04fe11148334033a35e4f9c8b892ef009e0074019403f8ace324c28585090b4a15b409384310412544450a89ff1472054451b403780aa00f401b8053007d00de01e80e50072012ca8a80730006060c07680ad006d015e072802680ab02f404f405381a2192c025803901f64b148839067003e0664233403f8002194201cc03f007245cc838403fa0ce05d46f7403980f637ba016d10b250600e2014d09d1bfa01ec84a401d8062030c06280db00ae02a407e80fb01e2008c001803d0caa11ac07c80d9051a00740b681610052113409a803f00aa014a014c0a9003a05b42b380ef0a210076001809f0cf200742b3926f0a110076054803d018a03f402b802d018203e40a9817f00460364018846b00061134069802d0152007409e810101b200c4014801d0329015602a8eb71c9a3d4c09c8f3680ab018c02a8ff31dba39d409b901880ab078c174833b00aa3bf40c8814e80ab0cec17481e3033212b409f813b021a053c1cb917f00763b4caa58ee480a701547cf8ecd1e4a3e4c25682df03da042419d80f2807f02a407e80571f7602a407880fd1d5202a407e8091003a015c0d8803f2176240c04d806700a500fe01f81b103c602a407d80fd046e43247ad9547021200248d2819b0eae056c82140d381a604d209fd0ab1dea42948228faf1d3604e60338137895a06c40294135a12a42740cc908e820305b407240a9815202ee0168029003a02ea054c0a901f302f4067809e8197134c0b580ca81530304011803d018602a4062803108d603bc091804680af00c406291190006040407c926f019500de091905c8033015c01b40058032001202ac055000903be077800481a7015c06940d581aa001201ac0570069042e0858004826323e4002400d80ae0032097c05725c9048e02b882a8233015c5bf41079976001207bc057115d03a602b8fbe81cf397c00240e5a212001206fc05728ad036602b930081af360400240d18d960012067c36f000903363608004817b1ab400240b980ae295a05ac057115502c602b8a50815b015c1f140a980ae0f82052c0571431028e02b8a5881431b0c002409f8d92001204ec0571405025e02b8a3c8123001404880e51e0d0246025809100063c1403a844481233bcc0a38d7702f23c12047c05714a502362b3806d026206aa025c00501a2012a041c023004d012e002907b0a4a012a03ac5250009009e0018a8b00ea29cc21f8027005e1114690402780062a2c31c8a29004e15a40a6808b010601d404f8a7280eb00140018a8b0c7228a406a8026805f149c0024027800a25fc0138a73087e149c095802f17ce1ab433486c50c2a269a013c005181e28ec2908a7d12fe01d409381ab004e06845474075800a157c2b3852127fe42bc3c986611a0e320c409808302d21744690806b0b4901062b3917319f9009600280410a42009404b9366804b001406880410ace14846c280250b4a309c1188075035604bc81380d9084a2a92044c55f002501d600285670a4200942d28c270dc2010409b80d7098e01d404a863304a60afc253407580ae03b489d8650804b001437080d10082159c2908593004a057c053889b204e1094317405b839e0012012c0050ace01042c9810b01a2539c29081ab00da409c817842500b6073c002806d0d8201d40124041800a159c2908089035601b4020850901a240ba044c0050ace148464980890a122b3c0af80be811319f4272819d0c5d021e0d0800480ef008c539400f800a003c03b8a72804f1b3c2ac802680ff4b2c0024077943a01a402b8a5100ee18e42db809880ef28c4037d3ed000901a600280d114d9017602b83ab14a22a9c2818a3080af08b4002404d800629da000c0010009012e222827f20c9011e8479095030237f201ed13d000900de5128a39151e29640d78a86800b000c002401b811a0242009c63900b9001600d80370046062c0098b5d0036008c009856700ae0014343804d011e00f407b81630d3e18e429181ac807b006c026802302e2015c0028687007a02e431c804a807b0134011817100ae0014074803d02ce18e40c7401b811e0014023825d0036)) (q (ReplayFast.packedGroup 6 0x3b40098049046208840d58fc5006e19f434084e5002e129c657862e802f01bc09780df0e460e6a009c00d0096159c0118003007a010406582070026023405380c7031a02ec3e540138096000c018802b003e13947219367205e02fa006c0230019004603a856700aa0144288801d258500360378123015a00342b380750022164c02481ab0a2224d40af80132136427c2988f7a802707cc5ec400d810e4d94056951500ea0034009806b002e4282006c0750ace167c0838511126a53b48b6800c802f013c00180c880272d84023401180ea00fc0208053005100260988001150e002400080110146289431c80990aa605345f5401180020024005ca250146283c31d8f4d0132154c0194009800204c451c400180060024000806f001618543668a37002602242ab896b00da14d2005c001001201bc30a86cd146214cc51b400980de00042f586e1146654dc718805b20461b8c2b8800b0372067c0564001801200040524009866e000400482a907661a74001800b0c2a012c5118a1f0c7600446b6885f101e52ec2188081143a05540124011800607741d9856d0ae203fc06b81ad004a16da005c5eb2a6e00d432782ef05e618cc9ae81b880130ecc00080090c9e0beca4283f10f6e1ee43ce800307660cdc34e86e1016e1a1c2d48011143e0c7ca6083548013000405b83b300020cdc31f86410d3a1b842e086870b5200240058063005e1edc1aa8010801716a42e0861507660cdc34e86e1001601841a0831f0023228450b801713f9002e0328067103900262d480010c7e1904335861507661a7400483410f3e018440d806501b9002603180850a26287a000c63f0c821a74366868b063600242d4800b0002185400883b300f6019401c401186361a74366868b001216a4008882f0f360d0c3b187a706921e343df800b0b820cdc32086e1013a02d400b80f7012e0cfc1a0951f239e474413b85f702120a4414b825f0c661dcc24380b302961072008c0010096002c004831b0bd6135400c80b10ace023c285850909b6137426f812700ae10c48b9801b2866049c30a85a90b820cdc34e86e10baa097c12c803b00aa4ffca9587930f1a02cc40d91c10ee617e45b7951f01d2005c04b4001801200442f785f7009a000436a855300b2010c26a85eb011e00b421894bb102e1e5c9ff812700ea142a016c4db09aa39f4287878d00ae43840168f570676144c41340598daa16a418d868b0d3a1b341a4882f0a021e343fa843127fe049c27880b100b2146c0474001809a00442fb85ef001216a418d868b0d3a17ac36680730dc60cec000882f0fea147c04740018086135404784db020a00b47ab8057000206aa039c04d06361a74048879b10be0d0404780730a264532039c04d0012024442f869d0636023c2d4868b0d9a0d243b1878d27fe0cbc09380730b9e20ca039c6cd104e15c43ba807301610246004804d0d3a0c6c366868b0b5220bc3c793ff024e010c04784db00e701d40d5404d8022019400580090b520c6c345863f0c821a7436683b30073018499e8085005e1edc417851300e50046005800906361a2c31f86410d9a01341d9912d00f6045c0a4879b0f3a1e3c3dc8f4b07e2172c0088038809b002418d869d0d9a0134058808f00fb020403885a909ae13cc36a8500809b002403885a906361a2c34e85eb0d9a023c01d85f9103220bc26a84db020a00b403a90be808702c400cc4d7011d002e0048f4d0c7609743c9881300e24db2004c0430006006418d868b0c7e190434e86cd009a01942fa827700fa4cf40489133104a3d2c9ff825b0016521428981ef0226002427086668017006434e86410c7e013404891331e96096c03285f504ee01f499e86cd06361a2c412811327fe0bfc005951103de144c071400b83c2049400540918d3a190431f801900ca17d413b807d267a0ecc18d868b0d9a1ee443083f307e235b40f282ff012220cc15a832f0f1a1c04289811301c502460f2831b0d1602449ff878d0e02144c2958132812306cc0a1407d87660c6c34586cd0f361c2c3ce878f105e21943dc8f4b27fe043c6b683f307e2096c0f282ff023a048440284dd09c215da026c3b306361a2c36681a5225a0524144879b0f3a07943c787b91e960fc417f82b5104206cc4608142802f1ddc988839f053e013408c867d0cfe19dc3fb8016809b0fdc3bb9311053e04bc33f811480330064021c0030171006600c804c805f0fcc03e83f080330ecc18d868b0c7e190434e86cd00062304030912d267a17d4042856d0ae2144c417802f01ae010c29e812703560062042d51100fa5212039c31b011e0ecc31f86410d3a01cc04285ef067e22e40304085811e1a741d980730b520c6c345863f0c821b3403d806504ee018499e80911fc252141f8825f03de1edc407878f105e0cc40878084812318fc047869d076601cc320807b00ca018499e807d2a2207bc18d83f30f6e1e3c19886cd0d1616a4417810f01ea203c12f8277010b002420c81bc80fb078404240618e161e7443287b9229a0fcc03083f080f716a418d83b30d3a052419f828903ca1e7c3ce881b0f7217e41f88067010901ce2d4831b1e9a02ac3c685ef1d9d00060b2800080bf05dc000400d801a000202bc159000101560b6800080a705cc000404f819a0002025c0a1000101260b48000807f) (q (ReplayFast.packedGroup 4 0x512c005812d02520b7442f811b0022155426c85ab0659001e002802300de01fc003400d801a29ba003c00d0002003c00b802712f628e40958012800b01fc0518001802a001400b80070106000c000806f146d000600188c1017200041548e712296217c3c7948727fe25e402281290236047c26c8018802b020c00280170d161a740008007000602e4506806f146e0054841914b056a01e2003c00d00d2001600680050162006c000869d0dc2005c345800f0c72001c963811b0aae202404c805c800f003400780b100021a748a58ab91462290419080710c72000401082610aae001a00dc005001a01da002c023004e1b3400285c10bd601bc0d18532800b16a42e085eb002e01c404081e90036020c000808f141200648a584d90026046c095800480371a9400b831b00fa1b34041401980021d8c95e4017801a008c0018a1d1446009c3668a1f09ae38d200ac0b9076628da009c3b327fe1e343c790e10f321edc7388d6d267a0fc41f98001097a0b840f78092802308e400a400d80060044083807500264d9c006926f25d50036008801726ca01d4009936700d63fa486885670022000c07380bd001a008c07680090115005e009856700be01242854013802219e407340118096159c0098055002202bc288401380460354025800d0ace) (ReplayFast.packedGroup 1 0xc03f8001001a020c0008a8700de0024003800501021b340378017000228e4463831b00261a848418e712296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33111 : (runProg 6 (evenMask 217) (s33111,get4 s33111 0) p33111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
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
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h44 h64 h76 h84 h90 h100 h102 h107 h112 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33111 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R Z5059 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5755 u107 107),Z1640,Z1640⟩,⟨Z2648,(R Z6855 u119 119),Z2648,Z2648⟩⟩,⟨⟨Z194,Z4083,(R (R Z7762 u28 28) u119 119),Z194⟩,⟨(R Z942 u20 20),(R (R Z5167 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1839 u44 44),(R Z6154 u44 44),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2963 121),Z6985,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4291 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z5325 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R Z6542 u28 28),Z2171,Z2171⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z596 76),Z4923,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1475,Z5515,Z1475,Z1475⟩,⟨(R u112 Z2437 112),Z6749,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3534,(R Z7373 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R Z7628 u44 44),(R u65 Z25 65)⟩,⟨(R u112 (R u76 Z791 76) 112),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u65 Z1692 65),Z5827,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6878 u44 44),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7792 u44 44),(R Z296 u102 102)⟩,⟨(R u117 Z1062 117),(R Z5203 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1946 38),(R Z6230 u119 119),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z3031 57),(R Z7018 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R Z5358 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2280 112),(R Z6615 u44 44),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩,⟨⟨Z649,(R Z4950 u90 90),Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z5551 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6779,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3579,(R Z7445 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7698,(R u1 Z41 1)⟩,⟨(R u1 Z828 1),(R (R Z5105 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨Z2843,(R Z6897 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4165 u20 20) u84 84),(R (R Z7829 u44 44) u119 119),(R u71 Z320 71)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6338,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3106,(R Z7064 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨(R Z1364 u28 28),Z5421,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R Z6690 u44 44),Z2330,Z2330⟩,⟨Z3443,(R Z7255 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z683,Z4973,Z683,Z683⟩,⟨Z1580,(R Z5608 u107 107),Z1580,Z1580⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R Z7741 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,Z6070,Z1803,Z1803⟩,⟨(R u57 Z2942 57),Z6939,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4219 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R Z6409 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,Z7120,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z580 76),Z4687,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1389,(R Z5449 u100 100),Z1389,Z1389⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6727 u44 44),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3495,Z7294,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),(R Z5000 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,(R Z5670 u100 100),Z1600,Z1600⟩,⟨Z2602,Z6833,Z2602,Z2602⟩,⟨Z3691,Z7547,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,Z7598,(R u1 Z12 1)⟩,⟨Z758,(R (R (R Z5064 u20 20) u84 84) u107 107),Z758,Z758⟩,⟨Z1649,Z5767,Z1649,Z1649⟩,⟨(R Z2660 u119 119),(R Z6859 u44 44),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4097,(R (R Z7768 u28 28) u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5181 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R Z6166 u119 119),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4315,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5331 u90 90) u107 107),Z1210,Z1210⟩,⟨Z2183,(R Z6558 u28 28),Z2183,Z2183⟩,⟨Z3337,(R Z7167 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨Z1481,(R (R Z5523 u100 100) u107 107),Z1481,Z1481⟩,⟨(R u112 Z2481 112),(R Z6754 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3548,Z7404,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R Z7639 u44 44),(R u65 Z29 65)⟩,⟨Z798,(R (R (R Z5087 u20 20) u84 84) u90 90),Z798,Z798⟩,⟨(R u65 Z1700 65),Z5891,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2703 120),Z6885,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4139 u20 20) u84 84),Z7803,(R u7 Z304 7)⟩,⟨Z1076,Z5209,Z1076,Z1076⟩,⟨Z1977,Z6270,Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z7027 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z450,Z4431,Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5376 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6634,Z2295,Z2295⟩,⟨Z3386,Z7200,Z3386,Z3386⟩⟩,⟨⟨Z653,(R Z4954 u100 100),Z653,Z653⟩,⟨(R Z1547 u90 90),Z5560,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,Z7454,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7713,(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R (R Z5110 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6014 u44 44),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2850 u56 56),Z6902,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4170 u20 20) u84 84),(R Z7843 u44 44),(R u71 Z325 71)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6357,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3120 u128 128),Z7075,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨Z2339,(R Z6710 u119 119),Z2339,Z2339⟩,⟨Z3452,Z7267,Z3452,Z3452⟩⟩,⟨⟨Z690,(R Z4979 u100 100),Z690,Z690⟩,⟨Z1584,Z5616,Z1584,Z1584⟩,⟨Z2572,Z6809,Z2572,Z2572⟩,⟨Z3649,(R Z7518 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R Z7745 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R (R (R Z5136 u20 20) u84 84) u100 100),Z909,Z909⟩,⟨(R (R Z1816 u100 100) u107 107),Z6094,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),(R Z6949 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5284 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6422,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,(R Z7130 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,Z5467,Z1393,Z1393⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6734,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3503,Z7302,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1604,(R (R Z5675 u100 100) u107 107),Z1604,Z1604⟩,⟨(R Z2612 u118 118),(R Z6840 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3708,(R Z7562 u44 44),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,Z7607,(R u1 Z16 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R Z5071 u20 20) u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1657 u128 128),(R Z5790 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2664 u119 119),Z6864,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,(R Z7775 u119 119),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R Z5192 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z6194 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R (R Z5340 u90 90) u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2188,(R Z6586 u44 44),Z2188,Z2188⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨Z628,(R Z4937 u90 90),Z628,Z628⟩,⟨Z1490,(R Z5530 u100 100),Z1490,Z1490⟩,⟨(R u112 Z2487 112),(R Z6760 u44 44),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3566,Z7418,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R Z7669 u44 44),(R u65 Z33 65)⟩,⟨(R u112 (R u76 Z802 76) 112),(R (R Z5092 u20 20) u84 84),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6889,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4143 u20 20) u84 84) u100 100),(R Z7812 u44 44),(R u7 Z308 7)⟩,⟨Z1082,Z5221,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3057 121),Z7045,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4447,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z6650 u119 119),Z2310,Z2310⟩,⟨Z3415,Z7220,Z3415,Z3415⟩⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨Z1559,Z5580,Z1559,Z1559⟩,⟨(R u121 Z2535 121),Z6787,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7466,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7725,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R Z5117 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),Z6924,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4183 u20 20) u84 84),(R (R Z7851 u44 44) u119 119),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),(R Z5250 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6366,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7090,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z531,(R Z4600 u107 107),Z531,Z531⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z6716,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3458,Z7273,Z3458,Z3458⟩⟩,⟨⟨Z699,Z4985,Z699,Z699⟩,⟨Z1589,Z5626,Z1589,Z1589⟩,⟨Z2581,Z6813,Z2581,Z2581⟩,⟨Z3656,(R Z7525 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z4055,(R (R Z7750 u28 28) u44 44),Z141⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5155 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z6963,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4263 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2154,Z6438,Z2154,Z2154⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7145,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),Z5482,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2413,Z6739,Z2413,Z2413⟩,⟨Z3519,(R Z7328 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z5028 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5682 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,⟨Z3715,Z7583,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R Z7614 u44 44),(R u65 Z20 65)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u1 Z1668 1),(R Z5806 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2669,(R Z6874 u44 44),Z2669,Z2669⟩⟩,⟨⟨Z287,(R (R Z4123 u20 20) u84 84),Z7780,Z287⟩,⟨(R Z1049 u53 53),(R (R Z5196 u90 90) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u38 Z1937 38),Z6214,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3021 57),Z7011,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4391,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5353 u90 90) u100 100),Z1235,Z1235⟩,⟨Z2209,Z6603,Z2209,Z2209⟩,⟨Z3359,Z7188,Z3359,Z3359⟩⟩,⟨⟨Z635,(R Z4942 u90 90),Z635,Z635⟩,⟨(R Z1498 u125 125),Z5545,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u112 Z2495 112),Z6764,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3572,Z7436,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7690 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R (R Z5097 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1723 38),Z5982,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6893,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4153 u20 20) u84 84) u107 107),(R Z7819 u44 44),(R u7 Z316 7)⟩,⟨(R Z1100 u30 30),(R Z5226 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7055,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4496 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1355,(R Z5406 u90 90),Z1355,Z1355⟩,⟨Z2320,(R Z6674 u44 44),Z2320,Z2320⟩,⟨Z3427,(R Z7249 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z677 u30 30),(R Z4967 u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1566,(R Z5590 u100 100),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6792 u119 119),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3616,(R Z7473 u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7734 u28 28),(R u65 Z69 65)⟩,⟨Z873,(R (R Z5122 u20 20) u84 84),Z873,Z873⟩,⟨Z1787,Z6046,Z1787,Z1787⟩,⟨(R u57 Z2938 57),(R Z6928 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4199,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5257 u100 100),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6386 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7100,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4627,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1381,(R Z5444 u100 100),Z1381,Z1381⟩,⟨(R u62 Z2358 62),(R Z6721 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,(R Z7277 u119 119),Z3472,Z3472⟩⟩,⟨⟨Z703,(R (R Z4993 u100 100) u107 107),Z703,Z703⟩,⟨Z1594,Z5652,Z1594,Z1594⟩,⟨Z2586,Z6823,Z2586,Z2586⟩,⟨Z3672,Z7531,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4071,(R Z7757 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨Z935,(R (R (R Z5160 u20 20) u84 84) u107 107),Z935,Z935⟩,⟨Z1830,Z6138,Z1830,Z1830⟩,⟨(R u121 Z2956 121),(R Z6970 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4278 u90 90) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5312,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z6502,Z2161,Z2161⟩,⟨Z3321,Z7150,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4915 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1469 u30 30),Z5508,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2429 112),(R Z6744 u44 44),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3525,(R Z7355 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z740 71),Z5050,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,(R Z5697 u100 100),Z1634,Z1634⟩,⟨Z2637,Z6850,Z2637,Z2637⟩,⟨Z3733,(R Z7590 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R Z7595 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z5060 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,(R Z5759 u107 107),Z1643,Z1643⟩,⟨Z2649,Z6856,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4086 u107 107),(R (R Z7763 u28 28) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R (R Z5170 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1842 u44 44),(R Z6155 u44 44),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6987,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4294 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5326 u90 90),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2173,(R Z6550 u28 28),Z2173,Z2173⟩,⟨Z3326,(R Z7157 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z597 76),(R Z4925 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1476,Z5516,Z1476,Z1476⟩,⟨Z2441,Z6750,Z2441,Z2441⟩,⟨Z3545,Z7378,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,Z7630,(R u65 Z26 65)⟩,⟨(R u112 Z794 112),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u65 Z1694 65),Z5837,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2693 120),(R Z6879 u44 44),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4130 u20 20) u84 84),Z7797,(R Z297 u102 102)⟩,⟨(R u117 Z1064 117),(R Z5206 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1948 38),Z6234,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z3032 57),Z7020,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4415,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5361 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6618,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3382,Z7195,Z3382,Z3382⟩⟩,⟨⟨Z650,(R Z4951 u90 90),Z650,Z650⟩,⟨(R u126 Z1541 126),(R Z5553 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u112 Z2505 112) u128 128),Z6780,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3589,(R Z7446 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7707,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨(R (R Z2847 u53 53) u56 56),Z6898,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4167 u20 20) u84 84),Z7830,(R u71 Z321 71)⟩,⟨Z1107,Z5237,Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z6342,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3117,(R Z7067 u119 119),Z3117,Z3117⟩⟩,⟨⟨(R Z514 u12 12),Z4565,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5422 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R Z6694 u44 44),Z2332,Z2332⟩,⟨Z3445,(R Z7261 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z684,Z4974,Z684,Z684⟩,⟨Z1581,Z5609,Z1581,Z1581⟩,⟨Z2561,(R Z6802 u44 44),Z2561,Z2561⟩,⟨Z3644,(R Z7497 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R Z7742 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6074,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2943 57),Z6941,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5276,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z6410 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z7121,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z581 76),Z4702,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1390,(R Z5452 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6731,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7298,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R Z5001 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1601,(R Z5671 u100 100),Z1601,Z1601⟩,⟨(R Z2607 u118 118),(R Z6835 u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3694,(R Z7548 u44 44),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7601 u44 44),(R u1 Z13 1)⟩,⟨Z761,(R (R Z5065 u20 20) u84 84),Z761,Z761⟩,⟨(R Z1654 u128 128),Z5777,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2661 u119 119),Z6860,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4099,Z7769,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5182 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1909 117),Z6178,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4331,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R Z5334 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2185,(R Z6562 u28 28),Z2185,Z2185⟩,⟨Z3339,(R Z7168 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨Z1484,(R Z5524 u100 100),Z1484,Z1484⟩,⟨(R u112 Z2482 112),Z6756,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3550,(R Z7413 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7650 u28 28),(R u65 Z30 65)⟩,⟨(R u112 Z799 112),(R (R Z5088 u20 20) u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1701 65),Z5954,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6886,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4140 u20 20) u84 84),(R Z7808 u44 44),(R u7 Z305 7)⟩,⟨Z1077,(R Z5210 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6274,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7031 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R Z4435 u107 107),Z459,Z459⟩,⟨(R Z1282 u90 90),(R Z5380 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2296,(R Z6638 u44 44),Z2296,Z2296⟩,⟨Z3388,(R Z7211 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨Z1553,Z5565,Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z6784,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,Z7461,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7714 u44 44),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R Z5113 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),Z6018,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2923 120),Z6909,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4171 u20 20) u84 84),(R Z7844 u44 44),(R u71 Z326 71)⟩,⟨Z1116,Z5246,Z1116,Z1116⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R Z3123 u128 128),Z7077,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4583,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1372,(R Z5431 u100 100),Z1372,Z1372⟩,⟨(R Z2342 u125 125),Z6713,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,(R Z7268 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z692,Z4981,Z692,Z692⟩,⟨Z1585,(R Z5617 u107 107),Z1585,Z1585⟩,⟨Z2573,Z6810,Z2573,Z2573⟩,⟨Z3651,(R Z7522 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R Z7746 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5137 u20 20) u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z6098 u119 119),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),(R Z6955 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4251,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5286,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7132 u28 28),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4906 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),Z5472,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),Z6735,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7303 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z5020,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1605,(R (R Z5678 u100 100) u107 107),Z1605,Z1605⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩,⟨Z3710,(R (R Z7563 u44 44) u119 119),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R Z7608 u44 44),(R u1 Z17 1)⟩,⟨(R (R Z781 u12 12) u48 48),(R (R Z5072 u20 20) u84 84),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R Z1658 u128 128),(R Z5794 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2665 u119 119),(R Z6865 u44 44),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z247,Z4115,Z7777,Z247⟩,⟨Z1025,(R Z5193 u90 90),Z1025,Z1025⟩,⟨(R u38 Z1925 38),Z6198,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3018,Z7001,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),(R Z4375 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),(R (R Z5343 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2202,Z6594,Z2202,Z2202⟩,⟨Z3353,Z7181,Z3353,Z3353⟩⟩,⟨⟨Z629,(R Z4938 u90 90),Z629,Z629⟩,⟨(R Z1495 u125 125),(R Z5531 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2489 112),Z6761,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3568,(R Z7419 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R Z7683 u44 44),(R u65 Z34 65)⟩,⟨(R u112 (R u76 Z803 76) 112),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u38 Z1713 38),Z5970,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6890,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7813 u44 44),(R u7 Z309 7)⟩,⟨Z1088,Z5222,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z6310 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4475 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1312 u28 28),(R (R Z5389 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2316,Z6654,Z2316,Z2316⟩,⟨Z3422,(R Z7223 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z665,Z4961,Z665,Z665⟩,⟨Z1560,Z5586,Z1560,Z1560⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6788,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,(R Z7467 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z7727 u44 44),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z6034,Z1770,Z1770⟩,⟨(R (R u120 (R Z2929 u119 119) 120) u128 128),Z6925,(R (R u120 (R Z2929 u119 119) 120) u128 128),(R (R u120 (R Z2929 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4187 u20 20) u84 84),(R Z7852 u119 119),(R u71 Z330 71)⟩,⟨(R Z1126 u118 118),(R Z5252 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6370,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u62 Z3181 62),(R Z7091 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4602 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1376,Z5438,Z1376,Z1376⟩,⟨Z2348,Z6717,Z2348,Z2348⟩,⟨Z3469,(R Z7274 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z700,Z4989,Z700,Z700⟩,⟨Z1590,Z5631,Z1590,Z1590⟩,⟨Z2582,(R Z6814 u44 44),Z2582,Z2582⟩,⟨Z3658,(R (R Z7527 u28 28) u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4057 u90 90),(R Z7751 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z915 u90 90),(R (R Z5156 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨(R u121 Z2952 121),Z6964,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4267 u90 90) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5302,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u44 44),(R Z6446 u119 119),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4911 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5497,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2415,Z6740,Z2415,Z2415⟩,⟨Z3521,(R Z7349 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),Z5030,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5685 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R (R Z6847 u28 28) u119 119),Z2625,Z2625⟩,⟨Z3716,(R Z7584 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7615,(R u65 Z21 65)⟩,⟨Z787,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z787,Z787⟩,⟨(R u1 Z1672 1),(R Z5810 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z6875,Z2674,Z2674⟩⟩,⟨⟨Z290,(R (R Z4124 u20 20) u84 84),(R Z7783 u44 44),Z290⟩,⟨(R u117 Z1053 117),(R Z5198 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1939 38),(R Z6218 u44 44),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z3022 57),(R Z7012 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),Z6606,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,Z7189,Z3372,Z3372⟩⟩,⟨⟨Z644,(R Z4944 u90 90),Z644,Z644⟩,⟨(R Z1499 u125 125),Z5546,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2498 112),Z6773,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3574,Z7437,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z7692 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R (R Z5101 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1724 38),Z5986,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 Z2790 62),Z6894,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7823 u44 44),(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),Z5227,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),Z6326,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7060,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z484,(R Z4554 u107 107),Z484,Z484⟩,⟨Z1358,(R Z5407 u90 90),Z1358,Z1358⟩,⟨Z2321,Z6678,Z2321,Z2321⟩,⟨Z3428,(R Z7250 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z679,Z4969,Z679,Z679⟩,⟨Z1574,(R Z5592 u100 100),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7479 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7736 u28 28),(R u65 Z70 65)⟩,⟨Z881,(R (R Z5125 u20 20) u84 84),Z881,Z881⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R u57 Z2939 57),(R Z6931 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4203,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6390,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z7102,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4628,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1385,(R (R Z5445 u100 100) u107 107),Z1385,Z1385⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6723,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3473,(R Z7283 u44 44),Z3473,Z3473⟩⟩,⟨⟨Z704,(R Z4994 u100 100),Z704,Z704⟩,⟨Z1595,(R Z5664 u100 100),Z1595,Z1595⟩,⟨Z2589,(R Z6825 u44 44),Z2589,Z2589⟩,⟨Z3675,Z7541,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4075 u100 100),(R (R Z7759 u28 28) u44 44),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z6142,Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z6978 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4279 u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5315 u90 90) u100 100),Z1182,Z1182⟩,⟨(R Z2162 u44 44),Z6522,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3322,Z7153,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4916 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1470 u30 30),(R Z5509 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2430 112),Z6745,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3528,(R Z7366 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),Z5056,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,(R Z5700 u100 100),Z1635,Z1635⟩,⟨Z2642,Z6851,Z2642,Z2642⟩,⟨Z3735,(R Z7591 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R (R Z7596 u28 28) u119 119),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1644,Z5762,Z1644,Z1644⟩,⟨Z2655,Z6857,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4087 u107 107),(R (R Z7764 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z5171 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1843 u44 44),Z6158,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6988 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z386,(R Z4307 u90 90),Z386,Z386⟩,⟨(R Z1206 u56 56),(R (R Z5328 u90 90) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,(R (R Z6554 u28 28) u44 44),Z2177,Z2177⟩,⟨Z3328,(R Z7163 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z598 76),Z4927,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1478,Z5519,Z1478,Z1478⟩,⟨Z2443,Z6751,Z2443,Z2443⟩,⟨Z3546,(R Z7379 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7631 u119 119),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1695 65),Z5856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,(R (R Z6880 u44 44) u119 119),Z2694,Z2694⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4131 u20 20) u84 84),(R Z7799 u44 44),(R Z298 u102 102)⟩,⟨(R u117 Z1067 117),(R Z5207 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1949 38),(R Z6254 u28 28),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3033 57),(R Z7021 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,Z4419,Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5362 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z6622,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3384,(R Z7198 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z651,Z4952,Z651,Z651⟩,⟨(R u126 Z1542 126),(R Z5557 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6781,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3591,(R Z7448 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7708 u44 44),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R (R Z5107 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6006,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6899,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4168 u20 20) u84 84),(R Z7831 u119 119),(R u71 Z322 71)⟩,⟨Z1108,(R Z5238 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6346 u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3118 u128 128),Z7069,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4566,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1366 u28 28),Z5425,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,Z6702,Z2334,Z2334⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨Z686,Z4977,Z686,Z686⟩,⟨Z1582,Z5611,Z1582,Z1582⟩,⟨Z2563,Z6807,Z2563,Z2563⟩,⟨Z3645,(R Z7508 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R Z7743 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1814 u100 100),Z6082,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2944 57),(R Z6942 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4231,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5279 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z6411 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),(R Z7124 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4731,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,(R Z5453 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z6732,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z7299,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z5013,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1602,(R (R Z5672 u100 100) u107 107),Z1602,Z1602⟩,⟨(R Z2608 u118 118),(R Z6838 u119 119),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3696,(R Z7557 u44 44),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z7603,(R u1 Z14 1)⟩,⟨Z772,(R (R Z5067 u20 20) u84 84),Z772,Z772⟩,⟨(R Z1655 u128 128),Z5778,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2662 u119 119),Z6861,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,Z7771,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5185 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1911 117),Z6182,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4339,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 Z1217 120),(R Z5338 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2186,Z6570,Z2186,Z2186⟩,⟨Z3341,Z7170,Z3341,Z3341⟩⟩,⟨⟨Z621,Z4932,Z621,Z621⟩,⟨Z1485,(R Z5526 u100 100),Z1485,Z1485⟩,⟨(R u112 Z2484 112),Z6757,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3563,Z7415,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7663 u44 44),(R u65 Z31 65)⟩,⟨(R u112 Z800 112),(R (R Z5089 u20 20) u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2764 117),Z6887,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4141 u20 20) u84 84) u100 100),Z7809,(R u7 Z306 7)⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6278 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),(R Z7032 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z460,Z4439,Z460,Z460⟩,⟨Z1296,(R Z5381 u90 90),Z1296,Z1296⟩,⟨Z2299,Z6642,Z2299,Z2299⟩,⟨Z3390,Z7212,Z3390,Z3390⟩⟩,⟨⟨Z656,(R Z4957 u107 107),Z656,Z656⟩,⟨Z1554,Z5572,Z1554,Z1554⟩,⟨(R u57 Z2521 57),Z6785,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,Z7463,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7715,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z5114 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),Z6022,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R Z6913 u44 44),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4172 u20 20) u84 84),(R (R Z7845 u44 44) u119 119),(R u71 Z327 71)⟩,⟨Z1119,(R Z5248 u100 100),Z1119,Z1119⟩,⟨(R u38 Z2031 38),(R Z6362 u28 28),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7078 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),Z4587,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨(R Z2344 u125 125),Z6714,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3455,Z7269,Z3455,Z3455⟩⟩,⟨⟨Z693,(R Z4982 u107 107),Z693,Z693⟩,⟨Z1586,(R Z5619 u107 107),Z1586,Z1586⟩,⟨Z2576,Z6811,Z2576,Z2576⟩,⟨Z3653,(R Z7523 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4050 u20 20) u84 84),(R (R Z7747 u28 28) u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5151 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z6106,Z1819,Z1819⟩,⟨(R u57 Z2948 57),(R Z6961 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4255 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5291,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),Z6430,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7135 u28 28),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4907 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,(R Z5475 u107 107),Z1427,Z1427⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,⟨Z3506,(R Z7322 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R Z5023 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R (R Z5679 u100 100) u107 107),Z1606,Z1606⟩,⟨Z2619,(R Z6843 u28 28),Z2619,Z2619⟩,⟨Z3712,(R Z7568 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7609,(R u1 Z18 1)⟩,⟨(R Z782 u48 48),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1663 1),(R Z5795 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6867,Z2666,Z2666⟩⟩,⟨⟨(R u38 Z267 38),Z4119,(R Z7778 u44 44),(R u38 Z267 38)⟩,⟨Z1044,(R Z5194 u90 90),Z1044,Z1044⟩,⟨(R u38 Z1928 38),Z6202,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3019 57),Z7002,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4383,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),(R Z5346 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2204,(R Z6598 u119 119),Z2204,Z2204⟩,⟨Z3355,(R Z7184 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z631,(R Z4939 u90 90),Z631,Z631⟩,⟨(R Z1496 u125 125),(R Z5542 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2491 112),Z6762,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3569,Z7427,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R Z7688 u28 28),Z35⟩,⟨(R u112 Z804 112),(R (R Z5094 u20 20) u84 84),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1714,Z5974,Z1714,Z1714⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4150 u20 20) u84 84),(R (R Z7814 u44 44) u119 119),(R u7 Z314 7)⟩,⟨Z1089,(R Z5223 u100 100),Z1089,Z1089⟩,⟨(R u7 Z1992 7),Z6314,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u107 107),Z7048,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z473,(R Z4490 u100 100),Z473,Z473⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2318,Z6662,Z2318,Z2318⟩,⟨Z3424,Z7224,Z3424,Z3424⟩⟩,⟨⟨(R Z673 u30 30),Z4965,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1563,(R Z5588 u100 100),Z1563,Z1563⟩,⟨(R u121 Z2541 121),(R Z6789 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z7469,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R Z7728 u44 44),(R u65 Z67 65)⟩,⟨Z859,(R (R Z5119 u20 20) u84 84),Z859,Z859⟩,⟨Z1771,Z6038,Z1771,Z1771⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6926,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4191 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u118 118),(R Z5253 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z7097 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4615 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,Z5441,Z1378,Z1378⟩,⟨(R u62 Z2354 62),Z6719,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,Z7275,Z3470,Z3470⟩⟩,⟨⟨Z701,Z4990,Z701,Z701⟩,⟨Z1591,Z5642,Z1591,Z1591⟩,⟨Z2584,Z6818,Z2584,Z2584⟩,⟨Z3663,(R Z7529 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4059 u90 90),(R Z7752 u28 28),(R Z163 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,(R Z6130 u28 28),Z1825,Z1825⟩,⟨(R u121 Z2953 121),(R Z6967 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4273 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u44 44),(R Z6478 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3318,(R Z7148 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z5498,Z1447,Z1447⟩,⟨Z2418,Z6741,Z2418,Z2418⟩,⟨Z3522,(R Z7352 u119 119),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5693 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩,⟨Z3718,(R Z7588 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R Z7623 u44 44),(R u65 Z22 65)⟩,⟨(R u112 Z788 112),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1680,Z5823,Z1680,Z1680⟩,⟨Z2680,Z6876,Z2680,Z2680⟩⟩,⟨⟨Z294,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7787 u44 44),Z294⟩,⟨(R u117 Z1056 117),(R (R Z5199 u90 90) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1940 38),Z6222,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z3029 57),Z7014,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4397,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5355 u90 90) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u44 44),Z6610,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨Z646,(R Z4946 u90 90),Z646,Z646⟩,⟨(R u126 Z1530 126),Z5549,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6775 u44 44),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7695 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R (R Z5102 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5990 u28 28),Z1726,Z1726⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6895,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7827 u44 44),(R u71 Z318 71)⟩,⟨Z1103,Z5229,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6330,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7061,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4555 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1362 u28 28),(R Z5417 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,⟨Z3430,(R Z7252 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z681,(R Z4970 u107 107),Z681,Z681⟩,⟨Z1578,(R Z5596 u100 100),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6795,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R Z7484 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R (R Z7737 u28 28) u44 44),(R u65 Z71 65)⟩,⟨Z882,(R (R Z5126 u20 20) u84 84),Z882,Z882⟩,⟨Z1790,Z6057,Z1790,Z1790⟩,⟨(R u57 Z2940 57),Z6933,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4215,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z6394,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),(R Z7103 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4643,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1386,(R Z5446 u100 100),Z1386,Z1386⟩,⟨(R u62 Z2367 62),Z6725,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3475,(R Z7288 u44 44),Z3475,Z3475⟩⟩,⟨⟨Z705,(R Z4996 u100 100),Z705,Z705⟩,⟨Z1597,(R Z5666 u100 100),Z1597,Z1597⟩,⟨Z2590,Z6830,Z2590,Z2590⟩,⟨Z3677,(R Z7542 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4081,(R Z7760 u28 28),(R u76 Z178 76)⟩,⟨(R Z940 u20 20),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨(R u121 Z2961 121),(R Z6982 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4283 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,(R Z5317 u90 90),Z1184,Z1184⟩,⟨Z2164,(R Z6534 u28 28),Z2164,Z2164⟩,⟨Z3323,(R Z7154 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4919 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1471 u30 30),Z5511,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2431 112),Z6746,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3530,Z7367,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5701 u100 100),Z1637,Z1637⟩,⟨Z2643,(R Z6852 u44 44),Z2643,Z2643⟩,⟨Z3737,(R Z7592 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7597,(R u1 Z7 1)⟩,⟨Z754,(R (R Z5063 u20 20) u84 84),Z754,Z754⟩,⟨Z1646,Z5766,Z1646,Z1646⟩,⟨Z2659,Z6858,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R Z7766 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5178 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R Z4311 u90 90),Z387,Z387⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5330 u90 90),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2180,(R (R Z6555 u28 28) u44 44),Z2180,Z2180⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z4928 u107 107),Z599,Z599⟩,⟨Z1479,(R Z5522 u100 100),Z1479,Z1479⟩,⟨(R Z2453 u107 107),Z6753,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3547,(R Z7388 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7636,(R u65 Z28 65)⟩,⟨(R u112 (R u76 Z797 76) 112),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u65 Z1698 65),Z5868,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2697 120),Z6884,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4135 u20 20) u84 84),(R Z7802 u119 119),(R u7 Z302 7)⟩,⟨Z1070,Z5208,Z1070,Z1070⟩,⟨(R u38 Z1950 38),Z6262,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3034 57),Z7025,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4423 u100 100),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5374 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6626 u119 119),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3385,Z7199,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5558 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3593,(R Z7451 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7709,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z5109 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6010,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6900 u119 119),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4169 u20 20) u84 84),(R Z7837 u44 44),(R u71 Z324 71)⟩,⟨Z1113,Z5241,Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z6350,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3119 u128 128),Z7074,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4567,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨Z2336,(R Z6706 u119 119),Z2336,Z2336⟩,⟨Z3451,Z7265,Z3451,Z3451⟩⟩,⟨⟨Z689,Z4978,Z689,Z689⟩,⟨Z1583,Z5612,Z1583,Z1583⟩,⟨Z2566,(R Z6808 u28 28),Z2566,Z2566⟩,⟨Z3647,Z7517,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3903 u20 20) u84 84),(R (R Z7744 u28 28) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R (R (R Z5133 u20 20) u84 84) u100 100),Z897,Z897⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6086 u44 44),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),(R Z6945 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5283 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),(R Z7128 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4904 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,Z5465,Z1392,Z1392⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6733,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3501,Z7300,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z5015,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1603,(R (R Z5674 u100 100) u107 107),Z1603,Z1603⟩,⟨(R Z2611 u118 118),(R Z6839 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3707,(R Z7561 u44 44),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z7605,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R (R Z5068 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1656 u128 128),Z5788,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2663,(R Z6862 u119 119),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4102,(R Z7772 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R (R Z5186 u20 20) u84 84),Z969,Z969⟩,⟨(R u117 Z1914 117),Z6190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6997 u28 28) u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4347,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z5339 u90 90),Z1222,Z1222⟩,⟨Z2187,Z6582,Z2187,Z2187⟩,⟨Z3351,Z7173,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4935,Z625,Z625⟩,⟨Z1487,(R Z5527 u100 100),Z1487,Z1487⟩,⟨(R u112 Z2485 112),Z6759,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3564,Z7416,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7668,(R u65 Z32 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),Z5962,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6888,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7810,(R u7 Z307 7)⟩,⟨Z1080,Z5216,Z1080,Z1080⟩,⟨(R u7 Z1986 7),Z6286,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3055 121),(R Z7036 u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4445,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5384 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2308,Z6646,Z2308,Z2308⟩,⟨Z3413,(R Z7217 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z657,Z4958,Z657,Z657⟩,⟨Z1557,Z5576,Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z6786,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,(R Z7464 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7723 u44 44),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6026 u119 119),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z6919,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4182 u20 20) u84 84),(R Z7849 u44 44),(R u71 Z328 71)⟩,⟨(R Z1124 u118 118),(R (R Z5249 u100 100) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6363 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7081 u119 119),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4599 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1374,(R Z5434 u107 107),Z1374,Z1374⟩,⟨(R Z2345 u125 125),Z6715,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,(R Z7271 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨Z1588,(R Z5624 u107 107),Z1588,Z1588⟩,⟨Z2579,Z6812,Z2579,Z2579⟩,⟨Z3654,(R Z7524 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4051 u20 20) u84 84),(R Z7749 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5152 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u121 Z2949 121),Z6962,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4259 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5298,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z6434 u44 44),Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),Z7138,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4908 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R Z5480 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2412,(R Z6738 u28 28),Z2412,Z2412⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z5027 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5681 u100 100),Z1614,Z1614⟩,⟨Z2620,(R (R Z6844 u28 28) u44 44),Z2620,Z2620⟩,⟨Z3713,(R Z7578 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7613,(R u65 Z19 65)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),(R Z5805 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R Z6873 u119 119),Z2668,Z2668⟩⟩,⟨⟨Z268,(R (R Z4122 u20 20) u84 84),Z7779,Z268⟩,⟨(R Z1046 u53 53),(R Z5195 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u38 Z1931 38),Z6206,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3020 57),Z7009,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4387 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5347 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨Z3357,Z7185,Z3357,Z3357⟩⟩,⟨⟨Z632,(R (R Z4940 u90 90) u100 100),Z632,Z632⟩,⟨(R Z1497 u125 125),Z5543,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 Z2493 112),(R Z6763 u119 119),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3570,(R Z7434 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z7689 u28 28),(R u1 Z36 1)⟩,⟨Z811,(R (R Z5096 u20 20) u84 84),Z811,Z811⟩,⟨Z1715,Z5978,Z1715,Z1715⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6892,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4151 u20 20) u84 84),Z7815,(R u7 Z315 7)⟩,⟨(R Z1097 u30 30),Z5225,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),Z6318,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7049 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z479 76),(R Z4492 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,(R Z5403 u90 90),Z1341,Z1341⟩,⟨Z2319,Z6666,Z2319,Z2319⟩,⟨Z3425,(R Z7244 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z676 u30 30),Z4966,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1564,(R (R Z5589 u100 100) u107 107),Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z6790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z7470 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R Z7733 u28 28),(R u65 Z68 65)⟩,⟨Z864,(R (R Z5121 u20 20) u84 84),Z864,Z864⟩,⟨Z1773,Z6042,Z1773,Z1773⟩,⟨(R u57 Z2937 57),Z6927,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4195,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u118 118),(R Z5256 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2086 57),Z6382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7099,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4619 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,Z5442,Z1379,Z1379⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6720,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3471,Z7276,Z3471,Z3471⟩⟩,⟨⟨Z702,(R Z4992 u100 100),Z702,Z702⟩,⟨Z1592,Z5646,Z1592,Z1592⟩,⟨Z2585,Z6821,Z2585,Z2585⟩,⟨Z3670,(R (R Z7530 u28 28) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4067,(R (R Z7753 u28 28) u119 119),(R Z164 u20 20)⟩,⟨Z932,(R (R (R Z5159 u20 20) u84 84) u107 107),Z932,Z932⟩,⟨Z1828,Z6134,Z1828,Z1828⟩,⟨(R u121 Z2955 121),Z6969,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4275 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5306,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u44 44),(R Z6490 u119 119),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3319,Z7149,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4913 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1461,Z5502,Z1461,Z1461⟩,⟨(R Z2423 u48 48),Z6743,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3524,(R Z7354 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),Z5046,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,(R Z5696 u100 100),Z1633,Z1633⟩,⟨Z2632,Z6849,Z2632,Z2632⟩,⟨Z3722,(R Z7589 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7627 u44 44),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),Z5826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6877 u119 119),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7791 u44 44),(R Z295 u102 102)⟩,⟨(R u117 Z1058 117),(R Z5202 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z1945 38),Z6226,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3030 57),Z7017,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5357 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z6614 u44 44),Z2215,Z2215⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩,⟨⟨Z647,(R Z4947 u90 90),Z647,Z647⟩,⟨(R u126 Z1535 126),Z5550,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6778 u119 119),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3577,(R Z7440 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7697,(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1729 38),Z5994,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2842,Z6896,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4159 u20 20) u84 84),(R Z7828 u44 44),(R u71 Z319 71)⟩,⟨Z1104,Z5233,Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z6334 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7063,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5419 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2326,(R Z6686 u119 119),Z2326,Z2326⟩,⟨Z3441,(R (R Z7253 u28 28) u44 44),Z3441,Z3441⟩⟩,⟨⟨Z682,Z4971,Z682,Z682⟩,⟨Z1579,(R Z5597 u100 100),Z1579,Z1579⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6796 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3627,(R (R Z7485 u44 44) u119 119),Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R (R Z7740 u28 28) u119 119),Z88⟩,⟨Z884,(R (R (R Z5128 u20 20) u84 84) u100 100),Z884,Z884⟩,⟨Z1791,(R Z6062 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6938,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4218 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5272,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R Z6398 u119 119),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7113,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4647,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,(R Z5448 u100 100),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6726,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3489,Z7290,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R Z4997 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,(R Z5667 u100 100),Z1598,Z1598⟩,⟨Z2596,Z6831,Z2596,Z2596⟩,⟨Z3689,Z7544,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4082,(R Z7761 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z941 u20 20),(R (R Z5166 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1837,Z6150,Z1837,Z1837⟩,⟨(R u121 Z2962 121),Z6984,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4289 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R Z5321 u90 90),Z1196,Z1196⟩,⟨Z2167,(R Z6538 u28 28),Z2167,Z2167⟩,⟨Z3324,Z7155,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4920 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1472 u30 30),(R Z5512 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2435 112),(R Z6747 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,Z7372,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5058 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R Z5707 u100 100),Z1638,Z1638⟩,⟨Z2647,Z6853,Z2647,Z2647⟩,⟨Z3738,(R (R Z7593 u28 28) u44 44),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33111 ok33111)
