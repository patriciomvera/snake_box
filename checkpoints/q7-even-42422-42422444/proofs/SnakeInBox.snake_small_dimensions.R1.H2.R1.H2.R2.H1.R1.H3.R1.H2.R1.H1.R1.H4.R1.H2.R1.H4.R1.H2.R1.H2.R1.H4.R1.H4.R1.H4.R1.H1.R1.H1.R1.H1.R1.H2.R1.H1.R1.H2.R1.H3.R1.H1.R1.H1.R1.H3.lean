import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36181 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 8043735273822407524396) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140427) (lf 136354877866086) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040902862) (lf 8559955857719852957704) (lf 16040902862) (lf 16040902862))) (node (node (lf 7379382255801213173892) (lf 1026937269984591883) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 14630469684) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 666609715228344332) (lf 2056413) (lf 2056413))) (node (node (lf 14027202705) (lf 837753100688637976) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 1026926275271098432) (lf 12416508055) (lf 12416508055)) (node (lf 6241869901) (lf 1103496268921569316) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 7674611231267590848538) (lf 3277083) (lf 3277083))) (node (node (lf 12550660251) (lf 1035930175722176552) (lf 12550660251) (lf 12550660251)) (node (lf 15235375299) (lf 8412697198885266473044) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 138002669437008) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 96762929381424) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 10200743947) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1008900882987483180) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472298815690) (lf 1103472077786349576) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 811091) (lf 8191093033839028895752) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 119855223881739) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 16643981364) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 137998642118676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248821441) (lf 8560027917512914272268) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 9150539933640156676168) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 137999849930790) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 7453277329477995986980) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 14227767336) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 126458065109076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1130534361105285182) (lf 1908841) (lf 1908841)) (node (lf 3277151) (lf 111063023157322) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 11543830572) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 102261695397940) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 792708305905909768) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 1106026) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 954865382698156090) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 1130514567211335702) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 828744804740546580) (lf 3260681) (lf 3260681))) (node (node (lf 1252017190694215686) (lf 1026904285038542872) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823350956063) (lf 1117002667207360584) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 138000118366250) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359035) (lf 828759099599880230) (lf 3359035) (lf 3359035))) (node (node (lf 1302681) (lf 125352782102568) (lf 1302681) (lf 1302681)) (node (lf 57729259970569) (lf 125358956118106) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 134705744511046) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 122052099637316) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 12482723851) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 1008918473160097844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556937) (lf 1130493675819008012) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200461496) (lf 936823494653034504) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187857) (lf 774702702281457688) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961290) (lf 1130525562596212762) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 8560226080294565445652) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462613) (lf 1008900880973791272) (lf 101715094462613) (lf 101715094462613)) (node (lf 21475369008) (lf 1008918473831350348) (lf 21475369008) (lf 21475369008)) (node (lf 15504007331) (lf 138000521019440) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 828759099868315690) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 8043618180232095678508) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1035951068054077536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 1103509466953613406) (lf 7315742821) (lf 7315742821)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 954857686116761644) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1032298) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 6051225685288554807304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1138699) (lf 14228185172) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 1117015860944044084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 1103473178103300116) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 666609716570521612) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 864774698452910104) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 12885770304) (lf 12819161239) (lf 12819161239)) (node (lf 15101305051) (lf 1130534359360454692) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 7674755346455666966554) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 12885426216) (lf 14698373275) (lf 14698373275)) (node (lf 46734412161093) (lf 981901275455766612) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 134706147819630) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 1071953475720118320) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 9329000488) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 9150611975841031946284) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 1103475376321282056) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056437) (lf 828753600028393480) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 125353654567012) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 105565599039546) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400518164) (lf 1130534358286712852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 10182981044251920580612) (lf 116558433779736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 9150566955237920948296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 134701315194918) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 8781442902787499622436) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 1035947767908483112) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 116556689129556) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 16442392644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375457) (lf 1071971072872398928) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 105557411659787) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 105560230330420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 137997836812296) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 8560081958509419560968) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 8486484160886587736122) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972287513) (lf 1130534358420930582) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 1253527) (lf 126454038577176) (lf 1253527) (lf 1253527)) (node (lf 11732696719620923834398) (lf 954875278302806092) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17248821471) (lf 138000118513706) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 855785095410728998) (lf 3522875) (lf 3522875))) (node (node (lf 1581209) (lf 868392) (lf 1581209) (lf 1581209)) (node (lf 57730333745161) (lf 9150621008329054142554) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 138002265997386) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309929) (lf 122052099637318) (lf 3309929) (lf 3309929)))) (node (node (node (lf 22541666230281) (lf 12885426187) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 112158642372660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 1130496974353940492) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040507) (lf 8191291192222633558024) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 774702705905336344) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 8412634137495366893632) (lf 1466515) (lf 1466515)) (node (lf 104576584825607806998102042) (lf 1103475378200330276) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 6493992586751244533782) (lf 3211543) (lf 3211543))) (node (node (lf 10268876937) (lf 1116987273641295912) (lf 10268876937) (lf 10268876937)) (node (lf 141300197744817) (lf 1026932872340865100) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280612) (lf 134701986283568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 936842186350690346) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 136354475212896) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 6051162634893771505672) (lf 7315693613) (lf 7315693613)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 8412697176895033917484) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 16845283398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 6272631650169745866760) (lf 958547) (lf 958547))) (node (node (lf 614411) (lf 1026940570868416602) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1117018059967332404) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 1130500273425743892) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975096895) (lf 6125012663782550487052) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 7822338331533634011208) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101305045) (lf 101166210785318) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 7674593222366639472676) (lf 3309863) (lf 3309863))) (node (node (lf 10403094669) (lf 981896874993221672) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021381) (lf 123159530176596) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643239) (lf 138001460543550) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277145) (lf 114361557975108) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 8456044555) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 11543593004) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 134702523547656) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 8191102041038283653128) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 15301959780) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 7822338323837052616762) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653364884) (lf 1130494776001740822) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 936849886958714892) (lf 3350935) (lf 3350935))) (node (node (lf 10268876933) (lf 8412697165899917639704) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 9150593976835685220424) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321423) (lf 1130534359494672422) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 101166076330020) (lf 3244337) (lf 3244337))) (node (node (lf 1564831) (lf 1026943867054456872) (lf 1564831) (lf 1564831)) (node (lf 44535120453641) (lf 8412724223781565628506) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 134706147213380) (lf 57731139051561) (lf 57731139051561)) (node (lf 3514795) (lf 1071984267011932264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 864793387331960843) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664867) (lf 981894675969933364) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750395977) (lf 1103512759717183496) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 101164197281800) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 1032203) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 123157785346106) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1130500273828397082) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 936849887495585812) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 8265123241897275113548) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 1843393) (lf 918828887084269612) (lf 1843393) (lf 1843393)) (node (lf 127557309112456) (lf 119855224012890) (lf 127557309112456) (lf 127557309112456)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 1071984262045827160) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 13422911560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786243596) (lf 116555346772020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229187940496) (lf 138001058463756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411))) (node (node (lf 1187981) (lf 1008889885857579032) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703204) (lf 116561118134336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 1130500274499485732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 101165136642070) (lf 3326231) (lf 3326231))) (node (node (lf 828746454143238280) (lf 123151745187880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559289) (lf 1035940072937799756) (lf 17248559289) (lf 17248559289)) (node (lf 128108474425509) (lf 1103512762401538096) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 101166881472560) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300482) (lf 15301689444) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 630578719186059272) (lf 15906480301) (lf 15906480301)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 83569997447175) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 9150566939844758159404) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323595) (lf 1103463281693196296) (lf 130306155323595) (lf 130306155323595)) (node (lf 974899) (lf 738665110377365512) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 14630871130) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 126452293746740) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076869) (lf 137998641971220) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544902398014) (lf 7453178237092054122508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 918817893981454360) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 8265096218100487585864) (lf 16711622809) (lf 16711622809)) (node (lf 1810645) (lf 1130507971215212582) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 7674611236765148987428) (lf 3162411) (lf 3162411))) (node (node (lf 1810581) (lf 981901273039798312) (lf 1810581) (lf 1810581)) (node (lf 12027628456416746422278) (lf 125358553464916) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071984270166999206) (lf 138001460691006) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440987) (lf 12348751942) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 864785690750451723) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 11543756844) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 134699301765128) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 765686708007419912) (lf 1859763) (lf 1859763))) (node (node (lf 253959) (lf 15436144742) (lf 253959) (lf 253959)) (node (lf 8781505959783715651750) (lf 112162668904506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14899888278) (lf 134702523662358) (lf 14899888278) (lf 14899888278)) (node (lf 3383707) (lf 8191264172823892541452) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 8486511163792654336024) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1035937873914544200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926708908190) (lf 1130507971483648042) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 1044925280483475492) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 123153758814248) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 9150593986731289870426) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 16442392646) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424613) (lf 114354578571332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 1117002666804314164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632368042000) (lf 666609718919331852) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1693419988264583256) (lf 909801896486141960) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 981868287690604568) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 126456320278586) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794139) (lf 137999044624410) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 1044916484390305812) (lf 3260687) (lf 3260687))) (node (node (lf 1261056275853262868) (lf 864785690750451752) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144299262110) (lf 9150566957436944203852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 1130507971886301232) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729))) (node (node (lf 1335331) (lf 1116987273641361452) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 125359358771296) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 1130534362313244752) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3244399))) (node (node (node (lf 110510650499205) (lf 13690830855) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 1008926169741606964) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586627) (lf 1130517865075179532) (lf 6107586627) (lf 6107586627)) (node (lf 893021) (lf 6272559594774731063308) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 7822257240352062128152) (lf 11879456905) (lf 11879456905)) (node (lf 12416606375) (lf 119859653066816) (lf 12416606375) (lf 12416606375)) (node (lf 9224362949183415074970) (lf 134701180813348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522841) (lf 1071957876451164182) (lf 3522841) (lf 3522841))) (node (node (lf 10404368998033136959498) (lf 918836583665713192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004452) (lf 16443179078) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457357) (lf 1044936280431722544) (lf 3457357) (lf 3457357))) (node (node (lf 29139809902627) (lf 918828889097732140) (lf 29139809902627) (lf 29139809902627)) (node (lf 981896882577490058) (lf 15301853284) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 6124985639985762959368) (lf 61030076833871) (lf 61030076833871)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162635) (lf 15436071014) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040902830) (lf 6051207670890045292552) (lf 16040902830) (lf 16040902830))) (node (node (lf 900799099506311300) (lf 116555346771979) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1117012562409111604) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1130488178797658132) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 666609715362562060) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 125357211287616) (lf 12819259559) (lf 12819259559)) (node (lf 6510321749) (lf 1130517866685792292) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 828759098794573850) (lf 3293467) (lf 3293467))) (node (node (lf 14698143899) (lf 102261695397928) (lf 14698143899) (lf 14698143899)) (node (lf 124258908455107) (lf 981901274113589332) (lf 124258908455107) (lf 124258908455107)) (node (lf 61029942616103) (lf 16443179096) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 936845484885590064) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 94560953106439) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8486529189186280128556) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769868) (lf 1130493675550572552) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 811059) (lf 8560027915313891016712) (lf 811059) (lf 811059))) (node (node (lf 9887797121270128132100) (lf 119856096591962) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449600047) (lf 1032244) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 1130525562193559572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303889002688) (lf 828753600296828940) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29138736029701) (lf 8412670144302153367576) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104751532957909034) (lf 954873080621727816) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 1130514568285077542) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375405) (lf 7674638258362913259556) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 1117009263874179112) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1035944470984310868) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 16442245188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293535) (lf 114361558040656) (lf 3293535) (lf 3293535)))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 4630618117) (lf 4630618117)) (node (lf 58827026571307) (lf 12482723892) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 1103496267042521096) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 7453277314084833198088) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 868363) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 116560715481146) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 1130517865746268182) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 738671707312914452) (lf 3293449) (lf 3293449))) (node (node (lf 1252017190627065862) (lf 125354526933016) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823216705583) (lf 8043735291414593568844) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348688) (lf 1130514568553513002) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 7674638259462424887334) (lf 3391803) (lf 3391803))) (node (node (lf 1581215) (lf 126450951569448) (lf 1581215) (lf 1581215)) (node (lf 57730333810761) (lf 1026940570264436826) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 134706147213382) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408231) (lf 127550328864836) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 102263037575179) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 112157300195380) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 1103473177566429196) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905574121656) (lf 74772696842248) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1140957193) (lf 7084324427007554584600) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 12483280954) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961242) (lf 1130534358689366042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 8781587009179482718228) (lf 3227925) (lf 3227925))) (node (node (lf 10268893321) (lf 1035922479140667432) (lf 10268893321) (lf 10268893321)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1130514568956166192) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8560081977201117233194) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 837764095804915756) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 15033253984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 1130534363252768862) (lf 7315742797) (lf 7315742797)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 116559775957036) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 136347898544234) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 6125012661583527231496) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 123153758814260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 8191020978444014092300) (lf 2007261) (lf 2007261))) (node (node (lf 3422773267) (lf 105563317338136) (lf 3422773267) (lf 3422773267)) (node (lf 104465954128038) (lf 1116998268758081600) (lf 104465954128038) (lf 104465954128038)) (node (lf 14832853205) (lf 1130496976098770982) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 936833390794637338) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 918844280247222312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 8412724220483030745172) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 138004682702958) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 936853188446388286) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 1105960) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1026915281496997932) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298815628) (lf 1130496974085505032) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2007267) (lf 747672309632122888) (lf 2007267) (lf 2007267))) (node (node (lf 13758472325) (lf 15301640199) (lf 13758472325) (lf 13758472325)) (node (lf 16040468655) (lf 8043681238323460374586) (lf 16040468655) (lf 16040468655)) (node (lf 134155184283858) (lf 1130488178931875862) (lf 134155184283858) (lf 134155184283858)) (node (lf 3252619) (lf 8560054939110678544396) (lf 3252619) (lf 3252619))) (node (node (lf 83418980840614172431630340) (lf 9150539907251877609496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 8486511190180933402696) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577569822) (lf 137999850078246) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522861) (lf 101166076166180) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 119853881704488) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 16845045828) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408225) (lf 122058139484248) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 1105972) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 12885426228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130525561388253192) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 101164197117960) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 981886980462428218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 1130493676758532122) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 7674593213570546450452) (lf 3244301) (lf 3244301))) (node (node (lf 1237139) (lf 1035911485635477528) (lf 1237139) (lf 1237139)) (node (lf 12953575611) (lf 116561923440716) (lf 12953575611) (lf 12953575611)) (node (lf 15101305041) (lf 1130525563669954602) (lf 15101305041) (lf 15101305041)) (node (lf 3211583) (lf 101166210383910) (lf 3211583) (lf 3211583))) (node (node (lf 1843353) (lf 136347495776296) (lf 1843353) (lf 1843353)) (node (lf 128107132035209) (lf 1035947769519194202) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030211084331) (lf 1130525565817438282) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342697) (lf 1044946171204403274) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40134926016521) (lf 954873081225707592) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 981901273039798324) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 1103478675124649996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007723) (lf 1044909887320686600) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 94568200896536) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 918839884214009920) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 1130496975964553252) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 6494001593950499291158) (lf 3227927) (lf 3227927))) (node (node (lf 12416393365) (lf 94566456066088) (lf 12416393365) (lf 12416393365)) (node (lf 17248559295) (lf 125358016593996) (lf 17248559295) (lf 17248559295)) (node (lf 107598678058756990325784612) (lf 138000521166896) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227975) (lf 936842186350706730) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 15033417824) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315497005) (lf 6124949611188743929864) (lf 7315497005) (lf 7315497005)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 8486484153190006341676) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947084) (lf 134705744666728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007735) (lf 6493992579054663139336) (lf 1007735) (lf 1007735))) (node (node (lf 1155211) (lf 119856096428122) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 125352782102580) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 134702523645972) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 6272586616372495335436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 9150485864056349065240) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 8265060189303468556360) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101305037) (lf 134702523793446) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 747687704002871332) (lf 3326247) (lf 3326247))) (node (node (lf 14832328853) (lf 1008918473160097832) (lf 14832328853) (lf 14832328853)) (node (lf 97926090784102505085681668) (lf 9150593983432754987092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 1130514569895690302) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 12348751940) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 94561490010123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1116987273641803820) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 138001058430984) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 1117018060974129252) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8043699252721969889338) (lf 12819226791) (lf 12819226791)) (node (lf 134155184283796) (lf 1130496975025029142) (lf 134155184283796) (lf 134155184283796)) (node (lf 3416479) (lf 101164465717260) (lf 3416479) (lf 3416479))) (node (node (lf 14295441557) (lf 119856968712216) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998078618) (lf 1008916276150272072) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321375) (lf 1103478677137915946) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 1044936279626416164) (lf 3309873) (lf 3309873))) (node (node (lf 1826975) (lf 123152416636968) (lf 1826975) (lf 1826975)) (node (lf 57730333745223) (lf 8486511200076538052698) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 138004682096708) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539297) (lf 104459510775870) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 918836583665713163) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 1008916274136809524) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 1130534357481406472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 774702701744554008) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 9150593969139103825978) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426767385) (lf 138001058578458) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 936830091722784788) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 10201579544) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 8412697194487219961932) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 134702523875376) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 101166210547750) (lf 3375425) (lf 3375425))) (node (node (lf 15100747921) (lf 981879282806980652) (lf 15100747921) (lf 15100747921)) (node (lf 15570903176) (lf 136354072559706) (lf 15570903176) (lf 15570903176)) (node (lf 58830516477995) (lf 134704133767248) (lf 58830516477995) (lf 58830516477995)) (lf 3457387))) (node (node (node (lf 79791760605864921497911300) (lf 954875276826345483) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 14227767348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 1026904284635496472) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 9150539929242110165056) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675210) (lf 134702523777060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 101165136658454) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 426024) (lf 1269787) (lf 1269787)) (node (lf 17248559281) (lf 13691076684) (lf 17248559281) (lf 17248559281)) (node (lf 130307766132901) (lf 1130534360165761072) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162443) (lf 101166881488944) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1117018059967381604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307430383788) (lf 7453115184498247565320) (lf 130307430383788) (lf 130307430383788)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 83569997447179) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 981879285223211052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 1130484879457419272) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007715) (lf 7453223270889304653832) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 1117012563415990362) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 868404) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076821) (lf 1130514567077117972) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544365527102) (lf 8191048000041778364428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 112160387203096) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 8486457146985404858440) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810637) (lf 134701315031078) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 8560054952304818077732) (lf 3195179) (lf 3195179))) (node (node (lf 1810573) (lf 1008922871206674472) (lf 1810573) (lf 1810573)) (node (lf 98531217785703672605851654) (lf 9150611997831264501844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558852821158) (lf 1130525565012131902) (lf 127558852821158) (lf 127558852821158)) (node (lf 3473755) (lf 127555697705030) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 1116987274044571692) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 137997836648456) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7674611221371986198536) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 15435874315) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 918836587021303866) (lf 1450033) (lf 1450033)) (node (lf 1720470) (lf 138001058545686) (lf 1720470) (lf 1720470)) (node (lf 3178761) (lf 8781559983183671934988) (lf 3178761) (lf 3178761))) (node (node (lf 10256524826167014998022) (lf 123155503644696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 13422641224) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 134701583466538) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 1071946878650351652) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 125351439925288) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1008926171754922074) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 16845045830) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457381) (lf 5906153540) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 1026922976333217803) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 109959619084340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912858317001) (lf 1130484879725854732) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988130267224) (lf 936823494653018120) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695903) (lf 1008889885857480728) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 12483117114) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133398212635) (lf 1130514567479771162) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 7674755343157132083220) (lf 3293455) (lf 3293455))) (node (node (lf 10330573011789929414664) (lf 918828887084204072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 981896877409255500) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 134701986119728) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 91265371242534) (lf 3506497) (lf 3506497))) (node (node (lf 2617548835) (lf 94566456131628) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1026943868799320160) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 134705744511064) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 13690830859) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 1026940568519524404) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586579) (lf 137998105247756) (lf 6107586579) (lf 6107586579)) (node (lf 1711434936395595868) (lf 6493920523659648335884) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14026940553) (lf 8043618169236979400728) (lf 14026940553) (lf 14026940553)) (node (lf 12416606359) (lf 9150566950839874437184) (lf 12416606359) (lf 12416606359)) (node (lf 1810525) (lf 134701180829732) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 936831191771381782) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426501148682) (lf 954865381221548072) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5033730115) (lf 13691240524) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260004) (lf 16845832262) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490125) (lf 1071957878195994672) (lf 3490125) (lf 3490125))) (node (node (lf 29140078338083) (lf 112161729380396) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982089117834) (lf 1117018060370149476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 6493920521460625080328) (lf 69826438324303) (lf 69826438324303)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 8412670155297269645356) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 1117019159881777254) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 6124994647185017716744) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900803497552822404) (lf 116557561544788) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 792728653582860428) (lf 119855223881780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 1103472078591655956) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 7453151215494289850380) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 7527136356769936703512) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 1026926276613275712) (lf 12819259543) (lf 12819259543)) (node (lf 6510321741) (lf 134701180977188) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 936849887898239002) (lf 3326235) (lf 3326235))) (node (node (lf 12550627475) (lf 12482723880) (lf 12550627475) (lf 12550627475)) (node (lf 55530505150531) (lf 119860995244116) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 138003608961118) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 96762929397808) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 105557411561483) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1026915280154820652) (lf 15503581351) (lf 15503581351)) (node (lf 1062963875027697804) (lf 1103473177297993736) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 679987) (lf 8781388844198808289288) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 15033491552) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 136347898544180) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 1103509461987557396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 8486457120597125791768) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 8265123239698251857992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451359) (lf 1103496269055787046) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391789) (lf 792723700276658212) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 116556688949288) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 14227947604) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 16844898372) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 999913478834339920) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 2483200005) (lf 2483200005)) (node (lf 58826892337187) (lf 102263037575220) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966989007) (lf 1130517864806744072) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 7674638242969750470664) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 1138794) (lf 1187975) (lf 1187975)) (node (lf 35737416572945) (lf 9150539925943575281722) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287332377) (lf 134700241453078) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 738671707447132180) (lf 3326217) (lf 3326217))) (node (node (lf 10268893331) (lf 9150611964845915668504) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705567) (lf 8265096220299510841420) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401323098192) (lf 1130517867088445482) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440955) (lf 792724799788285990) (lf 3440955) (lf 3440955))) (node (node (lf 1843359) (lf 15435874344) (lf 1843359) (lf 1843359)) (node (lf 48933703852041) (lf 1035947768177016922) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093896) (lf 138004682096710) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457383) (lf 130849266401348) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 954868679756480523) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 13690830900) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 1130494775330652172) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410180968632) (lf 7674755336560062316552) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473613) (lf 7822194189957278826520) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 1116994970625966138) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357895706) (lf 1103473179177041956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326229) (lf 1044916484390453268) (lf 3326229) (lf 3326229))) (node (node (lf 12416393367) (lf 94565113888808) (lf 12416393367) (lf 12416393367)) (node (lf 12953575609) (lf 9150593979034708475980) (lf 12953575609) (lf 12953575609)) (node (lf 57731139018789) (lf 1103496269726875696) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 936849888971980842) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1117015860944126048) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 1103512766159634536) (lf 7315742765) (lf 7315742765)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 954857687458938924) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132458639373) (lf 16644030584) (lf 51132458639373) (lf 51132458639373)) (node (lf 974965) (lf 6493947543058389352456) (lf 974965) (lf 974965))) (node (node (lf 221195) (lf 116556688949259) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 125351439925300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 1130496974890811412) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 8559955859918876213260) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 7822320290746845429784) (lf 5570256915) (lf 5570256915)) (node (lf 104465954128022) (lf 136352327729216) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832853197) (lf 1103478676869480486) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 6494001601647080685604) (lf 3227943) (lf 3227943))) (node (node (lf 1269909) (lf 954873077803057192) (lf 1269909) (lf 1269909)) (node (lf 55531042054213) (lf 8486511196778003169364) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 138001460527166) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 104465953390654) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 327691) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 126455380754476) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7674593206973476683784) (lf 2007251) (lf 2007251))) (node (node (lf 13758734477) (lf 15301927012) (lf 13758734477) (lf 13758734477)) (node (lf 11745452199) (lf 8486403096093294919738) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269653364884) (lf 1103472078725873686) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260675) (lf 8560081960708442816524) (lf 3260675) (lf 3260675))) (node (node (lf 10268876947) (lf 954846692342661144) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276699) (lf 1008916274808094792) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321435) (lf 1130525563401519142) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 101166076182564) (lf 3178801) (lf 3178801))) (node (node (lf 1302683) (lf 14630469672) (lf 1302683) (lf 1302683)) (node (lf 48933703852103) (lf 14228111444) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 138003608223812) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440993) (lf 127555697705048) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 425995) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 918844280247222324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1103509461182251016) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 101164197134344) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 119859250413626) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769417) (lf 1130494776270176282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 7674611227969055965204) (lf 3260685) (lf 3260685))) (node (node (lf 1302679) (lf 10201415704) (lf 1302679) (lf 1302679)) (node (lf 106115691405487) (lf 9150539935839179931724) (lf 106115691405487) (lf 106115691405487)) (node (lf 17248821457) (lf 1103509463463952426) (lf 17248821457) (lf 17248821457)) (node (lf 3277119) (lf 101166210400294) (lf 3277119) (lf 3277119))) (node (node (lf 1581201) (lf 16643981352) (lf 1581201) (lf 1581201)) (node (lf 15570960585) (lf 14630600794) (lf 15570960585) (lf 15570960585)) (node (lf 59930564976683) (lf 1103509465611436106) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 1044949469739286608) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926082057) (lf 954873077803057163) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786292772) (lf 1008922871206674484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322190992) (lf 1130500272888872972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 1071931485487562760) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 774702707247513624) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 112163071557696) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1103478676735262756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 116553870114856) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526449) (lf 126457528238156) (lf 12953526449) (lf 12953526449)) (node (lf 107598678076771388835266596) (lf 1130525564072607792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 1044928579018358826) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1117015861346893920) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 6272523563778688778248) (lf 15906676941) (lf 15906676941)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 981879283881033772) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1103458883646619656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 828752500516749320) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 14630469639) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 15435874356) (lf 4228259887) (lf 4228259887)) (node (lf 51132995625029) (lf 138001058529300) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529118) (lf 7010456379322219577356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 8265060162915189489688) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 112163608428616) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 101166210834470) (lf 1843421) (lf 1843421)) (node (lf 3408169) (lf 8560036937906308562980) (lf 3408169) (lf 3408169))) (node (node (lf 14832328845) (lf 112157300195368) (lf 14832328845) (lf 14832328845)) (node (lf 97926681079912863791333380) (lf 1008922873220038740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1130517868430622782) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 130854232637508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 837764092583575559) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 94566456573996) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1103486371437723656) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 8781397851398063046664) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 1117018061242564708) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 8486421110491804434490) (lf 16040452263) (lf 16040452263)) (node (lf 14967005335) (lf 1103478675795738646) (lf 14967005335) (lf 14967005335)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 9150566928849641881624) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998013082) (lf 125357748158536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967070927) (lf 1130500274902138922) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 90164651655204) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 15033172008) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 1008926170412744794) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 138002265882694) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375461) (lf 936853182003937342) (lf 3375461) (lf 3375461)))) (node (node (node (lf 738671712145571973) (lf 954865381221548043) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 102815948431523) (lf 109958276907060) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396576851988690042896) (lf 666609718516678668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164312) (lf 855758701897170952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433735) (lf 83566373699608) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 125356808634426) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691792317210304249880) (lf 1130507970409906202) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 1044916484390289428) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 1116976278928293912) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325103) (lf 981896876067078220) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 138001058758704) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193))) (node (node (lf 15101075601) (lf 94565113954348) (lf 15101075601) (lf 15101075601)) (node (lf 127557309112456) (lf 14630764634) (lf 127557309112456) (lf 127557309112456)) (node (lf 109412288176133265261609034) (lf 1130525566220091472) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506539))) (node (node (node (lf 79791760605869319544422404) (lf 981896878281670732) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 1117009263874179124) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 137998105100300) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 6051198665889813790732) (lf 1007725) (lf 1007725))) (node (node (lf 14026940557) (lf 83569997676568) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 8412697187890150195264) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675162) (lf 138001058660388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424537) (lf 936849887629803542) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 136347495333928) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231119024) (lf 1117004865827848268) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008067021611234) (lf 138001461477438) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3195211) (lf 936849889374634032) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 125352782151780) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 7674476113383164837896) (lf 1957999) (lf 1957999)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 83572212711448) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 1008900881645305900) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130305886871693) (lf 1103466580228128776) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007699) (lf 7674584199774221926408) (lf 1007699) (lf 1007699))) (node (node (lf 9887652990688889487364) (lf 119855223881735) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 136347495776308) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130517865612050452) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 8781343810401557757964) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 9150503878454858579992) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 954873079279550536) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 137999849914406) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 828759099465662500) (lf 3244331) (lf 3244331))) (node (node (lf 120956615032972) (lf 1026937269984591912) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027736542807803314182) (lf 1026937271729553492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857454854310) (lf 1103509464806129726) (lf 130857454854310) (lf 130857454854310)) (node (lf 3490139) (lf 130854232637510) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331929636) (lf 954865381221548084) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 134699301781512) (lf 6375989319) (lf 6375989319)) (node (lf 1126034062429536434) (lf 828759097586614280) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 647199) (lf 15436177510) (lf 647199) (lf 647199)) (node (lf 26941189365801) (lf 8043735281518988918842) (lf 26941189365801) (lf 26941189365801)) (node (lf 1818774) (lf 1130507970141470742) (lf 1818774) (lf 1818774)) (node (lf 3211529) (lf 6051207677487115059220) (lf 3211529) (lf 3211529))) (node (node (lf 10256524826167014998022) (lf 9150593950447406153752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 136352864600136) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 138000118349866) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 8781695104366632828964) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 15301640232) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 8486529214475047567450) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 134705073340486) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506533) (lf 122052099489860) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 102263910383674) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 954875276826345524) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573325) (lf 1130488178260787212) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956185273) (lf 74772696825864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695919) (lf 1026904284635398168) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1116994970223198266) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130517866014703642) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 936830092259754004) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 954857684640038952) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 8412724216084984234060) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 138000521003056) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 1044926379995103270) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 7527109346167288709164) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 126458870415456) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176132714901618730) (lf 134706147213400) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 112158642372615) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 1035947767908483124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1130525561656688652) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 828743704692031500) (lf 2105595) (lf 2105595))) (node (node (lf 1450129) (lf 8264979098121896673304) (lf 1450129) (lf 1450129)) (node (lf 12819308711) (lf 123158187999296) (lf 12819308711) (lf 12819308711)) (node (lf 6510321755) (lf 137999715713060) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 8191291199919214952470) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 981886979388424232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1117004866230616140) (lf 5033746499) (lf 5033746499)) (node (lf 1099008067021611172) (lf 138002266783818) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178833) (lf 96761721421872) (lf 3178833) (lf 3178833))) (node (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 15435907174) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7674512142180183867400) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479))))) (node (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 8486457131592242069548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458688581) (lf 16643981418) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040706222) (lf 6493929528659879837704) (lf 16040706222) (lf 16040706222))) (node (node (lf 900803498022609030) (lf 14227767303) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062946280693907620) (lf 15033172020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 1130493676355878932) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 7674512144379207122956) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 8412580072309605793816) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 126456722931776) (lf 12013854871) (lf 12013854871)) (node (lf 6241820749) (lf 1103509463061299236) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 7674701303260138422298) (lf 3195173) (lf 3195173))) (node (node (lf 14698111123) (lf 102263037575208) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 9150566961834990714964) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780423) (lf 134705745166440) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 1044931877553242160) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 126450682626059) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 125355869110316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 1130494775062216712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 6494001586253917896712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13758505101) (lf 15033171979) (lf 13758505101) (lf 13758505101)) (node (lf 11879702695) (lf 8043645209526441345082) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 1130531059751780372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 7010528436916257636364) (lf 3195139) (lf 3195139))) (node (node (lf 10182836929063844724740) (lf 954846691000483864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 119860189937736) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913153249393756454942) (lf 1130517866820010022) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 8560081973902582349860) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 1008926169741606952) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 1117009263874359380) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 138002668585028) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 1044949475108126800) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 94566456066059) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 1026926274868150324) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 134699301928968) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 792708307113869320) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 136348770959466) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 954865384040333370) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 1130525562327777302) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 7674584206371291693076) (lf 3178765) (lf 3178765))) (node (node (lf 10268893331) (lf 1026904286380720152) (lf 10268893331) (lf 10268893331)) (node (lf 11732417495893935505438) (lf 8412670172889455689804) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321425) (lf 134701583630378) (lf 15101321425) (lf 15101321425)) (node (lf 3506491) (lf 8560081975002093977638) (lf 3506491) (lf 3506491))) (node (node (lf 1253521) (lf 126452293746728) (lf 1253521) (lf 1253521)) (node (lf 57729796874249) (lf 126458467762266) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 1130517869235929162) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211625) (lf 114355115524166) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1117004865827602484) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 1103475376589717516) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 936823495189987336) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 8412490000317058220056) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 109964048269376) (lf 1466531) (lf 1466531)) (node (lf 104576584816600607743361050) (lf 1130494776941264932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 6125057705276382412822) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 11543085096) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575601) (lf 1008918475173527628) (lf 12953575601) (lf 12953575601)) (node (lf 107598678076773038304280644) (lf 1130517867491098672) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 93463186538538) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 837764097147093036) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 123153758896224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 5460866824533992112136) (lf 7315693645) (lf 7315693645)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 8265123224305089069100) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551661581) (lf 138001460928574) (lf 59928551661581) (lf 59928551661581)) (node (lf 958563) (lf 6125057697579801018376) (lf 958563) (lf 958563))) (node (node (lf 352267) (lf 1008926172627337306) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 15301640244) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (node (lf 1153058959936815324) (lf 8781316788803793485836) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10134659219) (lf 8265042148516679974936) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 12885934144) (lf 101167016493206) (lf 101167016493206)) (node (lf 1810651) (lf 1130500274633703462) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 1269901) (lf 13422362664) (lf 1269901) (lf 1269901)) (node (lf 55531042086981) (lf 1008922871877861460) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 134702925660222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 12348604484) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 1138728) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 9150620983040286703660) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 1130500272620437512) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 747672310840082440) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 15301640203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (node (lf 134154714497172) (lf 1130493676490096662) (lf 134154714497172) (lf 134154714497172)) (node (lf 3318163) (lf 909828289194442764) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 8265123213309972791320) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 123158724870216) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1103509463195516966) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569))) (node (node (lf 1302679) (lf 119855223881768) (lf 1302679) (lf 1302679)) (node (lf 57729796874311) (lf 1117009264277127252) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 134705744511044) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490145) (lf 130854232637528) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 8456142859) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 954873077803057204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1130531058946473992) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 936849886690279432) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 1032199) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 981886981804605498) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 1130496975293464602) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 7674638249566820237332) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 83571340296216) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 954875279644983372) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 1130531061228175402) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309887) (lf 909828290939273254) (lf 3309887) (lf 3309887))) (node (node (lf 1843345) (lf 1032232) (lf 1843345) (lf 1843345)) (node (lf 13960290440) (lf 1117012562409242714) (lf 13960290440) (lf 13960290440)) (node (lf 61030076801067) (lf 1071967769841221706) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 1044957166320730200) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79790579942186610048679940) (lf 13422878792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 1026937269984591924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 134702523580428) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 8781695088973470040072) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 954846689523826712) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 9150503900445091135552) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 792723702625468452) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 828759098526138390) (lf 3293463) (lf 3293463))) (node (node (lf 12416393353) (lf 119852807651368) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695665) (lf 9150621000632472748108) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304034852) (lf 1103509463866605616) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293511) (lf 855785096081817648) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 900814491930394668) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 126459138850916) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 6493884492663606050824) (lf 15906676909) (lf 15906676909)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 1026904287253135384) (lf 1138821) (lf 1138821)) (node (lf 56627600613411) (lf 119858310889516) (lf 56627600613411) (lf 56627600613411)) (node (lf 121510062301387) (lf 1130480481410842632) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 738665110243147784) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 14630469643) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1117019159478976564) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529086) (lf 693631313126834188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 8412634115505134338072) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 8043735289215570313288) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 138001058676774) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 8781397866791225835556) (lf 3457321) (lf 3457321))) (node (node (lf 1220749) (lf 13690830888) (lf 1220749) (lf 1220749)) (node (lf 97926681115941660810297348) (lf 1026937270387376212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857454854370) (lf 134702925807678) (lf 130857454854370) (lf 130857454854370)) (node (lf 3391835) (lf 114361557975110) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 837764092583575563) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 136350985551916) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 1130507969201946632) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6494019600652427411464) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 126453166194790) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 918836585679126586) (lf 16040583343) (lf 16040583343)) (node (lf 1818834) (lf 1130500273559961622) (lf 1818834) (lf 1818834)) (node (lf 3514795) (lf 909804095509413900) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 8412724187497681911832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126002723126591642) (lf 126457259802696) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070879) (lf 138001058709546) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 90165859614756) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 123159932829786) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 138002668585030) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391845) (lf 1044939574134636606) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 981886982408585274) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 13422362676) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396644407632502259728) (lf 1103463281961631756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 74771488866312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 837753097467265048) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 1035930175990972474) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900403601361141784) (lf 137999044608026) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244303) (lf 936830091722801172) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 837764092583575592) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325087) (lf 119860458373196) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 1103486374122078256) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 1044936279760633894) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880251703440) (lf 11543150636) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 127557309112456) (lf 1117012562812010586) (lf 127557309112456) (lf 127557309112456)) (node (lf 109412288176133265261609002) (lf 1103509466014089296) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539307))) (node (node (node (lf 79791760605869320014209030) (lf 1008918476045942860) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 116556688949300) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1130514566540247052) (lf 5704933395) (lf 5704933395)) (node (lf 1007709) (lf 6124985642184786214924) (lf 1007709) (lf 1007709))) (node (node (lf 1187977) (lf 10200973336) (lf 1187977) (lf 1187977)) (node (lf 1387172460461588500) (lf 981890278997311552) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029609626) (lf 1130507971080994852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490073) (lf 101165136805910) (lf 3490073) (lf 3490073))) (node (node (lf 10404224882845061103626) (lf 8456142888) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 112158642618444) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 16443179076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244363) (lf 101166881636400) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 136354743648356) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 6051198663690790535176) (lf 69826438324327) (lf 69826438324327)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 10201653272) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 123156845821996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 1130488177992351752) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007667) (lf 738665111585325064) (lf 1007667) (lf 1007667))) (node (node (lf 9887797105876965343236) (lf 119855828156506) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 8456585268) (lf 4228243495) (lf 4228243495)) (node (lf 51132995510293) (lf 134700107235348) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018049) (lf 7674584201973245181964) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 918817895323631640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 134701315047462) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 792723698934480932) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 1035944469373550632) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 1035944469642133588) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857387704486) (lf 1130531062570352702) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539291) (lf 936859785516154954) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331913224) (lf 1008908577555300404) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731143) (lf 137997836664840) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 792708305771692040) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 126452293746699) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 8265096210403906191418) (lf 35737416622121) (lf 35737416622121)) (node (lf 14899888278) (lf 137998776188950) (lf 14899888278) (lf 14899888278)) (node (lf 3227913) (lf 6124994653782087483412) (lf 3227913) (lf 3227913))) (node (node (lf 1252013892092182534) (lf 1008889887871205400) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956079) (lf 13422805064) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 134701583482922) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 1117018059967332392) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 1026940568922259546) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 138003608223814) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 114355115524164) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 981896874993221684) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 1103472078054785036) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200461544) (lf 1071931485487398920) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 7600842271574581133446) (lf 10200875032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 102263037968442) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 137999044771866) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 8191291198819703324692) (lf 3178773) (lf 3178773))) (node (node (lf 84122774184073) (lf 981879282806915112) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369022) (lf 8486511192379956658252) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 134701986136112) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 8781695105466144456742) (lf 3547567) (lf 3547567))) (node (node (lf 3422855203) (lf 7822257251347178405932) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 9150621011627589025888) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 138004682096728) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 981901273039798283) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577765) (lf 119853881704500) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 1103509461450686476) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 7010429357724455305228) (lf 2056429) (lf 2056429))) (node (node (lf 1712273) (lf 8412553050711841521688) (lf 1712273) (lf 1712273)) (node (lf 12819308695) (lf 9150593972437638709312) (lf 12819308695) (lf 12819308695)) (node (lf 6241869909) (lf 1130514568150859812) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 10671579283) (lf 1008908577555300392) (lf 10671579283) (lf 10671579283)) (node (lf 14161633475) (lf 8265123246295321624660) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 134704134553680) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 936845484885573680) (lf 3211601) (lf 3211601))) (node (node (lf 55528357437477) (lf 918828890439909420) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 126452293779558) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 666607517547266056) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p36181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x333c6a08c2b087e2f1c56c81752237030436986d70d4a1aac35d876b21d743ac039511981820e6c36b91178fca1daa88ac7110f4a1dba889c05d00be3482888c08f052e19cc3389111086a2ff45e38ad9048e0b2439686a50da61c24060910f02ea3332888cd271b6e443c21f87110d5e1dbc1cf510f83c2086a886c5892211427604986712139442e1238ad8a2130df41d05107a0da0abc882c02d04c1440e02e86730432422c0ec8d3522030abc13050ff83a214e287ec43f1ac1422604a908898e328b46388a30a1e325244a990d58bee2532638c5f71471075686a90bf04260bf469b90f120d2435417e90bf056619cc0d883590612075463850f580de000409d5013809e404a879c0ed086a43ca0eaccbb04ce0a74047806521fa068408481d4907f43d421a8c4483ab016c0728267053a023c41f81d501be10b487c41d58ce2032c0ea85391b0a28e450b851f143d20fe04c883f0ba235f287ec35b00ca334c8368019005a07240e6807f041a33d4072804121b243ee04e82c721ef1b243fb872ea1e30bf46aa50e98132436e22180dea1ab0bf40d890d4a1af1f9437550d5856603c486b81e300a2024c86a806520d219cc1ac80df06b60c240c790db04c6439c11390f11aaa18c42cb81e300ca43a487b8cbaa1f3030436b86ab0dd6050a87bc05b085a18cc87a8445097d43d614b90e521e7030436d82cb85961cce3578732a1e332ec0d08cd2a1df43b467081a9195543b60d081a5198d43ae002839aa1d3431c04150e7811a023c66750e581da03a462250db83c6014410650d78566024c86a806520d219cc31a863321ae06c41ac835b05fa0c2407880df031e436c0cb811f21ca34dc65d8d5519a60a740d0808d085a18cc318805b210e03b40748d811866012c2218383205143966aa8cf504ca34da86ec7f50dcd436e17e90dd0096436a871c20113ad43860a7807ea107420c35d50df85fa34da86bc01b21ae06c486e47018fb61c0286ec2b300ca19cc1ac82fd01e2072403f90db99ea43666aa82351865435e33f82b301264354143906905fa088c86b89c91a6e26063398247130e17dc4c050d792ca25ac2fb8962a1ab19cc0f58260a1a70d6c81750d18182433e36b90cd8d561c34845509b8526017484d80c0a197068409d50c985660c3a863c5bb042140be163902f043143163fa8708a187018403f50c18fee1bf285fc67f0ce60a241468097055e42ea85ec28d2177079413050b98fea1d9a85bc0c10dae42d635590b38ed60e62858c1b10ce642be154836706b1426e84d86daa15b18d40318065061d42ae33981b106ca0d62854c0c1214f1b5c35590a58dd604f2851c1b720d9428609d806f0dce1fd435d509f8fee1b82109c673012e084a84ec41b07ed408604c9020a137086484cc6af0e21425e0df81bb097d42560b7804b00fd424e40590918ffa1f3a847c71101821abc36d50898ce619c48444213855e0972107c20f0036084a846c095211102e605d80b92117078410c5089822e062a843c2c7210b030439690838fea1b4a840c0ed058e1cb435286d3018210c46e2507f887a371283ec1bf037641ee31984b8810b0184042507980ca0acc0f18226a0ef19fc3188629009e15ea83acfdb0ca941ce00e8031041941c632886970d73201c35c87f98ff219ea834d06920cd41be07b807ea0db19cc338906b812a062a7eec64d1fb941a617f8d8aa0cf18cc25d50658c96145c2555049a0921d02330c64b0cc107be0f681ef0c791ade32385bd0cbd1966251878d0cb21adc3f8506382920c3a830c0a70855417e32785a70ca941763268738a08341043a0505b8fd21cde3fe8736a09b19ec2a1904d0ff54166323869f062e198282bc7af0d6e1d6c1af505583d200ca829c6b90ea5414629f904f8f0e41363fe87aa895b192c23e8519026612b239cc6690d311ad639c835f0d6a1d5a825c8072093202439a504785e6408e33d90230e71411631f86588f131fb43c446f78d6e1bda821c79d0f621d1a3c2c7850f2b20243ca504190121f9a81fc7ed0e7140f6156825aa07714fc238c7eb0fda1eb2234c469019611c281cc1e703ca0cda81bc333066e025c0f282af04b540d6030903381f201fa818c2c9205f1c243fa872c866f19cc19b502d8eda40ae3ed86eca053034406b8032a04f19042b790258cf61ee4811c7ed0ffd07a60f381e90c79408622483faa03f113406f501d8a26109a80dc6370971199634f8664a033147c2a1501781ee01840b7807ea02b144c215501380c20f2c04150118c8e1992807c6470cc140362a3900b888a11ba804c67315bd401e03080f90105401607e900386da0b62800c7f50ef93ffe15586088a9715342a5868e9ffb111423780c70a713fee62084dd18953fe60d98547088a14e27eac67b06ba1fec3fe87548d671ffc35a87390ff61acc3f48fd49fef146c3474ff58a0219b41ed85e309c23fce33d87951fe320243fc4fef8562097212cc1eb04b1176633685e307b617627f6c63f0cae15a47f5c7e90f6f1ff43db4fe98cda14042f58fe784da19ec39487df10013f96289868e89d319b429184e908761a527f1c66d0a020f6c2734fe189fa138a7efc45f08ce037a7eec6570d2e3f6e3f38fd99012201a7ebc63f0b66133432d44838902120c0194fd58cb218641784fd38bca272232ac63f0ca9) (ReplayFast.packedGroup 6 0xdb483b44e9854e0b4a1a1c161012a27240fb8343035a41b40c7802d19062a7c0fe8a3488f30cf41ae4343939208e434c863f233e1fac3f68757046a07dc0b09089012a019c0d6874120da063c0168c8322f60d0c0fe8361149245dc1b68d348687058404a81f7035a063c836802d190619c43398067139242243a082390d3218fc8cf87e71012201c3f487fd0f2e1d0c326803b00b2199c4ea8a15107a278c0fc82df09d20c9419489e9068a0d0c125831508f201a44744699939208d40fb81612112025403386670ce606b4836818f005a1d0434c81fd190628d44f18a3309d20c5c4f44c838cfe19cc146828b14830a94130469982c242243338673153e2a745209197062e29241b0833d0eaa1d743fe875f0e86204c19286190d311d0631a830d21624362274c33d0e8111ee33991b288f31c7438d87e50fee1aa436a80c109d211e423d80128e830b7c8a28325046a1d0238fc7fd0e8505868a6871f1906058460f8061009a41ba0b0c16119a22724319822f19a6333418084baa29b1c7c641816b19a5058638f8c830c660584030804d01f201fc0af84ba82c3307c0b0905302c218d48a6836d061945360b08635229a0db4185514d8602334a84bc0fd05b140ce3c186298ea21b420b0c1610ce618cc154909706b1058638f8c8313921a0431486350c6603f483b830b199a4614115810f02c2332c02984ab026d207639087a50d9d1c7e4e481210e3e053c669831502ca05bc6558c1f19be016c01c881d19aa46140d3914d0dce1fd435d903319a203f483bc2a705b140ce0748071076a336240ec2fd216246ba40cd0b119a11c7e66981210e3e206460f481ba32a1d5a38fc81b0e3e19cc5208a9f149223d419e81512332335240dc81d1036307a40ec81d0e3e24240ab8cde9213199c339894f1202242419e9144903b1c7c4e4867319a6206c60f822b199a0bf41808cd5195605444a78901067a242240dc12110330184340819d2242456a38fc9c919a61c7c40c88f48e3f334c4e4871f10332064665836d19a208a466683011956054c66f4819a362307c8d68cd28e3f46c460f8cd30e3e333440c91ad1995206603089c9040208a44a08cd120ee40ca38fc81b0ce6240440e8819129e46c460f8cd30242272418082fd195633540d3914d06861bb43ed871f235a332c0fc81fd0496333c8d9c1eb055a09828d6d1ad202d46c666989c9129a0544655830106da46be666822f19a146b60908681235701440ce51a98756335a83dd08920f5469e32b91a58cf61fa43fe87fa8e2f1f7c38b51a38c6612da841c0c1210601c232cc63f08ea132c27f8658a34311c42a0519f8c9a195a8ced0b12146063c0168019217e083284ad0951a1d466e3fe8796a3330bfc65551978c66147425c51958fda1faa8c9c6db0181464666a90891979463e85890be997732ec8c6d08919a51e1e3fe8786a317191416f82f2a31319cc56d51878ce6278c51a833d13d1461631a8312a0a70d8c669474186ba414c3a05183a21e46062bf8600a2ff0b7c178517d9b2610ec6d0517b812a19cc12f825d005a0364836517983b2097a8bbc24106da063c89d8c6d04d233c2359c6b30cf542260da9088a2eb00dc01c8c730322325a8b1c2b722bb111c303507d9012201c82e46e18dc21fdc35e4c71999e174466d4525857614940ea8c7120d13fee07b816300fd14968ae8635056e45d418785251a2e08a41178cf51866013c0b1916290473fec60f4525842641f431a82b70ce645748ba830f2112439c8b6835906b619c44b5895712be208c303842d0896111c2268525210e03b46ea8dc709ba3372292c1750a4a33828bac2b7061245ce3199171897e1134303516f888e037a8b6c2910526342a8b5c43d1a4145a611a8ce6a2cf0adc30351658222428a8a2c6452289458e030807f0196181a8b0c0db0c0d457e2168606a28b0b7c8a2514d827604240828c828e331fd438c513ba29a44ec634515d85fe419a8adc0ef00fd31c6318859f18e1434602e829721a1426e04b82af0ce609840ec909aa2b319c41fb913f07fa00dc04f515783c2162410f5155821243e28a9c1510275454607480e5182d453e114822f18454536135826719d545060b3807ea2731f9435f510780ba08bc89c509585fe0754883909520d219c46589141033e068466690ab012a41b40c780dd055e00bc85f8c651a160fec1338d230ba228c2883c673011202340478ccd1a1606dc883509581c203a46138061212945060ea8cb1228241a48a4829721f1452e02d813ca29310fc69050f980b643e284ac0e901ca309c84a8c64a283040c0849140a28f03b4060514585e24124192514390121d028a0d0a3199944fe338809907ee31d420d8db6a27b1914178905b0cad44ee1328c60a27300e403751378c6a42ac18751359a4616246da50f7a1ee0282899c7f70d91421684282c8a26333342c48cd8a25f19c40768ff91a4d3fc6313867b1fe21f8235cc6b90d3144b631f86b920b91aae06086d70d561c3410e512b8e1644a63fb871aa24f017488751259a46310488780e92061448e36987f50d8d4486340804b009a0672352c0370d5e01cc10d86bb00221a943b3839aa13b110c84e50eb887610fc6da46b18ee2030435886dc8d5f1c2438886a50d5e1aec3b790eaa23f1b5c060511da1ca0a5c339867121ce)) (q (ReplayFast.packedGroup 6 0x35128e0c671089202641fd837700620cec02c8673238211ec90b826123b60a9406086d30dae1fd43f286bb0ed648e468e924d1a41347602c839907420eac2c48d1ca38319c4224809907f60ddc02c8d4123821dac3f286d701820a3c90c91c2a44f468c91390eb24c20a8c0d1808d00b2030436b87e50ed6498c8378d431a8249ae837837d238301648e0526987620e62931d2610546068c8868c6124c6068c0468d2105460164060924d812e1b5c3f2870d0da61fd439682a300b219cc6b0822f249a499e15182c8a4cb08bc1645263854602340d1805901821b5c3f2870d0ed634ac69191351ac608bc10d8011074134ae046805901821b5c3f2876b06fa47246958398a49f025c36987f50d760164339826103ca339c01d823500e634ae1da8d2aa3930df402c80c10dae1f943b5924e98c3025c0468059018219cc1528cf523320974130826303b2318436987f50d8e023467e8c7500760272630c08d00b2030436987f50d8e318401d91c9239f01642c4822b211d318636987f50d8e02348e78c60a21b0a8c04681a300b2030436b87e50ed6350c6858d4100b24432930d1a3244e37448758d51012e11ec19d91db0346023402c80c10dae1f943b58dc524bf0df48f780590731472e36b87e50e1a354404b847b1a620cec8ed8059239608ac0ed8218a44f1134913925d856a181a913d20b24ae489c92e8db51a8210bc9098db6a4bb10dc2188d432426371a92bc295053e343a913d20b089a068c046805901821b5c3f2876b0e1a489c6a092550562473292ac0590ce634846a08d61012e0ac4130822f03b2086a913c44d00b2483c1be83a1073215fc1da860b05623522907cd432426483a905c44d230d47ee6f191fb053a10fc046805903c2489c2c49257211d36b6905808d03460c846d6520b81c603ac9054dad9bc60a7492a8dbf087e36b492dc67315c617dc56d4dad80b2030436b87e50ed60e6c1bc8daca4b30fe41fe8454a4af08bc6b652559b7e0eac6d652538b3e49462c48ad6a3330a948cc51fba3f634b2913d1f70ce60aa49138358a49f16241d0524d84c6097c0ec8218a48f099c923524981320164924524b81821b4c3fa877d0dae1f943b58099249319c41d8845507fa0e641bb83f8a48f480491b5095a12a345a922cd9106b20d8c6bd5243a3ee19cc91dcd1924760d6291fc0990ce248fa920c0f3085548fe22181012437486c1fd523d861212fa91dc3631a2d36868348da0a47301646988dc51ae636cc117803d075601ca91bc037014148d606582d8a1a308bc868523385fa35f2918c059211608bc6be83631ac548be074843723e948ae217805906fa48aa916c05924570ec41cd5229a1164894357522786c63612912c57f0c05488e07480e318d9483690680c0a4431df422a521f80b20ec41cf521d801e0e6290dc02501bd48662258606a42f19cc04b82b104c200c4338844b07f5483e02c86731a86371c04b847b056203ac9075215851e181a909c44724230ac4303520f84c20ec469181e5053e33fc060822b0076483636b913900e5482e63e909d1ba94826640909d1bb1481e190817ca40b1b740605203a38634e414e8da0a3830e6469ec3ab1a7936361fd91c11b1914ae349852aa4030ff41fb51b7818e036416b4347849246dc1a351ff868647f66388ce287cf17441f351c38536470a8e0c6d70fca1dac1bb803100b20eac8e0839aa3f70bf46c251f985360c84007801102fa0f7c12751f78c6647aa8fac23b076e446e02c911aa3e71ac41cf51f1873247be1d58db2a3530ddc8d48398a3db09944f351eb835e06cc25f51e9a2aa32ca8f3c24f001a05da875d0eb1b8a10dc6e851e58da603028f1c3011ae947868e382951a71477e8738ccf03c2423a8eec43d19b1476e8ed82a1054634628edcd31053e36828ecc6711a72350c34984dd1795423e847821aa3af003c0bc51d58ba234e23f1c7fd0fc6189a8e9c321068d474606d80d90c0d473e01b809ca39b15fc30551cb9aa233d468451c9813a31928e3c29b052235628e2c4371b7d064601b803918ca064464551c3854635428e0c57f044d0d260cf80c701b21a4c1a4835b05b146fe06d80d921eb164c30550a180b243d43d287110432003400190a0a1eb016436186ef21e941fe220907ea37b1a4c1a451bb8fb61d328dcc0c701b20b628dbc35b04c60b4a8dac6db049246ce3d28720a17719cc6788d35012e42ea8d8d1b119c533d60f28cf4a3630c846a85177834602348bb47638fca1d8a8d7c1e5051146b63a88770a33f0d8c16c5199812619cc13a825ca30f0aac3035177868e05dc3a787a50e05448e89180c0a29b014413b914583ca083286ccd3506423562837c09708f533d6339809704e6097a675c3630625321e02c80e3190d32be0a88c94990f027403889e9a2721b2a484c321049123d6339883d836e201e15483588e87023c124423d847a1c5c3f7434382c20d0c84480950c6a19fc0c7918f0e860c323cbc63f233d13a615482868687058484483430f2e32bc8bd89c90c6a063c0c68c8702a233d440381c9038e20f41898cf7230e44ec2748cf0907b42c417e8cf1045e339a403c16122f633ac47a88e922ee24223cbc1610f2e08348448635005a078c85183128fd70b041b04797812a19c43398019035a062a3a1c31308f60a243a0c0fd0d33) (q (ReplayFast.packedGroup 6 0x48ce2bf9232a48b0ae48d1924524eb19c47fc90b11b29347621f80591a3a0ddc1be9273226a37241cf52738ce249be04c83faa15b42b406f4d1d887e3472922c2b9049a461c6d092450b1242c468c524580b209348d1867123ee14e429d82b9230e36841d89243887e48ce607839e87e310fc33886d30dae1fd43f2877d0ed6114c1cc839f07fa0ddc1f89134a2230df41cc8c0f8ece1fd43be8456849b0ae48d18631089a36841268d91181e35840ea8d21216b167c1178c61938a27242fb89ce981f47dc06e867305724914126c2b9234611346d084450c6209346ca8c0f1ace0754693859f0b1208bc4e24c0fa3ee037433982b9234611141268d9506b20d8c6c0424d8572468c2268da1089210b428e808d00b2199c33983b118c20a7412690b503aa364c60784db0ba22b6c604817501821b4c36b87f50fca1df43b584552456100c2c386b8a16b468c2268445049a0ae46d08c61053a0ec4224842d011a05cc02c86310ce6167c85a85d115ae03040ba8adaa16b01646b18d23226a08bc8884ad78dae1f943b5824f87620164904424d8572468c2248ad7049a48cc6c9424da4862b5c15c91a3089a3684630829d076210b406580dd01ae023402c837d0ba2093411381d9049e42d438e424d8afe48ac3b482d70fee098c38d824ca487468c22482b9248649868588d92a48710b404682b9234611346d08c61053a01640ba923b81821b5c3f2876b076248261be839895af0ae48d18c61089203748fb867324122b5c6c9835906c635f256bd1a3089a18c42cf82b91b4203748fb86730ba22b5c2c4923aa4130ae48d1844d1b42318414e842d01ba023402c817501821b5c3f2870d22ae490a630d1a3089a0ae4630920920de075469c5209a34611342228c6107620ae46d08449085a037406881730c6219cc2cf90df04ba098c695817524b644763398ad89a5743dc04680591a56358c691822f210943de14b82a11a1d437e02c80671a6a342c11785892239318615c8c611b6741bc86f8d3898c30ae48d1844d1b42112422286310b3e31842c58db321ee46648588d38a1ef0ae48588c729b671a0433f809b080a109c6d9458b8ce6162a6d9c673156e2aec2fb8ab498c30ae421680dd011a47dc33981751b66116463091991a720d641b18d3698c30ae48d1844d1b4210b46348c6118c936ce15c91a3089a3684224842d1a86348c630c2a118c1116601b837d080a027c36587e50ed643da15cd1a30ce20ae4075845924c12ab62228db688b3468c15c80e301d649bc04980e924a6470419080e123ee019c31886731b6649c48c384592412167c84e8d270b1236ac1e78aaca4e3019415380de9b67468c2248db2a4df19c47fc8c7888b319c48c38ff91b8e37642e88458a4a719c47fc8d66a38319c47fc915998f246646a24db3857203ac07180e90166468c02c8445227e371c6b38c7906fa46646a283210ba236cc3fb8769073219cc03589829b671bf438d91c088b318c433992531a4d0ae68d182b9089245646d9845924c649b621a925d1b89116604c8671234611246d291f70a7214ec1fb83fd1a4249b48c38d6124c208bc01e8059077601cc35f87e50f021162936c6711b8a10d49304db3a2b2468c15c84491b6610fc218926d24ba369e04c8671089247dc29c83f7064219cc8c38da708c236ac5574da7853601646938d671b4e08bc01e83ab00e61aec3fa8709211549b633891a324d33fe46ec5267813219c41fd802507ee19fc153923f01be03cc80a51598572026433891a308920fec8fb853907ee0ff41bb8db3053602340d1805901821b4c3fa877d0dae1f943b592670d8e14ec8ac8dbb078a114a933c059073236ae1da83ab1b550ae68d182b9241636d46d982b9064219cc1ee8adaa4c719c4930cff91b6d482e338843708623fe46e342b99b660a6c0d1808d00b2030436a87f70dfa1c6c15c920b238236d2905c2b9234647c46e2925d241548e61538606a417468c8f88db3053602340d18d2103c2371490592278c0201642bf908f045e3582905c2ab241545560d1808d22a9482e8f886071b8947c62268dc4857336cc14d808d0346016406086d70fca1dac36a87f70e361bf419082b9238237248f883989b930ed46e451f18dfa02340078176a3cf032c06e82d6a3830c8414d81a3011a17448f3458ba26a2b6215cd1a30572162c6e887cf889a49722c5cdb3053602340d1805901821b5c3f2876b0daa1fdc38d86fd23f2482c15a91f0857347046d9829b011a068c02c80c10dae1f9438686d50fee1c6c19091a30a3a199c33982b91a46358c0f0822f049e092488785e50aae17542c587cf0ffa202c34a8986857336cc14d808d0346016406086d70fca1dac36a87f70e361bf4120833b234647e487b913f1bbe0ae48c083a0a41736cc14d808d0346016406086d70fca1dac36a87f70e361bf48d191f921ee377a8e0d1a32382482c6e851c19b660a6c04681a300b2030436b87e50ed61b543fb871b0dfa468c8fc90f71bbe0aac8f84ddf80b244fc1cc83a1076a15fc3058ddea27f11142268dd8a1ef01649344db38346468c04686710ce6489c04c844907ee0fec1fe80312382493423d921704c2097c15282631b6637146908d611b4a10d4117803d227e43dc9334db3887e10c46d99209247200f44f480a0a49b19c46a084311ff2) (ReplayFast.packedGroup 6 0x36fc29c8dc524ce35041908acb247317446da51fb9b1a48e492d8d909b1b0d1c127906f049a02348fb80590ce20ec46c691fb2406030436a87f70eea481c69c8da11b360f9c29c92671b25481e36b87e50ed61b543fb87750dfa093c837824d011a47dc02c86711b5a14e49338399243a003c9034dad849a02346f18d4b1b5a0f9c6e54d8d868e093c153906f00ca093404680590ce248e490180c10daa1fdc3ba925b1a7236841f38d930132363292dc347049e0a9c8378065049a05cc8fb86710ce603f406f885911461a4c8d85239868e47ee91c824e868f42c41a343e786fa0f9a8f7d1fb1a95478e22684be8e9b068c6c84347868e3644127906f068e093433886730d3335041908acc868f093c1a381a30342478c65e4347849e41bc34c9203049a023402c80c123de1b543fb8775068e366c6d084491b260df492d4347849e41bc34c9203011a016406086d90fb61d3436a87f70e361bf48f780cb054e0934916832102fa00341a3522da0de352c224921d8dae1f943b5906f24d6350a8f7c699049e47bc8f19196a3df023402c80c10daa1fdc37e824d24f6472e36c87db0f42093429591ca8d33093c837824d011a016422691d50d3236446a083210536030436a87f70dfa05ea8eac1a3034a366a34cc08d00b24754060869923de0a6c6ba51ef849e41bc34c8d36a3ab1a6422583b107e235d234cc0cb0d32093a607d22505731b5c3f2876b0daa1fdc37e922b245a0ae46c9424fa162093a555c2992115093e555824d049e461c6078d9099fb19c404b91d51125303e6d08d190ce218c4607424f849e2aac6ca8d19049a19c431884471b22167c3148da09557093c1268cfd085a47bc8c392630ce210b48fb8539049a05cc339843f21d6376404c83f7247e11841528dab23622aaa8f7d1ef20fe378c21f927ea3df10b48c34cfda346093c67e81a3011a01648c391db01821b5c3f2876b226a3474931513580b237148f7913499fb09343388631088a113489f8aad1a4e303e2cf86298b122f1a127ccfd049e346431491f70ce2487429c91870a7636441d88c0f07c94876126808d089a11246c88da11b2616241be922b24b647ce3b491d78fee1dd2127c24f19fb10b42188435230e3712127c629049e461c8ed8cfc9b77025c15280de99fb19c48fb9187011a068c02c80c10dae1f943b583e50daa1fdc3ba871b0dfa1b4c3fa877d0d7614e429d8d211b8a36ec1e2845307fa33f46da8da581320fda67ec24d011a475c20283e718ea46646a043e580b20ec489a424f834618a40468059089a11248ed80c10dae1f943b583e51a42093c69143e5811a068c02c80c10daa1fdc3ba86d30fea1b1c22480dd01a209343398cfd076247c46da8da507ca0f842e8800523e533f604681a300b2030436a87f70eea1c6c37e86d30fea1aec2268449049a33f46da8da523ae0f8267ec08d0346016406086d70fca1dac36a87f70dfa093467e8321221b48740be4cfd811a068c02c80c10dae1f943b591cb221a162467a911b245608ac67f46298c5233f46c85281886636fa67eccfd0c5209348c3927f8ce236fc6e2869317a949f602c80c10da61fd435d80730006423a67ec62919fa3642200c4011fe1496e1f383e11a7210148cc8c7299fb18a402c824d24b633f293dc32102f533f612686710ce636fc6908dc50d262b3c1908d4119ea33f411589aea4b7068c21680dd01a20234339844b1b6a348414f80c10da61b543fa87f70d8e1bf438d87751b4a0f8400291f923e735048cc825d18ea098c0504da587fe36928ebc1a3011a016400291f900e635041158cf519f918a6046805908620ec4314918723b647cc6cd81a523ad47ce314918723b60ec4218808d00b2068c8ebc0c10dae1f943b5913587320e7c1bb837d24e644d46e84629876210c404680590c52366c68c81a523ae36848ed858923e5475e06e8431049a023402c844b1b260df48eb920fa44a48aa8ebc7690ed61fdc3f287750dae0f84060840505321dc663991991a7118a6218808d00b2068c31491db01821b5c3f2876b0daa1fdc37e81a3076210c4126808d00b2475c1cc46298896068c06e80d1076210c404680590ce60fc4060829b053e483c685837d233209741cc8c6504c61dc42028629246d0fc602c86d50dae1fdc3f286fd0ed60e6415cc1a3049a0234007837d02fa0c84907424da3460ae412680e901d6490c8589252849b09341f8863309760bfc6bd5111a2ce368285ac6311a4242d46b043f1849a0ae46c8424da346093415c911107e2496c92e81d5248549e60028398a4b70fc4888824d0572468c04680590ce2496c6d0843f1a3a43dc3b587e50dae03040ba8ff90c62167c69385892239490e3389242a4b70fc412682b9234619c430382b724873fe46ca43f1a22219c48d191f7049a14e429d82b9011a016421883b107e241bc92e8da103aa34e414e84570f021e0c3f287510ed61b741cf80c102ea496a1f8c3b10862444433891a323ee093429c853b0572023402c92611b4243dc921817501822b5c1f85243a4b6490a930c3b108620164303828f056e0ac469c8d191ab20784117924507320ddc1be92731b2549163b787a50e22460410d5111a3460ae493a924523ee19c48d1824d0a72499c15c926100b209348d1867123ee14e429d83b10862444293bc0f324e1)))) (q (q (ReplayFast.packedGroup 6 0x1c341178218821b18c41f88dc482170ae4085810d05fa35ea086c24f1ac2459c0468059089a34846df822f0526069484d80c1219e3502085c2b9049e093404680590ce2199c33988990e9a41bc92e91e1089a112c8ea8c111b6a36fc6c88d4101820c8436a8acb159e1fdc2e685d30d221bf438d877523f205f41f0810d021610023a6c2b90e9a0ae444c8d2b049e02348768d1924220a4c1f28d38a1db0ae444c829521be0ae444c8d2b0c0215fc046805901821b5c3f2870d049e4952695c24f011a016406e844d23aa34846c8829f045e030436b87e50e1a48946908059221e495244cc24f1ac10f960f092268573093c126863105720f940ea906907e3167c56b43e585720fc41d8824d23ee016433883e5034647546d0853915ae14ec91943e585720f948379203049a0fc41d8808d00b219c406086d30daa1fd43fb877d0eea34ac6d08d3907ce226422a92011b2534ae15c83e520de480c046805901821b4c3fa877d049a0fc41d891f71a56437e19090de9a5719c46a88bd508ae1a4c29d85391a950f9615c83f1049a023402c863123b6167c1f28d2b01810f9636b87e50ed60f922c5c6310b3e19c46ac8d0f1ae635b4349858917950ae61f89167049e0fc492e82b90346498215cc3b1049e023402c82b9238e030436986d70fea1f9435d876b068e437c1908d19045e49e40394347811a016412791c701821b5c3f2876b0daa1fdc37e8241049a436488642b9849e0d1c15c92570526346215cc34707e20ec404680590182116490b82b1239a0ae222cc08d1a1608bc8c0927c868f093c6ac8d35242e0d1a1f8c24f049a19c42c5906f07e2075422c81a323aa368469c84491b2617445e64459849a093c2c5906f07e2075490183b1011a016433880c10dae1f943b5845921be0c846d08bd5179a17dc1cf50df849a2ab63388673159911663388d391aa22f545e686930bee352c91584491a850fc62c5844d07e2475418490ec87e311342c58633247a112c127808d00b211648e380c10dae1f943b583b100b20fc49048d9288b3112c2c5906f076211622c5c24d0c622ab42cf858b1a57068c6d08ad78ce22f545e685f7178d162e1278aad21be023402c80c11a561b5c3f2870d0b1641a48ab90948b17093c55690df1a5609040468059018218c42cf83b1049a45b48f791031a5a3464698844906422b5c2c551ef8c62167c33886731a1e43646b98589159145b6120824f21be093487b91031a3237246985103811a016406086d50fee1bf436987f50d7609340b9822f24fa01cc2c480011b4246c40be50f79ab237246b950dfa3b643dc8344d2b849e0374068867302e6113c1d88aad21be097413082630062023402c80c10da61b5c3fa87e50efa1dac8818d2b24be3742881c3b10ce2496286fc6310b3e437c6a84aad81ba0ec412791f700b219cc2268aad017606948ea8d2d1ada0d64117835b1bbe48a46a54ddf81ba0344339826104ba0764131902e955b093c6ef8241155a45b414c8d0e955b377c8fb80dd0ce62ab41ac844b011a016406086d70fca1c3488192311a45440e04680592475377e33980dd155a112c06883b1049e023402c8ddf04c2079488191ef0526348c673803b046a01cc35d87f50ece483a8f7c0dd049e01646878d6321760df401d822b23c701cc8e5c6bb0fea1d9c1cc510381ba034433983b123ee0d641ad8ddf04ba098c225805901821b5c3f2876b0e1a440c30190870afe08bc9158d22a20703740688d0f217608ac8814ddf9a6a342c149822f244a49f2607c32112f92ab622580dd01a20ec4127808d00b219cc6078aad04c207941a38d191ab233dc149822f007648321a3c3b1049e023402c9257068d303e22580dd049e023402c91c7181e0302556c44b08b3093c04680591a6a34e414a834787e20302127d1f7049e0a9c1a3842d08b22ab4303907f19fb498c6df4aad88b210b41538437087a228c91f918721d5228e3388dd51b8e499c29c4459885a19c4218842f250214e49338db4868f0d1c22c81a3216249d48ea4459a16211641a3824f054e41bc032824d23ee2ab43038cfd24b6377c4514cfd9b2a3684080923f19fa037a6efc6710ce648b2451c6711aa234e46a286930202228c06f4aad955a35046d98d911b7e3726338867306421a4c5674db39b8a36362238db688b3093c0468459067636348c390691bbe04246d9829d21f1363622c824f06120d1c837824d011a01646c69069232e47bc22284491a8a371c14e8dc89bbf116412791f7054e0c241a3906f049a023402c8cc3196648fc14e8cc11b9303041f391d70da9363631991e288b30d1c12782a720de093404691f700b219c422c86072406030436a86d70fee1f943ba876b1b1a472c9038dad0a72499c90e8dc906fa0f9c6ef51cb811a0164127906f054e0d1c22c860724060304032824d23ee19c433991cb245b0c8456788590d26037c0808dd888b30d1c127906f011a016422c91fb240603049168d95088a366a916c6d50fee1dd41a391fb049e41bc126808d245a36b42228449227e0f9c6e351fb889a111c6ea4d8d9a7236546d0923f07ce364a22cc51d23450d1e12782a700ca02348fb83471b1a068c85880fd01be024c04c8d9118e611646c94d8da1620d1c1278d8d23f6497492d8d9099fb33f46c9525ba0de09348fb86710ce6) (ReplayFast.packedGroup 6 0x2548fb818b022232340a880390686016422583e707e20f7c23dc3b1239601c222cd0b90d7510062239186868f01a48fb86710ce6335469c8095068d0fc603491f70ce219cc66c83471a810f9e03491f70ce219cc66d8d43068f44140c5424f834e06ac663908919c10936912810b80b20244358922a80d347dc126810b01c203a40758069049e488c6b380930b9a0ae615b8447215642b2127d0b100d3042c07580e9049a093c1a3806924a643dc6b64069868e47dc126810b01d2038c075824f057219c403482a7247e0fc46d08d930ba226ac046824d021602cc1a3824f07e2368407591f700d20a9c6c880e901c60ae491f8d9307ce1ddc3f2876b06fa0164035839887e30d1c19091f7049a042c07480e301d6093c15c80e100d219cc338885924e211148d14069868e47dc126810b01d2038c075824f057201a46398da1213a364c2e88d191b4219c4318859f1b2216245e240698ce619c412683470642093c318859f159225f41278671049a19cc5658acf0bee042c31a806911f6362c0b28312868f093408580e901d6093c1a3922324a634d4049847b0b1635821a3c10b01c603ac8e091a2857319c431886731ace36546ec9159064237245658acf1baa17442fb8dc715921124451859e849f093c2239187021603a407592532345093e08580eb01c603a4070824d23ee19c43398d671b2a31e48ac82ab0642024c42b80df021b11348d1410b849a093c086810b057241a40ea8347229208bc1f842b98216043421691668217043412686710ce60ae4333907f08b2042c1908acb159e17ec2e9410b821a199c83f810b1b4210046cd4667821a199c15a915e8ccf1c346c886910ce23fe43a686730ce2093415c83210cce34b4117897c8e9b0434333916b045e0ae41908673049a19c44be470d8d22199c15c810d0ce210f43868ff91b351c36086843d086e042c127824d06421c346d3920a8e1b0904338867f0ce6372c84e828918fa1a6613389e08d230ae40858d951b6e0434216925d021610dc21e8dc71b4e3752333c10d085a49741278d5905723584086810b049e10dc21e8d631b4e35b215cc10d02160ae483f84590c5210fc67e46298ce2174e7fc8de288b3043483f810b1bb23754200c43f24c50d1e87e8d72857304340bd8d41087a49346a5417b885a4842086c24f049a0d1c0bd82b920d2075408683f18ce218c44d789ab0bee167c4d443e580b208bc6ef417d9a8a0abc0be42b982f60adc085834705720a441f2915d011a349c1848cc30212068487c43e5868e0ae4148817b056e042c0468059045e422c38887a50db603040d291fb0c0d0ae61a3810b02f60adc8b1817da3ee19cc1ac835b00b2351404b847b04260984693826303b208bc149902e82f7093415c817b07ca36420bdc2b902fa042c200808d00b20d1c127817b20de478406086d50fee1dd436987f50d8e093433883f11b2a36841f38d9301324274221924718e50fc686f82b887cb0c8455642b982f641bc69b817b20de042c2008347049e4784837808d060247a20bec10b0802023402c8347049e05ec83791e101821b543fb86fd056a05f415c8d95088e182c2bf85931b2247d46cf42b9849a023493d417d856a41bc6a284470c1615fc2c98d4123ea353a0bdc17b1b2205ec690817b0216100404680590572476c06086d30fea1cb41a3824d0ce208bc3558dc5135e19c433985f715960cf4166417b8216100404680590572476c06086d70fca1c3436a87f70dfa0d1c0be817b064234646d0822f0b12443a0bdc24d011a05ea0bec2b923b6042c2008347011a0164339817d1a3234e46d0822f012e16241f8417d82160ae4200808d00b2476c06086d70fca1dac1a3817d1a62342c68e80dd249d05f608582b90802476c0be86310b3e093456b808d00b2030436b87e50ed644d20bec24d02160ae41f286310b3e1004046805923b6030436a87f70eea0d1c33980d101ba1114221845902fa098222ccd511b5a16248ec43e58c62167c3388d270c52376215cc10b0802093c04682b91b1a11648e385d307ca34622e9c08d00b2030436a87f70dfa093493d44598216100415c8d8d24223502200c1a32486475215cc4010572093c8e38347049a023402c80c10daa1fdc37e845924f6346222cc6d70fca1c342238059045e460a15cc3470216093433886731a4e0ae46ca4401868e10042239213242a34e40d18d3d08b110061a3810b0ce6349c6a28d95053e025c1588261034605f60ec817c868f042c127824d1ace0d1c20085cd9ac207546878d730ce218c433f86730b12167c5e28ac9135208ac2e682410ba2091c6b18a13213a0a222e6cd35055e42ea200c3470676042c1278d670bea111c8884347849e35841278d590346023402c84011ae60a8c06086d70fca1dac085824d0b9a41bc1a345cd9ae6359c2c584451a391006127810b1ace111c92e810b049e359c2238d5903460934046805924ae030436a87f70dfa484486c817a868f34d41a383b51ad5042e127810b085a10c421a8dc524da459c6b08435086210bc6e29281049a19c43398d211b2236d41179217181e493215cc22f181d0436117909482170ae4127810b021a075485a9068821b0ae412686710ce6043483786991b21043608582b9049a04321f8d085211e098c8bc417d811a016406086d70fca)) (q (ReplayFast.packedGroup 6 0x8bc03986bb0fea1c248c1419180d20d0c1f8819120de100484486a507e2064483784010ce219cc04a91f7031604440818021114642248e1834500b218a46608c9b1a8605440478667018210b4936907f1b8e3fe46e5466780b2429a314c3f1032241bc20086710ce602548fb818b0222040c01088a32112470c02c80910c52030421c843b085e49a46f1462980d20d0c837866700b21b5c3f286eb0c5217444ab46298dae1f9437580590ee906461a2874d211206440d38cbe832300841f8834523b61d343388673012a47dc0c58111114642240c888fb1ac106461f891db00420d143a686ed032210e421d842f0c5237620c8d17b04c602443388673012a47dc0c581110206228c844805901821b4c36b87f50fca1b1c35d86eb0eee25640c88cb1191602740a88c6500de09dc8b449598122016406086d30fea1cb413192648eef016465b915319211bb63768dc4868b0fc4010806906860d1483784012112228c35291c3080219c4339809523ee062c0888103211243ac034834300b21ddc04880c10dae1f94375866712b217443ba495980b2255e8a98c8c8ccf199c664477780b2350c660877719351c366b18d350ba235ca1a2c02107e2476c4d486310b3e43ac0348ce319b633342c4870d223a0d14601470d812201a466880e923910fc61f8925d0e19215e4ac8957067a25aa386c8570e1a1d3245fccbf117e326242bc8571353422483348fb9a46330464d822f117f054485048a3831e488a2c5c6710ce602548fb818b0222422469a8c8d1966162c685485787e201a466d925d06fa10dc010806919a20a54666822f0c0e0ac466781e119be01641da8691a48a0e622e9d1c723c234d22c5c151220d0fc6010844d20f601a4226824f088e174c216805919a2336c66e8cd9052a024491d402180d20d0c8fb80590ce219cc01083f119aa46446d08095031645d40178111192e05442c5808f053a17446c983fb1b2210b422184490ba636546cd83b10352420a2c5c3f1068e0a9469c43f1804247dc34086710cfe0fc442b906f054e1a442c58401089e02641fb924124e1215e1f8806923ee19c43398857114602641fd8cd9005e062a451c8570042476c1f88069068647dc3a68691054a371491c90891a8632cc0d386ed8ce219cc04a91f703160444081908900d20d0c02c8091087617446468cb302a204ec37687db0db203040718899831e31a242bc02123b60fc403491f700b219c4339885701320fec018802f06ee41b46718ccd226210fc1d0876f0f4a1c44520806900b2455c66748578042476c3198857211212ea42bd0eb00d201646718ccd19b610042c4837d19ea0e84665876f03b608ac3d2871104351a4633886730d21100603491fe87e30fc420080dd004241bc2c590890c6a0c3406e90048b1701a41a191f719ba338c91f8c70880301a41f8858b01ba03441a191f70ce219cc2008db319b2062c01682611a8217446da923f1b6d162e06e80d100d20d0c8fb86710ce6111489f844919ba371c0c585d1005a09846a2440187e2037403491f70c66100491f858a880301a4127802123b618d420090890625100621680dd01a201a41a1867319c6333466d8c71012233d48cc8261199631740ec80e3239d0fc621680d1004201a48fb80590ce219cc075840107e2093c44c906f23861d34844818b0206044442b489980d210041f8824f0042476c44c43f181ba0344034834323e2112491c83f0913303ac21680dd01a247dc02c86710ce61d34844818b005a040c088826110af350465f8c990eef023c0a890a88eeb454c654474d80d23362200c0dd01ae03440108069068647dc3388673080242240c5802d022209848e1870d044e15fc3a684490d4a0ec4075842d01ba034402c810b07ce330464d808f00720544841474d804241ec200470da1124612352c1a719923304333c5d1196511ee6a885891a151006075842d00d20d0c02c8ce30546100483790e718e21124127924a880301a467182a3076203ac2168343199a162423d8c710892100223dc06900b233d48cc8ccb18ba08ac352440180d2338c66685890c62167c15180eb085a01641278ce10d2622fc126c0c10dae1f943b5921e804301a48fb86710ce60aac20085d3049a33546ca8095031600843338069232233543388673012a47dc0c58111192e05448ba8059085a112c6c98d9106fa11ea126c2ab0c0e10040348633089a1c34126858b8b163372386c069089a093c21680d10802174c15591f700b219c433983f119b2023c14d90890316030465f810302221b5c64c87e502a24292126c069089a112c319824d19b6162e84484be849b162c8378069089a093c21680d701a210042e982ab23ee01643388673049a42240c5802d02060444113857f2456042c3b6829b0fb632cc64686ed22a509362c5906f00d21134127842d0802174c1558ccf053609322c5c069089a093c225842d01a210042e982ab23ee19c4339870d1a460f9c66d829f011e162a386c069089a093c21680d1055647dc33886730e1a062c01682610e9a0a6c14f8d0a8e9b0df404883b10802174c02c90b68e1b01a4226824f085a10042e982ab199a0a7c1264691812a062c010866781fa037a2e9c06901c603ac63c818f19b917368a98c9c8b1742240c58cc1020643e21efc069199e422465986710ce6) (q (ReplayFast.packedGroup 6 0x31146158c2f00ba03b4217832103c2030436a87f70dfa1c6c1248267182e065c60d8111820e05da086c6350626053408640bb8176352a086c635062604340108c1f0ce6044404b82a504c2090c669410d82220904109877119ea33dc0208d1900ba04348be8da11b2602343398097054a09840ec8d9106fa162415e8cbd0212004c35387f70ed2442215ec021186e04443398097054a098431a8342848703e412142138346023431a8313021a43ac88986730222025c152826100460974131919919ea18d48d182bd04260d0e07c824306150af608082b9888a037a086c111021a0a9430342138042084c62042438046006c8a042138042309c6228c23182e0a7c020840501ce075689180a0827b05bc09dd12100fd044631a8313027604f40b08111031505868fe81608323174456d418b804218c43398c27186e310462983210ba2167c9288c3e82fb1bf426e802124f630da09ec10d230d04ee0108c2b0223018c081d1211ff502de05b8d42817735443188d410b3e11ec8ec40b982be01fa05bcd510876342c02e86d70fca1dac6a0837d08f60e82034c04b22b5008601090b1016e01a409e8020816f0084034906f01720fdc0c790bf016e14948ce913a816f01a401083f703aa47dc05c8095056601943398359039a037c2268309016e32dc0d48d6c81730084034830920de02dc87787cf080101a601091f70ce219cc05c809900d242240c5802f07f6037489b40698172026408880b7016202ec010806923ee19c43398ccd19a2040c66782af06b209841ad803107ca0fea081c11100d23344666822f0172336405b80bd016202ec010834300b218c408190690b3e44c44c08963221e42fc357909d07623372081c021056e486205cc02123ee19c433980b9012a062c01691010ce219cc05c809523ee062c00c802d02220084034834302061c340c790bf0a4a083489d41038042422415b91368173044405b80b10176008403491f700b219cc6668cd1045e02e404b8213055e0984131835903b2434a05cc22f00d2336c05b80210802333c15b80b90e22181c30187a5088e15fc3b78cdd2456336205bc021016e040c09d83f7027b1bb40ea41038206008209dc0b7013247dc33886730276062c01783fb01ba064209dc0b70222008403480590c62333466c8cd1045e0a4c1a290690b3e10fc2c491df104e426a05bc021016e040e1a390b1114502de010813d23ee19cc159830906b241bc0328671020602fc09d809522ca0fdc0ea818f039a072485f80df05720ddc05b82910a4a32340be83df057a054446c40b7816e01a41a18c911a6a31b46b08d670072054412183b1190d0dde65b8291196504ee8b984008207008409e91f70ce60acc1ac806500b219c41bb80950316459408181cd01be10b409d80c1011e02441f3413b80420bf402c86d70fca1bac2c58caf0275162e01082fd00d232ea1fbd0b100410dde010813d05fa01a4669413d804218d409e83472112228c47a8363061d0d1e074802100d2206209ec021027a0a3c1a39089226d0d1e339802123ee0a3c1ac8069199a0a4c8298cd0827b00848fb86710ce604f404a818b005a44041a38111004201a41a1805900ce19cc1bb90690e1a10fc21d91490bf217ec6a0822f130e091c8924377868e10b48b38020868f04f40108191055e0d1c04780911a850d1e03483430222008409e8191055e0adc386906900b2030436987f50d76162c2e890d11a4506468449137004104f60888021067601a46688cdb199a04f4216843b222104f6117806919b6024401080590182426c36b90cd199d0446010806923ee18d433982a906b20d8c8c6830e804301a48fb80590ce219cc010819119aa464404a90890316228c016802f0206044409e8d9307f60fe46c880dd085a112c221844907fa0d1c13092031b36023c0d485cd018104f60348191232233543388673012a47dc0c58111192e0544081802111460d0c048813d1a3241bc69c85d30ba236841bb83f103521f3c6cd43f180b2199c0604377886e364209ec09100d206448c88cd50ce219cc04a91f70316044464b81510042228c8ba8d59220e1af43fb86c9027a06a46cd9243031e31cc202809e827b00840c88d5900d2464466a86710ce602548fb818b0222325c0a888a3220e1aec3fa86e70206016409e4191804201a48fb80590ce2064404c83f120de174c3768629016202f412784490a7249cc1fb906706ee0ff48448cd91b56151c1cc8cdd0ece40043ba46298ce2026403491f70ce618cc31486a519b118a6338809923ee19cc319874d0c521c222e6c0590da61b5c3fa87e50efa1bac3ba85cd19851dd61d884548e1301a402c87088e9b01a402c90890e1333448738ce301d210fc06086d30dae1fd43f2877d0ed61c248d492728e1301a4671843f19a203a4221924919b91bb6225925c87e30644010806900b20fc405880bd049e1124939906706ee422466b8cd119b233346d5803d045e478a1f8c02124ae19c40c8809900d247dc33983f11ac2336469080e92112062c1178111117d0fc601081910ce202648fb86730c660fc4352d0890c53062c01783fb089212fa1f8d257068a01a402c8ce319a23334898843f01d208bc66b83ab24fa1abc004821a868b01a48fb80590896485c939802f20da335c6688cd9199a333c01e83ab01d2) (ReplayFast.packedGroup 6 0x1f943b580210ce23fe4622805d087630fc1be858907360eb4624425d86860972124c2bd1aa9084e086817b016e18d418586711ff204441fd81908223495c0d1808d1ae634c46ec805d085e03b406086d50fee1bf438d81111b1600841a18c52831702041d184568223068c0468d512362078412482671902065c0888ca880d319f43388ff924ae068c046835b06ea062c21d8213057a09740b7806100d20d140b780f700c2025c33f86730ba5097604b80210ce6309c872805d018220fc36982630fea097c39681e5229e0b32121c4df09b63fc2109c08d0346495c33e8375031619fc339821303220d1414382431a16339c190826513c9090e3388ff903220d140b7806108760d6c0d1808d00d2017489d90f318f2340c11485cc832300843398c2b06420642109c6730e1a436456d418b86b619c47fc81b30042314c6b98d311bb20d1421780ed1a12100412e8c8104ca35440e882130a7102de0bd810d004202dc6208dd11b961a4c0c583431af9062e0108c410a560d146be40b7831605ec08680210b160ddc05b8243189636141a1c0f700c2025c339816f068a0f9403f42438876495c0d186710c6a13743498343113e0c4c0d7816502060234010824301e2075c0cb853b183614a408387a702f21d4438242438ce222740be9151019203040eb86d90a761f6c3d08528816f04340bd83770316162c33886730bf202dc6a58243064217442918346816f04340bd818b0b1613746e48343016e342a2fcc0211856208c6e48c4a86ef0ddc15e83428b17495c0d180210c6a314c6b98d311bc603dc02e907f09ba0d0c0b78345062634240d781db0452075c10c853b0e221e943d18526831705ec086925703460234010867d06b60dd40c58c411a46358c6e58061068a017483f8cff0452173405d8c768a5733fc6b1867f0ce6350c143832123d9062e33e810d06ea05ec01086710316162c2fc8c271a5a018426e8693113a02ec29545f98b160af402e852b0a4a00844118c4b0d2619c44d7914d229d14ae21d82bd012e495c0d1808d0cfe19cc0be80d5019214ac0b783450ba70a3412f801b00fd173613580e5210d14ae01088231896454406086d90fb61e84295458b857a0d6c92b81a3011a00846298de300c205bc1a2907f080201a464044019a120394135825c857b025c0108673185e03dc0b78345057a0f9600d804b1906097a15ec021218630ba0c5c67d021a0dd40bd802106ee100405b8c271a1634b4121834707ca372205bc10d02f60ddc05b84008177012c15e40b7887602dc0bd810d0ce219cc05d818b06421744121852387ca2b2a05bc05d021a0ddc0bd9257034602341a38c6901ca02dc0604401804219c433f867318a635448d88de3068a13741438d0904ca27821bbc021185e34d42c5824284bb34c4684805d0452421a109c05d012e19cc06e913f04ba098c13b9081045234220bec0970cfe19cc85e825c82f705ec0be82b122c105ee33f810d02fa025c158867304ba09840f2828d01e2008c00d9257034602340bd80df088e444c10983770ce60ac404b826103ca008461390e5229e4894355421380420ddc617417da3a2043492b81a3011a00840be8c411a46350c02e81e10642084c02590171af90f7e0b78d7c8427350c6b186710cfe19cc1448c7704ce03944f0824913ce1c6c3fb86d50182148c6e58ff91b8e10c46da417d821a19c41098ff90802162c1a383df02f90f962c583210ce23fe492b81a3011a1374696805d07ca1fdc36a870b0e96173406085d30346474a2e6c6711ff247121f2c08d0dfa0f920bec3210ce23fe40869257034602340108673184e208c625805d087205f43fb86d50e161d2c06085cd154e174e162908a8b9b068c1ad91d2868f0c84086925703460234338867f0ce60a242e6834704ce03944f0883513c613741ee8d2d018207848da45cd804219c433988230d32305a2c5c32101fe19c47fc80210cfe19cc3198c2f1ada13741a18859068a0a1c67889e104d231b402580af032e41946488d5d1ad6127455e440188020d0a292c04b202d10060108c2b07f7448480b43f78db203021f3c16722b5084e086821307ce342c19083f70096405c68b43f79a1e342c69386810cfe19cc144842718ca101413389dc87cf043410992570346023402e824307ce012c1fb832103c2100413183fb0492405c39087a50db6360423dc42f228d1006025809301ee1a0433f8421015d0fee80b8d5487ef495c0d1808d1a6a35146a480ed07ed0f9e22686710a7214ec02e92570d0219fc3398289084e0fec19083e71ace31e413389e313c20f6c4ee43e780ba068c046842f080231b463d80ed01821b5c3f283e718e91006217832101ee017403081a3011a19cc0738405018245544ee86d304ce09a43fa8cb719e21df40b1804f08a60e8c04043fba4ae068c0468d3518d235146a480e507ef10bc06086d71a821f941f3c37d075a42ca121c3df04850f960cb811119450f7e025806106ef0d0c15ec16f22b5090e34086710cfe19cc144842704860c841a382bd1ace375413384dd13c10d1e33f82890ce219cc6368c7d09ba278489d8343068b013c80b43438c6a0c2a15ec6710ce610144ee8ab304ce13746b642438cfe0a2433886351a6a31a46a58d4509ba10144f9913b009e405c1854213a4ae068c0468021184e))))) (q (q (q (ReplayFast.packedGroup 6 0x18223c6c49d02511e0e81c820c8ef7426410c4779a27201ca3bbc04f21851dd61bc839a883f107c0574773a04a15b23b8c1150c791dae86b914a8ecf19ec388835e82d303dc0b4804d21851d7e072804104d61d7a3b2d0d702851d8688a839a8ebf022c87d475d80ba423a35cc6690d711d46048922e821710dc08546af80be1aba3a7c08f12111d3614f91548e9719a489647498cd23f7239fc673206d1cb6045923680e70164039406f80b201ba03ac05900e901c602c807080ef016403b45dd8cd617722edc66b0bb5175e33585d68bab19ac2ea44e58cda1392270c66d09c115ae320856a8adb19042b64177811a05da10cc05d0431028604580a08147022c051424b811e092a0bcc08d02f10e7602f839c8737017c1cd409d811602721f1c09107c50e6602f83988743017c1d0439f80be0e7a10fc05d043d086e02e821a843b017410e414380b6050a09fc05b027d050602d814087c302441f0409f8116027a17ac64505e90bce32282f285ef191417b44a58c861292254c6430951129e32184a68947190c25142f18c8a0bc232bc63f0cad1a563348694864719bc19144e78cda139a271c66d09c51cae3368fe0865319bc19443278cde0c9a192c66f0649196e31f865a8943190c25046978cd21a5a34dc6690d3515be320856e8acf19042b345698c8215a205cc06301711bd63f686f48e531fb43dc46998ffa1a62392c7fd0e4919963f286648dc71f9437147218fea479238dc7f50ee51c463af875c8e1b1d7c3a4470b8ebe1cfa384c75f0e551be63af86f88e0f1ec43d747058f621e7237ec7b10f191bee3d8877a8ddb1f7c3e946eb8fbe1f12373c7df0ef11b763ef87ba8c4f202431346db90121f3236cc8090f811b5e3a887ca8dab1d443c946d38ea21e0a364c7510ec91afe3d287dc8d5b1e943e446ab8fb61e42331c7f70cc51aa63fb87608d4f1fdc383467b900a19ea352c8030cf51a663fd867a8d23200433d46678ffe19ea313c7e10c4d004e35680128ccb1aa400946638d4e004a32fc05d155518a6084805b219517e6077804b2185174e322917e8b9b025c81e458b8c8e19922bec0ff20190fce04c83f2815f024c05745778c9215da1fac09907e90fe604c83f8844f01941134261812e098212dc09704b5096604b825884bf025c12f43338ce60cca2bdc6470cbd13d633884f489ef19c427b44f98ce213e2279c67109e5021e03080868aeb19242ba45798c9215f2295c6490af114a6324857a8967192c25944af8c9612ba255c64b095512c632584b08107018404145278c8e198a19cc67306710cd63398334866319cc1984103812e040a291c04f200d137e07d90128043008462944db8042312a23dc021189110ee0108c448803008461f43fb804230ea1f3c021186d0f960108c4e87bf17b4347437780c6012c7fd43478d7e1f9439882cc86871cec169c7df0e510af620f854a84bb012c03183e6849f012c077806121c1092629c848509f1084e07f846a83ab1e943a74191809e40d205cc04d0171062e3fa86fa82f7022c072826b00820272034c9a900d10586145813d81e60b62081c673148102ee0108c3280ff08047f6406980d2040c66d8cd900be10dc05d8cd119aa334c0108c1f01ee41bc667829b21ce01940b7834500fe332c01a804b04ca0c0462e8cd71956039420481a703a902ee08180690042307c03280f90176012c03f816f19a5040e0818d75020601a40108c3701ee019409e410380d2019431a817b02c2040c186417b80d241bc010818b02f630ca0c5c02118820644629417b856a18cc180917082c303dc09e40bb81fa0a9c837867f01760db41a2828b05a502ee07e82a720de19fc0b080ba82eb06bc06f416180ca18d40278ffb061904ee0f182108223051408f410d829212ea060c0c10db21f6c3d0852681770a2c16b4069821a01a466d80bb0222058466980210686307a088ccd10ce23fe466e8021183e03dc666805d00c2024466a925702ea044423d81a71956058c09d41118ce23fe466e80ed085e06cc0108c1f0da61fd43be8cd302de04420bac6710366113487f40bb80d2336c048810d19aa333492b80bb19a633440108c1f0cfe19cc1a283431996333c143822904ca215a05dccd5049e334402e8ce123ba008460f80610cfa0d6c1ba8345199608a42e680bb18b902de04b8fee80d3043404680691b2634646ac817b22fa02dc92180ed02ea062c6ba41759b423464318859f1b222b5c2c481752239062e0108c37068a33dc114829300ba421413283431a7105ee68c8d59004230dc05b92431b3205ec67b83451ae905ee226842f052601740ed82291b220df41d68690816f34646cd84dd1aea35640108c37068a33dc11483431ab233dc338867f1a720a1c132895e81030184027808280d3023408680210ce2068c92b817b016e06cc7fc80691882348c6b18dd11b8e017421a80ed01821b4c3fa872d0efa02041ef811181ee01840eb91210a76062a040cd630042310433e835b06ea0b341a2822919fd01a631a830b021a05ec05b81b30ce23fe403481110426092421d925703460234010867304ba0af4613912f1a4e018407b816f03ae448429d80810746115c3c187510dba11ec42f833d119d0af604681a3021a495c0bd8671016e3fe4088821304920fec02e843b0ce23fe487280c10dae) (ReplayFast.packedGroup 6 0x1cdc178509b8402174a6c8cd910cb5425610185e90add423e8428e4ca117140c2a050878022000c46c4da18bd23682842c3b107763e3a841c6bb21720e627a1c5ef0d1d227e1bc889e9e23018c25d4e2d80ca01847168f11046a3d0a840c2290456391a83fcd7b05e137de6fb81531c053afe70381531bf537e6032806300c237e470281571d7d37e6032806102aa054c6fc4ee780ca018c0308e0f02aa3b9a83ec6070b3931f666480d701a6018c29c848509751ea663e87a8a0f70d74838c711102539261148e48a0d3035406282d8a0cf143c34750539aaa462a81ec22f04563c7281bc5ef0af140d60328daaa05f08bc7b946af8d5e086a811c2e5066532de1bc83a707311de60ed87038542086a380c1370a3212aa05fc39b017e086a366c4530ef21e02276c29701ca447a0bbc4ed20d5003619082670d9a05dc000800d196d1b36381870123661b343a78003013932de1488cb6a03f121c1c0863ca0270a6410f500d834e050a803c50d07d62162800c0ef01053fee2a78cc91fbd3fc6376879a9fdf0194113802901bd3f86339868e9fbb17ac2084eb788fa18f26f1c6a10d1d377e026808498a7170c2bd478f871a1e3c25286210c4a15b46bd82f28f1f1e2c3c786dd0e16314a6eac62305e937462aa85669b97185c30c8d5c9b93121425f4dc78c32195a6e2c1b1195536fe32686549b4f15646d34db789fa147c2704db58be202b41444d738c8a35ca6d9ce291e960eac7a64dad8d3e15ea6d5c5590b35369e2dd85749b4307fc2b746618d3e19826cfc5530c823fc26cdc099012a143c27b4d99995e15026cac6fd0941364e0498027002e025409b819c884f146c2134d918fd21cdc8c54d8d85e6361638587f3208935f6049809705120a142f78d369af71b7439d4d7582420672458c82f0b5e22c26b9d0230ba535b63f487370ba535ae2aa85689acf0f6c2704d63898a354623a84a28a17026404a850b1aa135861ed85da9abb128c6acc2f31aab1c2c3c74d5188fe13e26a7c0171a9300a41064d4585b20a126a0c6910dba159a69ec289019e030c16c4d398ab218f269bc0170052084269ac9e70bad34c63378698918b22c42f088c49a5b0b7c8234d2b8a3e138a693c099012a348e24284f89a4300dc03889e90e59347606780c305ad303e60786669a33313c2504d0f855a07ac1134d0b854e33da684c6690bca17dc8384323a2860c8a0f8c1f103e618f2681c63d03e60cda67fd19b0f56150267ec08f0522464a67bc1e3044d33d62c4839e99e305540a04ce78ca21a5a670c0fd0362037a66fc36d05a9337607e8cd78366037a66ac2a505ad334e07b877699a341f43f34ccb9fd6195a664c0630979331e2aa856c998732ac06f8095066d330674481551ce132fe07f80f11d0d233e467839e997b13741f04cb784ce32da65dc053026d32de04e881d0e8532c623a8ff4995f1c1c352478d808e1e32655c097055e037a094c3bf093a04a403846e1820a042473941298dc204a208dc11b20d532a602d90a88ed706843b586ff02ed328e2af863c993710fc2c0839a9933175c64bc33b04820cc2648c6150d290b6e1ac832d0fb50b5616d80c905a9323681f875699170d2c643c2e50661320e5508c8192e616bc5474c7d9fb21a5263dc5530ad131e62a08707102131d634f868e98e714442554c718c9a1962636c47f20c9319607a846c86371a7c18d900e98bb1ca43e84c5385ea188c2b64c4f8dfa1a92625c51f09fa1502624c5e1135131163c387b70ace18842504c41867a0c9a61fc50d015a30ee0c4819c986f11f42574c338d221bb42ed4c2f8c6e15d2615c51109651c8e36d87228e8b1d1481f918a984f05241864c2386760cca60bc50f182d307e3d5853e9837052425c4c17831213d2608c51f09c9303e3c484a2978b19348224acf855e0d62564c50d0c920f7a556caad05e52af609a84b0956715742ad8032955b18648224aab889e14fa553c4c30856113c2a24a418312284e24284f492b313fc4ac49f3839e071406f49e78dda1a424f1c33b06bd278633d8613208927768d28654935f0b7c19449ab83ca096a4d4c091011e257a4c0d1a52089258e3cc91952089257e2aa85da92b311d4273400980ba1dbc88b9099223e002410d4957812603c406f49098032083247dc50d09f123d680a8da491b30e6c467c45900e50ae60d980ff057122fe3248210914700f4074823b078201ca44fc03d07560e6c22c8070913b3aec2c48eb690bf111c30248598a6a121427948578be210a241fc0cb0192181a41ac5810bf9209e24285090a5a13ca411c0e70086102c0504819835e0d9c0eb48098362075a402c10105ad200e28c868e900346b41cc47ff85520d8c3fa47fb83361fec3fec3730d1d1fee2a582d905b60374056846c883f11f425542818502107a3fbc47509c11fd608082d88fdb018c0dd80de8fcb151c0eb47e1806e0eec20587df80e21f764f4809e8fb71f041ac47d389fa199a0bac06302e91f36080846a8f970d9c3e4c2a9212d1f1619081a302ed1f0617283368f6306fc3d847bb88fa41923dcc44d0f210c16182863c8f630adc80f47af85be0c8a3d3c5d320920c8a3d2c40b013d1e8e862865e8027452c815801285070a0c34747a18e42481435d91ad00e600141cc479d84361c4c8d6839c8f271c849104791856e)) (q (ReplayFast.packedGroup 6 0x49062f285e313ed48ee3de87bf0e161bf491d82f4a47f130c8e9523d8886153a8e9cdcb23a548ee31284a6a4731bf42545237840231ea919c44307e948c62d18656a45f1cf438586fd0cf61874253522d8c8a26028d4c5e3235148ae2f0869889cb05cc272522986ae0cc2913c201244b19ac2aa85e1244740942b451c58116023474e8e97238a023404588bb1a1e162474852218a2e110c255848108fe49ba90ec44308dd485e8d19044a42b16b452b52138cd232ba907d26f088610aa905c02f24dd2af628b8abca4131f443948dd0a40f18fc3208a90a40742d42bc5201854a09828ffc02d005e098406e926ea3bb036406d91dca3fb0abc0db8358935f05cc4d751fb805e007409b4aa789862a9c32d51f98986196a8fbc12105e5118e23180dea3c7193432c4025804a478a8fac6470d3a1a3a32cc1250cb1257e2f0895ea3e3052425e4bfb8c8a454c5fd51ef8c4a0bc28f6c1c101bd47a60e38136a3cb04840b9819ca3c7035c9374aa78a361fc43838aa6a39719ac2ab864f0fc6472a8f0c66f1a5b19146965041867a1e5c82087aea29f1bf43de505ba316416c3cb461188960ac48ee460fa29e183c30885db1fe2139a8a7c7f918661e548a74ff39fe625628efc1f303ca15da8eec261006249ba8bad17510192cb626184c71659476e26184c7165d476631b84b6a097412c34b51d5898626028e9d04522af1fa439b878722ad473e31284a2a39b03fc23750a5a14a196a8b6c66922d9472e3f48656a3931fa432d51c7a03e49ba8e2c5b92225437e2dc90de989f313c25351c3a07e0bda8e0c5f7166d46d62fb8bdca36717dc5d051b18bee2a528d4c5571865468e85887e8a33b11d46db5199891218f23c2c47512b21e142505197822e12fa8c9c51f0e5d4646076879280ff16bc03f518d803a084263ac64718e9461e06c81d6a09326bc82485d2a30b155c2fb85dca3070794294518181aa00ca8bfc4610a9d45f638582f2a2f3082c2945175a32a1e5a8b9c63f0c8629d28b8c1ad01bd45b634c87e90f2d30ce3358c329b7f19a434c87e91b7d45ae15282d8a2d31fa432a4d558952355417b486b9f7a21aa8b2c64122a5458e0f582ad04c145862cf85c0a2bf17845ec515b8bc22e628a9c66b0bc2454a8acca950bee2a8a8abc4a322ab189417951538aaa30ca8a4c669224b19344c05107a34a196a460c8c10bc222b2882c4c109862962870c6690cd62a7a854ca8f0bc22a6a366c0eb0d99003614a800ca0df121460d44ed811613b2166c0ed059920d621f8834821703ac08550198bc2449240cc0fd1031400602090e09ac713fc6b14eb78c963ada67ac43f19e91e9607387a499c30aa4670476b82121daa608c4fd18211f8607387e08e9f0a6c3a74f6b8272465a3a4c63f0e91338e27e901899b7143c8a44cd98372441a667c51b215133361559004998f17846634a418a1e2902140c0f505011cb6071872c935302340488cdb19b2023c667906f199a485c6718631135104760dc811c9ed316448824f218d3a403a025c04b200109661568258883b107413d8f209c773dac7b483ab1c753c8679080af0036007412d80dd07e945462c486aea29f18842735149831213da8a3c18909ea450631d8336a27f023404789ae9e430324065825b00620fd2416c8c3105a2132721c44d0562037a70dce431c3608bc7904e43845208ac72149a98b12167c45d482d8c8a26a433585df10861a44045808f05a609bc0fe882c935319ac2ef85ef115e279c4d4513b840609ba89cc5b90af544de172830aa26b16940ff85e918f544c60168019042144be31d830ea25b0de41ce508788960ac430246afa10e1aba893c44d037e14e2809c1e1202544961c78cc6a247448c5f885e716e5448e2f185e116d544865a185eb140144764a1891b071e24a2889c5590b2d444607c82d882ef0cdc139873e823b04740bb510f83b60a7c10c510d8ac200ca83ac64d20ea1a522e6c1eb0b99442608e84f120d5441e22484ef0a71180e00e87008c03180406e8602a20b18ac318863703de440e1538226a2030ee4205804301ce10c41bc8cb70ed2445c35487810726131422950ff86f210c441186cb222e0e6287ec5e70acd43ee2a985a30cae1fa43db87e30cea159a381c5890e0543de27f8475094143be23a90eea1e71a547ed9044995f32bc2a250ef8f0e1282876c105229543ae0d4914aa1cf18dc25850e580ca166a870c26b0141437e2ac8574a1b31fbc32d44a58f0e1292869c36f0d1d4346031901aa19f1c2c17b50cd8c7612fa7decfbd0a3a3322037c0e9045e0a4c3908ca90d7600040374fbd98fa43348678fbc8adf35ec2b750cfa19e0ed41d585471f81433e1da83ab1f7f0ec47df4fbda19a3ef486783bf078a3ee2867cfc707763eea7e4c299224d3ef68668c7d0a8e3f241df8fbca19b018486690cf1cc639841dc8e56a19f01848678e67074a3972867c06119a30eb41d38e5a8e5f33443cb46a78d4e1cba866cc7d0a8e3322865cc3d074e30e2732c47d18e537d673284091be942fe0c490229aa313fc6a84d859b0a462a85ec76d222e40ac88f8007229542ee2aa85e10ad1392631b84ba9c67392471950b58b8e17142ac8528a1670a7c85050b18e6e0bda856c3ab1f2142ae3268694a15317c4056842a8d631ac41d050a786fa0f82852c7e9213b) (q (ReplayFast.packedGroup 6 0x306c595851d25154ab693f916d0f2e1fa48cd90d125fe34ae23a8d2aa1a343442f185e513e943465b085eb1439267e32292f90c9219cc9ae92eb0d461a3c27d867b0d321c2c3f48dc70ab243448b692ad133d4c665a285e3171d4ab62d385a9131943469568ba890d70b9417592f90c9219cc351868f09f621ac86885750b4214a40fb86490ce61a8c34784fb25d60b9431e8473268e19148b6936509864c629b2cb6707122cca435d2eb0c8a4cec9ae867b0d321c2c3f4886b1b8e4d8e2ae855b264d371e294857503ee16846e382f0a1a343449a05361a60e1a62598cb3112254d7e26184c70996243a58dcba50bca282a4cfcb1b0b66267a9aec66d0cd62e0a9adc5750af2157410642eb85d64d0428d85ed0a521e0c055805303394d6628d85ed015610aa9abc7830a510bae0c4935305d54d568688574a6a7146c2f6801d0156483a9a1d0f715010bae9a190d105d54d462608b3c966313142648b30a69f2e542668b22a69b2e54268892ca69714e48a2c44d0b3d0bae2f68529228a08341758330a69319145eb8bcf143234245e45347a3b6196c3f487870942140c9a2c4ff176d43460c28181031202542ae855b20524344993534386961a8c95f53418c721574962533f8a0613fc5dc5105826e4cc252cc2c106b9293e5dc8475172524f649e8a591512130453a493d927a44142668a4e927b294c2638a6c922724f448984c112552c9659284c3099a2432592cb25098e248292dc5ed24b5007e04a801f26551e1627f8784a67b008c0fa825701bd478e27e8b8684b7096c9934b25921e2ccc58c8b3123c62c9299dc09500524b1299cc0ff20c1035e06280d7004a11bc2104a7f953e147c53f53378c7e1a6299ac66d0cd629fa868c53921a14cce9758a6515022a6c9898aa284b7035412d5331a63a06c4199532f92e616cc52b51078c7e441a996c5eb14c54cae1998335012e4c8a7eec6fb1fb94ca606180cd03ad4c9e9918033264b0614962532385d60bb40195321812a024c0ce531f8aba07d2823c645208d4c760ce80f103ad4c6e336866b179d27863f989e0a633196c8ca90a50c3e199a907d20f08514c5e152825aa62b1fe43ca8fe2a6270f6c8fb53118c9219cc175855d0c794c3e98785e30bca27fa987ca350bd62dda986cc090bca28e2975d2eb0bc617944fd4caf899e32ba8aad15509c54c2e2568932a613155c2fb8c9919cd4c1e5e685e5142d4c1660385e5146d4c0e98185e30bca27f2981ca330bd62dd293cc24124f14c062dc8526a5ff4bac2f18b56a38711cc31291c2a0f741ec34b52fd83fa0bc292cc57524b215e297dc5e5143d4be628c841ea5ef0ad42cd52f58bda369a95fc6490bda4a528fbc4fd0cd61fe43ca86910dda147c6088db702e6188430b85db0d72090495f51c3a3ee12c2273c17309cd1c9e8e1872697a319a43368bd09aeb19143338691207e0b4c17a826f013635d2944c66d25114bce34c92f18eaa0d82977c5a10a554bb628184fd17054bae5b985eb14614ba60b99244a5cf2fc42f48a30a5cb1e5c971cfed0fd2188c84e52e18c3241fa96fc7050bce1a9296ec12109654b6e51a85e917e94b666bd8c7aa57719cc95d52bd83fa4af25a9c50509fa2d4a96bc2030402258296ac203256d4b4e969850109fa2d92969cbb90a0a2d62968d03f1ba94b3e28f928aa59b158431e52cb840608044b452c98b9a0cc2961c63725854b1619b8333055e096a5add2c509fa14145ad52c78c7e2602962cb670a022eea961c2230b3d4b061208c3293bb18fc4ee52bf86760cd295ec64d242d46868d09044a5770b9475b52b983fe48928d1d04503ee468a5b8c64d0c9e2dc295bd263198d2f7e1728355066120365f6924717bd1e6628f8799101a3044611d05d02e6308a95ac2c11fa94ace5c48501169d4ac6323867305ca18f28c1d18304b54abe3228698a55b19ac5c48b95169e2e8c59184fd0bc6193c266922ca55708046794ccb8bc2332c6e852a985760d82953d24721264a2a952c6dd22694a8e2f486989b2b36543de52a186fe12da830c51b20c14a7e8128dd0a53b13fc930529b89fe141c52f52998d7e1dba94bc1250945460e2ae91828d674a5c3218bd1153e28d46058be70cda17a410184c30d654a0e3859282a52f13fc2818bb4a52b19cc7fb529389fe141c5ad52918e521d5a947c5e50d494a36408928b8bee194434a528988ea3462943c38f18894a162619260a5071864178528189fe140c53c527f89fe141c2818b50a4fb13fc2818bbaa4f704948e9527982e60cd293ac203244949b63158596933b07f44ce526b8482257a934cd590951499e356876ea47348e43de526585ca322c1a583170b9a0c2a4b5c20112d5498e6bd82f6a4c319a4326922ca4bf16bc4d2525b8a1a062427a86370c761cfc29452598c721cfa92bc7110fd549563ab86f502b9494e24284b69a33190c68c51e9a08a1fa43db8737198e127c17b40a7814e47a40ce5251991a0bda927d1cf05e92a5e55285f7152d48c63279230940f19ac4f88a070bc6492a926c49d198d10561c785e30c861a9433391530df61ca420a82692031451e2879146a19f433c33d524b8d221bb4923524984060bda920c5e12481491e2ab85f70ba927462f285e313a14916172834b06652da65b485e90bce27e25b4ca250bd62da2921c2032031) (ReplayFast.packedGroup 6 0x27d49a988a50bda4d049ab4b398bda4962592c6011e5127d69a08485256122960c48b2502e6191452792f9114a434453f86a50ff21c1436d8be317222ce45db82e50c8a11d47f189f509ca2d7c2dc8b67a1be2d3e342857a96732d9c5018bba914b0624527935316722f8c3228095114a4d8c50f8beb03122c9497d87f90db60b9495884e5090e2f7499385b90446166a59cc189268a2c72595c5050a06297253ec50716c5293e52782ea94e319a43358c0a949f062417292c5090a4c424fec4850c7924d622483f4925f0cdc19982af230524562828b4a90d71fbc375858e877b452454242eb85d60ef497c917326662a1a406ca71153e130c8a44473824a358a1dec2eb077a11cc5e992f914fe4c6c48a8a7d08ea1914406931b26061a94382886b02e60b9419b8241125e24d44fe492f88ea0f6c7fa919d23521474497493585ca0ccc1ab83370b9a4d0498d93030ff21b6c5be84e516de4d2c527480da5f229fc98d93030ff21b6c352870516ca24d41ed8ff502e6203428e8a4e94fb4c0c3228667207e1fe47ec86a50e0a2f94605886b0a3e283e0b98a3305ca0ccc19d87390c320bc40fe89ca925f293c6024915a5f22eaa239c2eb077a11cc48a466583ba199438e8742922b4be453f92ff122a24bc97c8a7f25fe130c3228bd10cce465481f8a0f165618643278bcb0ab229f2595cbd12459283e32292ff2291253e0f29316925f4be45c24915922a2eea493c4cb24f524563228b25141e1fe436d8fd9176a4be45bf864505ca13945d985bb24c2132c4978149124d11ce1758473122a4be453f894e94fb196c59582f092c71564295494f89862ce497582e508ea19b432286a50dfa1c142518121024a29f40b98d2b12c63f8c528894e96734bac17284c308ea19b432286a50dfa1c142518121024a29f40b98d2b12c6247c528c51d23e1293e9a085bb0b3612dc2e69140922b0b9497c8a7f0cda191486887f90db63f64352870517c611d448a83db1fc605cc19b82411866185431192c50036191433391950cae411c2d0812114a22c4248ac2e50c8a27d45b3926122da132c2d08915029213945af8927a22612f42fa851d2155139668485f70aae3262239cb2d163a4be4201866d0c8a29fc172892707b62ce43528705149e13444968149169e11cc9888c1b258a14742724b4f8c8a2d0e7fa851d0979293e322866d0d4a1c141ed8b4302e6293c7f14b4385ca191419b8241245a18546194b398c8a47da493c2e50c8a2ea4326851f0d720cec19885cd062605248a484d1124d2cb697c8b4a963b4be45c84a7fa4fe2c72208c4750712114420890f707b61e1c53f8c1e8dcf1304208c38908a2128420886e70f152cae0fb92ee949f185c916493da0764112201c4030bd6178c5044403969217944f843bda5f20ef449e82eb0786293c8b9929b13a24cd417286730d4a1a6437e87050fd2294c2018a8294a711d452984a302e6048453ed3410e7e4b14294801b14a31a340574403a536297c528838920be34642018a7c93a3274499689d494a734ac4ac8a6907b62a7a527d29b14c2294c53c90d107124a221e1d2f914e50ef617583bd0785258e23a872a926b2d945278bb91fc62f921e1d2f907864c6c96993030c8a0b9435286fd17d2258c2e68935258a006c12b91830d1a2f4c23a80af02424d4425140af833a03c40574935a6361a9438282e502e60cbc4358b59165211446578935130305241894963a606191498d86a50e0a0b943398337066205cc19d886b16b22ca49a4838909821e642398d1890d734ac4ac8b7d07b6302a1e1d3030c8a2e1c5c98ba7169a0f6c8fb8bae877b0bac1de886b24fe49144c0896307852c8e1a59136940711d47f14963898605cc98792ff0c9a258a4c0cc8b0b9a0d2c32282e51302434493f914916592606591831290d70ef492292f905d605cc645824113022c6c58e864514064d745a78b8910d62ea2592c66d0cd62ed2591c4c70996052448744b5896a18f24c0cb1d26ba2d145bf8b8f263221ae1ed860e877b0b9417592f910d6177c1e183bc880711cc3cc43c397a2191493f867b0e160f0c2d08403165a130c4c086170c32193c68c82f103ee14ac2ac8b7107122ce2201d27f23b645221e1cbd124fe1a643f4840322da196c2619364877b2f443228b1d16462eb458e86450786280c93083bd16312c7658e850509fa2d0a58ecb450a022dfa58bc6171a312c469a0873f0aed1e663248d38880749fc5e88403261e47e2201d27f22da1e5c86892ff0fd2130c87743c38c8a0f0c50191210806133458885e31639100e28f864d208a1f9c3f891951fb21c1c3cc86950a7e17242018b48940745242668b11162e4c4c58e43c38c8a2d145018b1916fe2e3c98c926107b61a941e18fdc96472f44592930f16462e5434c84cd23912c96326916d0f2e448498c87e7232a147c3cc8fd90d2a172450485eb1691267e5888505163121ae17582e510d6267c93f801b258a05cc5e8864525f24bac33d8699255a1c2c3f485a11b8e15e4617855903ee2c941788b2b0c324752956d27f17a24ab48fcc699165a1fa48fc4bd18cd62f42596d27f16662eec9b284c7251127864f0870b05e2187c30c8980965726e42d98b32964b49fc3268b2521a24bfc261896392c634aa592c6690c8a45243fc84c3098e132c5968b251fb2)))) (q (q (ReplayFast.packedGroup 6 0x2f443fc87950cf61c24518933305ca1cac120888713910cfe27e86410ff21e5433d8709067e298c4fc82e50e5626541208886867f27ec32091f707ba147c27e86410ff21b6c6248a6510f249d419f85a1176a246a4e8c2c301ae2ce47948bba9157035c16182eb0c822ce45878aed26262c22443c203058209b2175cf29142e3ca45e68f290586035c59c8b570a0a19045e886910dba2a047f882030a324064175441587b61052395c51f09fa0cc419b833b02e61ae430b872a85873ca45e880d707fa3f741618bf916062f0451388af11562fc428f84fd151e19145e591f70e0a0f7419f8943095a437c4e88b98867f191434c875506be36648268361067e0d0426791908f27147c321869920be202c64842c381ae146c7ee8f2917a219045dd8ff109fa0b0c2568793110e2e923c9c4ad09fa19043c988878ff21e54695817321bd1e4e3208a7321de282a161cf290a36035c7ee8bbb17a23fc428f84fd0c820b0c4a68d99098a1eec5d242c39e522f4428d80d71fba2eec7f891050a3e13f432082c30f2623ac2628d988f27123c27e864117961c14695817305ca2ee2161c2c30f76282a161c51f09fa190428d83fd23ee02441ee841f0d321d54494888706be0cfc1a08d99209a0d8426782c30f25441627e86411216292c3338789083e11cc5784ff18c82285c5e68a8104063fc4499930b16be43be93a85a117693fc6320841f16be3fc45c24bbb8c822f445ea84fd1775437e172831920c6173419b5095898a049433390470f12473a82fc51f09fa1a643fc880b0f2a1b6c34d8d2b0bae0cec93c503b8a063fc609290ce9fbb4b9c2f285e1144d1ea63d485409aeb080c6ba4fdb8aaa175a64ccb0514562f0c64c89c08e4f080c393826e9e530624323848505ca340e3398d032589371e18c900e9ac719ac94f4d598406425413787090f7d2d7e2818b5e9a73140c27e8b809a13140c27e8a6a91ab07fc46a495d895a2572657d07f1ad51be637c87b2993313f452f4c1f86be2f9664682f297732ee49624b69803600b409b446388b6118a5b3c9591fe21752504c4ad141129ee0c493308f1703dc043478587b60e3c87b87850f1605cc376926b066d25be53d89d3257225ba59cd24116d1293e3209224925f19ac321902520311396092926881af035c27283c281af139454384e51536035c0c484e5149e24bc95f8b390cba16e42df860114ae130455191b11f5d24be06b892f25f2290452781892682143c32486730636121429a863d09f20bb45b34bcb8cd64a3a590d0451fb61a5a503c4cf164121be7de886e8707121c1c146e78c7e4522175ca071695035e06b84e5150d035e06b86e726a617b417585bf26aa49625ddcb0f139e28e452fd2570cf51b9e27292f90dce29ca52ac4491b49035e06b82ea94a7121c31e49d182e634aa208d09f0ed1035e27292f91776035c2dc84e525f22a1c5398aa315360b5430091b114ae13047c489d714960b044b940d781ae104427289d114c129363ca84e293a34be420884e514ba10442728a5f0c864be453f841117a2139452684c113a21fe435287950dfa0b945294a4d89ca2932208c4e525f22a1c1fe841114d61b9e321933288230ff453f8a7307fa274420886e714a92eee34f92bf150e29944e88a7f1502295c539841189821042373c3db0c8611d48fb86e714b52d9e1fa801d026e02ba5a7c38908a21304588d05121ed1396527926509c9281e5d69313170927d62288b1e93e304946ac8d62914b114465744e593e213940c48a4f0a1e4be459c934105ca4ac49628b11091a006c3429105015e05ac80844e593e22d9c4fa89f1114a19145278a0725f20b945a7817317a24bac53f84e4940f4d4c2f689f126b5035e172933b26a6146c2f680d7140d2ed618c852693eb27c445289f5149d2d9e5b38a4e97670bf41984b8f8ab22dfe2f6857493eb4be43228b7f25d62d3c0b989f496ff0b942f69353267631f4503d3630ae927d69768bd10d4a1c145d28bcd1a5630224f8c92f25f22dfc53f89f5149e16e4452864505ca27c40b98bb493e319ac97584e58d4a1c1427289f116f6280c5ea49f1971e2832272c66b0d4a1c144f884e5179527c65c78a0713e20f6c5004b7f949e16fc2f68b7f0312496c9a093570afa4d625bfd353149e4afc32e851b13ea16e42df88a525f20b945bf817317652dfe5bf867916364c3498385e51a56147c516870525192dfe33586451776140c352870516fe28e45e5c5031a56285a5bfc64505aa139458789cf16fe2cfa272c66b0a061fe436d86a50e0a13946958bc6977719145af8a0b171f2eb433587f90db613945d04b5f89fa2e124facb5f125f06249a0850f149e4be417292b1125e4b14246831913e924be0c48a4f05ca24bc342900e96bf293c5c792eb114a191497c8ba516be05cc1728bb5976a24bc96283190d1a2ee600d802d22092ed697c82e5125e4b14346801b17652e3e45292f9149e4afc32e8ba50b7e2e3a5d9c2e5066e4b142e6802d061e05248824b8f85aa28c458489c916762dfe16084c11eed2d7e5e885030d4a1c1460485031a562f324fac01b220922965f589f5114a19145278be316be2d3e5a7925896bf19a48688a4f0b722d7c34c87f910161b6c5bf8a410a3a4a2c5ee4b7f976e2d8c5ee83db248d2d7e97c8a7d94fa2e424faca4f114a) (ReplayFast.packedGroup 6 0x1cac2688931128e1eec98989168e5718fc892863f193111ce2e680af01ae029c23985e5140a28ac50884c308ea193435cc51f113511ce31f866b11b6130c2688a05173a2e044918bcb0c9a147c0a487050d721cac19d847291b718fc892863f152628ac4f081fd138102be17280ae8e530a8c08391768da719ac2809314815f4be4057455fa5c215a21f0c63d077b157c88640af87c20ef43698a1d040617a40578be70c9a4b942d789b28e37178433586410406199c81f872914f11b4e1de83e1015e029c38d88db0bc21554326807f25ae1b4c4d3899b12c22a34528895c91b717843358641172a28844fc8667207e1ca463c471b877a0f8405785e1014e1c6c2f085550c9a01fc96b899b151a498238dc641144227e45c4447f8c9611fc0c48d028da7266c26588da87c32a1c1dec5cd077a13f438d86d309a2130c47283e10a3e257450488e892bb193433686410bd22592472c5cd0da6130c268871b077a13f42f0855507c2193428f807f1396257497c88e4939719342f0866d0c82259610186b90cce1a9419d903f0e0a0ccc17881730c4a138a384d03f25ba0bda369c71b077a173406b870907c23f74369851f0c9a13f482287c70c4201fc4b246d389fa190436943e1a5f20f8244dc7c72089203623a87c78fd21f9c8cd8fd91846138a3caca730f0a299238dd2f90b9a1c6c3c9c4c314e51c6e1de84fd0b9a190438489d50bd24be44064709a5f217841de85cd0c820f8427e91488da717a48a445fb8a0626621ded2f90b9a0f8405383bd0bf619342f4870909861b4c5c147098bd21934320914925da140c369c55500fe26621dec64113a629ac68485e909860ef2053c9d103121214520850f06664b1427c85370a6a0d5400d802300620fd40538cc28d67328c96693268bf7285450085e10a064a122e6d2f9015d11ce2e68312869f4cec1a743e1815e18fc16183e117a221e423986b30bc219ec348870b0dba17ec5dd8aa28bf7286c63c8a8488e721e431f8a0d175229dc92f927487c302bc31f80d7175a140c26183e1146a4b6c5c48a9e87c302bc5d684c30a06062419b82410c7e19ac2f0915307b2336c28e8d98815f32441618be9058602bc51b434f83120cdc39f92c50b9a062419b81f306660d3c5208535039a4cf2057c0af15d2140c1618d6b0c8229c4175847307c22f3c3fc879525d234aa1f0c2c31ad611cc5388c8b04822a844e582030c82140c34886dd198e0e441c3838d0ff21b6c33d87090aaa454c2eb913b04da17ec072809f0d8e1b4438d86d307c2115428f904c88e7140c3208a71154a2f5c333878908e607244aa42eb83124912057cae90a060b0c6b5864114e202bc1758a3b146628643fc87930f2a17d42fb8d2b145e05cc1728337258a17340f9859e85d70b941618d6b0c8229c457485030ff21e5433d870b0d32202c05782eb18162a745e7851f141e34aa175c641058629c46b58ae90a061fe436d87950d32202c0578c0d2612272c1758b5914ce2dbc3c98d2b0e5649d42fa81730b9a16842cc81f325890bae1618ae91ad602bc60689cb0c8229c428187f90db61a64405930926761a4436e87950cf61c241758173030234ac541889b15f6080c93a8cc70b420e341c88b290f8e0904198835508c60f323e3c203110e44ec13685b701ca027c89987c685d70b0c57480af181a35ac5388337258a173417549cb8a06190498988fb925e080c54142eb8aaa190428187f90db60cdc12085d70bea1a644058333067607cc984851b05d6147c35c86191aea167c54b42eb8b3e2f22057c2c315d2140c32081890a1e0b9419b80af048228cc8a983d91a4502be1618a710c8235ac57485030cf61c240c48337048202bc54e8b0b110e272a057c189066e4b140f9801b0b9a0904199833b058635ac3208a7115d2140c33387890a1e035c47d8b7d148202bc28e812105d617d42fb8bfb071e1ae430b84a697f719045338b6f24ea16842cc4b7da67627440c48333066e4b1400d81f30b9a1cfc28780a706ae401c99e48fb83122a941018bfb125e0f645be848511f53f6e39287549e53121c6514d6b8bd217845194c9181ae0b0c5fb4c798c8217a41019249249a27825ddc4c30a0619044f08699251215948e44bb981da11525c4c20313c12d4638d86c6960b1b7486c4b01a4123f6a57ac4d1125125ae4b5865a95d30b0c5d54a8da3d2126424d92b694f3331c531c49d05ed291e32a896b9fd635aa22dc38f071a2c5220ac2410bb50b0e16180d717b20b0c5f1845b1e520b0c97c8a1f0c8219ac2f08a7f0d221b745c8896b082a2d8a4b5ca7924862d4220ac66b0829116e1618a1f0586146c7948a8708b6107c5c8445b840619cc5db85e10cd6190432384ff12d61a4493a86850dba168466382e5071a2cbc29383cd07a60c6422d85f9238e10a2512c2e5259244da4fcd27d1729274601693249377026490d4995a36a2faa161d265058525ae320896a867f080c19f496ba44a16842bd48ab8a0629ca43cc50309fa2e2234dc51d07bb31e439c433f92d6276a175cfdb21261a6a161c0d71e522f441618b3905d62d4c19f8bc117f22dac1ee8a8d144a19143fc879505ca1cac12089bb03fa0b047f443dda6261914547433f96022c145748af52626191452342eb81ae0b0c59c8f2917a2190417588ab13a20cfc98984fd0c82)) (q (ReplayFast.packedGroup 6 0xb7c19e86b4803f025404b80cd019e1f6c00f4111a64600cc096818509120442006c0e50019328e27f92889933033c8c04c918c720c32589c475094d267e4cf85030a0e2c4a63cc1b1159d308e28c932102664ca25ffc55d041215da5fdc11503392fce8ef826097af03248c34bcf835a41aa5e5c187025a06725e4c033030a4caa5e1c2e520c52efe2ad8a52977b06145ddc12d02212ea619e904b0ba52d162688b44972f091c1364b898a5a284a54ec1fd15392b7e337866b15bd29163378a44970709043d74b81836229e40eb4b7d812a025c19b4b75867a29625b7cb6f172614145a64b6f8a06141c5b24b5596aa3eca5acc50313492d063388b4092f325e4283897a96ab3f043498fc496a70c2c4c0831c9683298c4fe496f830e25ba124c24909ed1e9602187a4967318e42ba4909805a2422599c63f1b7d2cc61fc855b0a5123e626188f896530abc1304b218ba2092a585c031005a19c483590a301b62bee939806895ef0dfc1f946b58d6a0bc2574ce511eee08bc7a94ae59fea2ffa563c64522e52af60a49063061a2a96159822682ff24d425b411f82fe06bc08f4a7794ee28ea54fc33d06bd2a7652c8c8d0ba52a5e7228f7f07563e0a4e5c50f13952a367c68fab0d263eba4e5c48d030e272c49a84f89397143c4e584f507ea061c8144a85807201c2452c50511492a0e0fe90489413282470a903d1e1d27e60fe85d290f321e44fc4a7d837e12f253cc0c9018e0d6253bcc0b048e2b92531c2e714c5182e06480cb0c1528ce31f91ca941328cc5044a719fa23edc3498fce94c70ba40194a4d856a089a487c90f121a134458c490f8996130c4874a498c9a2c82037c64d21e5017602e806e940f14145034a4783664c72503c4510a89244e5988913140e2e4a519c235045238a2508c2b90979283e5088a0f269d28be56385d314ed28760568426943705241884a19896e285631d830a94232d045d784c117d9283e26384c3166528267a0903d1c79280659f845116f51dc628a91f48227044c3b849d58196036c0eb49d385d20c2a0e3c1c723d9274628d88569397143c27949b39ada1e5a48aca7d0a0624524b7c48d09e925960a684be92c329942288a5692bb45d48554917a5264aca359cc1719b6122c1fa40a79122245c0538a3103e6029c05786b3174a132c0e5894c8d6707cc0538fdd069e2f4432080af174a1acc5e684ff0cf6495c4e446b38c8229245858af704061a742bd84ff0b42199c813903f14c5029e7ee81f30aaa029c35989d71472193403f89668e3719343208ccb093245b2359c34f015e1acc265895d0c9a1c6c0e588f68e37080c546871a92bb2a8c4b08bd48d6715545d68a730c9a0af603f89a0814f0d3c05780a7141628dc320869d0af616844eb8a1712ce13fc91340a78d6607cc7ee8555069e2f441728641015e0af405384ff0d221b74550820324ea15b42d0838d04b62cf215ec6410d3a15ec2d082bd09fe49d491281ff12e50af615e849909364b5454046b385ca1acc5d5434f85ca062419b92c512ba095c1a748f587b240721f4d01d11ea0fa4810496189fe1c6a20cc4190d1d25760e280ae8adf15bc178494184064b9247dc24111f507ce0f989179cca02ba47dc3d90bb523a62aa85d491b7112c4dd489b8a021d9a2d6c5ad0b5e263a448c1d1015d07ce17281f28f2b13fc2838b5483e707cc0578fdd11222f4446d889b0f2a2a6c604929d1799226e51c864d11351e5632087950406278427f8a8d11cb19345ea479595462a0432684ff0f2a27742d0825b2429236e0578b85175a2e945058a730c9a49841018a470a0216842d68b4b04b62c7a44dc9d7142e13fc9164891911202ba3c2c6690cd62ea235ccb850a022d2a161c5af131107ce1728641015e07cc35c88890586224498d878516ea2f3c1c790f70f122ce43334785815e07cc35c88890586224405788891672226c3c28b789137286447d8b58912307cc35c8baa911314b452046b9815e145433985f323e907ce0f986b88e5728dc1018aa08d73301c51b8bab14e235ac32080af014e13fc23a8d19071a2a8459e92750b42096e23083cc814f029c5e941f3814e02bc790820f0d3a191c12d81f2857b190493a896e84b702bc2a3825a83e702bc28a86730a9e073c0e28531238e0af499d8333258a0cdc17e81f326791ace33980af014e191c12d85311ff2471c057933b0a2a22244f9835506660af60c7842284b702bc0e281cf1e42083c18c869d0a2a19cc323933b22fe153c6648c53010e035c15e835506660cc40c6825700aa3ca412d45cd8e1647ba23fca4d0ff111ce838869688cb1a7435b434fa67602bc0c492c5039e008c06f83eb0a5e336a161c2c309fe14045a642c3970e141c5ac40d788ca117406f40af815e0b0c06b8bd8858702bc16180d7069e2fcc2e6847309fa140c5df847f172d173626184d1172e12b44a04473a5f211ca23fc2e508fd11ce06b82c3015e0d3c5f98b9717ea19341728473177e11d435c447385ca029a1a7c2e525f2173405780d708e60d3c69c45cd85ca173405780d70ce64cec395867909fa226c325847f08fa12b45a98bc3112224c455e864d09a241143f487e721223f6498486b31779226e05780d7014e34e2395c5cd015e035c239847f095a1cac2f28a2b1422239c326851f09a24682395c63f0cd6) (q (ReplayFast.packedGroup 6 0x2332680c5f11fed2f9616f8be4997316846d64c29846608ec11c8f0c9737146c5cac5ed19912c6604b80950f81251e4a38b191bd209946f74b1984ce09a47094ac59cea159474049479bda38441358e36926f145c8738fb69263374466587bf0c3245f2491c679120f16bc7a34481a0ca120490748ff999e48844e84473867a11cc54f48b5867a3fc454f47c7871e37423c8cc4d0926375a367c44b0f21124e1d88dc088cf1edc84e86230ad5048e09181bc827f041409f41238292048a177c62305e10b2e32486470b810a3e32486470b8d06f631684ba82470a3c0de8123099613441658467092603dc04385f90c8e0744177831d1b0e31bc1e58d7f220235e2249c6490c962e2c4cd820114d9119e07b80870f8e1b3a165c28f037a048c26584d309a2055c32486470c9618b4618831d03a22c645c5899b14da0f3c25b8b951ff248241758abe8247055c0a986490c8e192c23391f71226268c53a8b9b0402048c24982cb18721b3e6698cf885970d6c325864714ea19245cd89a304021f1c6188c2106ca0db461a82cb031e453460e8ac518510b2e61682950c92192c3238a751736268c1008c21041e098c60a80e5013a0b2c36747c78bf2334c62f8d07079634048808cfa8927191c18e8cb9230630c2233c6490c8e192c0e882ef063a127461889a314ea2e6c66992aa85df191c0e8831d1aed0a3e147864712a10a3e47b864b1252131c48884c31276254c45a846723d60a3c0de849d2436131c24987c705de193428e864703a2151c18e8ccb12ba35fc6bc843122920e7a3e3c1bd0c9218bc32589230926126c2618937128e1e5c90d851d0a5a1cbc49887c711fe0cf40e88906a43718b425b51698bd245a28f5d1eb039e2e32212c53712c90bbe2a9864f0cae10943f482ef0f6e15aa5c6c68b0d062e3406f521583b60a4c10d520d81d63ca26b1c5e11ac547de32384c5024a2a228f5c62d23d52e362988ffa924b2e3426889249273130c26589389523130c265893a928b18b425b844507a922d6090868b2641119e3168f10837b48340de88b50996237c31684bb00c6048434593210b421924323846712e922d60de86471399119e315862d08ce12da0ded20d0c92191c0de85af1166320c0928950916718b408641bda41a192432381bd098e2fda0ded20d0b42192431586470c5a06f454888b3116a04944a284b72436119e2cb859b089a0ad40e341bda41a130c3248b350c5a12dc25d81bd0b42192431583cd08ce111490a91f724371924323897488cf119c5ec521580c60484345932101bd4836324864b241a2e64323864b0b5e2eaa906c64b1341412e023904aa41308044d948038c96200a903c37f09d649ba8b4c2030abd31166229168860718f4181859ea3f3095419b51f7a5ee165a7a3c2010abd3c562f785769987330c0194d99889a3662719c48515ed1a9e3538e331c451a9e353822f04563c9a353cf15046a3d1a103c0e90522077401d8265046a0b1c3538206928319342f48940a157147c85544838a32120a6bac3191ae9459e2269166a06309ac0729030a3df17b42bc4dbf812e0ac46df421d853e08728a8c43f22a13de61588260958b09040b98321066a2b12799d1ef1e663de41148f56a3df47bc11b822d1e8147be78e82311e1d47b633584fd0c1d47a607f854ea39f0e9c1bc81e1087e1d824bad1d5239e27324b4c9bf12ea080c4b451df83fa07fc54851d5a3aa26f42d189c4a3ab16a42d78beea39f2fdc2d28c00a39716c45fb41ef83de089a8e3c10902f146d601b8070a353023c0468e928da31b2436851a1809e084410691918bde15d28c1c0f7035e075a8c0c0fb079611bc0258469088610a28bfc5590b7215da8bcc0f920ed45de0d7931ca2eb013409b477981ee075a36bc5830ef21c4c36b85b48ebb002c008875ca2e70aac91a8ffe9ed33da468585288bfb17942fe5153870214aa8a4d2990bf913ce297923d09e5157e8a486150abd45269718656870318dc27a84f9070224d2241c4830955203e375880ea283122425d4c6588363192892c69d0af54486031932b022e00ca7cdc5890b063e6a886c9c9220b178c4cb50fb857212da86dc1ad012a03fc86d50f383361a3a877c0592419437e0d490eca1b310f465b50bd886232da095c6e9213e04aa851c097055a037a849c43706fa0e623efc3bf08121f7a094c03902510dae1b5868ea0bf06a40a1504b86f20e9c24e83929fe33fc43aa503d81d201ca812c503247d4086282869894f7143c53d501983120cca800c43f03b61d827f8c71f064b0b7c1924feba04a43f27f4ce290b1239327e8c5ef21ce14a27e7c3130c7612ea7e2c51322fd0b3614b82cc93a302b44e848e98bc223a27e0c5f122f137462f08dd09f6f17b42944fb381ca40025c4c509171125be287896e97ff17bc5ff4adf8cd22b7a7d5c645240d2c2e3398b0a8ff71a746e3460386fe180a1a4c2a30691109632090fa81eb03d43fd405b80b642f2211c4250d1a108a7c6c04507660de42b28f83893a0e5a7bfd11504391d862c487610e053ca61dd803d00e138f632092a285a30b4416780de9c2b14043334dbf81fe45ba6ccc2ab19b92f965f28a9e9aeb05240b84d6b980e178c5bc4d09851a0a2c16782609993024c04c8428998f052c1874cc394c6466260dc14918361f6e31d830c8d6b) (ReplayFast.packedGroup 6 0x4b0c96646e1828201c236bce7f03563a2c07e8e7f034e39c40d18e73022e002c0b2836d05f6075c198852d20d507c615281f08b6b08bc81e43f79cee076c74187030e2646b47df8e8086c70aac8b7421f86c639dc10f87311cf50d8e01e8379087e0e9c2bf839b235a1b143a08e7b01d201c41808cc0843f15fc22a8de71cee0a841b1822b1cfa39d466f82731cf20784740821f222a3efa1b1ce771cfa40141528e79239e3a02126c24d035639fc1b187c8849b0ec4066843f00be0a7404783f70e42481481586bb235a1b5c12685891cee342c73a803b00e616d47388dad20bd0936047829d087e017c066824c8daf017c0669205235a28421f8c29d16410ece2bf83b31cee0a9c16c82d71bda17bc2e083171cf90ece2bf85891d1e11347ff43499a1e39da19cd099202505061e28e88819b03ac066400b9d0647dc0a08e870862002c73b86d7035a06c46f38e731cfe03ac3a64141828203320cfc5851d0505060a081b11cfd05068fb917d033e05040058e7701b21bbc84c8339045e488473d4339801639dc0cf80d92166443c32f80e91cea39e473d81f184e620120f6c1f104c1075607480cd88aa379a005ce3d08aa39c46f3917d0015031e1da8e82801706c473f81b31d1606b4739800b07663a3c314844105461bbc1f881d501d20d22005c1b11cfe06b4739800b01b6036406980cd03da07ac73c83390642071c46b400b88aa379c8be800a80d7013c10885592341002e0cf80d91bce002c67b8d0f1cea46fc73c8235245a3a3c047829d1cf639c403587f51d0e490c07581ad0dc232a2005d1f7018e3a342c98e8f1d0610fc0058de680d7379c73e823506da39ea005ce831d1e15fc0cf81410de246b41cf83a100d6002c0078ca905464522063cde7018e036411d8e7d200639ea1d9ce89076606cc745521fa25a3a021d9ce83087a0ecc8fbc14d1ce129f60dd8a7ca37f39d411c91bf1d190ece0cf80d9044e15fc2c98e831d1a05041d986f1235a0e7a8bec1af19810d261a48e7a87e30424046819f07e12b163038ac522931d2c73f4ac5852a0a8c73d8e8f0202111c9384a118afe487a2dacd0b245a39d222acac51d061b5c22a8e8d0c0e01848be8e871d020de473e8345202e006c1808a11149a16d47474a11844a2842562ce7d158a1b5c22a8e8d0c0e01841a28e75046e47dc73d8e87054e2842562ce3d0dad1e7638991ad22591b5e73b84551d1a03dc9238e8f0f3a39ec8a48191010e39d41d1822d158a1b5a923ce77248e39ec3cece832292115474682311d123a041bc83b30b0a0a4c6698e7503b61e72923c2ab01ee148690382d888ab3a0c22a8e8f0a4239f46668e7a85930a4413282c8a48710c474152418e9639da91fc76d2056050291ec06101f2037a14dc08f0536447a916c22b1cfa0c0473b5227807a3a023bdc22903b60a4c2258e850fb21dec8494cfd9cf608d407682971a1e0b241328e7886c70d8c73e45218a4239dc14980f71d123a0473e816f068a021c73a83cb03b608a474390bd0ef71dec3b7452188aa3a3c15a8593044e006c67e44558a4239ec8a484548a434524740843f1d1232dc3b79099032239d42908e25854e4882290ce77054216240ed821e88ab03dc86180f71d0210fc00e80871d120e8c1e58cb71d0e445c076878108aa115c1fe8e250a7a1482912c3cb010d488684b920786da39f28fbc23922fa379a8f5c0eb00e545f62d080f7089e0f34043914982de39f267ed0171cf91f661d68e888d7f1ab473b80ed0fb2445c35f843f00be31642bf8d0f19ee39e41598cfd1cfe069c82ece711c7b0c0473e4c598762315621f839e8b6b16047408ac50752326c93385b4906b1124903474b85fa39f2398c231045208bc7468e751bce1ab426f8e868d5b17f46f383451cf917f607682a1045e0ec48a845b785fe39f21d7ce71198242821a0ce7f061239c2166c73106820ebc1664521926a3a2a1a0c341075f08ec11b8de71cfa0d1473a43418e6216041d7829701da10c402f8c5518b20b243a5839b0ede445c35686bf0f0216d42db88350bfe17f45dc84570a0a38f43fc880b0db6312488f83410a4241723a5c29701da1cc41648581075e10c402f800b073e1dbc88b86ad0d7e1e0488f85b70bfe17f45dc845706821484282874a8e6316041d784310e62439e88b839ea13b379c832c3b51d113fde18f87429f7f16241bc843f07412b2e52c8c8d25f924864908fbf1cb924861d283ab1ccd244e3358aca921f244c487935f09a613344904f47847608d479c4a3b947628842618a0c9e1b298c1864acb8cda19bc5654e378a361082712ce251db610247434e2588160ffc7424e118172383e7078d828277192409d4d2181c63482637c647063a31ba707c123192530666238123183137be81984549bdb343c685828a9bd30c74186405b9952016c6d6c00f073132e611682331c4930a629c824901bd1a9e3538dad185232e43538dad1852384a486c49d074e24326d6c6a7046e08e41168e26997308c470748bd81f2021a458c4750da7178c3694607997222c42d088bd01a2033c3039112917b32e441785a91179223e337866b10b921de2f68517199121d6447887709fa21d2447c5010a0a223a65cccb91199092633880d1019a026404a8248997336b465c85a1265215ec293868702d64c826d6c5a1224a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b04794401188aa379c6608009800603f47418e7b1c7a39dc14984551bce08bc02d86bb2172431414f80c70012086c008839c818f016c35d90b9053e39ec71e8e77052611546f3822f218a3a1c21883990022086202dc4551bce39ec71e8e77045e000c0708e89076a1162001c0031d05001601e83bb23d5000e00180bd0009000e02d8e7700063a1c00480cd052611546f3822f03aa419435740098b12031a002c16500c6002421b80051d0900260018e87019a016c73b829308aa379c11781d500121d74063c585018e3a3a002c0031d0e11546f3800b21d241940018e87019a016c73b829308aa379c11781d522a23a3c06382b10b0a39e47e48713218a46b435d839d000a16d20b2c0031d0e033402d8e77052611546f3822f03aa39c40b2857f02ea3a3c06385a10c0e0edc356843d1d16067c73f87b11c9243920cfc22f043a1c3c862902b0d76403400085b482eb033402d8e77052607540ba4165819a016c73b829303aa05947478175887e1d720b2c0031d0e033402d8e77052611546f3822f03aa031c2c283b70ea23a148438e791f92431435d8cc100ed000e066805b1cee0a4c22a8de7045e075400585fd00060ec42188e8f0d5e15fc0b28e79012e0ac406f80631ce2067c40a8174833f069c73f81a90f723a2a0bac0590f41059602d8e7703c210c422a8de70762033402d8e77052608bc10c8713218a1aec2da80051001042e01d823500e61b0c39982c880b73a0c22a8de702ca042c15a8e8f019a016c73e416582160ad4747843f019a075422a8de70afe3a0401e83790756236422a8de71cfa3a0410f8e888217019406681d508aa379c02c800b02163a1c8748e8501223a0c0b2843706fa08ec11a80c71cea39f47478cf705fa0c0414b857f1cfe39c40d386b082cb042c7438065001605d474584452146037c73c8607018e05920bac4551bce419421b809102163a1c03280cd03aa11546f38175018e3a3c14b8341223643bc2bf803b19ee39d20bac0cd08aa379c005860701be111c7478581052e16dc3a8410b80ca033422a8de70016042c746860704760f1c06f8e83059a3a3c226844b1d163a141a0905d0e82424c00091ad0d8a0932085c0cd08aa379c0058c5b18ae3a0c21881750afe164c2c88e8f052e067c0f582351cea39f435f82fd060217fc73f82f91ce21a4c31e81a71d16042c742844909d626ea0f5c4551bce489c126419f88aa379c35d90b918b105d674180cd057611546f3800b19ee39d401d8235049a1b0c3998cfd044e07ac7f740cd819a39ea0b2ce8f0ba220a2066d20705363a0c22a8de71d020eac7418175019a3a041bc80c71d1e07c47418175019a031c747843f033e11546f3800b18b6315c115874d05aa39d473e8e7f04fe152c0eb81651d123a047388379034e0e848168cf083e310fc3b0900103c239d40f88e78853f115484e429ba0ee39da066ce831d0e10c422a8de70762033414f819f00b2481c1508e7905b239f41548e7f0dae439c14d42a1801641a46dd429f81ba1482126c3b123d5067e0cf8e770afe3a0c2c486011d1d067e2bf82a71a16343c0cf8e870fea0b5c14585ef20b21c0a0cfc57f02ea3a346878e790c023a3c74184551bce09341d98e8a82eb11546f3860702ea15fc1fb819f1cee0d2468587311cea00ec7418581076e3a3c039844b0d762c84742419f833e05d673e82a102ea03548cf417588aa379c0328e770466018c66f8e7f053e05d2150c4551bce0a841198e251ced0a867df85a1054216747df8e8f0c0e002c938842d1d060d8c7438443088a2b147428e8b08aa379c1be8a110eda46ec04883b7054e0d0488d8cdf061233d484b436388aa379c1db8e81075e00f48d686c523d50a8630382a11cee0d246858e750e620d8c741473188aa379c71e8cde86c711546f383b7007610b446742a19f7e3a3c30384551bce002c150836301be326c741843f0d590d8e15084551bce037421683631d061ab61db86ae86c711546f38f7f06c50fde22a8de7046608e473b8d0b1ce90ebe21883a50ee9000e7418e77000639d43bd83f71d1d000e14980cd0d5a3a3c2258e850fb211546f390930ede46b484c86c5000507ae747844b1d0a113474587d906fa024402f80cd085a07ac73c8291216e0d060d481ab06810d2600580fd24e105d673881a7075d016e21f8e89052e07541da81751cf2023c02d8e770e62454202dce89076a0bf473f83011ce233040d3805a82eb0a5c0ea81751a1e1cc473b4175876a45441a440c79d1a3efc73d84470016115407f8de7018e08bc73b82b50b263fba063ce8903aa111c0ba80c71cf21aec3d18e77056a43d2063c4551bce031c22cd22700e505d622a8de701fe111c0058097056236fc0ba8fbd1d06330403b845921263a14843857f243d3efe6668e7c99eb39fc1ad91bc99bf3304738806719363a0c1db80b3016248fc1b1839f00ca161473b4c9b9bce075473d82ab054e0a947478e771cf2160c1198fc90e2646b474183b719e90d8e00580e1019a3a1c30381d51cf60d8c74780df1d06110c508837d1d092c8685c909294230edc64d48d782020d8a3aec5890e620026004875d074120160a591408fff0cbc73c400380e6000c10c47c982ce430a3a6c7ff1cf91d060a1902d212516de0d481ab1ce216dc73f47038b8225d474646ef85ce) (ReplayFast.packedGroup 6 0x17c21f911882bf0e5c0af853b03c639dc11380dd01b2033c027813b00c208442b8878119e20be474485388f0312f41cbc1490b29057e2ca81491cee013c0f1815f042229342b1910307960e8c1a28ef51dde03b41cb87630f02115c77c43979de63bc477b8e8b1d81011e24e8047072d3a2e02383791f05057e0f18e77044e16540af816d19e139de0278e769d1319c431e8e87891a122c0194e8589862682741c1e300d539de0f190c68b2b013c86180c919ee078c73b85930b2a468273bc04f2186032467b81e31cee0842161cb0305862c32740c7db0975115e21a84569cff013c1084e618fea03747304e7d80a20842125c1e10532092a73dc69311a139e62df8526932b26545f14e778b76444a721c0971c8539d678c8e9f04ce3c8a2b5c553040215aa19fc33f12ee07fc10089da9ce72ebc2628bec9ce3142429784f69cdf0b547ba4e61820211ba3afc75f1819396e65491f32125395e283838f2472087a0dcc1b9089241b401792729c7b02b42f8920e9c6f080484d85a525b115ae2d2856a9a5705cc6954e358ca2147c39c4d638c82358a712d0431821379e07b80809bab193c2d486569b930cf440d4d7b974a178c5a54d6d9e623ddc1148f529ab3156402e4d2b9fe20d7a4b2c53312c9206e1af881b0f2d33fe2f18a6499fb29cc2648a5699eb2b6c2f18ab88d4f17043534cf189761f6c159912e8873033c5318cf08183023426e8439018133c68648f0c99bf03ec9124aad86be1d543ab8737232a2ab266bd0531aa133562968dc899a33f646734cc18c721c3a5a7c2df04022d3a65fcbad0a062faa5a2c4cb168932f65f484c5175532e660485e117f11d864a185e1129913ce29684f30ec11ea62f387a88e9b19443a64b978bca2e5a657c5af24111f960d987e489e7142427949cb805a272a053c563014d07ce2b181f2801b068c0064ca9886e429a64dc09324ed319607191b498b7058c8c14c598886319262bc44b242100ae0a990de803f00ac00f4c458d3a3f12607c08b23512ee60da908c8e37178438d460f8cda183a5c9c3a521fd2d3e2f08cae93c319144f0492f8bce24ba590c643245d272e00c89ca960317a46ac4ac58bd244ea393c5e90e4d29ee2818b4e803f005c00f49fd8ce227f250ec5e11601284627f8d2a9377014c82a448380a6120c65d4921856226aa05ac0b512420ed466840b5816a26ec1df83b91cc126ee7dc83c51cad02d605a8fba9273423c7cb43bd826a04bc1de44218a2617b42308420924b0f2c66748d98a0a0e3c2618c448bfb2a7c40d85fc89c314fc270844f07b238da467c0af114717c494a48298ac6170240ac1e51ef1200e1728a7a9003343c19847ffa26a4a443f547cf8ab236ac3e785968447131484541f5844607d23ecc5591f6d1ea628392868f4718fc8b647a18be23f823bec6491e851dee0b98b88816b02d47e347758b7a149a3b0d1e908d6153a3afcc010bee301a1f6c50d0bda0fb4214475d845240c23a8c16f010d1d362ab85f70b1d1d2e0fe81ff151d1cc62b082608e2703f40eb470f861a0c3c15981ee8e07154c10f46e18c86303a36bc34b0da30b9461346bf8c7e469a358c2010bfd1abe02183930da2027a2ffc6450d2219ec36e870b0bfd1ab62f482030f6e1cdc2ffc2ef0ad117f62688bc48b6f191481d459d9ada2f122c8c5030c8a425222dc45b163e0e2c5a5456f85be15ba290c5a30c9e44f2271ce5b080a396222cc6a11fc111563b486bd073202cc038442d88860fca094c10702510fde21c8cbc8767014c8d543638cce186c2b343498a6212f21a3c59f0b3617d42d090748683147c3d4430989fa147c67f84e283d708040f582f6859b130c4ee4085809e0212164cab30a550a863db87371baa15a214fc20105be44f214dc6451fa909361268f5f1e7a08ac737424d997238d411c8f16843f0e3c87e421d8c363fb210dc5590b7614aa0f8c687085507ae6bd856a83ab196c0ac86f70fe106a6029804f02e1067e49c892482eb02642248cd6800b00147568ea104ca3aaa0b2c68506e905062309014819b0b9408d40c7852e1d7a05ac9210776398a03bc34305e101762f7852880b717c40574011a67e478c5c9400b8ce6200a004c5f11439001e31c830a800b00147b182691e4d001613582671e35000e079827519a9000600180fd1cf6000414a8e7f05264902000c0011d06000c2188cbe8003001473b874b0001001600484551bce3304002800301c2001c73d800b06b60d1c002805c8017001400080091ce2000c064800b0022016c0d08e7300ba1aec86283590cbe1ffa02ec003197e038422a8de7028201da02dc0071cf60024738845500ba379a008c0091ce2000c07084551bce02d48504005800611546f3822f0021000673f80011cee3a040018005002303f473d4005800a023473980911d0a023c73c8003197e004485c805b1a1d004622a8de70776000c0658c5b18ae1aec3be88a31d1a343c73e859105f218f45dc84f107fa2bda002c0091ce2069c00180e1019211546f380590e42447c35d91170022001c73d8e81000a08d473a8cf700b73a0c2bf83ae802332fc001400781fa000a000c0091ce239fc0d3800301c211546f38059002242cc1178e7b02023a1c003872119521aec00086e0800f000c0808e87001239c407084551bce001c8a5902b1d02)) (q (ReplayFast.packedGroup 6 0x1f3c4b181f7265e12942ac86530b42243c2ba8b7f0bbe37dc4f04963894a16844b14df7933e16cc4c9c99313411f3e25285a102921f3c25e4cc3899a330a5c7c5a1094a37dc5c792f508da20fc8894df7888e444a5c7c5a1171e11a26fac12f095d37ce30385a1156615d26f8c14b062537ae86884c308053756042857882e3379c0b84dc58bc60f6c9254dbf99220f4a6ddc9e3217d36662f3902090030b944004d8d8a121a3a400c80113011f6e3ed81ee99c3141c5c54425890a10924c8c4ff0a0e26424c9c5030a0e264a66eca690a0a2a2a035c06b07a112c61aa835701bd0c1e31d8307097d0ef628c8637077a12c249ec2871cfa0a222fec64d09fa147c49e4565937612c2252c65312ea17f42d78565094a39944d044a58bfa16bc2b28653139e193466e88df0996129464145658ca617f42d789b525f2268464184c30c0e16846c28ce111bd12960929045242e36343f485650c4a12922fec65312ea194c2d685fd1b2a2f0429985151b32107c5cc4d99928613fc4938a8e885f052c2174d958a5a494a66ec5ad0a67052430385a1097618dc8f8859b0a6614c411280df103a01f41ea4c8d8272056223cc5d3191a11e22fec5fd17b1290628f8a41178117f654791d525f22e6426185fd1606072466e89428bfb36544a185fd17f1365630385a119c305248f88e490b3633842cb4d858a0649ea2fec5fd178a2b543f887f30e0e1c44625835f17820cec85f4ce1844a11340e34cdd8a06249a5a3c5050a062d1a5fac6690cd62fd21f0c48707c101fe59d855500fe263a3d4c51b0f51015e265805689cf146c273406380c637d41ff840b1be532ae5e7819c98fb4aa4756496b92d62a6a0b0c161050d30a62d68dda802b00547214bfb802a39da217c015085d165600a8594937700544dd4439802a10e21dec0150779120e00a8482859300541644175802a05d21f0c01507c12f2600a90e891af005446b4b8d802a2e32559c01515652d0600a8c2894c700546df42d1802a0b424f9c01521f527be00a8d9892af00545e44111802a04420e3c015038d236600a8b4081af005406b48c9802a298a231c01508c5230600a9322917300546e2486f802a36ea433c01519b9215e00a8caa90830054670482b802a255a40fc01513e50ae600a82b88f6300543d840df802a037a40ec0151fbd00ce00a80328f431e8405347a9802a02b466789d121b606723a7c5e116750d761ae8241057636d23a0c5f118e91c86283838f11b2185430b8d9521f90b6626582d889cf02b44e8819d07b2139a353c31b1221138e2f880ad051510c61ed8e8285b31ea48e442c58c9e1afa15fc9ef25fa296a0bdc669167d050e2e2857681ab415c2a240d384aa146c05680d306fe215a069c015179200cc1978bfa818b00548a38c1704aa3a1a020c04104d2077404e881d0e9d019607e916a80c7138c6f840619f323d4c2c48fae80af04946c240258452309200acc7d03a20052011c66d0d7d005600a8023105601840128e1f0d4e41a47234025804a20ac117906911710096011882b01aa019478990970d4e3d12011c81f1056035400a9097004622e411782351dcd008e06a882b002a425c032806300c2008c7038e050452380a011c0d5105600540119097032e0634062881f10ce01940308057004a389c7158e0b1bd63b9c16282bf011a06840bd86c70e4210c442085471c59009606a882b002a008c84b818d00c2034c1148e0d021206840308e4110563ef40a187410dd2386c860817909b20092069c0d5105600540119097031a031443380611c32384c70482c5057e02340d0810921f210f42188e210a8e3872011c81f1056035403180611bf2034c84b8023045237da069c15702aa08ac75e402380c6018475f4015804621bc00a82111d820b6474f85bf0639031616c80d3018a075a45cc81f1056019445c81551e4a08ac7a248b980ca018c774822b1dd5207e16c881e915b16fc892484b86764062420c06500c238c421e8e2a85b30b6441546a780ca018411a82291c5d0b6601180151d3e210410888ad06320354062806500c20b6435348419d3e0c6446488ad1172219c415806500c637543f487f30e6e1c44425884103ee0bc416e89e30625210641588671dde0b0442088c100b93bbe433882b1baa1fcc38883609d833b0443748c18c6e3c42456c86f115a16ec81a48ad9d3e0c64415884b118222b448388c89c2b19b470a4ec180c20f4a756c0ad0be20a32755c5ef0ee102c6058807091b3179c46c4ea18bce154c7f54e9f80ca018c74cd12f09753a3e89784be90d7154c4354e8d8a22153a745c2351c5d3a2655784511571313e687913696432c84179861f0c4a313a6aac6791aa93a0e6e88c5d98ba23a2026c04d010539de04a91708b5b39dc2d68b350b6626f273bcb3d23962732661cbe923b62e42648c1e3009e01ac04180c302760184217806b0292021257bc08b01223a62275c4eb08922bda066c0cd066241aa0afca3905822c3a035c06b03c6013c09d815f044e033c09c8061085d1e061fe83f4885f12ec72486330c761652202c2c1146d0286217840508a640cc050439786f20e5a2caca531985057e0f1804f218e3a0a035c1e30b2a057c3c0806b03c6013c0308227028a08440678ab323411e060af878103c62a941a28c9123411e060af8e82872f) (q (ReplayFast.packedGroup 6 0x251c54b8e3b040e39d277bc5e113793bc6255868d0a5116162c2893a9ddf3bc459d458588a2246a2c1cf5302aa3bb22c0c5810b0616147ce45819e9a16047ac4e8b9d16420470f822f1e493a2e7a28e8b1e25397e2158da4929f09cc4a74c5d98ba42ea72cc039006e000271cce391cbe174472c493992723bbc8568e4e81f703ec0434ef3a21628b2778d1c1167d3bbe84283a51c950c0e8b383029dd703fc2364ee99f3a3d642c28fb09dcf2a941874e718e2e08fa38ac715047d1be637c815c9a33190c34886dd071a159c3108d189747476c5d14cc3829233525d1ccc3163d1ae6338850f0ef9096e12d86b890ef21dc5d14a07831239c440f42a58c9e193459541ed9d5a138c15281ec830f061c01943bd877a4aea238c4cd140e11c47eb4ec188c2333a1b1c6570fd246543db83629d7f025c69ec0931a793af631084a69d3f0e240bd4e878a1e06241c044e79aa204842734d39812e024c1454bb18aaa31b485d4b8b9af61a62474c07b00a919965c58d3909fe2ec214ecc4911d2257c14e866490eb142c43a4e858bca275a51fca3d0a0628fa73bc66b0c7e48aa721c5ed216a47ba718c5f9079d23c6269891091df23bc26188f09c5b29645184e2b8ab23ada713cead00ca138a6d5c28b24020a32097c135025e2aca6cdc66b220d27ae2f289ea9a6b178c48d4c6d83ee23ea240cc6d09011f7e06e87de8927038c24940c59b360312390c4c30e411e8628d87a088af03b422b421d8c26087261dc5bb1b552bde2878c3a8fcb03fc3f249cb805e272a553c55b16fd27ce0468af6820719fc14681030515138627e84e08ebb140c553460385261d722d7c66b1a690d8e32083628a2f00bc301429f8b5e0a7a1a0c4fd06810b3628182cc8903145c24047df81a227ca249c0430fbd087633a821c8253055c09443c7878e124a6b9c66f1ae5221e2f48886925f141c4974e19a38a303a47dc4e311f62742706c875220d330e3298cc289a7131c26989289c0f2b7c8834b8b9a722e2a6fbc86f066126c628189b09beb1a14143425b89fe096a6f9c8c3189222ba6f1d159153536fe8ad8ba49acf2d5c670c5e317992f9e5f185e316c51e4e3c98a86974718dc6fa8ab296bb11d46b34b47968e33845ae494b9746132c4a54be18cd61e142618be696572e8c2618be093ff27fc2828a2094c32cac536850714c1361636d9308968718742504af59a1e3862548cdbf1b5529264d085a91741271e08c830c92ef33fc54d46e780662acc52945b397fa178c5b645a7825e04d4164459d83fa282a2bbc5151bc5159617293088a6725342f288ea894b2a4457a8b9087af299454d83db150101ae1eb8e6500d5096e2838b5680d70f5c252863f0aca16a40358ba1152a300c334825b0bbe17b42f78b6d145a141c0fe89e11ae6132c56c894903a22004583833b0ecd096e32685a9152a12942d0825b1292132c092865900ae485c5e38ad903ee14240c491ef22a5096e2d385a9094a18fc2d0814919aa2f1c23a825b16da14cc28e8ff517f914ce2d0901b0ae901ae2b285b307ae129429985770bde16742d983d7094a01ac58f8911167e27b42658125257915de2b284a50b660f5c2bb859d80d6295a2bbc4a50b4215642b285330b660f5c2bb806b8b4201ac8898dab08be49722bbcb1f12222cfc26581250c9a15da299c5650b660f5c252863f0a66052458f8cd5164e11d42ce85ed16762d0c58a456587ae194c2b289a10dce237c265860118c23ebc0e8831c8aef468c2bb496382923922373c1cb07ad159625285a10ab2258c2b286e71bee0f4a373c5650a660f5a2b2d32f094a1b9c2ef85ed0ac91b9e252859d8ab216842ba45658aca263c26389a08acb265c4e789a10a0e49821ebd2f90dce0f5c1a283d70dce32440fb856512ee271c2ce8bc31b09271e2b289770c0231847d746e7894a16842bc85df0aca25dc70686e7094a16842bc85df0aca25dc70689c90cd6271a1ebc56507ae4be44bbc97713033a144da49778b522f742618ba087af4be42b289771b0a38ac1eb85651492260417284a50c0e16840578bff041637cc8908312949315944c08565139219ac71581f707ae383425286070b42389c2ba86390626381c105814b156525de71581f70aca129430385a112ee16740578bff041637cc08849778aca25dc4c0c33b149125de25285a10aca0f5c4c085751c5607dc70685df12ed38ae2528e2b0b4215e42f780ae9c5712942d085651c1a2b7c2bc8e278bbe1b9c4e34a49939e318452449818c722602710c8c920c5386e31c90629be700bc00e90730bde37ca70cc227054e0a1a373c5a90dce300a6fcc64f18050f5e2d085650b4e37e41eb49c78dce4b1c32789c69c17006c01682c89bf315946878df91a1633dc5c785651c1a36d47054e0d9c1216a45d0850317b9382e0fb8565015e381e2ce8e069bf3159425285a11bf136162d48949152a2e846c28bdc9c1326d428189a08b3b16a456c8a950b3a300a703c9771c0b3f4c4b34e0397fa17945164df9a3de14ac2ae8227171f032406e846c8b4f169c4c785a9166d169e2d985a7138915962528b8f00d615926fbc04f2186324441f859892ef2784373897680d715642d08dab00d614aa2b2c565094a16843e7c55923211596252855912c6242483987cf08fa192430385a10aea19fc34685648f9f) (ReplayFast.packedGroup 6 0x4bc48a815a825f2b7c9758206825b308c09740b782961c3a050d2f90ca601e4035834725d602bc56f8ba3040d01e673280550ca601e40e580a10bde192402e855d0259028603c85ef0c9214547f0805d0c6e152425b4079814201ac975807915be02dc255894a816f01e456f92eb00d63654528863f04b61e8c35f86170c9e2dc457288e480f302dc02a8653003e050c1728649037618dc6818185156618dc4b2831d07ae28941aa881d096e14c43f68079079d06ee28a85290d0a0c74512835706aa3fec298881e8287007c0a483491002074c25840a1816e015432486530142050c2f7811f80ba15746a2819f023e04b618e81ba823f01742ae86390c6e17bc24b8ab3025a051408f8302892f02a409888e8833f3f6c57a4143814201ac25740a180aa007c05b83a30a7601ac32486531b2a125c13185ef1662072c02e86370aba156c1eb831d12ca2bd40a58f311f423e4c003803300920d54054881d1d663e8c07380a0816f194c03580b70b4e067c0a184d2833f36540cf8adf25d6134c8f8851d12ba245c6fc86be8b4f02dc0358653068e12be56f92eb220e12ae6ca825a816f02dc2f78653240502de444806b0ca6125c05b84d2892f2f44975825b220d0ffe55c850115990f5e18e84ae86df18fc1b787e90caa184c58b436f8f0e2d0a1b4c66f0cd62b02181c3030625050e2f78963028506ee57a84af000e06ec181cb29100e0a1a152c33d15b1056e1528deb02b504d688386130269067e78884c71ddd056e5f086be826b19543f489dd16663a7c3c240b792c63f5a02ac0b704364be40e481d1094a067c02a813503a20da435c81c9069601ac0c94135833e01541a583fe80ab067c2f7815b0392129436b819f0bde01ac0e4805502b604d41b786b90327196c3f48787122a2b7c8838d7b12ee16cc1818d6719ea49ec16f8497146625320adc6490aee1a844ad4055833e1b5c2f781c900d6192433982e51632322c92282eb0956169c2bb80031a1e434c02e819300aa0c4c033813923b21474252865b0fe21bdc3f4919b14fe2d744ae8f11132a20341eb8933024a056a36bc19f0bde0a1c6be828d0152343c2d3805d0c7237c468445a784aa255c2ad805c833f07440578adf039201ac9758915033d142e0578e0687ff17bc1ff8286895f18dc3188cc08957313c64543ff80ba157459440b7a5f202da17dc5591de102de05b865303a225c205bc653068e0bec05b836d236e479c68e8519039a0d9c9388a1509550bee32982fb068f17bc90143039af63fd44bb42fba5d601ac0e880af122a381a103c915220d05fe18a86d6826b14a42bc8f69000d02de0bf855900ba05fc1ff85590c92194c05b92030cfe059423e8305060502de0bf83ff03a202bc56f865308d24bac2ac835b00d6192431f83150cb61fa439b850b240619fc05b81f5039a021c23e8eb7095e0b7417c82fb024204d42d3851d068e1a6417989ff14b6065c103450ba5d6142a1ffd2eb03a202bc1ff81cd0392021c0358fed0ddd0ffe0e880af15be11a4975806b062a073404380b507fd1bbe4c989868a17142c4478e0c83eb0b9c0fa45a7a19a0f8205bc25f016e1bba0bfc17f0b4e17bc1438097025d169e329817f03a202bc56f92eb00d618fc32d85c50fd21a6443a8fd70c6e169c257495b966201a20bfc65302fe171481b417f8ca605fc2e2806b1f5905fe0e880af00d6194c18a84690b8a05fc7e643ff933e441a0bfc5c51f0e3ce4901868d1b26382c12f8f6d04ca3f5c7e186370ab639240bf83011f963d741ff822912b540161a58b2892e3072448744b5896a0c324b6c971059a25b2801c5050f453f464da8505132d04be28c805d025e3f426b3cd7b21ee359a684c5ef0aba2acc0548d08a003178c6044b5d96f62eb448b8c0916ba2f527ffd34314e50f5e1eb8a81233a2a8a7facdcb22ae19527f8c61d220d3fbe07c828c9fdb3cc472882351eed261e3d191070cde261a7f5ca731aa22a02599c63f0d322ccc7efc66b16ed1286250840316662eb25a1cb430d3124fe261893e9fb7343c110816091e31a3c0e586a289a723c426984cb163d2ece6878bb29faf171429546a18d4236327e9c4c721ed3f1e50f85031415101620289cc833f067c8834fc588c610aa162cef71391067e162819e9a8b025c04980c3019e351232fcb8f0fe9092e32f912b049510162028b0c84db09b47ed8a589f7f0f6c8f648f989a223e27ddcfbb137923f626588fc923b2d945a684c512393ef62f38b4a9d430e3c7504fbb8bce265a7dcc9670bd6265a7cec8eb0bd6246a7c1c461085938f628d8e3c9eff035c80e4f79980e17845fb4f67a03e10a27b1c5a11c751dce32087728c1f0f6c3074add8cde19ac56e4f5f8bd62de27a2cbd90bce2d8a2c2c5851221252e16287a312953d0e55c850715853cf6568850315852d7e5af8bb709fe2e42794c5e70cf52a5e54b8a369e3748742144f19975613fc5e94f1783621de2789cf110a062652788cbad1e1b46cc5d24ef98ce2419a73acbf71ce7179c5bc4e5f9236179c4a14d8d8ce2363271dc64124452f863348be0973b130c5ce493f899624fa4aace7312a932f665e8950952f17a45fb46818d0219c433f8e5f00d1251e2048e5a87c346641f080328257041409590ec86070c0c25f4207928e2a5c1dd83b11efa3d9c1038f34952f)))) (q (q (ReplayFast.packedGroup 6 0x3c82330c24d1e420b7c126864702f62cbc52d8ae70d3e198458f81250a0627c48238b270bbe3be2330ca5b0cc22b9a52dca5b167d093659f8a57062e0c645738911049a2abc52dc33d25f20b7c58f8125183d093612685590632244452b8a5b14c22cba52dca5b0499264e0fe9250849b295c126831715ce263c4f681fd063224443b187550e6e0bdc0908125186e2c7a126c5ef166e295c3228b3f0c8e0934597869d0a2236345578b270ce6264c58a81bb167509362f78b3f166e194418b8ae70632244452b86450c8e093432e8b3b1dde155c2398aaf05ca3f8427d8a611c920bfc19882410b5e178c4518b1494c30b9459f8647257627f458f8b27024a131449f424d8bde0c646ea8b3f166e194418b8ae7131e21c43008eef08e62abc1728bb30aea09342ad860302960c4c19d835f20e2339a4d3c7370f0e269a52dc5b9224914467908511062e2b9a288ca5714b614442598b3f02422f9252dcb3f14ae1fec4888b1f024a2f9203fcb3f0c9a2cd452b874f00fd29462fb85e1060529060fb80a0934f0bcc312929686870b041a1494180d625024c3cc971fcd0d0e0fe8b97068627e24aac987160520a650b82c113591d8e4d3898e8c07082c1048032872b12bc4aa4293874a1b2c3b1911706f20ebc1ca857f105108660ed82290c060a4c10c41f18d0a07c2519c5a10a4d28162d0912493ff16e478a499d940a2674537496b8abe25aa4f5c06b0c9a1afa4eec5e10c82293c34881f70dda23ea0ddc5010375103632085eb0f6e1c9434c8da1081a09c24c9c6491325271e32290ce93870cb408d4419a1ba42e421e8dad21d5105e20b8418936f26dc4e188e28c13275430591870c11270e16088ea9373282c1608af0936f0b04485427f84fe0b52136c2c104d9269e3f589ec9347037491a499fa3721c4a1f9d01f07e5266e2fc8fef010d264e2f68fe4931b1a1c0ce81ad0ef1262e035874889b71a4c26d4987937a0b0451341f584aa07d24b8c60100410b9e224853884a30b9c5ff82090bde16e40cf931f061e0c2c12a8251029a0d620b8cabd05ca05246ba804b02e217bc6d549659a1e2a941984805954e20144adcbff0066082c8f740b7919202dc019443982961fb421c8226929717bc2ae82090a511d0628f90511aa11436338850d0e8124fe625904f1aa124e64e3863c9203295425b413982720c3247ecc0b14ee30142ab85ae87bb19441ee48f98b7e2ed2477c9eb16110f7e28d83de91d3190c3228a7291cb0b542d685c71e4d23863208d9891ab2fa4469c503175522ae4db850313450c2623a83088baf17a42eb45b7840616da2fdc5fb133613fc4d345fb89fa17ea447c201149d21d64558a86907f2bf42818af0906b0b044eb481d901a438c4b3480d83fe080c4b948019e3611a23edc5e912cd0c4632387db06210d4e1a9814d062116ee2dd88d3040223823f6c2e9198d1e1680f83f88e430a2414681e520091c3e5f68503175d1bbe337866b12011b5e32085071d411a86544850314e91956579850315fd185e28e906e8bfb024c04a851b0339175e33484aa8b77080c46a44ab8406190425545a796b226e22b0d1b11535150604b8093051114c659491630615142e5278a9a89a70d7c57844af927e4d32255c66725a238ea253d20b20d512868fd920e892f474446b9219001111ae47784cb09a229b2211d28114e50f5e2e38dda86df00c48c6436391f223f455f4349841e02821a3c4611d1a31cc6158835032e108a191c5e913ad0c1e1c68fd2860731ec66887b4853b0f6414e42fb871e129a15fc2e305390af62f382a1871e18fc1b186150c2635020fac56103e9081e334876683a713fc40641bb8cd637120d2c5bb152103060d280c081a7025c069410b81d2042a0cac3cf0b8d064e1238322826b45a44b3412da122175a050c06b026a04b4050815b120e273a0adc5e716f504d6096805517f104b605080550f2e1fa43db81d1025a448c0c9815b200604d20c9d12317b2400c5b5415b95a232bc4da412da5f2015489181d10f2e1fa43db80a1032607240ad87970fd21934334812f025a155415e419380aa2d1c5cc87970fe21c1c5ec8193098615020c9c51d14822f620adc997040242ec1508919024a2d22097c507025d04d64cb8caf040242ec55b412f8bce4aba050c0a1154504b65f18b730e422e92050c0550ca6320c02a81d121524be453087a280f3113c2fe4065953608044e1405580ca156402e806500aa11f417d405580ca086c02a865300ca01ac05084d30ab2192416a831d00f2096c48a89fd104e14b4183859f107e112c2358087127228244c585071319047e28384c707120dba050c06504360284975806b023e2b7c09684ab174504b631f87a30cce1afc81f8619175a131c15f898e823f072c0574079a5d604d403c40a180d60284255891481434bac28592eb1b2a2f4488340798cb61fa43c38ff10941019602a8079025e04b409785ef01420154324865300ca047a0a2c0a905150196032812f014201e40ad84a480cb019409785ef014201e402a806b0ca61a8c35c805d1a8a067c318877d032601742ae86390c6e17bc24b8ab3028a2eec189819516520a2a032c12f0ca6015403c86a30ce617bc32490f305160194146415b80ba18dc58c82e5092e2ef4559412fa5f204ba0a1c1fd1e3904be03c80af00d6) (ReplayFast.packedGroup 6 0x36d48b1859f22c23c4c39c417582ea0ae400443959f8e2454069850d16bd034e0698914859f067412089ae81a7034c1ca88d3059d0e5616783951f8d105633c8422872b125c281867914e6241c70442cf81a63f1c24b83950caa105456982cf0d411056387865509f60c94350439581a63f1c20a8395107d126e4988dd109362c1220ac497082a2c6433f81f71d5a2d7c85f90071081108e21189070bf519fe33c855f12d62a2c536871b15350e567e384970cf20e5451f890712fd0e560698fc7082a37241ca863115150e5643c83950c671214086463185be196c85287630fe5125e02e8186882b01ac46a42cf96de004461f90bf02420cec1af87550e6e0bdc10088aa81a73f1c5af86710c8e13ec48a805d04920b3c0c48c3f05ca389c19b836f22620ecc06989ba859f0b3c48a43ed8ad207dc713436b83661c4a167c4fb107e3cf4167850317d60c9454342cf94e60c945d641879732140c5ec417d82d60aac24b416b9d5a20546da40ab815610a205dc20f05aa3c9a02ecccf02fa2e6c089805d1c4e02b428d8603179638f202ec17d0396044c056851b0c9200bc553855b07da274402e844309be02ec1ef81870d4502ee3398cab02d602ea0bec0ad0a3617bc324817d06d600bc00e83ed199e27442a5837f0ce60b3a1b5c17d015a17bc3248ccf08ba152c8c78afa82fb044c4ea89d106d649bc66781130a362e543f2896f02f90dae08989d10bde00bc00e837f2672075c06c87010f510b3e3808caa830f16fc8e68cce82fb180c7134113815a146c167836b041608244e88ccf088607240e681c305a2037c6da8253030e0674089802f06fe1c02089c51b015a0b3c1b5820b041205f44e88ccf0886070c1688db5039a037c1298187033a15c4324803324e6044a0c3c4a707da061a1f2c67323ba41b21b5c51b1d5a17bc32487fd0c6618c431a867e82fb0b3c2f7817d0af10b3e04c89d082fb072428d86490bde334c0be8db5059e1ff41b9836d092e18c41f280212022165c20a417d815a2a9c4ad820b17fe146c32485ef04e605f406e82af055a2bec1ef83710fd905f6324817d17e60dac4ab478f84aa029a3b1c1f70e2231f21aec7630242462c39a873722861d541ae87ae8ec7146c0568d2b03390c9619e80ad153e1d5439b871f23164794192475d8c862c823a9c463199d1d46231800885eb0bd491d873d0ada1d3e37e8ebc8e7325d47d846e78e6e466c8aa46d98c8a34c233fc6490a5219fc31e46d1824a35543c7460b8c16021a353c0f70ea119862c982b519ed0fde1bd840907ee2d4404f45dd8c9e21ac918441580d61d7a126cab316fd05ee4b4817b23be4b2c4ec417b937e477c51440cd837e215a02bc0cd167a01ac02b8b3e80ff19243734057819a2cf403f817b15ce295c0668b3d0f2e1fa439b91950c7e192402b81f70ba62abc339824d162a10542bb85df1c2a0bac5934415965e093458a817b15ce295c0668b3d0f2e1fa439b805703ee174c5578b3b082a177459344158bc61e5c3f490912336147c1ed872f1b6e304419d862102e6105419a45dd94ae07dc2e982eb155d09360bd8ae714ae033459e87970fd21cdc02b81f70ba62abc324851b0bda116459780af11fe02b43ae8b1e80af05ec5738a57019a2cf43268055049a2abc82d8121126e2c7c02b81c9122109360668b3d00aa17b428d83fd0c9205ec57387970fce3f643f786eb0fd242443268459165e09342a88559166e3bbc59d80af0b1a42ac2718e5b05a709042ee424d819a2cf4103cfb700a905ee0668b3d0f2e1fcc388887102f6081c19d833d155e0b9485f8333030a093402a935305a5144627f87a285a717b45598528849b0cf4557833b05ca0ccc0c283310ce6192443881e50ec6082c3734207819a206c59e417b819a01fc59e41718cf64a0c35f40cda5f22c7c1038b2f049a2b9c28180cd02e22cd4320817b0e9e1d9a126c207165e140c169824d122205c459a864702f61a7c52b87a10e9e04946968aae85a7416458a8207165e2b9c2828171166a179c066864102f61d9a126ca5702e22cd44c78319040e2cbc0bd84ad0a4e2c7c2d085030e9e1ac2103c6470d3a081c0b88b350f420932128c5150ce2209c29684170a9d081e103824d8a222aba103d05915ce05c459a8b150bce14540668b3f083e222412d8641040d033619d8171166a093455782e504a2244452b898f0402198458f812505ee1cec37680cd06622cec120892f12be2c541ec89d0819b41640b88b3514ae263c10082511222198458f812505ee1cec1698ae7204627b44438241217e06040c280cc8cc305c459a8a57131e080495d855102e22cd40bd874f083e1a1c27d8f630af509461728319184d093659f833d20b22b9a0b8c17106761984488824d167e309c18d82e515ce0cf45574171967e1984488824d0d4e371c18d930115ce263c59b89f10ca21ce440588130e6e1c4452c89ed04a2295c5528171178604848c58aae8d4f1984488824d0d4e2b9c36c86d1155d1b6659f86d90ea62a7a36cc6611222093459f86d91436149c98082150b422cdc3a68b3a93e3147459f869d165e147c9298b268d4f1a9c330ca57167e198455789f1165e41645738a5b06760d7c3a98fd914c2156459b8eef19cd296e4f88b2f0cc22abc1728b3f25f22c7c09284c5127e406459349f1849a)) (q (ReplayFast.packedGroup 6 0x4c7518f53001a344c68b878d0dbe062c0cd8da5070213640bc81a103463bb41828f488057004c0c78ea28027004c714800d1ea63d341da8c650d821aac35e86a90d7642e40218ec91e9612741bc8cb7225a135c023843f0b461772009cf4b1e9a3d4c00980b91dda010c764802b001e15f47aa40b99ea6010c764800d02c63d2c61b890c80273d347a980431d9200341d1800f089e0f2c7a58f57093a004c77680b91eaa43643b686ab00d6135a05cc1630fca162c61b80b380d624aa009cf4d06f2010c764849d00be00fc045800d0186344468a810500563d540d980b3196e44b405e858121da04ac00980150dd21bc41708f3f0d521b540ee80470a42135a059c49d007e1da43b686a90d560e4c26a8505081e4132015c02b205a4362007cf511e96003c1dc8f52801f3d447a5800d00863b247a987a50d961b8c073849d0f1a003c1244059a1b210443c640438086065c751404d876a3d4a021cf4b1ea6030c02c8eed0166010c026800d077e06643f0849307fa3d447a784430a8e38cc25b40b3817238a202cc04d01661db402c8f4c816700340604059a17a43647a885471ea9013600680c3009a0e8c0708f4b02a601641fe841b1d46010c0cc8e2901723d3477680b3013e1b2c36390d7083218a47aa8cd91dfd02ce02680e1001a0e8c02c83fd02a6106c7518f4b008606647148f4d1ea6030c05c8eed016605ac65b419998ca038c3ee405981c201640a9c0c3033202e47148f4f009a0e8c0068f4d032e054a0ccceed1e9e01341d1800d1e9a424c0b5c76d018340ac060415380823a8a070c0e11e95045e85c90dd0732003c8a540e182d2030c02680e11dda3d440068e29241a1aec86e80c081c302e41e7404d809a3d2c7a98e29018f0efc02b404d81860132060c629031a3bfa02cc0c3088611b2020c37d086e420c632400d8186053c0708f51022e38a47a98583035e003402081d720b2243c23e87df2399010668b80e11ea2045c7148f5302ae3b240a78d131cca06345c485471eaa153477f816b1d4600dc07191fb1e960fdc7a784170859003608b8e291ea6055c764818d00823d0408b8e290b0606bc0708f51001a117c06180c710ae3cfc14885471eaa14ec7a981571d9205ac75180e300b2053c77f8b8901823d3c28b8f82818f03847a88153001b030c0a780e11ea205ac75181171c52160c0d78f5302ae3b240208f41021e075c0c6835b1dfe06647a48a15001a1f7c79f8eeb14c61eec7ac8cbb1e1e28240634199822e38a47a981571d92030c0a78583035e063477f819903ae05ac751803701c603847a883511792348c7a78ff91eaa0fdc7a5404180821f2c0708f5102a7151c50c4041822e38a42c18f5302ae3b2408781af02d63a8c07180e11ea2053c0618819031a3d2450a8eff0fbe21bc7758f3f0f76010465d8f0e822f03847a881170a8e3d547a9814f1e9607b41e58f571e9a43643b486a902d2334c7648f8d1e1d045e08b81691d91045e7a980e11ea23d2c061812102a63bb40d78c37022e1a1c28d824f1e9e2e3c5e4424f9ea605ac751814f08122d14807891c822f053c0908f5302a63bb461b8c5b1e9605ac751819d022e2c8c82c8cab121e136424283a3096e3d3466c89471e9d05ae127816a81c303840a785f901c205ae0b581971d9105ae0b58e2881c303847a5436d80da015a1a1c4a519790c5e0738def013d03860708ea283db053c0f640e181c23d4a136c6f302b9092620586ae83db030c043416b82ae3d4a061c0c301e23a8a061cf5301fe3d447a580c301c344047a640c38492030c06580e10192219c7a080f71c5207b4690826304d6099c78789ab1e7d038607f8f511eaa038429e8f5281c33d540788ea301ee38a401b80fd1e8209b407f8f51086607b4070824908a61b343bf8a0922661cb4131826702d5092607f82491ea109b67ac826d01fa3d02136c0ff1ea207b407084570efe44cc07b8e29006e027c124c40b1e9507b607f81879ea23d4c1d68f4c82d7248479f40d3994e32943474077a52244d2008c8750022098c0578077002220fc79e80d306863822096d2570fe5044e1728189217e0cdc19d824104d901de48a812d00ee01ac0088263015e19dc33c816b0226169c326896d22d226cc4d8899c82d705ac096c12d25ea156427d8b5f0c9209240088263030e41cc0f683eb11b20b468e6935883db004413190730ab217b432484fb049202ac46c41878fb204b20bec64907bd04b60968e0882d701dc0c3892310e904b60088263015e3cf465f8077002204b45ee85a90f2e1fa439b89f910e904b665f8f13002201dc33c850314922e843cb80d30fd2091c2ab812c80ef21d403b88d516be19c4324869f07be245203bc18716be13ec338807718ea235203bc8d50022080c13180af1e7a0b7c069824700ee0cec3d3407780ee0aec18b8164822725fc281897a80ef0b7c008820300ee2e5a069cba50a062f8a008c39502d6004406989151f8e044c20a866482d7034c17589151f8e044c1ca84fb049205f4341862b03da0db46da816b22c60b448b08f1312ea3792168c62b0b3d07b605685f1038607b480382d083db1c841ba417d81a60bac33889151f8e17c477c837102fa18dc31c81ed03d214c41b98db482fb245480384fb01a63f1c48a85f11df20dc412482eb02fa044c1ca842505a2) (q (ReplayFast.packedGroup 6 0x39944d081df139a01ac020805d132e273c283910d0f4501060ef89cd00d639944d089bd03da265c7dd804083db077c4e6806b1cca25cc4de81d1139a26844e4866b1dee15544ee83ed0936126458241df9cca268428a81d11312191c34e831911be25cc4e4812503be26f416281ed132e228c4c28325139d07b60928507071e1d720efc66b0a2a01742f786b9220a3f8412d8d2d130907763d189ce83370e2402b41998c8a1a643f4816b20b227320c5cf211399061e24286470d3a142412884f282e318fc0b841798bc22ec20b5c06b0f2d059e3c3919b016105962f18d6082bf057c4e74153936e237a0a3c4b11bed050e4d187cc827f080416086ad0e2904d6606833d161904ae18e8ee6824f290485d40138b7e004a08bc65120f5044e2f58666820f095c5ef4105a516203c3a640f5867e270451581fd152503960bd8cf2807f16ec01f40c384a61d4a05cc06b0cad008e54d8023017233fa011c0c315024be453984ff154601ac32680228187030c4bb806b25f229cc53285070f462a8a061d2f914e6030c3c984cb198623da061c0c301ce0392075c253069a0cd2073c05d069d0396035865b0fd2424438f8a43153619ac06192f914e6017405c89d7048e03941ec85db0c2a188c16683290ef62a1a072ca9b0cd64be44138aa3002227aa061cc8101862a1c54792f914e6194c0e8803901ca23dc26582d90cb629943f48787233636547ff8feb1502127c05840e581862a1c0728d95150103960618a871902074452592f914e647c4086851d0c762a8c3cb872f03a6038619e8a4281874be45398503098601ac54d90a91b3502f654d806b199502e654d90a900ba3a12059c83512e502c623a84e68147146c05682cf09c5027e28991f48127394c1178f7a80fb3fa47294059810a266a026c1f722fd011e105807e808b0cf44c5404398f61efc38582f10c3e17fa020c507054100fe47388f303fa237201cc0410072083c16a804312aa289c4de8a8f03fa00fc18e8f251fba12b45cc84c302922f6466a8bc10a222fe2021c0410072207402189d71fba157a021c0390082010c40e821d041e0b540228a4b106a3c74472831d0746053c02387971545011e2f487e90fde1edc392840d0e2e3684138823f007a0662022c039008245a2021c13512e501060358038807f0b544aa8143137900e651b82d5080a083c0bd8f1d063a00e46418cef152e3eac16189cd007e303423c8ae1095a044c78c403f939a3f9c95a8d7304820cec6438ae080732fdc51b8aa1161a273435687550fd500a62ff850a800f4bec5f1400587a6004c01491ef00aa001c04b8093000a17bc14540058c0e024c04b8d1d000a2112003c007002600fc01c831c807f00a42bc868d083e47bc81b801300aa086c600852b0aba18e40038d6b158e0d9401f833115ba0744008875f0ff223f47ec86510d2a14748ec403f9122097a01cc07b00520b240a39140800f00a48f780550026001c2958579043640dc2ae8a4d22062a940b28038800f00a48f78055002614ac81b80071e662732003c2d506ce001a014ccd3192230ec0148601007d00a60278c910052025c6a485ef1a7a468418a8e1a807f334c0208c911876013c0098ab3049a46442ba868d083e0f34346807d192207dc8399233008a11b42228859097a2f440b3803f008501168399233104e3fe48f8404380222b1c9758c0100d61a643f4879700222a6459589e08083013c3248027005a10ba01fc00d1f363ba201cc75f080a3dea009c57b0d0a004c7248574802744942bd83d30d3e316a007cbcd17c6147c604400d80863b240068f4d007e003c00981631e963d4c05c8c37093a0f2c7ab85270165004e7a68e29009a010c7648039001e004c7a78f4d06fa017c048800d1a26345c020909308aa3a8c8d6909f031e1b1477f8075150a041c0748663024e3d040fc80f51e1e0144140400f830e003c7518f51007e011c0758044808f004c7a78f4d212646b4362800f1d4600fc0218ec9001a2a14022c3771c5100fe02380431d923bb408280131e9e3d341be843700be024405e86e923ae44cc65483e3008a3d5426e8eff031e3a8c01f809f01ca028c3318f4104c6076412293171e7d01167a680131e9e3bb402380bd0dd2475c65484d92266430402281b30186005479f80431d9204140588eff0f8a01647a481d1224d02c60218ec9012a063c4f78ea31e8200fc072809e80b306cc06180151e7e010c7648105001a1dac3e2831f1e920adc1ac40459e9a004c7a7837d086e3bb402380b1074202f437491d707c6155c6549093074601640218ec9020a017c04880c31a2234547ac85870b92020478780450cc6077c07082431dfd038602f80131e9e02440218ec9020a0df4022866300863b24022909f226600340c781271d4607ec05140c1865e2ca205eceed00863b24006813e8163010c764800d0eda40ac09f40599dda3d340098f4f00863b240068e29007236cc02c9092808f3bb40098f4f1e9a3d2c20480471d4501663b691ad20561b1405890ec808f010c764810500263d3c21b800d031e3bfc7a981a1074e1e3408b86de80571364937401380263d547a98f4d00863b240158eff020e003402c8f4a8027010c0098f4b1d9200ac77f810707fa00347a9878d0dca1b248258f4c80273d2c275844900863b240158eff020e) (ReplayFast.packedGroup 6 0x10602081870d3a4be41bb41b9a3ba47fc83541878122022c04786730ce226a40c38c69043a31da0c3c9a9161619c433980ad030e0304130806901ba36920c3c9a9211202440478cb31a863dac0dc8d4a8083022c0478041135245ec44c404186ca145434e81870ee220b402081cb0a9e09640c6819713e613ac49a8c7323f5096628a869d0a9e30dc43d85070a0214b443f4041830e0104232845f0a8e09646158771105a061c426887b0a0e151c046838110ca223445a885484b306340cb89f304b21acc6d2425991760234045808f1d2627cc12c90871d3a3a442c48e96830f213402081cb07fa1a7432387710bda0d1c0c383710f4222ba1b8c3711041061e1ba883a8083213434e8771105a01040be818725f221ec283850110fd010689285a10ee220b4045808f0082141c97c8881107621b41c58b00808321ec34e8647115e1e84421804110c10e5689c895480830234047904903fa01021b8c12506e220dc429817d0116023c092872706e2216a1c0c771109a20b434e883b06ea21cc280887f0312336c8a385f318ae107470c421da3fe08721bbc6470ee23404416888b0a0e21ea1bac17d11062204045808f18921c8c56243718e8a44fa1b2d05911950d46329806b22d206da1a7cef51c9e05547d1434da35e0a3219fc033118247e2194c81d144d04ae0a582e9005a04ac6f4431b9d0a2a6a127c24f150d0c1658d89270a650bee02783ce85eb3de46b5805d26090bbe6498c950d1d0b860f18e7c85b325242d28942859f32ec484805d22610b3610081fd13ed0b261e28056858b0ed402b42c38a0e08042f3838f05e90ade2fc877705190a863c5847a853744c465d428b8402498a140c38d0da1097e33d877304af1c2c17742518c3e1b5a127c5d315a109362f1866b0a020f6c2ec8dcf13cd092602e805480ef01dc52c424784020bdc0f5874f0e7909160cc88f68487191414d8d730cf60aec0fb870d17060a1a0eac5b90f9d0666100804c827317844f54133899e13245c840b19412013203cc5150ef9013603c89cf009a3eec4de8669008203c44c28fd1132e02c409089730c8a20bc17290470d221fe435286250dda3f6437e821b1342272498483bd1389013602080f1130a02bc03c80f1130a272488285ef139e19a40208fd1016204844b98645208e27ac34887f90cce0b744e686ed1fb240fc98482f7009a2712078c04100f23f44058812112e619bc16f910d208d01e64b98079130a02c4090918b0e6e1d5407889cd02661a7c4c48a9f139d04ce03c80f1139a371c03c80f1139a191c4b980b10242261416f866f0082237c09987bb1342004466b89ad0ce234047029046826701044da84c50f762682078c985016204844b98041136a409403589a11b2204cc26888de80f3010403c80f1139a273c4b9805b016204844da82e50f76268400881991b9624fc09c89ad0676121434d8c16833302c40908973008226d426284c111be015c0a4831911f2149c3ba8cf120c626f42d08cf70bae067c4b3413985ca02c40908973008226d485f8333135a05cc27e851f18961b9c3d540f192e626240588121008226d43299025134204cc46f831d09a22ab419d82e500d604e40ea40798082016c339851b18ea27344e78079134200444c08bc50fd21e1c8cd819880f3010402d86730a3631d44e680b1136a04cc46f84d105d602bc4d68079199d02c60588519096602c6020801112e603c44e689a1048626244c0864500d6196c3f487f3232a1e1c8cd8711048a36ec4d6866d0cce443405880ae848b2734035865b0fd21cdc4b989850db2174c0fb824500aa3eea122c973139a01ac4c289890c623812121c97301e2273402089a10022249c0e488de833301041759245015e26b40b989c90162280c4cb40f183320c6c07881990d3e273c3238041002226844b989b511be049426280130af61adc4de8ca10b4227142a98e570bae265c6808966833325cc4c489cf134201044da819911be0494262893f17ca26b44018984833303c40cc89c50b7a2ed20ccc0f10332004c4de419992e6273c334804101e200444d089b5048a06644b387db103a16dc12185fe848b158c4b98041136a265c7dd86d70b22090e2d08bb511bd06664b98989105e146c0568325033a26140c080c31b6a2f7c84b40f1939e03c402089b51342015c2608633135a0c2428f817314f6265c6ba851b00960672078c041136a268402b84c112e6237c09289cf127e26b400886690c8e25cc21280f10d3e3be42ef819881e325cc020898903ae2f940788af7130902ae28d80aa843b19c41f2421b8a0e0bea0fdc4ff0fed07e62ac89fe83db13fc58941dd8342471a0dbc023154106b60db89c2834b063c8c786730ce22f3c00c863521120c3480b83e7005e2bec06e80cb035a01a446d80210372136a0c9ccc91f89062e0d2821a808301040c58e651342072c46f81d11312273c0c9806b18e226b44448dc91309064e0928972808307444c48e65134201044b381dd12e607b44e6869d0632237c09289cf139207e44c282df23160cf40c9873483f3029c95f89bc83db07440208e650ca60c744e7806b134238143d184ff198626b20eec9731cca26844cb80411f7207744e6831911be28144cb8fb912ce273c09285070cd212ac3ae89bd0712077e009805683bb141c03581dc8083))))) (q (q (q (ReplayFast.packedGroup 6 0xd1e31f91a501710cfe008846b1ae60d8a193c4470425093600889c682e301ac0b841f58cda1f4a0a2c111028a19cc17287990fd202e42f78c2f0b722eaa0a2c2e5066e0904811833b02221fa405c880b0ce605140088d7b1e222eb434b8ce70c1a18542d78b9e828b3aac7888c0119ce2eba088c2e50c92044474389fc822317bc088820b028a0904088820b00aa00741fc81f50ce6180478883271d562d345d3824d170d0c9e6bd935d068d04460888b19067e2acc2a882e526ba42443398185066e09041938eab00220d943228b8a86cb297454d816514d50d1e00888e90d31044658c833f1566156c2ae81f50ca60444095433f85ca2c643398649129616520fac1f5041635620fac67305ca07d42ac8b190c920f82193cb4d174e05945c3426f83ea15641728b190ce61924137859485cf411c31286e08587148c2bc41f5841207d2157c51508b109de2f28ada84cf02e43f4806b0c7e1a643d1866d17a902e697c80b90c9e01ac3cb8c0300d6196c3cb8267175a131c02b426f84163f0402a4267804609bc133806b0f2e013465c890684df099c035879717f1099e133826b8bde369a133c06b0cb602e432787970ca6099c035879704d636545ea84ff175909ae0358797261a008c05c86130c7e199c81f806b017218643cb8a3925fa0132133ca0f165628ec0c58351173a099a134c4870219099e5ed83511441098653c868084b300442e982f7024a072c481417182e2184c30f913c849313345c8404180820e5a111c04121dd0876020866284373a2456841f99e063d841908f6e8383326411341b9871e08042f382c30c4618942b6914f043506b64148af8830f0bdc33c873b0dba022a0c1c05526a621dc103416b824a269a0b3c16704d209ac699416799d2099c6764133835e298a08dc3ad00ad028e1d3805681230e9402b408f869a39fa046c4c900ad022e2d2923681130484051405b82ce333c3d58aaa8083230c02d804125f20222020c04100b631243e8919502d61f54382808d012239946ca808a81130244047801122c9016e461804100b61f448ca811a80b70104044835b026622ec0468091115e23440b587e90e3e466c02d867305ca1e64242889712b238ac44541338122023c8c288d081130224020811b82d62342045c8a112b22232044c8690fd242446f9811b0fd21c94339864901120b94645834b109a230c045884304aa04cc1058bbf12ad04ce12480408117022c04785e501e209ba08dc8610fd21c7c89f8023008103c60fe804c81b70b0402640c58c823ca2052c50923e9016e046808f10c23104434404191960d94020805b015e0292060c13300ad02a60928b90814b029402d808d018202a441b88b51065030602d883910a2023404780c08153029405488608183212482481fd104902a619e808d011e0c9c38f875516ea03c2052c05b108e218c046808f109e2a0c418405b8306016c05280a913e62ee406084bc8153016c0c1811b01ba036c22583590152031208dc0c100b6060c052811b181e061c0d690971b6906b6047808b181e31a4130418781b2129a062c0a5181e022c0478c6900b6060c32380c5107a06b46da8784818b022c052808f00b60314753411b80b6060c308811b159e02a60dc80c100b6060c052808d0122022c74d8e9d1d2a1a4c97c80a88237016c0c191dc818306cc0c1805b014a030452a86470122022c63b89f320d6046c08e802d0c7a14e40458091011e3aa406e844d0e62087445d40c18be214e42248445084d016e0c180a5030e030402d82e703f1016e060851b00b6036c0c0819d038249bc24091fa83f302940c1818701824a8471e40c180b60224048808b011e109c75489f304aa094c0c080c122ba1d4475a8ebb1ffa088a0c3c0a50122022c0c381f906323aba0c3c183030e2754052808b012227cc0478ea9065e3ad40c08183011602440478ea9242214e475d82239cf63ae210ec89d044e3a920fcc183030f3694224825883070294044808d0116023c0c1818915ee27cc749825504a607e44e5821d13aa4be4044818913e60234047808b1d26094c0fc801101122bdc0c489f3011a023c0458e9304aa094c4e5821d105a47ec49a8186843b071c09883ef205107e6287805b07d6071c97c818703660ae48308b40821f043c25d41878a1e062457b896f09ea32ec31d828d10820cca062c0c510d1060e052808d0116023c43481831d2631e40628e94830721a405280910116023c0c183471d522b3c75a80c591a20cf443040a990c6228444689590f3e1c3489f884e814b063c052808d0122229c468889706e230443cd87050dda20441729023066e0cec13b8df31c6a07e445d40a5831e02b4453886910f62344052805708a2087419d833d20462182052c18f114e143c4688869014a0224046808f0152218462087470e0e4be45098535084a222c28e80df0446208418c814919e102a60c780ad0a1e234443d80a90112024406289cb1186147419f85e3254e122c45d84f90b7a061a10ec50f06ea0294054808d0122023c7848f011e0e0abc10e80c5089206fc5a0437598b2348a1b8c08d0122023c43488d110c2225c7128c40868f336427884b684c32ee432390cd097e0fcc06d910884b34a841fc421d8a0a0234048808b011e21a446888c310c2178c62084130df61d1a0c3cc590799) (ReplayFast.packedGroup 6 0x34346ad8379045602fa04bc235242a03cc8968d1a802f00f40d5803b021604f4024801700e703fc45c401785660e8c0018689050e01cc35d80970d1619243238689036220ac0bd8017007103a611a903c80e7000c3448287074642e407480731a7644b469f40e9874633ec8968cf880e742e41d1800300e6357c8968d5a80e70e8c3248647046a03a4148826500e61b0c39982c706b600e209ec1ab07a615fc165410b807618b425d82ff186103ce0018d5f242a347a01dc0f30afe00f40d583a30076308467d8d05009233e411e8097800633b407485b500e233940aa8cf3060232b201dc1ab074603cc2bf80030c5a00ec6168c4d186a30f402f8c3906f2042c11480971849042e01d81ab189a30e40798c3d000630b41d1857f021630943ce9214821730f461c837900be30d41d1857f0c5a025e2c98c51087e0e6c88b84b7000630b4222809709da30540d982251055025e222868b0d12068c60e80ff1ff2151c277846d1832065c214403b83560e8c079857f000600ec09e8d5f1b82363c11a80e9052a01cc35d90c5242a347c2c98dc30216092c69f8dbd012e0ab415c413d807603cc0d581db074615fc00183d3027a356c11a80e900e61aec85c90c5242a346c2c98c551b6104f61d1857f00060de41118d57027a08ac6a98d0d0b2635c413a82a3000601040d38301196904f601d83a30afe000c03a86bb217243141cd80bf087e34342c98d7080eb0e8c001807300ea04f40ab8197191d088e1bc803b074615fc11a80e900e61aec85c839c83b70e8c2bf80031bb6311c6b48db9007608d40748da900e60de435d90b9218a0e6c21f8ddd0b2634a405fc1db017d06ae324864707ae015c8658057077e0ed46d140d38246034a079c0f3007a0b2c6f08d9d03563134683803b000635bc11a829501d2376c6e083b5087a088a13ac13d032e048c647424b83561104111413d800603a40718c6a81e7111401e800300920b2c6d78c4d1ade341c074823501fe15f42a3846d07460ff403986bd22661aa47d98c7f18b237341bd83930d161a0c3448ddb093a065c069404981e630e40248c208267000c1198231185903e62d083d2807b03e401e83d2820324f4107403d8c8e192401e85c1041e000c345862b0d1218b40de83010b3e04cc14484b70a8e3fe462c818f1a4503e6147805701a2313408080f881a3192432385ac807b35dc00186490c8e354c618803d027a361c2e385c1074615fc6bc8d8301a200342da823d8d7642e489640d18006354c074868b0d061a2433080d11b120bbc21f8157113d04f60018d53027708ec026410187920efc6d740f99b520f046ed40f3807a00ec67c40d180a604ea01fcd9705fa360a01bc64716f1005e0c980a0800700fc001862b0b3618bc01f80d1061603cc0a680030c9218ac323862d0b3e12dc15591450b8e00dc07c87c9002e48f201bc03f000603cc0a681490d16192c6c98037079d03461b380d081e700fc068862f19d60c3a01fc62d097600fc0a7864b0602052c0798cf31976383a079c0f30c92191c0fb85c7060203f40a6803f029e0a9c323864b0d120b5c69c8b8d0686360a01fc0f30b420a9c10a80d10576192432381bd029205344a888f7009a040410081f7007e205c05087530b8d04064a8804d047a02e2079c0f3060206f2079c00301a21a2c324862b0d06191c32586890c5a361c303806b190616b45d58597021a254409282ef0386235c0b483d081cb1924323820f01c90346317864701a20aa41538b5281a3192432380390fea04f413186470c5a043418e8c6f1afe35e45c98d76806f18ac46b859e8007192432385c10c8e19244ba80030c8e18043af8de48007192c324806b0c0237947888037129e341c001806501721fa43db90910e06034454d820118c103462a982410d161a242fb85e10bb62a8c5bd83d9040610a413a8a3880cb2fc42fb8bf8800719245f7806b129e341c120864b0c023794788868b0d1202e43f487b7212201943e3895f16da0f640018428806f192c03586011bca3c440688d4d006e2ff43248bef0c963c4403580b90fd21edc3e38b6d0b9601ac2e780b90fd21edc2b481f7212223ec0538ef2806f01ac6a68649006e17dc2e58bf9154602e43f487b70116013201bc64f00d6304c3248a9b17e202e43f48787025e0404079803716e6401c5e68371060e322c02b9111128903ce0358a9b22d235345ef82a71a5e092c14f8ada806f037c01b80f318fd04063179229084a0dc201bc0df247a04046268dd7006e0f1c21a831686e319245f88bcd09fe2a6c324826719722b6c657804c81a31a2c324862f0c8e192c04b8099019e03443038d2716fa304c6a68dcd0c0a23146f285d1116e231c4428a9b10ba224c454864f05be0dc21f7c17b19090fb6262805a87cf0cf43b343df8a2a0f7a02dc51f00b50f962f485b687c70b946c243c59b160f1401043e18ce61dc405743df8ce647d21e6c6790116080483f43c586321e2a1dec961150d0eb623a851f09c10dc623a8370874f0b5478e41718d3219d43358171153509262638248874b02e43f48011266d0e864fc804c84ef09dc4f2430581721fa43c3806b060a441c30e8369252e1bba1cbc653036e1d844938dbe870314540e58d9286ef244c9b0437592ee174c67a437189fe367a1b2c66d08fd0d8e00384c31635)) (q (ReplayFast.packedGroup 6 0xa320dece87232106b600b8671027102262e9918b03ee02220d5d0bf002d000e0018f66834f000c15741a3800624e205bc003016d065e00184b4832b000c47841838006407a0bdc0030aed059e00187a082c7000c2ca41558006233a09ec00308b104ee00181ee8273000c68041338006294a091c00313f9042e00188d88203000c68140f980064a52079c0031fc103be001828281db000c3fe40e9800607a2072c0030a9501be001868e80db2c6c34c4017802e4164037401795f22a0400b806f0ff601b45da85a1009a12b4008888f1799005e036893301ca005c5ea86690c8a0f942f480e901da146410187eb0e121d5a076c01704c6039429d8bd504061ad4057897c81d314ec334801114be2662072c06d176e01bc00b826306b644942d081ad0d5a4bc2069c48f024a093200bc01700da2edc49992f917aa19a45c285910bc22f3201fc4cf00ad005e50b8bd50cd224cc03680170006015c037869d0a2a449497c85a1170a1324150868f1a0200fc2ef80d31a31005e036806f17aa119407291250b424be400b40e5815a17c4622846107d1034e4c8899881a32a7402640c5867a090a036c06d142e03145e0806f1d5622b434e91390c022b5c1e240c5978201bc0ef806d142e01745ab8ce100da01bc50b805d074611a45db8b5708a22f543348645114a24cc18c92f9170a13047d1406d80da2f54131835b035a01340fe8479015e2b32036cbd504c601bc1ad87fb178224cc45681ad05aa013402b81fd00da11e456683df0f16384c2b9912480e707f41608645130e3f52037cbcd00de2f4c039805d01721fa431f866b16ae178c34c92f904b501be0db807304c62f4c03780b90fd2424439b87b70fce01ac31f8bd517a2193457c8895179a2f042f0855f0aaa3744102813902f213ec5ab825b238637241c28407057e189a039cbd300de02e457c87f30e2206b41b0406f97a601bc05c87e90f6e01ac03980a103ee42ec5e6407380e62f4c03780b90fd242443db806b02f22f32039cbd300de158c5ea8073150101be5e080c517a62f5431f806b0f2e1fa439b80d1063e2a044d981f70142060c037801106ed03465e080c511222b32062c00317a62f54026806b179a01745ab85e300aa07dc54089b3159a1e5c3f490910fce3f642b28bc70bde19cc2bb8bb708e209ac02b40bf8bce19a43b982570189025e1c6805680eb1d9437f4073942e25045e0406f8006144c2f68a17009a11644fc8acc808305ac3d5403f84020a0200bc66916ae2f1c36b8b84802b17842b24003837a005c0b180170c560054037803f0c8e19240018689079617042cf8c910d1617e4215828d00720d2418080e4807f00fc00a80170d16192434186470d1205a4936897501a500fe039803f002a192431586470b82167c1808d82807f1924323803f18520a3c01fc3a3002a37740018d69052e331400b86490c56191c03983cb1b7236a46e980ed0b8215fc2cf8041034e00fa039c6471bb619244ba8015000635a46ed80170c5616646488d05046e013200ac0170d1201cc00a8649041e013c45f862d00060d3412e84b9002e01cc34480150c92083c02788bf00060d3412e80ef1a6e324431787b10625005603a8123002a01cc00b80030c92191c3448d0502f614941464075802e05a4344800300ea0a3400a86490c8e0fba03ac8b30bf2005a037c0730d4e005a00ad21b0bea147400a803b80d6257200ac0030d1201cc00b834501ee06cc00a828702de192c03780750a4a00ea03ac8ed09962832037c06f002e05a464f406f80e6005c1a280f70366005428e816f00ea17d4091806e80eb000c34482870c96048c6b48d051a8e09944768a0d024a276a039c01701ee18b470884ba80930ee402b403792a600960928bac802f01340248037002e1924323802500e601d46128133032a313203ac6490c9608bc6928075029e0a6c64481571a5101d62bf8d1b241a1aec85c83af1a3d01ce0398003006e012400b8d651a6634346ad857f0006357c1d783390edd01ce00b80030c9201cc10781e5229a098c45f805300ea35946168c6b1ab6323c20583bb1a42055c6b44075809a01cc0f288bf006a19241078263229a00dc00b864700ea08ec1178d2518c6346c697882308160a4c68f4075802e01cc8a6804d03ca22fc01a8649041e098c01b86471886309460a8c390266208c2058c4d052630f2039c037009a00960398025184208bc6724025846a0092039c003185a33b41158d0c809300dc00186490c8e17044ba8c4d1ade34bc01ec22f009900de00186490c8e1a2401b85c112ea343c6268d6f007a01246838287046a259a024c0030c921a240f18100807b1924131820f000635bc68382651a9900de01b8017007a164c3c883d100ad00f600b86490c56191c0ca8596806f005c001868b0c921a2401e8d6500920b846ad842b006e31aa024c003007a30b46768239009900f609d801718861a2c3248689009a08dc61082e10856305461c8037881601ac01b4017807a03e400b403d81a2005a01dc00302ce31ac62f826518cd005e31687df035600f43248647002e376c68281db0b81005e08581ab074600ec01e8003027a012400b8073012e1aec03a8ced0b6a339203ac3a3000603a4686822b00e9025e00190b9218a03cc04b80be81e7000c6768ce519d208bc7e440bf9abe) (q (ReplayFast.packedGroup 6 0x2bc2095c61f0cd628d497e90e0824f03e402e80ec81f3365407c411f81721fa43f987110e6e174c5878dbb15c503e600292f9122e2dec002900104cd02f62b88d4f20e6042a03fca3113f22b6a002c0ed0ca603e402a80bd0bde0744104820b1d7e001402b811f0ce60b94137816300fe258c095411f81da01540fb806b004626cc3cb87e90e6e0dd455c811f25f22b0a002c0bd01da03e402a865304d617bc0e88ebf1b2a00142b881270c060e0c2438900824f072c09540bd817a03e607685ed01f2050423081cb1c6103e6076805d0046365400b87bb0bda14540358797009a049c07c813d025e051c0968af0828f01ac3cb87f30e2206ec3f588ee825f005c02e87bb0c9a282c32c81cb11d5044e3298112824f01ac07686531366044e0fb8e4281f309dc0dd8ac2817b03b4011806b0f2e4654026863f00aa4bac0fb89b3017a005c07c8e1513f503e600b92eb00d61e5c8ca864d0cd218fc35f8e15025a0ffc4488aec817b008c03580ed00aa07dc4d98797232a19a431f92f9017a2ae47a1811313c900ee03587970fd2466c01d81fb1e2103b603580a101f2049c3cb87e923360744076812f248a0bac0b9801717b22844088412f81da03e4093806b0142008c56a87970fd21c7c39b89b301122902076c04d01f2049c0e8806b0f2e1fa439b80a1015e03b454789f9144d049e0508bf881fb212c00b40f98ca600e407e8127002e17c405c87e90e3e1cdc0508653151e022407680f902221a8c24781bb09fe072c1cb412781721fcc38887e90e3e1cdc0508a8f160602246dd80ec81fb02845fc80fd224601ac0508b6b1b921e8c0768507022103f60508b0281db028456a40bd8a1e06241d9878281434be407e80ed017a02843348fde814303f40a384ff002e02e43f487b701da158c891806b024e02840978567092a127c00881d50ad20e1c1c880bd0fce424439b863f070205e4326862705ba2ae405c87f30e221fa484880ed031242fc19b833b06aa090450383d912be0d7c575417984c62aec5bb887d14d242fc179835505c60a74503414781da158c8918346825f02f40768563224602e43f987110c36155455b8b7715d627ac6dd8794817b02e43f487b700d6087c30a861b0179028607e806b02f2049c05c87e90f6e01ac07681d5014207dc09790bb04f2322c55b412f81da01ac05c87e90f6e03f4093919b03ee42ec55b8b77248a05cc0d38b6114220bac00b41278cde03f409381470c9a02f40768aed01721fcc3888a9e817b02e43f4838f025e02f20a3c0ed00d603f40a38b7702f3141c15e414781da01ac05c87e90f6e03f42b191230cde1cdc31f8dd10f8e1a6424f918b14d1049e07685632246049c05c87e903a22a6c00886d8824f02e43f487b700d603b409340fd81da2d2c0768fbd01721fcc38891950c7e03f410282eb217e278c57840fd81da3ef405c87e90c7e0da434c8a73120e25e403580b90fd20da44708b9103a22bc40768fbd14e6241c6e489a481db194c07e80ed05ca075433985f10a3602b40b386a31112000c71e40fda5f203b40ea85f1248a322c129817f015a03f43d440ed828e02e43f4909101da19e42aa81d5004601ac636855e828f008c076806b0cf2157c05c87e90e3e1cdc0ea8089044903b60768057004602e43f4871f0e6e01ac0ea814701124be41128ac1071a119a0a3c0b91cee1fa2081c2e30c4d03b6076802301721fa438f87370f6e01ac0ea85f10ca6146c0568089028e06740e4810303ee42ec0ca81a52011040e0e4851b015a06742f881951616040a0a3c02301721fa40908199216103b63dd802301721fa40ea85f10a3602b40bc80ed024242c40fb84e304a603f48118357032503f628d8189094103b617286730f76146c6c980ad01721fcc38887e9233617c40ce8c3f02e6060400b80c301fa03b411c814703ae256422e88f4818706040618db482f307543dd802301721fa438f8737011242443db806b120605e411590b1024a2b0211cc2bb01da0d84578422b81721fa4848806b03aa008c38f873701121edc0bc82258402260a0eac35101721fa43db806b103a42ec51841bd8c7e1a643d18a448377136427f8266828b19143fc4111813e029697c8b98813f089417292f9013e0e8c0528b9104d62e842ab8111175601ac05c864f0fd21fbc3f38bad1e2242443758fd90e924c242c690ab0676178c72d82d30661044697c826b174216fc4748bad00ba06f40dd40a5a5f222b45d5826f25f22e841728bab00d602e43f487e7175a3c448488fd90e924c2419d8d7b0662108412083d92309027e11292f90bde19cc474822b028a07545d0809f175602e43f4805d0221027e04f80a5175a06ee5a581bb002d075613781d51755051611292f9045619ac11c81d51722015c5d08223175a3c44328823d1252133c1a0801700ba06240a2423d85ca0c6455e4239972200443398bab00d602e41378ba3220e1f9c5d68f110d4635ec7ec90ab1592005a115d2f916320b9482c8bab017209bc3f487e7174217145d690911fb24c244028d7a844717bc1728222844b4be45d242238412095498f8c8b033d08760e180c30661081670a80168287050c82c85c683df080402b838b1e5607bc0b780fa83df015c100838b00ae385c79a83b51e6d07a60b68dde816b02d41e7805683bf08743b441db8d1a) (ReplayFast.packedGroup 6 0x16c0d18189003e1a8c079802d066a0ccc129827b0c760bb40ce81fb002e24d4224801d038e4be409b402d80b6068c0c48673014e095413d832b033a06c4016820503f605fc0dd81a7016d00b60c1893507ea00b405bc9d5026240a2053c1890f81016e04c8005008e15540538127016e016c32080b907b60b949608336814f016c0aa86a30216058202dc0a70132001402d8163014219a427e864125bd058e02d81730142058c023405ba5f20b9404a80a101720554351834b043a01fc27e820b00b5058e1ed8c1114062c72075c0eb039a06640e0801682c3146c05681c30be203ac0e68ccf08c6200206fc1c3031203ac0e6817501be07d410240998132058c0db8645008e19ac02e805502c202e4280867b0e22028407c92f9049a095e349835e82c306dc2f780b90a020f6c322866b1c2a1a943fc903f0e0a1b6c2ea85d90c42188c1208fe305e205cc0fb833509d205820e9c337066a06fc16d409982c619cc0d180990efa1524351416383a2058c0c481a3013203ac0e681c18382074c5a041639916491402e804700aa02e4120817302c5093e1b6804c849b32c403f409983460624102802d002e026431b837f0bde180c29442058312068c102424b8a0e02340cd84a88493190412f42438b4244944ba423d843e013205bc4fd0a0202da038c3a300e108e61d1839884570e8c1cf40578756015a112c3b100ad088e1db8056843f16ac02b421b8b62015a10cc3a900ad082e26080568413136429c420789b241aa00bc4f5002d081627b801683f713e400b41f587d6005a0eac52f002d074e29a8016838314dc00b41bd8a5a005a0c4c189002d06ee2458016834f123400b41a38a1e005a0ccc485002d065633880168327146c19240c3812a030a055c5ed015505fe691853882f313fc3a0417185d2068a0b1c5010c1d051e025828c82830864006413d88a2015a05ec767017900160028bf6826b00144a8412f800a04d2096c0050e5504ae0028f5e824f00147394123800a39d208fc0050809044e002875e821b00147bc410b800a233207cc005161903b60028b4c8197001453340bd800a2bba05cc00516f102de0028b64814f00145f440a1800a3032047c00515c101fe0028baa80db04948f0406b800a029c95f8bf680ab001417a4047800a301a022c005146d00be19791fc805b25bc00b402780ca2fba011c04b0a46023a007ca2d05822c1a002d2f9004603b40028011001e009c18a802d005e0c140178adf01f100ee48185d311ed00be33980af05ca322c9228b7d00ba09540c2804700a900b60078027062a00142524027800a02e43f4873701da009c1248be100ae062c085802d090a00bc02e805503ee0dd4086833e805f004431f83630d3100b60768005004e092402b818b02162f8405c87e90e6e004431f802d26a601540fb820b005d00b600b80ed000a009c5f0824900ae062c0858045005a156c2438383096e0f64134851d007612ba022c0b90fd21cdc008863f0aba081c0fb8209005f093c261806c805b009c07680050492015c0c58019001e070481483530a723a3c0a484a4803300b400c802f0871009e0768045004e02f4085806a804f0ba40178019004e00b4338848d0f3202da035cadf008a001405c87e90e6e0044076863f0196005c56f800501721fc438387e923360044076863f00da047c48484750c9a015410385ed0aa20eb43f18a8705be2b42022c00501721fa4007835b01da01ac03f8017017a042c08980a1024201140fb8055040e4d4c2fe8ab282272f4407cc0b90fd21cdc00880f88217003c00280ed015e0b941118965164502f600280ed031602f413780ae817b005c007835b000a03b4035804503ee044c02a4045804602e43f48737049e174c5718045158501fe007800501721fa439b801101da0134175807f0ab2062c0918057017a015423481f700460dd436c8ab91586086c1c48f90817b001407686530bda01748038b3924060b4405e407f85d60044085807e823f4c3434c407f95be02e43f38fd90fd21cdc008863f004601fc34c8305261a380c30b928a82170bac56f80b90fd21cdc07cc63f0197017402a81f706ea1a62050cadf002201ac31f806d23a60c6c0de4045898602e43f38fd90fd2466c3c38d51232642ac3948a10801f00140768045001e17bc32986a301721fa439b91950c7e1ae402e801700aa07dc050800b03ea093a050c6530d461ae45e883a4801f011405c87e90e6e0014076800f00ba01540fb8374801f194c35180b90fce3f64050826f02220b9400785e302aa1ae42d98b7b16c64b3c00b400f98121ae400b800f03a501163298005009a032c07c81b711de01140578276808b02e43f9871100d62dd402290410b9628c207cc06b019600143d180e7a5f20042065c00501721fa439b80ed009a18fc98680cb02561a643dd801081974c3405c87e90c7e01540fb817100aa07dc66e811f16b5026e065867304c1001607680f90bda039c0a0809b024e0014026865301721fa439281b7021607440af410ba61a28e40fe827081cf03e407687bb000a049c98686530c7e042c9a980e71c862b7c0fb80b90fd21cdc34c8a2f04b22a8a085c0f901da194c72180b90fe61c4407c80ed0f760014093930d009a194c6a790731212083455988c903c6042c00b81d116a606ec19d8a0d14b2)))) (q (q (ReplayFast.packedGroup 6 0x151204ec05b1011014e5438003006a1a7402986b7115a01345398a8f0486000c54a869d0a2a153c28e87ff13ae2a6c30085612516376440581390f6e1f1c532405394e6000c00c831900a50256892800280a723dc046878b049e399a01ac05b1495006600180cd006216fc00c8f2f009a00d4029820117f1014e01a8aa280a3080455140358006033401885bd006a18047d440358006033401885bd00323cbc02680350402158201ac003019a00c42df85bd006a009c7d440358006033401885bd0c0100c629380028033000c06687750006006404a80cd006a3e9c2df9131041e098c0288fa51f2e0bec25e84b7087a08440da819903b207940f182071eca003418f803105321d0c38e9117047208ac1be85891f3e1b3c7d440518006033479085bf003233647cf820f04c600640668d811f2e0bec21b837d042208e40ec81e503c603a43b48f65001a047489482991fed00d651980028033000c293804d0006006479780cd0b7e1dd43008fa9004e08046f1403380b6067a00cc003019a16fc69b913106de00d401981e303ce418c00c4035819a00647d18f0500f601440298e4f1f223ac476880e30251006600180cd017a23dc02680190196098c05b85bf0172080479790390422013c01a80511c9e3ac4071809d13d201c205cc0bd128502de05c80b71f4e006402683371a1e0034118822d1eea05dc79740b79f4e02f40268639016e464416c40b980061dd406640199e0a02f40268903017203447ba8019000603342de818b1f4e44c411b8f2e81a3016c1748d812372201c7c5830d02e2274c1908119054e3d94398813a8173000c02d804d019a360404892f9201e149c34385bd01722f5c4cf8b811c9e0c447ba823522ee32ec79740238046083a066cf971f46028c7c840cb816e02f606580bd049e393a065c05b000602f4727814f019606bc97c8f210a4e052c4ea8bd7133e3e8c2de882b1eea055c7588ed116d232ec11381411e5d032e1a780bd9b02053c04880b980b6000c3c581690bf22f5c3bc8c5b131a06c480885bd062102de02d81531cdd00c601888c104aa0cc2055c05b02be0e9a054c05b041e03d40af82d51e4902860468e548133025c12340919e42000a00fc51d0a3e068c00f408f840e12248cb408984320244770407f847a2a52036c0a9150d016e82c800280ab04f450f404583120cca01cc12502d609b2002ce511f26015c7cc4003a5f20114001808f0cde00e4008804500fe190c02a867b0e161c340028089036d001601c805b000a023c0088055036e04b46b9405b80aa01fc3218045011e00e4008805d0cde02640db403983a200e2022c04d008a00e4131807f0172141c02a81b700b6023c03681c9026901160db807f0172141c3218055014219a433d870b007201144fc8891011d01ae33483e6807300e4050400380d6000a01cc1b701f201fc02a8039011e04bc05580b906ba034402240ab8cd2190c28383e6807319a402d800305ca01ac05c85070071029e0df82088133199c81f83a1008901be16a815303f2240a023c93d03c637d2017c1fb126a005a016c199037a007e0c48016803b37f477082231dad002e0d982088013066c004400380aa002c03f8643005a13fc33682e5003a0ccc19d8003248a03e408f8fd4803b00741728673026601ba00ec18502e6002c03f8003003e00b400e85510ab22acc0238055022600bc5b383d9015501be0c2818102e6002c03f8643005a19b4001801f003a19cc037817d11221a8c02a809907b202ac0198107031e3dfa037c173005f011c016800b00fe11d432186d30171002e0db800b01e2016a005c05b00161eec095400b800619cc017800a805719b4322867b0b9a0d92005c02d0f76002c28080b88017002c351802d0cda30ac09089c7036d0076015801d00d601bc050401d8ce605ec00e409989fe3fca037c00300de17cc016406f80de032c02d8003000a07cc03786690a2a17a4101809909fe39940764099938e0924090849d096603b2037c0470a02001402d8099101a01ba04cc38f1cca01fa037c5550cd217a43b9406b8d0a000c035405b8006011201cc073009900b60c4802c803f19cc00f802f82f602ba016c003005a18dc31c8100805b068c016819903f500b60158673034601bc0168549002d00b6015802d000618ec0dd83370e7e4b141fa878f0a520012016c1a303aa016a015c003015d007600180388013082c6514003808e0264002802d00120cb400e81d1005e06240c081730ce6007c320835525f2000c05c88b100fd000e28a81d10be202b46da80031efe268c0154009a5f20b94198824104a60264002801d03a200b40c4810d014e011c0c08173003e1904369800909fe01fa004c5550c8230cc1ec80b901ae0022053c47500fd00b681192f9003a19cc01685f1015a039480a402d867600b4336801d03a2026400286410246029c05b80ed11362bc205bc01d0132048c016866d03a20014320838f09fe02f2053c01d03a2072c09a8099067600b400282e5066e09040238555014e1f443eb87890e2202dc0f6807e816f06dc09284d2814f059405c402d803a1454016805b8332005a016c01d03a2007c02d81cf0059016e28a83350666094c31d881f03aa005a016c01d03aa0334053401d80b600742f881550d460dcc2a080de803b016c0d1818901d6) (ReplayFast.packedGroup 6 0x326c6f6407b94362f0c8574061808e043c601800d021601d4089868501520182023c0ff25f22eb403d812b008e2fe203dc091001a049c00c80ff02160454601810d00c100360068031017201d407592f902562fe40b18bad008f025c7c9400d980600c404080790156011c03e80dd01b2032400680750d0a0adc03d80931bea215c50d4093819e0dbc710400d810201e4055804d008e01f400682b1012602446da811e8127113c05a4081808e01f406e80c9009a024c040815900320244237404780fa0ad468780dd0192024411080750d0a011c23780f50032052c08a8c9115e9011e3428079008e02aa07acf7b02b63dda03ec07d02da33dc04880310c02052c7bd8f771e3a03d403c815b97d64be41058f1080fb00c403e809301224be40088079015616840268aa317f20804021892502b5024e02680931ada03fe97c809102c5024e02584df0032024403a81f101fd01f6300804d001b003403e8092823f013400c811f08d22e3c087885f022602ac0b6800d00620f2c0498c0300fb01f42c4902e8157083c07a80aa82e32dcc5bd85f716d905b66878cf71bea01d2087c0b90061008e03a8685006202e4095810f1eee012c0118f31051a059640e813e81032ba40408d6c8153343c05480331a16011a0b1cbeb04162eb20b0cfaf00923e520afc19b027a2e42005c4bb097a002c0cc40c782be39340638f8e82bf028c1628e4a822b0564087ce51044a3e62041c06f0036020c05a4057821e045402b8e4682b30b2408d8e4c80af015c7c240b1841e02c208ac0a3018e3902087ce3f1efa0b147c040ff94022faa037c0ff01ee02d200ed2f9016a007400c816d22ea0454087405b80b601ba0abc05b03a5026e02d809a801f016c007400387be000a0aac3e10005054e02d8bd682a31adc001414b80b6057a0a0c05b02a504fe02d8954826f016c4cf40bb80b602ea09ac05b134504ce02d86088263016c4dc412f80b626da096c05b237104ae98080028253016c4c6412780b63982091c05b1d7d047e02d865e823b016c71341199d56000a089ce790005044602d9110821b016c8bc410b80b645ca084c05b18b5041e02d93308203016c98e40f9988a000a078cc53000503be18c800281db197400140eb8d3a000a074c05b15e1038e02d8aec81bf016c1ac40d780b62c0a06ac05b03ad034602d8904819b016c48540c380b62c2205ec5b9000502e62de8002814f016c16a40798b7e000a03ad00f000501c602d88e280a7016c57e405180b62c3a01fc05b155100f62bd8002803b000c01f801d0b7e014401e82fb042100f60288019007a0d146fe403d80a2078c7658053007a3b3a029c00300a200640298dfd06320642029c05b0006014403a827d000200fc13f8c9d1cb2038c0298071029e1dc44cf405380b6000c01f801d0b7e01441b785bd22e63b8c6858ecb00ea09cc76681e104fa00044d182630d761af438c913307e21cb43c08eda80a33b1c03c804d1d9e014c028805b000600fc00e85bd22e63b8c2df802680a7000c02d803f003a16f42df92f900a645cc10080271dc501e6026800305763b1c03a803f003a16f400c8235045237f47658d0f050a0c642fc407580b6000c01f801d0b7e0b547678955041e2074763401d8172000c770804d00ea3b3c00e8edf224a016c1b5401d8a3a3b8401f804d00ea3b3c00e80790a76016c03a8ecf0032267c84b816f054e37f41198eca80f3016c03c85a5012a2f741ea91d922f2166a03cc003224a2f6203ac231047608dc7658dfd19223b1a01fced31dba028c76b40138026000a00ec0030026016c00e82c30bde0b5200fc00300b60e5200bc0171722014c00f803f00c717845d2403f807e005c5c88053003f000c02d801906322e640268929115a0db400f89b905aa282c72281fd010a3c8a00fc0030d3a007c03c403f80b6000c00b8b910032014c026803f04020c6449485630d3a2bc428a807506da1e2c09f843b1c3a282c09c836f01de153c5a5893500c501d60018669007e1ac42328ba11c6e022c1e68ac30f6a0b747ec86db26122e9201fca050005007e3c5843a802f016c5788053003e0cec00b835e803f016c00f853b0022014c578864501aa1514909833d0f661c441b0804d00b626e45618ba50bc2044200fc01900a6000c18c892900b62bc401f8017153e0d84026805b057626e4561902301860b941988ba502e606246bd8b4b04823efa00bc05b0a760044578875b0e0e338c2a181990346147400f801702e622d4561405394e6000c00c831911ee01d402984c51f6a016c02980750a760044525800300320c6447b84c5067a15143d5919b14860b9419981731422062203ac01905fe000c02d80530a76006405e831900ea06245c040758006016c029853b00ea006418c88f713aa029a05ec05b00ea014c29d80b911ee032c05381a30332291c00b40a78a76147c05380bc8197016c4ea40bd80b63b7c77e81511e2e39a205cc0030632006203ac003003202e400c80bd00a6033417f81211df629cc0bc818d00ea3c2a05ec053017a032c066c4c514e5032e02d812100a614ec00880cb0a3e05e429f8af10f661c4454f8a3d031a408a03ac1a1021201d40ee40cb817a063409080530a7600447da8f0b0a8a1eb437a81590212077437f90d7201902f6001801901730c6447b40b78df2)) (q (ReplayFast.packedGroup 6 0x2b0c17280250ece0cec199804502e6147c0154025a5f2018a00fd2f9003200940034019a5f229cc00c801f1546038401a401f812a2a1c262801906760b94199804f1545006697c814f012a2a1c539804d098a007c1b68019001601fa00fc00b25f202540088a87154629cc2628013151e053c0268a950b4a0f74099801e803300f400c8e6a800f4be4003804d154629cc01a802f148601441b6808d24aa2a7a028d2f9154600d419e866911d202540088767002642a2017d2f9000e29cc551805105ca025454384c5127e00ba028d2f9012a004400392f9154619a401a88e913ae013418d8a5e805f068c028802e80ab068c172802f8ce606640c481fb030600ba028d2f90022053c1f6818900aa041a003d2f900a219a404a8011000e01bc026801300822e641008dbf138d01062628041127e05ac28e81990de6323425c406f800e02540268047a5f20304008836d0072057405b86f7089e27d43ad8047199e2d2a003c09500a219a40378077000d01be97c804d1722004403780d3018208040098bd880ef4be404a804d1722004403b808517b2086c04c4085812a01745f34077812a004c8af8be280a34be402880950022053c0268bad17d613140b580390eaa0db41b080131e8e08ec050406f85ce187430f8d5c80cb20d401a405380a6015c2d085f70afe19a454d806500f20134061802704021ffc51886b52312023a032c06f0bee2a6c03280530b42030c0268a3106da0b040fe823f0e2e1d641b0406f80624352032c0310afe43c42bf805300ca021403780310bee013497c809080df15fc0298065010a17dc026836d00ee01bc687833101860cf456d40858062015c04385f919be021445e809b03b61df407840778112162403b8e2e8113398c03bd2f9011a15fc786406580ca17dc029804d0676015c2d0857f0cd2030c8c4808900f2009c03b8a31011f4be45d286d7027205c2044d2f9006225341b68a9b01860cec5d28125011228c44c98e2c8113023402b857f01e21df427d803880cb17dc029804d06762a6c01882df018625345658a3106ba2dcc044806500f24be45d285070336023427240898bce38da029c053009a023c10f92f90bee15fc0188ba50ac22534092836d011207dc04282f71c021cf416786fd04962dca044cba5129a0234026836d024a087c05480891c4607f481b8a30811f004c029401f8a3a147c0cc8a71003e12e2020c4c50082422a029d2f9009a014c2fb857f004e2e940188561012a25341008125132a42c426287550f56095c8454053809a4be40748053043e00d40518031024a0db404680a91cd6022604780fb01123b52054ce63011e3b62051c0310199014e01a92f9012a014c01880cd01d21314092801301ae16941008f3901430a6c772409380260232048c94d174a0db405040058d4e0012047c1e90009020e29280048103405c002407d868a001203ac16f000901be17c800480af03b4002401f85fe0012005c0050016007c05c86a70169007e97c8005001602f405c801f0d4e050c02b80750426110c234806f064e15f40e5807d00960394026892914e62e645a58ba506da07bc13c8e3880fb02e405e85a100fa0134040808d1cbe091447b89530ade19a4481820509fe409a040c0051cba0db411789531eb60bf45aa407d817202f4026894300f70db40468e5c80eb116c5b5819b1731007e002800b017215f435380bd01da01bc25e84b723b203bc18081990b3e04e46668fdd00ae007c02580970282012c0468ca280df02e423d83fb0146100202dc0e900964bca02ac05d05360472027c17306120622025c0e90093036c5054017802e24b2023c0e91416036c1b0400b800a00f407580ef0196054c005830120f900ce1b68dff1bf60234098403181de0012011c0eb0bbe145407940198bf205a4094400f8e960ca2006c00f00990016024804700ea1a1c33e868501224be40278033000a043c09d82270c6e18ec0cc804b144a309c0cb808f16d20402002c033001a04ac1078004801b00cc0278049008e01d433e868501224be40068d0f0c0204ec113819900de020c805804b144a2a3460d808f0182016a002c03300ea1a1c34280310122008c00c91810009008e09580a70046046c7b981651e5900ce027804700ea1a140188033017200140888c91028d00ce67b8032809f0244678814902a5012e159907901be00cc0aa4049829a29f47404047808e29f40a68fce808f024402381091d31011e0248113008e01d4342804b02460134504836f00aa011c0268a0925f20124089804f03ee2ba408780310b420244006866900f62f645cc84c5128501ee00880619c761ac42a98a94809f01240898047009a28241b78ae900ea1a14025812301224be402a804f1e8a397c2628fbd17310156831814903522322027d33901a9012e0248113008e02c2024c049000b031c0024049808e01d4342804b0092379c146404980ea1a14018868701224604024804f01060832024d2f9012201d434280310d0e460400c8049027a01540af8053009a0b047b84049812201d434280310d0e460400c804b03e20ef4030812b009a35b416680491e55018604880750d0a00c434391810032012c0f8860102e20582023c09100f604da006c00d008e043c0968135014e018403a868500fa024497c8beb00f6254c2628bac80fb) (q (ReplayFast.packedGroup 6 0x2c0174005a5f22e82001c00901ae000c0268007009616840b3803f169e030a001d2f901ae03a400480e3009a06e409280a28003000c00280d725f20014074804d0026000402e80e3033600c4051878b00f50016018800500120004001857f000e00bc30080270022003c5fc4011809604e44928020801f448c00780a50a0e2daa007cbf50c8a01ac34c814517e22b5440583e2800b4be40008013000a003c008805d0b0a11a400b820b127500462f7801300b215fc08c860121e20082007d2f9000a00042f780130afe0234060805902323c444b84005800217bc009800f009a004c0048001002a0db42bf801100a6004c3c5800480234be4008801306da00e45d6401592a64be402580150022004c494893b00ba0a843be891b0b0a068c0cd801a802b17bc009800f80b211ec08c4001800228e4004800300020134018814b03fa4be400385a1006e2fe401282f700261cec1b68e7080030134025801500a619a42bf80090032003c00980310002045c19d833d003e240c95f82e503563e7427f807311d5007e046803c8003004c2bf812f0002024c1b68004801f006400a8003001200c409f801f024a003a00fc0031285003e004800f05ee1cdc97840198032005402980090062007c09280cc803f4be405380130afe002400f81f703fa01c4046836d006a00040198e6d1d162da4526401f819a4be405380130afe02341b68035000200cc70f8b691212353c24140198006035a00ac04d25f2006400a8ac300964be40748053000615fc95f820f133a029c0248b2480334be40748009067a2a74505401580122cb400c801525f2100a00cd2f90b3a002200ad2f901d2014c3288ba90cd2012408b833b1586282c17280730a020112001d2f90006007c7de92f9000603a400c80530012194402682011752169400f866901161ac43da83cd1fb21b6c16e8029169200545584029a5f23d0c2f3805300860c0c28080fc803f013402592f9000603a400c80530ca200242d282011752007c0b381391582294462e833b07b201a200fc04b25f2000c074801900a6002432882011752059c97c80e90ffe277a00cc00325f22eb2001c04b0ac60024026801f024204940188003005223b4015891f0a36059c00c8139015a04740ce819522620714103402b8012013410085a50a0e00aa014c04b006208042d285e9226a38dc3df89030e16059c1788251123d000e02580310012007c092804d0b4a19a400181670dae246a001c00300a619440188009003e04940268201120600ec5d4873b254a01c2001c04b003e0484001851b027202b40d2819c8007014c32880310012007c092804d04021694001890300762ea439d80d10dba1c0a001c0530cd2002400f8125009a08042d282e5009e000c2ef830300520cec27f8044809f4be4008866900621b5c52789188097015c003402b8bce010a012c03112a5007e004804d0096169410090b10aa6191400f8025009e022c2b590bb0cea0e1c1c8849105ee1cd46048651020600aa027c00905160132025c201030d009600f85a5040242c42a980250ad642ec1c383911b960bdc39e86fd094611dc604802b90161f0c02986950b1a163c21e805f042e077c11c40258f7a1efc37e870b249d007e2d28553012e07aa004c04d0012001c01280bd1529002600f800900262a3a004c00900a62a8a004d2f9005615fc00f8a8f14e60194018800911ed00ae2bf802b1546014c01888f7007b0db401ac035021622f473640359f12182c723402f8b86001a015c007004a4be403c803119fa23da012ca8f003f2a8c1e1801f014e158c10780350166001c02b800f004a054404b8f1e804b001c01a801f0166029c2b1820f001e3c9433483c30646168403084991e3d007e97c8aa3000e015c539801f00a62a54015802509fe06b2012d2f914e6001c02b8151012e1684012402ba5f229cc003805700a62a540a880970b42299428380259ac62a6a00fc00b1546007c5218035152a1944239401f95364be4539800700ae059c532838f0b423a0c50e843107b20904102818917be055a00ec0b9000d006e28f8b108013001c03c85ef06da023402c80058c0239b2000d2f900ce013400380570096052c03e800500ea05a404080830796050400d801d0012042428a854f037a13fc032800100710076003800500f2002c006805300ea05041e5808301ee05a403e804d00ae027428a854f0f72003c00f40098296002c00680530282002400e800700f204fc02681ff003f000479d401d801a001c2d08fcf097a085428e8105146100260058a4d1f9d000697c800700f2083c025804d00ca003c092801d00023b0c8808ec4800f00c404a8025000e23dc4a9800911d601340a081fd08f202bc4814009a5f2007c2f7800712a619a449d8929002223dc012894d00ba246c69a80c5120601540098008804b001c066401fa5f2001c47b89531252250c122801f1236447428380be803f001c4a18245009a007c0a080bb00160b6200fd2f9000e250c47b8953048a19a406685f10326240c0018011003204843b089c6803317c4056851b033a054c065933917f5001e04a92f9003e19a400c8007024a191400880251636016a012d2f9000e006409280e900da004400f8669004a2e642f7805d013e2b0c6bd80c4804b4be402680110cd203a432282010d6a) (ReplayFast.packedGroup 3 0x5801d00020014008800d0002190c00b8007009a168400a86690012000c0928be50032004c3aa835f001e2fbc01186b080270034004804d0e6e1a6417b9123040207f40098a228033002c28a84ff0a0e06f401680f91569005e000800500022f7400b80e7002a00240928040802f000400840158002300a009cec1001500460188948801f0a94601400d8026002e018800b000e02f40008949001e002c00380bd009a00041b68005011a0a843c58119001a029c723400f8016001c05e800117ba002c0188007017a00240268001000a252409280468017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36181 : (runProg 6 (evenMask 217) (s36181,get4 s36181 0) p36181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36181 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,Z5269,Z879,Z879⟩,⟨Z1926,(R (R Z5866 u56 56) u120 120),Z1926,Z1926⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6746,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z189,Z4567,Z189,Z189⟩,⟨Z1118,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z6893 u98 98),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4822 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1375 91),(R Z5639 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2356 62),Z6382,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z628 78),(R Z5110 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1704 65),Z5762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6552 u28 28),Z2619,Z2619⟩,⟨Z3691,(R (R Z7708 u98 98) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4039 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z5297 u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1971 u98 98),Z5974,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z2945 57),Z6803,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z4647 u127 127),Z270,Z270⟩,⟨(R u7 Z1148 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z6156 u108 108),Z2157,Z2157⟩,⟨(R u126 Z3306 126),Z6957,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,Z4861,Z440,Z440⟩,⟨Z1461,Z5670,Z1461,Z1461⟩,⟨Z2411,(R Z6424 u99 99),Z2411,Z2411⟩,⟨Z3524,Z7516,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),(R (R Z5780 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3754,(R (R Z7755 u28 28) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4242 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5336 u90 90) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6832 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5547 u117 117),Z1193,Z1193⟩,⟨Z2253,Z6212,Z2253,Z2253⟩,⟨Z3355,(R Z7043 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4890 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1563,(R Z5707 u127 127),Z1563,Z1563⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6468 u99 99),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3589,(R Z7578 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z5182 u84 84) u127 127),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1834,(R (R Z5825 u56 56) u120 120),Z1834,Z1834⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6646 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3784,(R (R Z7812 u98 98) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5366 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2067,Z6048,Z2067,Z2067⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6864 u99 99),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z334,(R Z4768 u90 90),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5584 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2316,Z6284,Z2316,Z2316⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩,⟨⟨Z575,(R Z5066 u84 84),Z575,Z575⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5734 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6508 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7633 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),Z5227,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5846 u127 127),Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z6702,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5273 u117 117),Z897,Z897⟩,⟨Z1931,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),Z6765,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z194,(R (R Z4578 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5401 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6118,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),(R Z6897 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4834 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2377 126),Z6400,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,Z7383,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1723,(R Z5767 u127 127),Z1723,Z1723⟩,⟨Z2632,(R Z6566 u28 28),Z2632,Z2632⟩,⟨Z3710,(R Z7729 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4176 u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z5301,Z971,Z971⟩,⟨(R Z1975 u98 98),Z5982,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2950 121),(R Z6808 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4680 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1163 71),(R (R Z5518 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2162,Z6168,Z2162,Z2162⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4865 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),Z5685,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,(R Z6434 u108 108),Z2425,Z2425⟩,⟨Z3531,Z7521,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R Z5167 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,(R (R Z5785 u117 117) u127 127),Z1821,Z1821⟩,⟨Z2675,(R (R Z6614 u98 98) u108 108),Z2675,Z2675⟩,⟨Z3758,(R Z7762 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4263 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5348 u90 90) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z6016 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4722 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),Z5561,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2257,Z6232,Z2257,Z2257⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z4895 u56 56) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1578 u27 27),(R Z5713 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u80 Z2490 80),(R Z6480 u108 108),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3596,(R Z7588 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1838,Z5830,Z1838,Z1838⟩,⟨Z2722,(R Z6660 u108 108),Z2722,Z2722⟩,⟨Z3799,(R (R Z7827 u99 99) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4459 u56 56) u120 120),Z158,Z158⟩,⟨Z1082,(R (R Z5372 u90 90) u127 127),Z1082,Z1082⟩,⟨(R Z2077 u120 120),Z6056,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6875,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4780 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5602,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2321,Z6354,Z2321,Z2321⟩,⟨Z3424,Z7204,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z583 80),(R Z5071 u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1641,(R Z5739 u117 117),Z1641,Z1641⟩,⟨Z2582,(R Z6518 u108 108),Z2582,Z2582⟩,⟨Z3644,(R Z7662 u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R (R Z5850 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6717,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5286,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1945,(R Z5926 u99 99),Z1945,Z1945⟩,⟨(R u57 Z2936 57),Z6794,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4626,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5406 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,Z6128,Z2138,Z2138⟩,⟨Z3230,Z6919,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4846 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5653,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u126 Z2386 126),(R Z6409 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z7496,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z683 78),(R Z5140 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1732,(R (R Z5771 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2643,(R Z6576 u99 99),Z2643,Z2643⟩,⟨Z3729,(R (R Z7743 u28 28) u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4187 u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R (R (R Z5307 u56 56) u117 117) u120 120),Z977,Z977⟩,⟨(R u7 Z1984 7),(R Z5990 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z6815,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4684 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5532,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u98 98),Z6184,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3328,(R Z6996 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z477 78),Z4877,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1495 u94 94),Z5691,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u107 Z2432 107),Z6448,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R (R Z7527 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5172 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1825,Z5817,Z1825,Z1825⟩,⟨Z2682,(R Z6626 u98 98),Z2682,Z2682⟩,⟨Z3763,(R Z7768 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1050,(R Z5355 u90 90),Z1050,Z1050⟩,⟨Z2041,Z6026,Z2041,Z2041⟩,⟨(R u57 Z3029 57),(R (R Z6844 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5569 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2261,Z6252,Z2261,Z2261⟩,⟨Z3380,(R Z7132 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z548,(R (R Z4901 u56 56) u120 120),Z548,Z548⟩,⟨(R u91 Z1584 91),Z5725,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3613,(R Z7592 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z5197 u90 90),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z5834 u117 117) u127 127),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨Z3805,(R Z7851 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4504 u56 56) u120 120),Z163,Z163⟩,⟨(R Z1102 u30 30),(R (R Z5378 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2082 u120 120),(R Z6064 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4792 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5614 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,Z6360,Z2339,Z2339⟩,⟨Z3430,(R (R Z7249 u28 28) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5081 u84 84) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u80 Z1651 80),(R Z5746 u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2590,Z6530,Z2590,Z2590⟩,⟨Z3651,(R (R Z7689 u28 28) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1918 u117 117),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6723 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),Z5290,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1953,Z5958,Z1953,Z1953⟩,⟨(R u57 Z2941 57),(R Z6799 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4640 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2147,(R Z6144 u99 99),Z2147,Z2147⟩,⟨(R Z3234 u64 64),Z6926,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4855 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1430 91),Z5665,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6416,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3517,Z7507,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5149 u84 84),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R Z1787 u43 43),(R (R Z5776 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2661 u123 123),(R Z6588 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3737,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4203,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R (R (R Z5311 u56 56) u120 120) u127 127),Z986,Z986⟩,⟨(R u7 Z1992 7),(R Z5998 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6821 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4698 u56 56) u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1177,(R (R Z5539 u56 56) u120 120),Z1177,Z1177⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6194 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3341,Z7024,Z3341,Z3341⟩⟩,⟨⟨Z493,Z4884,Z493,Z493⟩,⟨Z1499,(R Z5701 u127 127),Z1499,Z1499⟩,⟨(R Z2451 u127 127),Z6460,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,(R Z7562 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5177 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z5821,Z1829,Z1829⟩,⟨Z2694,(R (R Z6638 u99 99) u108 108),Z2694,Z2694⟩,⟨Z3778,(R (R Z7798 u98 98) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5361 u90 90),Z1070,Z1070⟩,⟨(R Z2056 u56 56),Z6031,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6857 u98 98),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4760 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5578 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2295,(R Z6268 u99 99),Z2295,Z2295⟩,⟨Z3386,(R Z7156 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5060 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1603 u127 127),Z5730,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),Z6500,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z811,(R Z5206 u90 90),Z811,Z811⟩,⟨Z1871,(R (R Z5840 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2743,Z6688,Z2743,Z2743⟩,Z3821⟩⟩,⟨⟨⟨Z180,(R (R Z4541 u56 56) u120 120),Z180,Z180⟩,⟨Z1109,(R Z5390 u90 90),Z1109,Z1109⟩,⟨(R u57 Z2100 57),Z6084,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3191 62),Z6889,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4816,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),(R (R Z5629 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2346,(R Z6370 u98 98),Z2346,Z2346⟩,⟨Z3439,(R Z7256 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z621 u14 14),(R Z5104 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z5750 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u98 98),(R (R Z6542 u28 28) u99 99),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3675,(R Z7695 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z866,(R Z5264 u117 117),Z866,Z866⟩,⟨(R Z1922 u117 117),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,Z6735,Z2837,Z2837⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5270,Z882,Z882⟩,⟨Z1927,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1927,Z1927⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6750,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4575 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R Z5395 u90 90),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R Z6894 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R (R Z4823 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1378 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2360 62),Z6384,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,(R Z7343 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5111 u84 84) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5764 u117 117),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2620,(R (R Z6554 u28 28) u108 108),Z2620,Z2620⟩,⟨Z3696,(R Z7713 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4121 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z5298,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1972 u98 98),Z5976,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z2946 57),Z6804,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4648 u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,Z6160,Z2159,Z2159⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6961 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z454,Z4862,Z454,Z454⟩,⟨(R Z1469 u30 30),(R Z5671 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z6428,Z2415,Z2415⟩,⟨Z3527,Z7517,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R Z5155 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z5782 u127 127),Z1818,Z1818⟩,⟨Z2668,(R (R Z6602 u98 98) u99 99),Z2668,Z2668⟩,⟨Z3755,(R (R Z7759 u28 28) u108 108),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4243 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z6010,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6833,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,(R (R Z5548 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2254,Z6216,Z2254,Z2254⟩,⟨Z3357,(R Z7087 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4891 u56 56) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1568,Z5709,Z1568,Z1568⟩,⟨(R (R Z2478 u16 16) u64 64),Z6472,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3591,Z7583,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z5183 u84 84) u117 117),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1835,(R Z5827 u127 127),Z1835,Z1835⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6650 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3786,(R (R Z7813 u98 98) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4419 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5369 u90 90) u117 117),Z1076,Z1076⟩,⟨Z2069,Z6050,Z2069,Z2069⟩,⟨(R (R Z3121 u108 108) u123 123),(R (R Z6865 u99 99) u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4771,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2318,Z6292,Z2318,Z2318⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z577 80),(R Z5068 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1637,(R (R Z5735 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2560,Z6512,Z2560,Z2560⟩,⟨Z3635,Z7641,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R Z5231 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6708,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R Z5274 u56 56) u120 120),Z909,Z909⟩,⟨Z1937,(R (R Z5871 u117 117) u127 127),Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),Z6766,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5402 u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6898,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4835 u56 56) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5648 u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u126 Z2380 126),Z6404,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,(R Z7388 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z651,(R Z5127 u84 84),Z651,Z651⟩,⟨Z1724,Z5768,Z1724,Z1724⟩,⟨Z2633,(R Z6568 u28 28),Z2633,Z2633⟩,⟨Z3712,(R Z7736 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5302 u127 127),Z973,Z973⟩,⟨(R Z1976 u98 98),Z5984,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u121 Z2951 121),(R Z6811 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4681 u56 56) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1165 71),Z5524,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6172,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3322,Z6980,Z3322,Z3322⟩⟩,⟨⟨Z464,Z4866,Z464,Z464⟩,⟨Z1484,Z5688,Z1484,Z1484⟩,⟨(R Z2427 u43 43),(R Z6436 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3534,(R (R Z7523 u28 28) u98 98),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5168 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R (R Z5786 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2676,(R (R Z6616 u98 98) u108 108),Z2676,Z2676⟩,⟨Z3759,(R (R Z7763 u28 28) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6020,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6840 u28 28) u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4723 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R Z5562 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2258,Z6240,Z2258,Z2258⟩,⟨Z3375,Z7102,Z3375,Z3375⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4897 u127 127),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1580 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u80 Z2495 80),Z6484,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3608,(R (R Z7589 u28 28) u98 98),Z3608,Z3608⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5188 u84 84) u117 117),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1863,(R Z5831 u127 127),Z1863,Z1863⟩,⟨Z2723,Z6664,Z2723,Z2723⟩,⟨Z3800,(R Z7838 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z160,Z4474,Z160,Z160⟩,⟨Z1088,(R Z5374 u90 90),Z1088,Z1088⟩,⟨(R Z2079 u120 120),Z6058,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6879 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4781 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5604 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z6356,Z2332,Z2332⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z5072 u84 84) u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1642 80),(R (R Z5740 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2584,(R Z6520 u108 108),Z2584,Z2584⟩,⟨Z3645,(R Z7668 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5244 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1899,Z1899⟩,⟨(R u62 Z2792 62),Z6718,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5287,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1948,Z5947,Z1948,Z1948⟩,⟨(R u57 Z2938 57),Z6795,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,(R Z6130 u28 28),Z2140,Z2140⟩,⟨Z3231,Z6920,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z4847,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5656,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u126 Z2388 126),(R Z6410 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,(R Z7497 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z685 78),(R Z5141 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1734,Z5772,Z1734,Z1734⟩,⟨Z2646,Z6580,Z2646,Z2646⟩,⟨Z3732,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4191 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z5308 u117 117),Z980,Z980⟩,⟨(R u7 Z1986 7),(R Z5992 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6816,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4686,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5534,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6188,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3331,(R (R Z6997 u28 28) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4880 u56 56) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1496 u94 94),(R Z5692 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2434 107),Z6450,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3550,(R Z7529 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5174 u84 84) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1826,Z5818,Z1826,Z1826⟩,⟨Z2686,(R Z6628 u98 98),Z2686,Z2686⟩,⟨Z3764,(R (R Z7772 u98 98) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4379,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5356 u90 90),Z1051,Z1051⟩,⟨Z2052,Z6028,Z2052,Z2052⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4751 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5570,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2262,(R Z6256 u28 28),Z2262,Z2262⟩,⟨Z3382,(R Z7147 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z550,(R (R (R Z4902 u56 56) u120 120) u127 127),Z550,Z550⟩,⟨(R u91 Z1585 91),Z5726,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2509 57),(R Z6494 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R (R Z7593 u28 28) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z802 80),(R Z5200 u90 90),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R Z5835 u56 56) u120 120),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨Z2738,(R Z6674 u108 108),Z2738,Z2738⟩,Z3806⟩⟩,⟨⟨⟨Z164,Z4515,Z164,Z164⟩,⟨Z1103,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1103,Z1103⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4793 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5615,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2342,(R Z6362 u28 28),Z2342,Z2342⟩,⟨Z3433,(R (R Z7250 u28 28) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z599,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z599,Z599⟩,⟨(R u80 Z1652 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2599,Z6532,Z2599,Z2599⟩,⟨Z3661,(R (R Z7690 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z5858 u117 117),Z1919,Z1919⟩,⟨(R (R Z2821 u117 117) u120 120),Z6725,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4035 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5291 u127 127),Z940,Z940⟩,⟨Z1954,Z5960,Z1954,Z1954⟩,⟨(R u57 Z2942 57),Z6800,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,Z4642,Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2149,Z6148,Z2149,Z2149⟩,⟨(R Z3235 u64 64),Z6929,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4856 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1439,Z5667,Z1439,Z1439⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6418 u98 98),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3519,Z7510,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z5150 u84 84),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1788,Z5777,Z1788,Z1788⟩,⟨(R (R Z2663 u99 99) u123 123),Z6592,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3738,(R (R Z7752 u28 28) u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z5312 u127 127),Z989,Z989⟩,⟨(R u7 Z1993 7),(R Z6000 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6824,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4699 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5541 u127 127),Z1182,Z1182⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R Z6196 u28 28),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4886 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1553,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1553,Z1553⟩,⟨Z2454,(R Z6462 u98 98),Z2454,Z2454⟩,⟨Z3568,(R Z7563 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5179 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z5822 u127 127),Z1831,Z1831⟩,⟨Z2695,(R (R Z6640 u99 99) u108 108),Z2695,Z2695⟩,⟨Z3780,(R (R (R Z7799 u98 98) u99 99) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4399,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5362 u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2057,Z6032,Z2057,Z2057⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6858 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4761 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2304,Z6272,Z2304,Z2304⟩,⟨Z3388,Z7158,Z3388,Z3388⟩⟩,⟨⟨(R Z570 u28 28),(R Z5062 u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1606,(R Z5731 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z6502 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R (R Z7608 u98 98) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5207 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5842 u127 127),Z1879,Z1879⟩,⟨Z2744,(R Z6694 u108 108),Z2744,Z2744⟩,Z3823⟩⟩,⟨⟨⟨Z182,(R (R Z4543 u56 56) u120 120),Z182,Z182⟩,⟨Z1112,(R Z5391 u90 90),Z1112,Z1112⟩,⟨(R u57 Z2102 57),(R Z6088 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6890,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4818,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1370 91),Z5630,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2348,(R Z6374 u99 99),Z2348,Z2348⟩,⟨Z3441,(R Z7283 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z623 u14 14),(R Z5105 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1666 1),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u98 98),(R (R Z6544 u28 28) u99 99),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3677,(R Z7696 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z869,(R (R Z5265 u56 56) u120 120),Z869,Z869⟩,⟨(R Z1923 u117 117),(R Z5862 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z6737,Z2839,Z2839⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z5271,Z884,Z884⟩,⟨Z1928,(R Z5868 u127 127),Z1928,Z1928⟩,⟨(R (R Z2874 u117 117) u120 120),Z6751,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4576 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5396 u90 90) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6114,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),Z6895,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4827,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R Z5642 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2362 62),(R Z6386 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,(R Z7357 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1718,(R (R Z5765 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2623,(R Z6560 u28 28),Z2623,Z2623⟩,⟨Z3707,(R (R Z7714 u99 99) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4139 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z5299 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1973 u98 98),Z5978,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2947 57),Z6805,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4662 u56 56) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1158 71),(R (R Z5417 u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,Z6162,Z2160,Z2160⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨Z456,Z4863,Z456,Z456⟩,⟨(R Z1470 u30 30),Z5680,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2417,Z6430,Z2417,Z2417⟩,⟨Z3528,(R Z7518 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5156 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1819,Z1819⟩,⟨Z2670,(R (R Z6604 u98 98) u99 99),Z2670,Z2670⟩,⟨Z3756,(R Z7760 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R (R Z5339 u90 90) u127 127),Z1030,Z1030⟩,⟨(R u71 Z2012 71),Z6012,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6834,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1199,Z5549,Z1199,Z1199⟩,⟨Z2255,(R Z6218 u108 108),Z2255,Z2255⟩,⟨Z3359,(R Z7088 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z522 91),Z4892,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1569,Z5710,Z1569,Z1569⟩,⟨(R (R Z2480 u16 16) u64 64),Z6476,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3593,(R Z7584 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1836,(R Z5828 u117 117),Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6652 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3789,(R (R Z7814 u98 98) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4431,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1077,Z1077⟩,⟨Z2071,Z6052,Z2071,Z2071⟩,⟨(R Z3123 u108 108),Z6869,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),Z4774,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5586 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2319,Z6350,Z2319,Z2319⟩,⟨Z3420,(R Z7168 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z5069 u84 84) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1638 80),Z5736,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2576,Z6514,Z2576,Z2576⟩,⟨Z3641,(R Z7647 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5232 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z5848 u117 117),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6710,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5276 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1942,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1942,Z1942⟩,⟨(R u57 Z2933 57),Z6768,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5404 u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),Z6124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z6899,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4839,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5650 u56 56) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u126 Z2382 126),Z6406,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5128 u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1726,Z5769,Z1726,Z1726⟩,⟨Z2634,(R Z6572 u98 98),Z2634,Z2634⟩,⟨Z3713,(R (R Z7737 u28 28) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R (R Z5304 u56 56) u120 120),Z974,Z974⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6813,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4682 u56 56) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1167 71),Z5527,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u108 108),Z6178,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3323,Z6990,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z467 78),(R Z4867 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1485,(R Z5689 u117 117),Z1485,Z1485⟩,⟨(R u107 Z2428 107),Z6440,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3545,(R (R Z7524 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1823,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1823,Z1823⟩,⟨Z2680,(R Z6620 u98 98),Z2680,Z2680⟩,⟨Z3760,(R (R Z7764 u28 28) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5352 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z6022,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4724 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),(R (R Z5563 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3376,Z7113,Z3376,Z3376⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1581,Z5715,Z1581,Z1581⟩,⟨(R u80 Z2500 80),Z6486,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3610,(R (R Z7590 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨Z2729,Z6666,Z2729,Z2729⟩,⟨Z3801,(R Z7844 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z161,Z4475,Z161,Z161⟩,⟨(R Z1098 u30 30),(R Z5375 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2080 u120 120),Z6060,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6880 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4783 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R Z5605 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6358,Z2334,Z2334⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z586,(R (R Z5078 u84 84) u90 90),Z586,Z586⟩,⟨(R u80 Z1649 80),(R (R Z5744 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2585,Z6524,Z2585,Z2585⟩,⟨Z3647,(R Z7683 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5255 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5852 u127 127),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z6719,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5288 u117 117),Z917,Z917⟩,⟨Z1949,Z5954,Z1949,Z1949⟩,⟨(R u57 Z2939 57),(R Z6796 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4637 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2141,(R Z6132 u28 28),Z2141,Z2141⟩,⟨(R Z3232 u64 64),Z6923,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4852,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1426 91),(R (R Z5660 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6411 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3509,Z7499,Z3509,Z3509⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5144 u84 84) u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1735,(R Z5773 u127 127),Z1735,Z1735⟩,⟨Z2652,Z6584,Z2652,Z2652⟩,⟨Z3733,(R (R Z7747 u28 28) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,Z4197,Z35,Z35⟩,⟨Z982,(R (R Z5309 u117 117) u127 127),Z982,Z982⟩,⟨(R u7 Z1987 7),Z5994,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6817,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4688,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5537,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2228 107),Z6190,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z484 78),Z4881,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1497 u94 94),(R (R Z5695 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 Z2438 107),Z6452,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3563,(R (R Z7539 u98 98) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z5819 u117 117),Z1827,Z1827⟩,⟨(R Z2689 u56 56),(R Z6632 u99 99),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3775,(R Z7787 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4383,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1054,(R (R Z5359 u90 90) u117 117),Z1054,Z1054⟩,⟨(R Z2053 u56 56),Z6029,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3092 u64 64),(R Z6852 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4752 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5574 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2264 u43 43),Z6260,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3384,(R Z7150 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z555,(R Z4903 u127 127),Z555,Z555⟩,⟨(R u91 Z1590 91),(R Z5728 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2512 57),(R Z6496 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5204 u90 90) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2740,Z6680,Z2740,Z2740⟩,Z3808⟩⟩,⟨⟨⟨Z165,Z4524,Z165,Z165⟩,⟨Z1105,(R Z5380 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R Z6076 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z6887,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4795 u90 90) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),Z5626,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2344,(R Z6364 u28 28),Z2344,Z2344⟩,⟨Z3434,(R Z7252 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z615,(R (R Z5086 u84 84) u90 90),Z615,Z615⟩,⟨(R Z1654 u94 94),(R Z5748 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2607 u98 98),(R Z6536 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3663,(R Z7692 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z859,Z5261,Z859,Z859⟩,⟨(R Z1920 u117 117),(R (R Z5859 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6726,Z2825,Z2825⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4036 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R Z5294 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1960,Z5966,Z1960,Z1960⟩,⟨(R u57 Z2943 57),Z6801,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4645 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6152,Z2151,Z2151⟩,⟨(R u126 Z3302 126),Z6931,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4857,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5668 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2401,(R Z6420 u98 98),Z2401,Z2401⟩,⟨Z3521,(R Z7512 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5151 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1789 u43 43),(R Z5778 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2664 u99 99) u123 123),Z6594,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3739,(R (R Z7753 u28 28) u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z992 u28 28),(R Z5330 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),(R Z6002 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6829 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4700 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1183,Z5543,Z1183,Z1183⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),Z6200,(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3352,Z7039,Z3352,Z3352⟩⟩,⟨⟨(R Z515 u43 43),Z4887,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R (R Z5705 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2459,(R Z6464 u98 98),Z2459,Z2459⟩,⟨Z3569,Z7566,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,Z5823,Z1832,Z1832⟩,⟨Z2700,(R Z6642 u99 99),Z2700,Z2700⟩,⟨Z3782,(R (R Z7800 u98 98) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5363 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2058,Z6040,Z2058,Z2058⟩,⟨Z3115,(R (R Z6859 u98 98) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z332 71),(R Z4762 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5582 u117 117),Z1235,Z1235⟩,⟨Z2310,Z6276,Z2310,Z2310⟩,⟨Z3390,(R Z7163 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5063 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5732,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6504 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7628 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),Z5224,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R (R Z5844 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2745,(R Z6698 u108 108),Z2745,Z2745⟩,Z3824⟩⟩,⟨⟨⟨Z185,(R Z4549 u127 127),Z185,Z185⟩,⟨Z1114,(R Z5392 u90 90),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6092,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6891 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4819,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1372 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2351 62),(R Z6376 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z7284,Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z5107 u84 84),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5752 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u98 98),(R Z6548 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3689,(R (R Z7705 u98 98) u99 99),Z3689,Z3689⟩⟩,⟨⟨Z875,Z5266,Z875,Z875⟩,⟨Z1924,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z6743,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,Z5272,Z885,Z885⟩,⟨Z1929,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1929,Z1929⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6753,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4577 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6116,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),Z6896,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4832,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R (R Z5644 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2365 62),Z6394,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3489,Z7365,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5114 u84 84) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1720,Z5766,Z1720,Z1720⟩,⟨Z2630,(R Z6562 u28 28),Z2630,Z2630⟩,⟨Z3708,(R Z7728 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4171 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5300 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z5980,Z1974,Z1974⟩,⟨(R u57 Z2948 57),Z6807,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4663 u56 56) u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1161 71),Z5513,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z6164,Z2161,Z2161⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩,⟨⟨(R Z461 u14 14),(R Z4864 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R (R Z5684 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2423 u43 43),Z6432,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,Z7520,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),(R Z5165 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z5784 u117 117),Z1820,Z1820⟩,⟨Z2674,(R Z6612 u98 98),Z2674,Z2674⟩,⟨Z3757,(R Z7761 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4251 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5346 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z6014 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4716 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5550 u127 127),Z1203,Z1203⟩,⟨Z2256,Z6224,Z2256,Z2256⟩,⟨Z3372,Z7090,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z523 107),(R Z4893 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1574 u27 27),Z5711,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u80 Z2489 80),(R Z6478 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z5186 u84 84) u127 127),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1837,(R (R Z5829 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2718 u84 84) u120 120),Z6656,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3794,(R (R Z7823 u99 99) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4458 u56 56) u120 120),Z141,Z141⟩,⟨Z1079,(R Z5371 u90 90),Z1079,Z1079⟩,⟨Z2074,Z6054,Z2074,Z2074⟩,⟨Z3124,(R Z6874 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),Z4778,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5595 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2320,Z6352,Z2320,Z2320⟩,⟨Z3422,Z7202,Z3422,Z3422⟩⟩,⟨⟨Z580,(R (R (R Z5070 u56 56) u84 84) u120 120),Z580,Z580⟩,⟨(R u80 Z1640 80),(R Z5737 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2581,Z6516,Z2581,Z2581⟩,⟨Z3642,(R (R Z7660 u98 98) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R Z5234 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R (R Z5849 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6713,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5285,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1943,Z5918,Z1943,Z1943⟩,⟨(R u57 Z2935 57),Z6793,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4624,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6900,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4842,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6408,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1729,(R Z5770 u117 117),Z1729,Z1729⟩,⟨Z2635,(R Z6574 u99 99),Z2635,Z2635⟩,⟨Z3715,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z5305,Z976,Z976⟩,⟨(R u7 Z1981 7),Z5988,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z6814 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R (R Z4683 u56 56) u120 120),Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z5529 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6180,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3326,(R Z6995 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z473 78),Z4876,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1487,(R (R Z5690 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2429,Z6442,Z2429,Z2429⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5171 u84 84) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1824,(R Z5788 u127 127),Z1824,Z1824⟩,⟨Z2681,(R Z6622 u98 98),Z2681,Z2681⟩,⟨Z3762,(R (R Z7765 u28 28) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4311 u90 90) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R Z5353 u90 90),Z1049,Z1049⟩,⟨Z2030,Z6024,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z6843 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4725 u56 56) u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5565 u127 127),Z1210,Z1210⟩,⟨Z2260,Z6248,Z2260,Z2260⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩,⟨⟨Z546,(R (R Z4900 u117 117) u127 127),Z546,Z546⟩,⟨Z1582,(R Z5716 u127 127),Z1582,Z1582⟩,⟨(R Z2501 u108 108),Z6488,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3611,(R Z7591 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),(R Z5833 u117 117),(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨Z2732,Z6669,Z2732,Z2732⟩,⟨Z3803,(R Z7849 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4502 u56 56) u120 120),Z162,Z162⟩,⟨(R Z1101 u30 30),(R Z5376 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),(R Z6062 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6883,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4789 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,Z5606,Z1296,Z1296⟩,⟨Z2336,Z6359,Z2336,Z2336⟩,⟨Z3428,(R Z7238 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z5080 u84 84) u90 90),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1650,Z5745,Z1650,Z1650⟩,⟨Z2586,Z6526,Z2586,Z2586⟩,⟨Z3649,(R Z7688 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),(R Z5257 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,(R (R Z5854 u56 56) u120 120),Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z6720,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4028,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R (R Z5289 u56 56) u120 120),Z921,Z921⟩,⟨Z1952,Z5956,Z1952,Z1952⟩,⟨(R u57 Z2940 57),(R Z6798 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4639 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5410 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R Z3233 u64 64),(R Z6925 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4853,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1427 91),Z5664,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2391 126),(R Z6412 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3512,Z7500,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1736,(R Z5775 u117 117),Z1736,Z1736⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z6586 u108 108),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3735,(R (R Z7749 u28 28) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4199,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R (R Z5310 u56 56) u120 120),Z983,Z983⟩,⟨(R u7 Z1990 7),Z5996,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6818,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4696 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5538 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),Z6192,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3337,(R Z7016 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u90 90),Z4883,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1498 u94 94),(R (R Z5699 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2440 107),(R Z6456 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3564,(R (R Z7542 u98 98) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,(R (R Z5820 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2691 u56 56),(R Z6636 u99 99),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3776,(R Z7792 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,Z4390,Z88,Z88⟩,⟨Z1060,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1060,Z1060⟩,⟨(R Z2055 u56 56),Z6030,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6856 u98 98) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4754 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5577 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2266 u43 43),(R Z6264 u98 98),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3385,(R Z7153 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z561,(R Z5059 u84 84),Z561,Z561⟩,⟨(R u91 Z1591 91),(R (R Z5729 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2518 57),Z6498,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7595 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z809 80),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5837 u127 127),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2741,Z6682,Z2741,Z2741⟩,Z3809⟩⟩,⟨⟨⟨Z166,Z4528,Z166,Z166⟩,⟨Z1108,(R (R Z5381 u90 90) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6080,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3182 62),Z6888,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5628 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2345,Z6368,Z2345,Z2345⟩,⟨Z3437,(R (R Z7253 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,(R (R Z5749 u117 117) u127 127),Z1659,Z1659⟩,⟨Z2608,(R (R Z6538 u28 28) u98 98),Z2608,Z2608⟩,⟨Z3665,(R (R Z7693 u28 28) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z864,Z5262,Z864,Z864⟩,⟨(R Z1921 u117 117),(R (R Z5860 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6734,Z2836,Z2836⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4038 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),(R (R Z5295 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨(R u57 Z2944 57),(R Z6802 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4646 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1146 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2154,(R Z6154 u108 108),Z2154,Z2154⟩,⟨(R u126 Z3303 126),Z6954,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R Z4858 u127 127),Z436,Z436⟩,⟨Z1447,(R (R Z5669 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2404,(R Z6422 u99 99),Z2404,Z2404⟩,⟨Z3522,(R Z7514 u98 98),Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z5152 u84 84),Z705,Z705⟩,⟨(R Z1790 u43 43),(R Z5779 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6596,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3741,(R Z7754 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z996 u28 28),(R Z5333 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1996 7),(R Z6004 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6831 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4707 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,Z5544,Z1187,Z1187⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z6208 u99 99),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3353,Z7040,Z3353,Z3353⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4888 u127 127),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1562,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1562,Z1562⟩,⟨(R Z2475 u64 64),(R Z6466 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R Z5181 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R Z5824 u117 117),Z1833,Z1833⟩,⟨Z2706,(R Z6644 u99 99),Z2706,Z2706⟩,⟨Z3783,(R (R Z7808 u98 98) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4409 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5365 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2061,Z6046,Z2061,Z2061⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6862 u98 98),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z5583 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R Z6280 u108 108),Z2313,Z2313⟩,⟨Z3412,Z7164,Z3412,Z3412⟩⟩,⟨⟨Z574,(R Z5065 u84 84),Z574,Z574⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5733,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6506 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7632,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z819 1),Z5225,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,Z5845,Z1888,Z1888⟩,⟨Z2772,(R Z6700 u108 108),Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4559,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1115,(R (R Z5393 u90 90) u117 117),Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z6094,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z6892,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4820,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1373 91),Z5636,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2354 62),Z6380,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z626 78),(R Z5108 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1703 65),Z5761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6550 u28 28),Z2613,Z2613⟩,⟨Z3690,(R Z7707 u98 98),Z3690,Z3690⟩⟩,⟨⟨Z877,(R Z5267 u127 127),Z877,Z877⟩,⟨Z1925,(R (R Z5865 u117 117) u127 127),Z1925,Z1925⟩,⟨(R Z2850 u56 56),(R Z6744 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36181 ok36181)
