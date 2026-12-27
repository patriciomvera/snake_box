import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35229 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424615) (lf 12348883032) (lf 155653)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 119855223881782) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 1130514568285077542) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 15301927012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123788) (lf 123151745204264) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972369477) (lf 8265123241897275113548) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1130534361910591562) (lf 2007157) (lf 2007157))) (node (node (lf 116558434312338) (lf 1026937269984591883) (lf 116558434312338) (lf 116558434312338)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1053967665586847844) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 74772696924168) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 12482723880) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 981896874993221684) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 101165807829024) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3424627) (lf 999906875724726340) (lf 1597575)) (node (lf 57727112241189) (lf 14228111444) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 8633941019886220738618) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 1130525563669954602) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695889) (lf 116553870016523) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1116998268757737512) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 8265123246295321624660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 6051198663690790535176) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233367) (lf 102264782405656) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227823600260169882) (lf 918828890439909420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 138001058430984) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 6125057699778824273932) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808763408) (lf 116559775957036) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747289283) (lf 1053962166686400564) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1130507970409906202) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 792723700276658212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1053944575842664506) (lf 6376005711) (lf 6376005711)) (node (lf 1949872) (lf 16443179096) (lf 1949872) (lf 1949872))) (node (node (lf 3288604689) (lf 112155286732811) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 119855223881768) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 9150621005030519259220) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 738665111585325064) (lf 2056427) (lf 2056427))) (node (node (lf 720660063086346376) (lf 7822194189957278826520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691405487) (lf 8634085127377715462188) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070879) (lf 1130488178260787212) (lf 14967070879) (lf 14967070879)) (node (lf 3277079) (lf 828759098391920660) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 15435874356) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 136347898544180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846534) (lf 1130507970812559392) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195211) (lf 101166210547750) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 1105972) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 3624304680) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502292496) (lf 8634085138372831739968) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 138001863278660) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 918836583665713163) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 954857684640104492) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 9150639022727563657306) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058959936684220) (lf 101164197216264) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 120409073868947) (lf 837753102030815256) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 128649974431796) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095008) (lf 1130485979774369812) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260711) (lf 8781505945485701529622) (lf 3260711) (lf 3260711))) (node (node (lf 55528894275619) (lf 112162668904506) (lf 55528894275619) (lf 55528894275619)) (node (lf 7046995977) (lf 1116998268757737526) (lf 7046995977) (lf 7046995977)) (node (lf 1925227) (lf 1130507971080994852) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 999903583229689918) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 891817185730150462) (lf 155659)) (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 1117015860944044086) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 1130525563401519142) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112711552868493) (lf 15704342539) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 136347495350312) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076821) (lf 8412724216084984234060) (lf 51133264076821) (lf 51133264076821)) (node (lf 958517) (lf 16442523728) (lf 958517) (lf 958517))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 837764097147093036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 138002266234954) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 666609716033650700) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 14630469672) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 1117004865827602484) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130514567211335702) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 855771895499833376) (lf 3473717) (lf 3473717)))) (node (node (node (lf 873787397950718084) (lf 3408249) (lf 108858631127110) (lf 873787397950718084)) (node (lf 26940786647049) (lf 128657491050586) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 9150503897146556252218) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 1130512369932877872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 8456044555) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1008918473160097832) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 9150566961834990714964) (lf 14161600663) (lf 14161600663)) (node (lf 1693419988264583272) (lf 666607518621007880) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48929945329673) (lf 119856968712216) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565801365676) (lf 8486457131592242069548) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825498701903) (lf 1103490769484300296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954585) (lf 126455380754476) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 1035951066443415604) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788124324) (lf 137999044706330) (lf 134155788124324) (lf 134155788124324)) (node (lf 3350935) (lf 101166076461092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 15704506474) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 9150503900445091135552) (lf 7449731147) (lf 7449731147)) (node (lf 958515) (lf 1130511271360757822) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 123154362794036) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 1117015860944044072) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865689) (lf 1117009264277127252) (lf 66526426865689) (lf 66526426865689)) (node (lf 958573) (lf 7305658325498614562824) (lf 958573) (lf 958573))) (node (node (lf 828750302635262088) (lf 837753097467363352) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105565935583390) (lf 8634103141776224976940) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690051105) (lf 1130494775330652172) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244315) (lf 101165002588180) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 12482723894) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 981886979388424246) (lf 4765294601) (lf 4765294601)) (node (lf 1108016365720617126) (lf 137999447359520) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457357) (lf 855785095679164458) (lf 3457357) (lf 3457357)))) (node (node (node (lf 684626317392527492) (lf 12482723847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786243596) (lf 116553870114856) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107586627) (lf 1026926276613275712) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 1130534361507938372) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1008908577555300359) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1035922479140732972) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 8634103170363527299168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 855758701360300040) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119859250946194) (lf 8265096191712208519192) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115288670369) (lf 981886979388424244) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589652128) (lf 1103486372243030036) (lf 140752589652128) (lf 140752589652128)) (node (lf 3244331) (lf 738675008263716890) (lf 3244331) (lf 3244331))) (node (node (lf 29140078338053) (lf 125356808634426) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047159817) (lf 1053954470104891446) (lf 7047159817) (lf 7047159817)) (node (lf 59930565173291) (lf 134701180911652) (lf 59930565173291) (lf 59930565173291)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3178861) (lf 1071961172301447230) (lf 548899)) (node (lf 88859811120685952352403462) (lf 136353133035596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398221003) (lf 125352782102582) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742765) (lf 1130500274902138922) (lf 7315742765) (lf 7315742765))) (node (node (lf 918828891648401540) (lf 1106046) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 954865381221548072) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 8486529206778466173004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 138003608223832) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 1053965467167572064) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 8412580083304722071596) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820749) (lf 1130485978969063432) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 15704342568) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 1026937269984591924) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 137998776467478) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 882793493800976416) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 122052770775120) (lf 2483101701)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 8634058113476532584506) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 1130525564072607792) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 837764092583575563) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1008922871206674472) (lf 1450033) (lf 1450033)) (node (lf 16577519767) (lf 8634085149367948017748) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315284664) (lf 7305604282303086018568) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462613) (lf 128653061865496) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 8265123224305089069100) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 137997836746760) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 828744804740546580) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454609) (lf 442420) (lf 123708011454609) (lf 123708011454609)) (node (lf 954875284410613892) (lf 1035953265466703924) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616103) (lf 1130534358689366042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 891802893152731172) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 1053944578930204834) (lf 864785690750451752) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893198023) (lf 8486457142587358347328) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 138001460625470) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 105557411676171) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 125352782102568) (lf 3959857203) (lf 3959857203)) (node (lf 8120901657) (lf 9150593986731289870426) (lf 8120901657) (lf 8120901657)) (node (lf 2056413) (lf 7305676339897124077576) (lf 2056413) (lf 2056413))) (node (node (lf 10404224882845061103626) (lf 837753097467379736) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 53332555800609) (lf 1130512367516958732) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 891794097059708948) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 14630469686) (lf 11476983971) (lf 11476983971)) (node (lf 7047159879) (lf 1116994970222805046) (lf 7047159879) (lf 7047159879)) (node (lf 57731273498665) (lf 134700912672800) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 855785096081817648) (lf 3391829) (lf 3391829)))) (node (node (node (lf 83572548509830) (lf 13690830859) (lf 83572548509830) (lf 83572548509830)) (node (lf 103915460059301) (lf 126450682724392) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 1116998269160849472) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 1130525565549002822) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 1053944574500093959) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 837764092583657516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 9150621011627589025888) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 882780299661443080) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846487) (lf 8412724187497681911832) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 1116994970222805044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 137998642053140) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 101165405372442) (lf 3375405) (lf 3375405))) (node (node (lf 125905692565667) (lf 12483280954) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1026937269984591926) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 137999715991588) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 108863999836230) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 891820484265033796) (lf 1335429)) (node (lf 126455515504774) (lf 125358553464916) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921925) (lf 136347898544182) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 1130512369530224682) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81605370723245044590002182) (lf 102258474024967) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 102263037575208) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 9150621000632472748108) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 1130534363252768862) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 10200875032) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029098) (lf 8265060173910305767468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 693631313797922828) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 11543167020) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 116556688949300) (lf 5704884293) (lf 5704884293)) (node (lf 107598678076773038304280612) (lf 1130494776270176282) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 7231871364596804927524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 126459138850916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120960037978252) (lf 1008908579568877626) (lf 120960037978252) (lf 120960037978252)) (node (lf 1076488969238724782) (lf 138001461477438) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 116556688949288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254024700054) (lf 8634103163766457532500) (lf 135254024700054) (lf 135254024700054)) (node (lf 1040507) (lf 7305631303900850290696) (lf 1040507) (lf 1040507))) (node (node (lf 101715631349909) (lf 83566373699608) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672799) (lf 9150566939844758159404) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195679) (lf 137997836943368) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 828752501322055700) (lf 3277077) (lf 3277077))) (node (node (lf 1008911880453079184) (lf 14227767348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 1117019159478976564) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1130496975696117792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 792724800862027814) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1026915279751708712) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8486484164185122619456) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 138001460822078) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 123154362794038) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 136347898544168) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278171) (lf 1026940570264436826) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105533) (lf 792708308187611144) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 83571339870232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 105557411676212) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 1103503963892465676) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178789) (lf 828750302432985110) (lf 3178789) (lf 3178789))) (node (node (lf 15235113123) (lf 15704342582) (lf 15235113123) (lf 15235113123)) (node (lf 7047094341) (lf 1008911876090232886) (lf 7047094341) (lf 7047094341)) (node (lf 8121032805) (lf 1130496975964553252) (lf 8121032805) (lf 8121032805)) (node (lf 3539285) (lf 891817192172601406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 102258474139688) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 8486457149184428113996) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 138002265931850) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645284720658) (lf 1026932871938015243) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 136352328261784) (lf 981879282806997036) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 1117015861346893920) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 891787498916200456) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 1116976278928293912) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1026926274868150324) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 1130491477466808342) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 855785095008075808) (lf 3178801) (lf 3178801))) (node (node (lf 1026915284114751620) (lf 123158187999296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 116556688949302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288167125515646877738) (lf 138001058676774) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457381) (lf 111063023157322) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 122058139566174) (lf 286725)) (node (lf 30239321546787) (lf 12885934144) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410282221763) (lf 1026943867054456886) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 134701315129382) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887797121270128132100) (lf 15301640203) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 846771849111306380) (lf 125351036895272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369429) (lf 8412697194487219961932) (lf 48933972369429) (lf 48933972369429)) (node (lf 991349) (lf 16442392656) (lf 991349) (lf 991349))) (node (node (lf 116558232961156) (lf 1053958870097805396) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 8412553061706957799468) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 1117018060370149476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 74773770665992) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 12885426216) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 1008918473160097844) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 101165807894560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3506547) (lf 107759119564868) (lf 1335443)) (node (lf 26940786663433) (lf 123159932829786) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 9150449853951027707962) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324271) (lf 138000118644778) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302663) (lf 119852807553035) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 105561572507688) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653250196) (lf 8412697198885266473044) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023655) (lf 828743704423596040) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 105563317338136) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559227) (lf 8043735273822407524396) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034767) (lf 1130507969201946632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 738667311682322444) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884619280) (lf 119858310889516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 1117012562409111604) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370116) (lf 1130511268944838682) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244351) (lf 792723701350400036) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 1116994970625966138) (lf 7449747535) (lf 7449747535)) (node (lf 17181819056) (lf 138003608961118) (lf 17181819056) (lf 17181819056))) (node (node (lf 5436088337) (lf 116557292929076) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1026943867054456872) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 1035944470984310868) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056411) (lf 738665112659066888) (lf 2056411) (lf 2056411))) (node (node (lf 828750302635278484) (lf 8264916047727113371672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115691405471) (lf 9150593961442522431532) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 1103469879031496716) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 855785094202769428) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 15704342580) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 864793387331960886) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720846502) (lf 1130512368859136032) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293515) (lf 101166210678822) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751602697) (lf 425995) (lf 2751602697) (lf 2751602697)) (node (lf 11068262641749675245580) (lf 102258474123304) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 134703328460868) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 981879282806980652) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961290) (lf 1053962168028708954) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826975227999) (lf 101164197281800) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102265185853586) (lf 8265006119719660945432) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115557171377) (lf 136347495350324) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564941984) (lf 1103469879568367636) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309863) (lf 828750302701420570) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159889) (lf 105561572507702) (lf 7047159889) (lf 7047159889)) (node (lf 61030211084387) (lf 1130511269615927332) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490139) (lf 104465953521726) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 909831584239665214) (lf 286731)) (node (lf 88859811084653856798556166) (lf 125358016593996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 123153758814262) (lf 129207314768067) (lf 129207314768067)) (node (lf 1126029114627145898) (lf 134701315325990) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 112711552835717) (lf 16643981319) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 8456159272) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 8634085144969901506636) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 16845176912) (lf 2040053) (lf 2040053))) (node (node (lf 10256524826167014998022) (lf 119855828156506) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 7822284272944942678060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 138003608412254) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 666609716570521612) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 15033172008) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 112158642372660) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520133) (lf 134700241387542) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506485) (lf 855771896036704288) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3424633) (lf 108858631192646) (lf 1089541)) (node (lf 57727649128485) (lf 136354072559706) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793849541) (lf 8265096210403906191418) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584176538181550126) (lf 1130514568956166192) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 94561490010123) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1026932871938015272) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 981901275455766612) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264583256) (lf 828744803935240200) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48930482233353) (lf 123155503644696) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 8634031084182186917932) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1130512367248523272) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 101164465651724) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454623) (lf 128654404042796) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 1053965465221333044) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 137999044771866) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 16644030584) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989319) (lf 8043735284817523802176) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 1130512370872401982) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 125351036878859) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 123153758814248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967257) (lf 8412724223781565628506) (lf 8120967257) (lf 8120967257)) (node (lf 893021) (lf 747672310840082440) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1008889885857579032) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 9150611975841031946284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 1130496974353940492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 999900282278887444) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 12885426230) (lf 11476967587) (lf 11476967587)) (node (lf 5973352519) (lf 1008908577555300406) (lf 5973352519) (lf 5973352519)) (node (lf 9076870067985174806694) (lf 134700912541728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 101166478983210) (lf 3490125) (lf 3490125)))) (node (node (node (lf 684626317392527492) (lf 12482723851) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 119852807651368) (lf 97318390292645) (lf 97318390292645)) (node (lf 12470404363979179180050) (lf 9150620994035402981440) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056439) (lf 1130514570432561222) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1008908577555300363) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 1053936877918650412) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350219) (lf 9150612004428334268512) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902398014) (lf 855758701897170952) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 981886983952621714) (lf 8412670144302153367576) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 141300197695665) (lf 1008908577555300404) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 1130507970007253012) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715))) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532535098593280008) (lf 1117004865827602486) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 59930564976683) (lf 134701180977188) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408225) (lf 107764488208452) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 999903577189843006) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 13691240524) (lf 95668720124038) (lf 95668720124038)) (node (lf 1053962173263995074) (lf 1117019159478976566) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7315693645) (lf 138001058709546) (lf 7315693645) (lf 7315693645))) (node (node (lf 112161729912964) (lf 1032203) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243499) (lf 1008908577555300392) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 8634103159368411021388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 16442523736) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 1117015861950873696) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 9150449846254446313516) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1130488177992351752) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 828747003226963980) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 1035944469373550644) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1130534358420930582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 8191237162221244547104) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 130849266532432) (lf 1409392645)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (node (lf 120960038027460) (lf 981886981804605498) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 138000521297968) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 954857684640038919) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 1026937269984591912) (lf 35737416622121) (lf 35737416622121)) (node (lf 135254830104774) (lf 9150593983432754987092) (lf 135254830104774) (lf 135254830104774)) (node (lf 136905708437688) (lf 7453178234893030866952) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88520954929289) (lf 136349643374616) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148527) (lf 8412697176895033917484) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357382577569822) (lf 137997836812296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178773) (lf 828750302298767380) (lf 3178773) (lf 3178773))) (node (node (lf 864779649745617040) (lf 12482723892) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1026932878448541828) (lf 1053967664244621364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 1130493677161185312) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 90166933520420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 1053944579064422562) (lf 918828887084204072) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966972619) (lf 8634031095177303195712) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 138001460691006) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 112155286749195) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1117019159478976552) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 1008926171754922074) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 828759097586614280) (lf 2056381) (lf 2056381))) (node (node (lf 10404368998033136959498) (lf 864774695634255896) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 9150638997438796218412) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130514566540247052) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 999880487445594132) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 15033172022) (lf 12013854883) (lf 12013854883)) (node (lf 5973270537) (lf 102263037575222) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 137999447556128) (lf 8121032807) (lf 8121032807)) (node (lf 3424597) (lf 101166881636400) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 14228185172) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 128649974415400) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 8043735291414593568844) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 134703462809670) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 1053944576446644282) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184537) (lf 864785690750533676) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 1035951068054077536) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 882780300735184904) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228128799) (lf 9150593950447406153752) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 954868679756480564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024067) (lf 1103503964429336596) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 84669375381530) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 112163071557696) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1035944469373550646) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609034) (lf 1130534359360454692) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 108864000032838) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 107758045757508) (lf 1597573)) (node (lf 1035923583015338118) (lf 126458065109076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 7822284280641524072506) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 102258474024971) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 981890277923356712) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364932) (lf 1035940072937799756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800631) (lf 138004682096744) (lf 8523800631) (lf 8523800631))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 8412634126500250615852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 8781343810401557757964) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293663) (lf 102266124582956) (lf 53330676293663) (lf 53330676293663)) (node (lf 6778626117) (lf 1008926169741606964) (lf 6778626117) (lf 6778626117)) (node (lf 107598678058756990325784612) (lf 1130496975293464602) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 747687704002871332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 128658162139236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1026922978078392378) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 138001998348358) (lf 17248936113) (lf 17248936113))) (node (node (lf 2214731785) (lf 9060139060) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1008926169741606952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830006422) (lf 9150611997831264501844) (lf 135254830006422) (lf 135254830006422)) (node (lf 1007723) (lf 6125057697579801018376) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 1026904284635398168) (lf 101715094446217) (lf 101715094446217)) (node (lf 96111964126363120197550110) (lf 981879285223211052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 1130534357481406472) (lf 15101321423) (lf 15101321423)) (node (lf 3162391) (lf 738671708118220820) (lf 3162391) (lf 3162391))) (node (node (lf 8265006124671624741008) (lf 14630469684) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 126452293746740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 1130500274231050272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 1116976279532273688) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 1035922479140667432) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 8634058116775067467840) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 1130534361105285182) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 125351036895243) (lf 1812127763) (lf 1812127763)) (node (lf 102266595197074) (lf 94561624293420) (lf 102266595197074) (lf 102266595197074)) (node (lf 51133398212635) (lf 8634112174264247173210) (lf 51133398212635) (lf 51133398212635)) (node (lf 2007261) (lf 855785093397463048) (lf 2007261) (lf 2007261))) (node (node (lf 102815008776339) (lf 7084387477402337886232) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691421873) (lf 119852807667764) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212065) (lf 1130525561656688652) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 855785094336987158) (lf 3227941) (lf 3227941))) (node (node (lf 8338730055520019054755) (lf 16643981366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436383241) (lf 1026926274868150326) (lf 5436383241) (lf 5436383241)) (node (lf 66527500738601) (lf 1130500274499485732) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359067) (lf 909831590682116158) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 15033171975) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 105557411676200) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 8634031101774372962380) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 138002265997386) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 1117004866834595916) (lf 117108257235091) (lf 117108257235091)) (node (lf 16644513944) (lf 1026915279751790636) (lf 16644513944) (lf 16644513944)) (node (lf 9224371956933029675210) (lf 9150621013826612281444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 891787499989942280) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 11543085096) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 1035933474257109044) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 882806692772347936) (lf 3211569) (lf 3211569))) (node (node (lf 125355399856260) (lf 125357211287616) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1008926169741606966) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176132714901618730) (lf 1130507971215212582) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506533) (lf 111063023288394) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 130854232637544) (lf 548869)) (node (lf 30239724216359) (lf 116561923440716) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 1035951066443415606) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126030764498763978) (lf 137999850012710) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 95117487743109) (lf 15435874315) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580074636) (lf 126450682740776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 9150566957436944203852) (lf 51132995625029) (lf 51132995625029)) (node (lf 958565) (lf 16845045840) (lf 958565) (lf 958565))) (node (node (lf 116558434312324) (lf 1117009264881107028) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909034) (lf 8633913990591875072044) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1117021358905032810) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 74773770731528) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 13690830888) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1026932871938015284) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1130511268676403222) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 999900283084193824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3252619) (lf 909835983359918150) (lf 1597587)) (node (lf 57727649128487) (lf 125358956118106) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 8412634134196832010298) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 1130534359763107882) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 123151745089547) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 954875276826345512) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 8486484175180238897236) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 7305577260705321746440) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 112160387203096) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107373) (lf 8265096202707324796972) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1103489669972656136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 855785093665898508) (lf 3293453) (lf 3293453))) (node (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182403) (lf 119855223881780) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370084) (lf 1130512368456482842) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277119) (lf 855785095276511268) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 15436071014) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 7822338327135587500096) (lf 5302214727) (lf 5302214727)) (node (lf 2097328) (lf 16443179112) (lf 2097328) (lf 2097328))) (node (node (lf 5436219409) (lf 116553870114827) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 1035951066443415592) (lf 12953460909) (lf 12953460909)) (node (lf 8120901717) (lf 9150639019429028773972) (lf 8120901717) (lf 8120901717)) (node (lf 2056379) (lf 6494001586253917896712) (lf 2056379) (lf 2056379))) (node (node (lf 828746454143238280) (lf 8412490000317058220056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864796144299262110) (lf 1008900882987483180) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 1130491476795719692) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 882806691967041556) (lf 3162395) (lf 3162395))) (node (node (lf 6644080675) (lf 16643981364) (lf 6644080675) (lf 6644080675)) (node (lf 5973270597) (lf 918836583665713206) (lf 5973270597) (lf 5973270597)) (node (lf 1071983720075411622) (lf 1130514567882424352) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342667) (lf 1071957877524906022) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 442375) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 105557411659816) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 1008911878103760960) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 1130525565414785092) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 981886982408585274) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 1008900880973856812) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961242) (lf 1117012562812010586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826438225983) (lf 101164197412872) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857371898002) (lf 864774699795087384) (lf 119857371898002) (lf 119857371898002)) (node (lf 106115557171361) (lf 8456159284) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564941984) (lf 1130491477332590612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162411) (lf 7453205266386399789082) (lf 3162411) (lf 3162411))) (node (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352457) (lf 1008918473160097846) (lf 5973352457) (lf 5973352457)) (node (lf 61030211084363) (lf 1130512369127571492) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211615) (lf 1071961177267748926) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 104459510874174) (lf 286739)) (node (lf 88859811120682653817520134) (lf 126457528238156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982156300482) (lf 1035953265466703926) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315742821) (lf 137999850209318) (lf 7315742821) (lf 7315742821))) (node (node (lf 94567664820356) (lf 16644104312) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228259887) (lf 864793387331960872) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 9150593979034708475980) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007269) (lf 138004682096720) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856673923078) (lf 1026943869403299936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105016045559963) (lf 8043645201829859950636) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321749) (lf 1130480481410842632) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 666609717644263436) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 15301640232) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 981901273039798324) (lf 14161600707) (lf 14161600707)) (node (lf 59930162520101) (lf 137998776270870) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 8191210140623480274976) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3449251) (lf 111057654448202) (lf 872488965)) (node (lf 57727112224777) (lf 14630764634) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 8265123232001670463546) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943847) (lf 138000521101360) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695919) (lf 94561624227851) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1053954470104891432) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 8412724220483030745172) (lf 14966907031) (lf 14966907031)) (node (lf 1693419988130267224) (lf 7305586267904576503816) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88520954929301) (lf 125354526933016) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 9150539918246993887276) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 1130514566271811592) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 101164465848332) (lf 3260687) (lf 3260687))) (node (node (lf 123705863905425) (lf 136350985551916) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 1117015860944044084) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616163) (lf 1130525562596212762) (lf 61029942616163) (lf 61029942616163)) (node (lf 3408193) (lf 882795693897973796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438178) (lf 94561490010152) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731143) (lf 8265096213702441074752) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 8456142859) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1035953265466703912) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 8486511200076538052698) (lf 6510288921) (lf 6510288921)) (node (lf 1711434936395595868) (lf 747672311913824264) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 50031738740763) (lf 1026904284635496472) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935485086) (lf 1026915281496997932) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018337) (lf 1130500272888872972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 101165002719252) (lf 3293467) (lf 3293467))) (node (node (lf 12013838499) (lf 13690830902) (lf 12013838499) (lf 12013838499)) (node (lf 7047094343) (lf 1026922976333217846) (lf 7047094343) (lf 7047094343)) (node (lf 66527500755045) (lf 1103503965234642976) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178833) (lf 101166479114282) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79174032212100) (lf 12886007872) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511147) (lf 123151745187880) (lf 103915728511147) (lf 103915728511147)) (node (lf 1745107) (lf 9150639008433912496192) (lf 1745107) (lf 1745107)) (node (lf 2023651) (lf 134703462613062) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1026922976333217799) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1116987273641361452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350171) (lf 1026943868799320160) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544365527102) (lf 7305793433487435923464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302559) (lf 9150539907251877609496) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 1035930175722176564) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 1130512368053829652) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7453277323980437848090) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275589) (lf 128655343566906) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 112158642372662) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 1130525563267301412) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 107764488273988) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8781650082664010203198) (lf 1106053)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 126452293746742) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315693613) (lf 1130507971483648042) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 3489988619) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 1026922976333217832) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 9150611993433217990732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 138004682096728) (lf 8121147495) (lf 8121147495))) (node (node (lf 711652314142883974) (lf 123154363039840) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 864785694911365164) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1130491476527284232) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 7231817308207136849932) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 1032232) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1053958868151468084) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 1130491477735243802) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 6494001601647080685604) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 122052770775128) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 136354475212896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120960038027404) (lf 8412724206189379584058) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911023) (lf 1130534360165761072) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 954857684640038923) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 1035944469373550632) (lf 35737416605737) (lf 35737416605737)) (node (lf 122059885166742) (lf 1008922873220038740) (lf 122059885166742) (lf 122059885166742)) (node (lf 140754200461496) (lf 693629116385280008) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715094462601) (lf 10201579544) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 8486484153190006341676) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 1130525561388253192) (lf 15101321435) (lf 15101321435)) (node (lf 3195157) (lf 720657309608706068) (lf 3195157) (lf 3195157))) (node (node (lf 1008894837821472912) (lf 12885426228) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276495052932) (lf 1117018059967332404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 1103473178908606496) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 828759099599880230) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 125353386082315) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 954857684640038952) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 9150539929242110165056) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 1103503967247908926) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 116553870131211) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 126452293746728) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 8634103167064992415834) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105589) (lf 7305703361494888349704) (lf 2105589) (lf 2105589))) (node (node (lf 10404369013426501148682) (lf 1008889885857595416) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 175926223028272) (lf 1053936879261270060) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 134699570298892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244321) (lf 81370840432660) (lf 3244321) (lf 3244321))) (node (node (lf 15235080355) (lf 15301640246) (lf 15235080355) (lf 15235080355)) (node (lf 7047012361) (lf 954868679756480566) (lf 7047012361) (lf 7047012361)) (node (lf 66527500754985) (lf 1130534359092019232) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 101166881767472) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 14227767307) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 136347495333928) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794259) (lf 8265096220299510841420) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 138001997692998) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122309) (lf 1053944574500093963) (lf 46732801122309) (lf 46732801122309)) (node (lf 12886417560) (lf 918828887084285996) (lf 12886417560) (lf 12886417560)) (node (lf 122610245066907) (lf 9150639026026098540640) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105569) (lf 7453376393276635529224) (lf 2105569) (lf 2105569))) (node (node (lf 6375612447) (lf 1008889887871205400) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 981890277923356724) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024035) (lf 1130488178931875862) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 828752502127362080) (lf 3457325) (lf 3457325))) (node (node (lf 94569074278532) (lf 116561118134336) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 1053958868151468086) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609002) (lf 1130496976098770982) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 1071965575314260038) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 999906875724660804) (lf 1204359)) (node (lf 26940786663461) (lf 128657088397396) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 8043645209526441345082) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 138000118448170) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 112155286634507) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364884) (lf 9150639015030982262860) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346069) (lf 10200973336) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 8633995055385167888428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 6051252709085342334988) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 105564659515436) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778691653) (lf 1026940568519524404) (lf 6778691653) (lf 6778691653)) (node (lf 107598678076771388835266596) (lf 1130500273828397082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 747687705076613156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 8634112156672061128762) (lf 5436465227) (lf 5436465227)) (node (lf 2097390) (lf 138002266783818) (lf 2097390) (lf 2097390))) (node (node (lf 3288473609) (lf 3624304651) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1053962166686400552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568218308758) (lf 1026937271729553492) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007707) (lf 6493992579054663139336) (lf 1007707) (lf 1007707))) (node (node (lf 101715631349897) (lf 774702702281457688) (lf 101715631349897) (lf 101715631349897)) (node (lf 96114251527134608856825886) (lf 8412724198492798189612) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321375) (lf 1103463281961631756) (lf 15101321375) (lf 15101321375)) (node (lf 3211543) (lf 738671709728833556) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880453030032) (lf 15033172020) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503777987) (lf 1117021358502264884) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 138001058627616) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457353) (lf 891813892429758502) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1116987273641295912) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 981890280339488832) (lf 6510223437) (lf 6510223437)) (node (lf 679987) (lf 1130512371275055172) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 8456159243) (lf 5570256915) (lf 5570256915)) (node (lf 29140480991253) (lf 864785690750517292) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905947) (lf 9150621008329054142554) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007229) (lf 882806691161735176) (lf 2007229) (lf 2007229))) (node (node (lf 120407194820755) (lf 7527109335172172431384) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 123151745204276) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 137998105378828) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162407) (lf 101165136805910) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1032246) (lf 1351717) (lf 1351717)) (node (lf 7047159877) (lf 1035933474257109046) (lf 7047159877) (lf 7047159877)) (node (lf 7047258153) (lf 134702523777060) (lf 7047258153) (lf 7047258153)) (node (lf 3391835) (lf 104465953325118) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9887652990688889487364) (lf 15033491552) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 112155286749224) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 9150539935839179931724) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 117108257235077) (lf 117108257235077)) (node (lf 136352328261784) (lf 94566456148012) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675162) (lf 1035953267077333092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8781541966586139164680) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 426024) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1116998268757737524) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 891813892027105312) (lf 3244337) (lf 3244337))) (node (node (lf 1026915284114751620) (lf 126456722931776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1053962166686400566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 1130511269750145062) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539301) (lf 12348751952) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286727) (lf 3359083) (lf 891817185193279550) (lf 286727)) (node (lf 56628540153895) (lf 119860458373196) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 1053965465221333046) (lf 129207314784459) (lf 129207314784459)) (node (lf 1126030764498763946) (lf 137999850078246) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 112709673787525) (lf 15704580202) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 128649974431784) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 981896877409255500) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 138003608223824) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 116556688949259) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 9150422824656682041388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 138001460928574) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 999873891047030792) (lf 3293443) (lf 3293443))) (node (node (lf 12819112095) (lf 14227767336) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1053954470104891444) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 1130512368188047382) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 101165808025632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3375481) (lf 108857557385286) (lf 1597603)) (node (lf 57727112241161) (lf 126458467762266) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 8633995063081749282874) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291503) (lf 1130507971886301232) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 981896874993221672) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 8634058127770183745620) (lf 14967005335) (lf 14967005335)) (node (lf 13872496543863466164312) (lf 666607517010395144) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233365) (lf 116558433779736) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559213) (lf 8412670155297269645356) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034719) (lf 1130511267736879112) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910169) (lf 125355869110316) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377247941) (lf 1026943867054456884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 1130514567479771162) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 999900283352629284) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 8412634137495366893632) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 12349038696) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 119852807651339) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1053965465221333032) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 1053958869493825620) (lf 5973385241) (lf 5973385241)) (node (lf 1007725) (lf 828753600028393480) (lf 1007725) (lf 1007725))) (node (node (lf 828750302635278472) (lf 9150359763266782461976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105565935583406) (lf 8486529189186280128556) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332690051161) (lf 1130493675819008012) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195163) (lf 101165002522644) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 1032244) (lf 2886000675) (lf 2886000675)) (node (lf 7047012421) (lf 954865381221548086) (lf 7047012421) (lf 7047012421)) (node (lf 1108012517094375590) (lf 134700912476192) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391821) (lf 8781505954281794551846) (lf 3391821) (lf 3391821)))) (node (node (node (lf 84122371432581) (lf 442379) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532857727317475340) (lf 112155286732840) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933443) (lf 9150611986836148224064) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 134703328591940) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 1026915279751774252) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357895706) (lf 8486529217773582450784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529118) (lf 7305766411889671651336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119859250970779) (lf 9150503878454858579992) (lf 119859250970779) (lf 119859250970779)) (node (lf 106115557105825) (lf 864793387331960884) (lf 106115557105825) (lf 106115557105825)) (node (lf 140752589668512) (lf 1103473178103300116) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195179) (lf 738675006653104154) (lf 3195179) (lf 3195179))) (node (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094281) (lf 1026932871938015286) (lf 7047094281) (lf 7047094281)) (node (lf 61030211084331) (lf 1130514568150859812) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 891820490707484740) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 999903577189777470) (lf 548883)) (node (lf 88859811120685952419553286) (lf 128656551526476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053955576194228418) (lf 1053967664244621366) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7315742797) (lf 1130534359494672422) (lf 7315742797) (lf 7315742797))) (node (node (lf 112159850864772) (lf 16643981323) (lf 112159850864772) (lf 112159850864772)) (node (lf 7449485359) (lf 918836583665713192) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 1008918475173527628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007253) (lf 134705073340504) (lf 2007253) (lf 2007253))) (node (node (lf 10256632915856606773254) (lf 1035951068658057312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399648923) (lf 8265006130714777223212) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321741) (lf 1103463281693196296) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 6125012663782550487052) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 15435874344) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1008922871206674484) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971973) (lf 1130525562327777302) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 882793493264105504) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 6980042832) (lf 1409359877)) (node (lf 57727649128457) (lf 125359358771296) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793849485) (lf 8486484160886587736122) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 138000521166896) (lf 16040943823) (lf 16040943823))) (node (node (lf 927837191354318982) (lf 837764092583575559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 1117004865827602472) (lf 16040583343) (lf 16040583343)) (node (lf 16577716375) (lf 8486511196778003169364) (lf 16577716375) (lf 16577716375)) (node (lf 140754200477940) (lf 6051225685288554807304) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84122774184073) (lf 126454038577176) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 954857687458938924) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 134699301863432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 909804097522712588) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454617) (lf 11543756844) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276964839618) (lf 123153758814260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616135) (lf 137999044902938) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 8781532974780047196196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064430763) (lf 94561624227880) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449862223) (lf 8412670166292385923136) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 134702925742142) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 102258474139659) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1117018059967332392) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 8634085152666482901082) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105595) (lf 6494019600652427411464) (lf 2105595) (lf 2105595))) (node (node (lf 50031738707987) (lf 1116976278525083672) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015844126878) (lf 9150620983040286703660) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 1130507969470382092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 891794095985967124) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 14227767350) (lf 15235063971) (lf 15235063971)) (node (lf 5436399625) (lf 1053944574500094006) (lf 5436399625) (lf 5436399625)) (node (lf 7047274597) (lf 1130525562998865952) (lf 7047274597) (lf 7047274597)) (node (lf 3277139) (lf 909820590197129258) (lf 3277139) (lf 3277139)))) (node (node (node (lf 83572078723204) (lf 12885426187) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390292621) (lf 125351036878888) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1053947874377547840) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 138001997496390) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1026922976333217803) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 94566456131628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 8634112177562782056544) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 882780299124572168) (lf 2105593) (lf 2105593))) (node (node (lf 2214846491) (lf 954846692342661144) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1053944574500094004) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 134700107169812) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 855785094605422618) (lf 3326251) (lf 3326251))) (node (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829040083011) (lf 1008922871206674486) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 134701181108260) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 107764488405060) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 891820483728162884) (lf 1204357)) (node (lf 126455045701766) (lf 123159530176596) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 128651317035062) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1130511270018580522) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 3624206347) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 1053944574500093992) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1026932873683042380) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 138003608305758) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 125352782102539) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 7822338316140471222316) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 7305604284502109274124) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104918) (lf 11543150636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778560579) (lf 1117009263874179124) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076773038304280644) (lf 1130493676758532122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 15033417824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 8634085135074296856634) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411994799) (lf 134702926594110) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 981879282806915083) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1053958868151468072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830104726) (lf 8486529211176512684116) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056315) (lf 828750301493461000) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 774702701744554008) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672815) (lf 8634058105779951190060) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195727) (lf 134699302060040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 8191075026037589147668) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880453079192) (lf 13690830900) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026937276964839556) (lf 125352782102580) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798918) (lf 1130494776672829472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 792724799788285990) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 128651921014795) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1008900880973791272) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 954868682575216704) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 1130525565012131902) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 119852807667723) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 128651317035048) (lf 12550824099) (lf 12550824099)) (node (lf 51133398278219) (lf 9150612001129799385178) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105565) (lf 792708307113869320) (lf 2105565) (lf 2105565))) (node (node (lf 10404369013426299748362) (lf 1026904284635512856) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 175926223028256) (lf 1116987274044571692) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 137998105182220) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277089) (lf 7453178242589612261398) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 15435874358) (lf 12013887651) (lf 12013887651)) (node (lf 5973352517) (lf 981890277923356726) (lf 5973352517) (lf 5973352517)) (node (lf 7047274537) (lf 1130494776941264932) (lf 7047274537) (lf 7047274537)) (node (lf 3490133) (lf 8781505959779352690736) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 14630469639) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 8456142888) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 8412670172889455689804) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 1130534361642156102) (lf 2056371) (lf 2056371))) (node (node (lf 10182981044251920580612) (lf 105561572507659) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16644571321) (lf 954857684640120876) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 1053965466563592288) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105537) (lf 891787498379329544) (lf 2105537) (lf 2105537))) (node (node (lf 2080595991) (lf 8486529178191163850776) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1008911876090232884) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1103469879702585366) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 738678306798600224) (lf 3522861) (lf 3522861))) (node (node (lf 125355869642914) (lf 119859653066816) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1117009263874179126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261412394) (lf 1130500274633703462) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424613) (lf 111063023091786) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 107759119499332) (lf 1335431)) (node (lf 22542605918217) (lf 136353669906516) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 8265006138411358617658) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 138000118513706) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433745) (lf 116553870016519) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 1117004866230616140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 7305541231908302716936) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 10200989720) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 9150503889449974857772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008927827197329612) (lf 134702523547656) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195149) (lf 828750301761896460) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 112161729380396) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042086981) (lf 1035947767908483124) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 138001058578458) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 828759099465662500) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 15301853284) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 1035930177333149754) (lf 5436465223) (lf 5436465223)) (node (lf 17181819056) (lf 16845832272) (lf 17181819056) (lf 17181819056))) (node (node (lf 5435957257) (lf 102258474123275) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 1117012562409111592) (lf 11879702701) (lf 11879702701)) (node (lf 6510288981) (lf 8634112170965712289876) (lf 6510288981) (lf 6510288981)) (node (lf 1007675) (lf 828752500516749320) (lf 1007675) (lf 1007675))) (node (node (lf 6789122479188201341064) (lf 6862963498122637312024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96114251522628260181950494) (lf 8486511174787770613804) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070927) (lf 1130485979237498892) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 15301640244) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 128651317035060) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1103486373048336416) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 101166210482214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 11543085067) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 94566456066088) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 8412724209487914467392) (lf 6510223377) (lf 6510223377)) (node (lf 111830139851395718072385586) (lf 134703328395332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 864793387331960843) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 918828887084269612) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 1035947769519194202) (lf 52232909840411) (lf 52232909840411)) (node (lf 1810621) (lf 891813890416492552) (lf 1810621) (lf 1810621))) (node (node (lf 120409073901723) (lf 8633913979596758794264) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 125351036895284) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668572) (lf 1130534357749841932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227943) (lf 101165136936982) (lf 3227943) (lf 3227943))) (node (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973254153) (lf 1053947873035026486) (lf 5973254153) (lf 5973254153)) (node (lf 8121032745) (lf 138001058660388) (lf 8121032745) (lf 8121032745)) (node (lf 3440987) (lf 104465953390654) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9887797105876965343236) (lf 15033171979) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498580123812) (lf 116553870131240) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1744981) (lf 954875279644983372) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 138002266128458) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83572884127876) (lf 1026937272333533268) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 7084387488397454164012) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029609626) (lf 9150639028225121796196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 909801898499457032) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 442408) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 954875276826345524) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 1130496975025029142) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 909828290536620064) (lf 3260721) (lf 3260721))) (node (node (lf 125355869642884) (lf 128655746220096) (lf 125355869642884) (lf 125355869642884)) (node (lf 113813212455107) (lf 1117012562409111606) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 1130512369261789222) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359079) (lf 12348883024) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p35229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368487a8d82a34b1b044c847d1907a1f428d1c68905a20b82830c2531c292f7e1a886c10d8a2f7c8d1906098df1b043628c2117bf1b045ef832d066a31ba5efc6c1182e0cbc5ef51a386622f3a8d0c2d105bd467e0c6834e8e171c2c366519d8b9a414a87ac18b21e9466e36186c5232d466636186c5005e35ac8cbc0e102d1465616a8335060d464e06490ec908f212442390cea3231a0c16883070f2e212441386a8a31f366c2f78da6a31b03340998068a0b7416c689518b85120a2c6fa518988b6150a8c3c37d002545b6225844722d946163628191069d460e0639130a3030274876516b8d1245aa8bfc2b122fb1b3c322516b85a245aa8bdc0550e5a1d8404c86250421446e11b809922361d9a8bcc0c700d145de36186c11c36424470c46fd80aa0a3c04c87270dfa1de4362834706a20af28bac755104a1c628b9c6c30d8234b48488d2aa2e3014c085516f8d861b04224844d22db38048488dfe8e07014c381516b85be42ec183516990921e5a8b3c38508714596055834ea2c71b0c36090911cdd458606080bd1a29457e34482df219a1aa289bc767226e0ae2035c03f00d545763628187069d43c670085b51cd51c7e41b871ea1af43c415c50558cbe1b3482a881c8dd7435c375515b8d06435c86747138e26211c85f51599cde12b47435157906e1d9a8aac16f013201fc8a9c727106a1c728a8c449089a39aa8a7c72b0131453638482b8a297015402b8dfea29306fc1295147838e082a8a2c5b522870df41dd51418046094a89fc6c30d8211242268e2b212238a2003c07704b202dc003513da12239c289dcda52122369a89cc0650002042289bc8370ef51d963b280988f03209439f47658e7e2094395470381321cac381873f021d0aee04c872f05761c263848780800f0a3c36186c1056e43cc3bc800700a6015c37e8d7f1b0e1d9484882370bde362289ac07500ee366a574c61d15d144ce41a873aa26300f4046511580a64452877c053006202ec08f8065013243bc38a512f80ba084a896c8150e95378e6f18d1707923792895c6c506ba0d1a894c6fd0e76042a893c05900d1447e26f911ea24b20dc3a35123850a44860e58252a23f054c04c911d8e8e446e41b8728a233061c36282a106be0d2a888c0db00a644421bac6d30d9e1b141a3834f05420dd288bc09d0595445606d911381324446395910f8e061cfc085510d808e0232885c0df022944263a088150ec1441e0848065220b1cec41a87148e6b20dc39a41ff8d8a1b040ff51038e121d8a880d091097943fe01e8068a1fb212c404c83d101143ee3b180990e121cba87ac6c50d8643d20ffc2a7049d07de0fb801903fd43e636286c302cd43de0e38208a1eb039c0b550f3856e43c604c877921df20d439350ed808a0232875c6c30d82112c22390e99cee424474050e78d8a028c052834ea1cb43846f950e3813a027c1a750e18392084a037c05900dd437e021806ca1bb006c86dc02703e9436634c86e921af211c389883990721b3286ac6c50d8605aa869c6cf0c79412e349904a869319d433583c108ae12da1a3c34901520d1a3cac6c50d820abc31c80ab06951c463888794a17742ec3cb46b18d1e1ac2387c1d303aa19fa355c4910fae1aac3878830a1a31a542e986a6a19f1a4c85f50b3a1661e5a866c8290f0b20f43c2470d90561c343d78354a1970ac41aa46af8d161bbc35750c9839e00a2863c69b0dd543161ab82ef21871eac3c7c8490f1d43062aa87d1107a1faa85fc6b90dd51e1e3c383570e1a1eba85ec847217721243c150b985c241de36690770f0d42de34186aa9043208432f47d3905a1f4a3edc8490fb542d63ed90b39092209a858c0d1059542be34586aea15b1c343c982eea157197c3ef882d104142a6362831b063a0b5c12650a7905a1e1a852c2c9058202ba851c1d905520932850c2a50499427e28b840708651fb62aa882b105a1fb22d1c68d0b45427634d833105d9426e00b8025076142660e681cb210d425e18d908703964256153824c84e3072c138824aa12701640678068a0bb0e2c82e509188a20e2c20a508fa11e3c041e68ef88d6b1bc435a508f9df63c0c1e88ef6a11b03fc01181faa1170ae4844c75d106a1de218fc6c5064a0c7a843c6c5063d421604e80a10a851ace35086b2a1070c9c3704efb87c60f2c77d508180be1a8c1e0406b80b2033409b806aa0ff20543a0507d814e00a283dc6850b3e41e636687f720ef20b441f41cf839a073c33f44b58d4612d402f8451078141d62298414a0e71a8435741b3819a061409981b2a0e318f432282a320df116c057506d8a3610d2835c66d0cf212da230c43d08c141a60668185026606d2833c0cd00b204f403450658a3610e20dec09b014606e20dbc1bd013a06da831c0a90371418636086c51881417e02c80cf00d94176228840c897712ec33784b4a0b734b426f8d34a0771b341aa883b107a1eb2385c83f0e1a1e1c41d870b105240ea82cc50b0d7a0fc430784e320af1b343ed9055909220e2829c6830d521664828c8290feb20f43fa504f8a361b82826c6bd0a160fc4274504b8d521ba4824c827208f2124423504581da0592821c6830bbe132c35650418d061a5c355503f88e211cc014503d8d0640ee355865105bd40e635f82d5065a0c1281bc1d1054a086a353c6830d4d) (ReplayFast.packedGroup 6 0x18605580a90d861b043628061088e113c22590eb0c7216fc1f78e6a80c3234403087b9102a1d046b58213006201843da88350e2a477c468818300a237646dc80bb023e35840324de3853638926ecc0610f6e2094395818302da014403b8293013236ce05d821b817e3722109c0610f6e20943958183031a05b402888df1bb237846d98077052602ec04c40618152028c10d821321c202ac03086c30d82379c8488415070a378a6ecd1df11be3762109c21b23be23440c1818d02da02ac05480a30d861b041098027082a37147268e1b00ee0a4c877822d1cfd086e8ef88d102961e5c0c1818d02da01e410d85ef1c2a36e414d88df1bb243bc6b0c22d1c45237e05480a321c1086e05480a300a2237c6b0821b0b56450c87285bf21c23792872c0a90146439210dc0ab0152028c360821b0c7207246f94d6180f2477c4688183031a05b405580a90d82458431c807923be01442d591430b7e392c6e18d611c31458672d8dd51c4a358614990ee91bf02a40518051042608640e485ab2286237c6f9822d1d35237e2df8de5045a39d2468d0f5031e363c904818d1b06002c6be91df1afe0a4c0c18d79017605b4028807701321cbc3f4881702961e5c05580a901461b0c36088df1b2617bc6c48415004e23442d5821491bf02ac05486c10c7216fc6c883d51b0d2346372862a87df105401281688017052c3cb8183031e063487a816d0152014436186c511be002c6bc8d831b1e02ec14b920911a248346b080991a7e1c9c394872b005a20d441b88250e3a1bfc3af9149043e35ec8f88d7f038e0fba8a4c0a90d821b1487b8209229235fa468d0f5031a002c6c18297030635e405d88df00a21b4c36783731b02088c1a988d12421002e0c180610016466405d91611b75466600588df02961e5c0c1818f02da02ac05480512332088c10f8dbb1bb6480c40a9218a333237c0c190f502da1b0c3629199052e35948e9811f23b944e605486c10d8a43dc1049107a29236e26b2c0510e361fa43b18209001a000c883400b91be060c0c7816d0152014436086c5243e466414b8d650016373c08f871b0fd21d8c87b820922134524710471b80a21c6c3a191389acb487c8cc829711be060c0b680a900a202ec0598d45233647ec6b28db90236035487b91090211002e90f9199052e237c0b680ab0152014436091d1102a1cb43b08209041e002c2d580990c72488622790eaa3a3237c90c81831ba60f9c6e4519991be06340c1816d00a246646e080bb023e4744032521f8152060c10f8227240e237c0a58797031e05b40558051242e480c40a81832432374a90ec6c30d8a30041978bc8a43737148488dc2a4331d040b68051023e043290bcdf1242b47c471152139b7247c46d952078176374a46fc18d11be0ba49039197844e396246fc183031a43d402886d30d9e1b146bc8d8301760a5c8cb8373240a088c1a9921111be0cd447b5211a1ea060c6bc818d1b060d4c0c78d8f241205b4907c0990e4e20d43bc82bca32f43d40c186c30d8a483c8e99196a41f43d46b08d3f005a063c6c79209031a360c14b81831af202ec0b680510152483404c8729106e1bfc39388350e2a1c740a587970d861b14032820307df05a487a80ab0d861b0401280d3082a004c6c483ef00fd358687a818f1b1e48240c68d83052e060c6bc80bb02da0144054920d01321c9c41a871523363584017812500ca087c8e18d7aa41b01dc0398d7f241747ec69f52098d861b04223844b1b1242446c352078306063402882e92332370405d811f00ca1c5441a873b1ad706340c18dc1023e05b4028919b1ad6035408552059c4e0ba46c052038522071c03b86c10e5a1d8404c82110b56187c31c90eb1d31480636282a1233d44863c087489c231fa43b64ddb8d821b146ed91211c2147fe1518638a3e3072c8f851fd882a38aa8fdc6c10d8a09bc12751f9882e023a8a9d153013147de0e581f4a23b026488e8150a3eb0a8c31e51f3a3820d628f8c6c10d8a09ac12851d38236474a8bad175034147be06d811f23b147b651f89fb065e27a28f5c0db021147a61818234981f017460751e780ee08d28dbc683236d479631990d2a3c70ad41ac51e1865e0d528efc6c10d8a46f28cbd1971ac147768cb8d64a3b7212c3ccc83d0f31476602880bb02e2068408491d78f021d528eac8150ed5474e0928d78a3a31c5441a873b0219473e02580fea39b1db48e5c7e90e4947260c481b8a38f365c8e2c0cb04f20b2a8e1c0cb04f244328e0c82b0f5d46fe1138daea37b07441528252a377270c8dcc93101e628728dac29f042546963548b618d9a20a441e883a8f2f46943cb8b61066a1b0452451b18cd619d425951a58d822762683c61b0b951aae3418465099214243554c0f853e43823cbc79716c31b0436289ec8f2f1e5c8da866b0d8a19d48c2834f032a12da3cbc6c123622d8468386c12362469433186730d6e0b44183879710921e0c16f81dd03ce169460751b78d261aa28dac2af21a51f7641e87dca36346d48d886b7236e1e428d8c2d50d361adc17781072362431c42591b7907a1e648ca51b585aa1b045df8689234a1adc183879710921e0c33186730d822efc16f81dd03ce169468051b38d2e1aa4176822506a946c629091af8cd646b633a84b6a3570ac48d4c61b0c7d20ae416882aa34f)) (q (ReplayFast.packedGroup 6 0x93c70a800704ae353c8868de097af0a2c05580a90d8218e42d5820b0dfb422415e4333815201846b28761057606948ae833317ae1bf414582911b7636e40ffc2c503fd1bf60058d9500ea05b405580a900a21b043628dbd06ba36ec05e86fd1baa18e42d582bd0efa20943af820b228e441a60ec2531b711bf66dd844f0df90aee030800b01520aec6b28c1d1b4245746ca4d65831206546e04c1d8576069403080a9183a089c72c915d1ba53076054810700c20aec3b08351034a02ac36886c30d821b145eb810f183a0a2c14892051c2a094c8fd80271a9e105472884351c9a106c26f8aa6983b418406d807502da02ac05480a300a21b0c3608e51017e110404c87290e5620dc41286ff0f821d7c10585ab0c72396c2da8e4b2122393426f8c1d06ee0f0260ec09d00a2004c1fb802b005a105c0478d4e94fb02ac36186c121221054725837708960eea40fc83d103e197a087d06101b605b40288a7d021e082253ec0ab01521b4436186c10d8a0a2c1488e271c2a094c8fd80271a9e105472884351c9a106c53e4bd78d8a0d1a087c7630fd21d0c08747619cae45746e742bb834a018400582e9040a0aec38c873b0ec1237e03a82970152014436086c506063884129824f23f606fc12a8d5b041202cc016807d23961d8a3b0c6c515161d061978a788e77089c74b471985d20a5c38c4235838e0c0c12a82348e33062406d816d00a2043c3a088150ec244e4199c2271ba50aee6d681891b290ace19789dc840b148408391ae834b0184083800b01521b0c33586c10cea36646db915d031237ec7048205034a084e36186c5243a0cb41988c32840b01846db81891c12084c054915d1bf6002c6cc807502da02ac02886c30d821b141028df504a6093c0138255082a380426f820d058a37dc05e828d0575083636186c517ae317419a8c1c840b01846db81891c1202a4083915d1bf6002c6cc86c30cd61b043628675060608140d28c1c840b02a40308db722ba37ec14981891c12084c1028df706d237e2102c00b1b3201d40b6809d00a202f415d825504b2095c6a4910d1bad069626f91011c01018610682b300c245f48958df880c3065408f80bb001605b405580510d861b040308333034a1d543ab8825102a1c0438c873f0e5a1cec0328223040a080c6ce8e3100ea036c04c8013088e0ddc8fe473b823e05b40288001021506961998195023e02ec0b681a511be1cec41a87791aca36ac718854f1c5936ae14582bc9acb088c1138e3291bf05b405d811f034a0654005805111be36b42a68daa91bf05b406d810a8667065408f80bb001605b4028912b1b3e390c06d83331bbe438415b43338016367c03a811f017605b402891f11c26444414880990882111c22591631c790186005816d11be47bc6ce8d9f06ba018215bc051043e00c403242b3841a047c00582b306660adc6d0433382da0acc199820d023e02ec14b8d65044e0adc0058dae86670acc005820d023e366415bc0db23b10ace7328dfb21ca35240058d99041a047c05d816d0152014436086c503420acc3ab8333060620546fa877f04a6093c8fd81cb04aa37dc6eb8229056d43960058d9900ea083408f80bb02da02a402886c10d8a06841598757060620546fa87230ed71dac12742b381b601d46a6420d8d8a0d441068347056639961748e64a1c344a438a506181521b0436281bf038e4182732ce511c6b0f9472942b386a21b1410683471bf60cb419882b29a9b0544887874885671b144f8420d86a2047c05d800b02da01440308d9900ea47ac39d8741106a205438e87150e5a083404c82b31bae00c4032822d1c19234603e8d48856702ec04e805105660194015802d1a92470c0468df704e6462a159c00b1b3201d41a880bb013a02a41598df723860b2c6a4876b84aa1c6e016807c841b02ac05486c30ce619ac360916f0426383c7048639032a37ec90e8bdf07e6380484885c680c3047c05d800b02da237c0308d9d041a365c8f88d9b052246fc6b2420d823e02ec005816d015602a402886c1043e07046b2871b05321fa46d88763041901860b688df00c2047c05d805100ea47ac39d8741106a205438a872d0ec21dac6a688d1005a087c03248df823e02ec111828b1ac91dae028811f02da47ac3a088150ec21cec41a8715017602ac05486c10ed6237c6b280650532000c01887b5041b08346b0c5ab0c71237e10f8227242d1ed671291f11be51dae028811f02da47ac3a088150ed61d843968075017602ac04e80a90d82071c1488099042216ac165863904aa08dc11a92030c3e0c0c0ca8e5a80c3047c05d816d01520144030807523d61cec3a08835102a1c5439687610f6a088c10f822711a247146f848d182da02ac05486c11bb6071c1488099042244fc2d586391c691ed608f80bb02da02ac05480510d823594032828b05220a6400180311bb608348fd85ab0c723892030c11f0176002c0b680a900c2359414582911b3a47ec6cd4061801602a4111821f238e3672005c8d10016060c0c7818d02da02ac36186c100c2382472b8dcf23be388403b829311be37b43da90ef1ac2376673e90911ad710547388385079239926b0c0ab01521b0422284491ce23a643dcc5bf0c711ed6030818f0016382446f8ded045a3a5a030c06100160fbe70683e71c09084e36186c122d9) (q (ReplayFast.packedGroup 6 0x20dc3a380ab0d861b04181815509be3a0484884151cee0e1415ec3c91cd1083e0d2810f0322018400586c30d82083c7048e571b5a0af4710830306661124226833ba27a39f2199c2bd1c42071c0058dad00ea05b405580510d861b0404c8729106e1d9c11d85ef1bb10af60058dad00ea05b405580a90146014436186c10d8a094c01381bf039610546f68e7d043e112410285ab0b6a0f04738420f834a043c0c281910da61b0c367833306e6083c19d82bd067a36dc6fd8e011bee1b9430f433d81520cf4111821f1bb5187e1a984df18b90cf6227816d00a201d404c8727106a1de436786d3032206141b987190dca0cf430f8dc509be084a38cc0a90d821b1470a8e27049e1bf612a82b8867b1b9430f8353067a084a30fc075089e1b0c62e8dab067b137c715433b8d9e1b4c0878191030a0dcc227800b02da36646d08d951b3a1b94111835311ee36aa107c10f03220614199844f001605b403b820f1b3236846ca8d9d04460d4c6d54333889e069400580ab0d861b0419987971b320cec8c79091082a36941c283c91b450cee005816d015602a405180510d821b1412991fb23e2009c0df8d411b2e01cc10f82050b5616d41e08da48667113c0d2816d00a201d404c820f057a1cb440a87e70e4e20d438e810f032202a436086c506761b9419984df1c36093c8fd82550e36354a19dc07501521b043628e15049e47ec12a871b1a9d0cce0b6853285d71b9426f8532857b02ac05486c30d821b141f68415004e0e141298e17079245da107c44f034a05b4028807501321cb440a87a50e5220dc3e08747021e064436186730cd61b0410790910b961b0c360810f03220614227816d00a201d404c8729106e1d1c3e0872d102a1e941079091057a37241e78dc2857b018408781850d9e1b442b286c10d860644227816d00a201d404c8729106e1d1c3e0872d102a1e9410790910d8a0af43728303187e30e42a7916305cf16d470242bd9ca20f3c725420f80ea113c0b682bd1c9a137c2f7820e857b1b0c35b86c10d8a1b941818c33067e310426f84dd09aa17b42f38e011a120aee17582e720a9069608781851b65043e0308007001605b405480510d821b146ba8d7d1b1e01d40d29209021e35fc12981cb1af6087c15d8d9305320af410280bd0166482c6c042bd8b62364215dc007001635d40308d8f01561b0c36086c50152043c6bf8253004e10546c484df1afa072c6bd821f2412069403a816d00a21b4436786390b560aec10282971b0645746bc8d8d0aca153c55d4205a1f6082a087c00700c2363c9048d7d034a002c6ba807502da02ac05480510d820a441028d930c7216ac087820b0ec61fa43978099057702fc6c64205800e35f414880611b1e48240058d7500ea05b405480510d861b041028d8909be17bc67186e51b0645746bc80bb01321ca441b87470f82083e1fe800f02a5081605586c30d82424420a8d87070a0f246c24061800e064c6be8061021f089c6c84061800e064c6be81a5001635d403a81951b060a5c0c48d79017619ac0b680ab0152014436186730d8201845ef8213021e364c31c85ab0416171c6c6876321221fa46c4872f087a0262087c1a5001635d403a8297017605b4028810f0ec61fa4397809907e6110c22691631b11043e14b86c504120cb41988a9880c3001c0c98d7d034a002c6ba8075032a360c14b81891af202ec0b680ab0152014436186c100c2082c2d582050c7236046c985b51b0e42446c4844901321c9c3948835106e1c743b3810f1afe0c0c2f7823a840b06940058d7500ea35e405d8d8302da014436986cf05620dcc6378bd71b26187c6d541a581521b0436281bf038e094c6bf406180a2001c0c981951b06002c6ba8d7d031235e405d8061052e1d7441a8779034a0af490241a58326001c0c48d790176002c6ba80751afa06546c1829702da01443b187e90e5e02643af88250f461da439280ab01521b0c339866b0d82043c6bf81c706060cf411d86211b2618e42e38d8d212210f46c4410f8016064c6ba8075031235e405d80a90d821b1412791fb04aa1c6c69f406180ea0a5c0b680ab01521b0c36086c522921d8c3af87e9104a1cbc3d1809906760c0c6bf8253004e10546c4843d1b19001e03081a50576001c10782e9021e0ccc0838719040a0cac00586c5032e390c718836911be2f0a107c061034a0aec00382e9021e0ccc14b8051017a083c10287190dfa3a6238cc71906651bf603a82970d8a1bf4710830314f11bf60b680ab01521b0c36086c504a6093c0138255082a43cc2248e7c841f02ac05486c10c7216ac37e820e8667002c6d483e71b5d043e00582271b5e089c10f822305d20a5c0b680ab0152014436086c500ea043c6dd92072426071c1818bd306761e8c3d28825102a1d7c8bd82111ac23752087c189040a1cea003c1a50666465c00583331b4201846e081a5020e02a46b287610576043c71c80070f76396c05586c1015218e436186730cd62a6c2e347bb8016368403a9061020e05b405480510d861b0414c844f1b5648146ef820b0ec61fa439787bb013229f40598e4d1a9e137c8fd8c5b0bde38526efc6c30d8216d47258a9ba122393426f8a9a9b570a6402880bd241d001e0058da100ea41840b6809d0152014436086c506d2481405e828b17ae396c22790f304aa) (ReplayFast.packedGroup 6 0x351a685c29b00ea05e402880990e5620943db8e1b1bea35e470c84ad1a1535e6028914498df053c6378e811af210f47464d799c4a477c707832b041e05e403a8d791cee12b43818d929af30f3c74647b58e5620943af8727106a1c5471291df1c1e0cac107800700a21b0436287b5053a087c0e082b704a6082408b801f00460ba408a8d9298df116c63791df055a086c70c8d6b87aa388a6b2c43d1cdd354e222843f1cf131be0038c6f22f9342e3818d7e98df1b0c22d85430da219cc33586cf0d820a8c31c85c700be30f62b480d1015d1c0e06d82e90e052f5e2e585b5187929e614e91fa8f4708ec3aec00d02a11ade2da83ba8be33944270d12b1c7d136e1ae8e3a857b0af473b42bb805a020212dc3691c79053e86986c30d821d740a7909108aa35aa0a7c75d1cfa136c2708d0b029e01d402886b71d0e02fc21e87a3050e0a8c15682af055238c47048e571c42088c0e3817901321ca43958837104a1d9c3af90d7047643dc12d85f105751e8e3ae8e87000e1b143d18a791c422f5c0bc8c6e97af1d7473e80070d8a2f5c6374c1d844e08125ebc6c10c7216ac21e80bf00ea014414980990e5620943af83cf1ce2086c7048d531d2d29e6360875d029e1b148ef82531c12072c60e8dec8f471d74743875d08b20f3c738475d8f460abc3ae87a3055a0a8c14380ad09aa137426f817b029e01d436186c114f22f5c62dd091082a0e1462d8e6f1a130f247304c5b879e0f6c72e4bd780a21adc6848e791c56380405f8441038e088c04c82050e4e1ca43958835106e20943bc87670ebe0ae411d82090c2215c415d4a798f460aa426f8a788f47001c36886c30d9e1b0462d8bd718b61e8c26f80070d8a39341a5917d21ce429262dc7a309be19ac33a845908aa316c25e4c1d843e26023d1c0070da21b0c36786c10f4611545ebc411082a00846b247a397ae0a4c60e84df02f6053c03a80510f4639e406d80bf0882447260ec05b000e1b4436186cf0d822f5c1498c1d08aa104420a8d65815e0e1462e8438983b137c0bd807500a21b0473c80bf0882026439588250ebe307431c85ab079e39ac10d8e011cfe354e1139146983b137c73c8459079e39aa5ebc4df02f601d45eb8c3f14f329e48bb4bd78d821b1470d91df04a6237c0df81cb1839053e0a6814f17ae35941578d531cad359600386c51aa631be1a78e5697af2f5c63782af0ebb39441e7875c98df1b046b286c308aa10443688415070a10e40108c6e9acb2f5c26f80070d8a39346b0c2af069d354e03a86c10d8a0c0c71091df055230fc1298e091cfa06fc0e582971bda087c0188e8700a21b0405f843d040a02642d587290c7220dc22c86ff230e39c2637c0070d9e02bc62ec0cb0c89316e72682af23092f5e26f814d00ea1b04362830317ae1d648ef82a904a606fc0e58c1d187f1b1436082a904a6009c36184550829307602886c11cd639e47008de708b202fc2208297043e18e42d5820497af0c0c53c4a9b855229f62e3863894f3137c36186c10d8a237c22a8415004e0f3c70e88f78552094a46fc3cf1cf11eee10d8e6e8f73360c6c481a507dd001e00390d28f4b1cb440a87e71c2a36e47108e250dca14c42a78e1c8e631cc404c47a39b1e137c6c4473b9b2611246c4433d867a1cea14cc6c30d8243a2003c299000e02ac0548761843639d41f38e6e8ebb1b0c3608e4b1cae424426f8e4c8eb345dc26f8e208e77385414a8e5a8a671b9429947258236042a38cc051023e042a1fec797231e36c21f7c5ef07f90cf61498de285330f541e78e8a84371b043dc41a585260c0c007801102b20fd411d410fa12239f2030d1511cee1114740400b8e4e0262003c3ef053202ac05486c1034a18e42d5810f030a01840058051000e36b46e7807501760cf410d80ab0d8202a431c86c30ce619ac2e38e87212210f473e433d800e018439d421b82da026439588250ebe02a436086c5040a451c8844007853202ac05486c1034a18e42d5810f030a002c0b680510d861b14003821b1b2a02ec19e861f04a6009c0df8415040a01e46d3461fa26a366c0e38204867b1b0c3608447089644ea10dc007053202ac05486c1034a18e42d5810f030a05b402886c300ea0cf430f821b040a111c225921a8c3f02a436086c5037e071c60e433d80ea001c14c80ab01521b040d286390b5605b402886c30ce619ac36280bb0b8e0ee4848833d037e00340e3825322ee111c88f433d840a1104199c4471cf1001e00381a5021e0614030800b0446087c1138dd31b5e38cc05586c1015218e436886c30ce619ac36786c50b8e37c42b28e8b212247c42a78e7f1c46137c1818c2c800f0a6405580a90d82069431c85ab021e06140c88061000e05b402891a71b82418472b807501760ccc8cb820486671b0c3608447089639348488e4a8533043c0c2819100c21b443678333052e370472b8e590aca394411382988667043c0c2819100c21b443678db71bf63824149828d1bea37dc8f88e0d1bae1594702822d0533153c4c541a5821e06440d2820f841e0a6414d8dfa841f383c14b8e5a834b0694087819100c2002c0b680a900a21b04362820f1c1e36c472d8e9921d601d404c8727106a1d641998e2504a6093c0df81cb04aa37cc10f8031040a07bc2e78e9a8667002c6d8807502da014487580990e52)))) (q (q (ReplayFast.packedGroup 6 0xcea007c4db079e018c0038011041e242c36086c3212201d40bc805101321ca441b87c100c61b141f2800f02b20c0c61983ef1d29056639688150fce1ca441b87c102f2018c03a85310f69003e03a817900a2026439688150fce1ca441b874700c6003c0ac83031a121ed21f7c3ef11e5242e36186c51ce239dc3728c3312160c0c70c829d190d004636186c10dfa0a8c31c805f212216ac0088d4702f2018c03a800700a20a5c04c8729106e1f041f38e7f07ee106c6ae80cb015d00460088d4787ce3832643c6c10d8a093c0d2c2c7015d0046008817900ea014414b8099040a1ca4113821f106e39fc6f887470ece069490a44db879e136c725845921a523ce3728e7c8a631b4436188f30dca14c422e83f7190e45dc53c843491e739f471083f714f2106c6ad44db879e014403184db087601d40bc820f013223cc39688150fce0f940bc843b1a1314cc74848f38e5220dc3b3874702f201d414c87b5034a1ca441b87c108760284031807505320fdc20b8419083639a46af85f18092023a26dc179087602b403a86c10d8a115422c8e6b1bfe0a5c04c87270e5220d441b871d0e8e1d9c3e0809107ee00140d282359c3229e41278d5104aa0202048c297014201d420b8419083639746a88a790092386411a8090829f106c640406380c623cc2f8814f21a6001c36786c5055a086c725834b09b619120a7c14f21a5316e72584ad1b06394c06d81770246444a0a7c14f11e645f4610c007183b1bf4151805f187917c68be8063079e17c246fc6c502de0d3c6e04377a2323942173c2e706ee0df446f8bdf8d861b0420a42e7889a014417383ba97af1bf486948f3829e042e22d90d280c7053c003810b016202f405980bf1c5a257c1818063021a2a5c8b1810d0a421b043628e6f1cf229f4702805f05d20af45e785ef1d19043622b8e6e80c7042c05980bf1aae02f4716895f060602c400386c30d82018c54b88f3082210b40864a9780ba0a7c0574063829e114c03148f387721bf473c8e8d0bde23ca4afcd5714f2387237ec6730cd61b0437e4063821602fc05980bd029e082473c8e2d1aae29e470e83030bde1b043628063152d1ade3a387670d6d23ce1dc86730cd61b043628bd71c09042e361814f0216114c3608c5a91a31b0c3608415070a0084208829f015e032c832410d879e3422085c10d060605e40a7807500a2042c6a988d11cd612b46c48e7b01b6048c6a6421b855a086a468c14f021a042c6a9843b0606112421e83f311a23a3415687ba91a31b0436288f30d86001c21d854312be0af44688e0f05d22f3a4afc32b0a421b4c36786c10d8a2f7c6108373035e257c53e81231d090af6339866b0d820a8c31c8c3d0b8d042e086829302f2053c03a805101321ca43958837104a1d1c3b3873f057a307435b8e6b095a362406d810b024639ea60ec2bd021a0a4c03a817900a2026439588250e7e053c38d8c6f1a8e0d2460e87031cd612b46c44d478ec245f2637c05111a2036c08581231d291d8614f8760987f0f9c73a4c1d8d86053c003871b0a861514086829300ea05e402880990e56209439f8729106e1d9c39388350f9a0c0c2908349038e08ec1f8870308c229f68ac8d8c91a339dc2568d928e0705e403a87028f47014436086390b563074745471b88ae116c73b42bd821a0a4c03a817900a2026439488370ece1d1c15e88df0d6f0c0c149817900ea17bc3d142bd8d9e191435b829f11be0434149807502f2014404c872b104a1edc39488370ece1d1c0a781a5079e0af235bc3b9029e19cc33586c10d6e3a0422d86fd854629f235bc10d052601d40bc805101321cac41287b70e5220dc3b38747029e06941e782bd05463a3215ec0510d8208241dd85ab0c723a32104c45b1d1904360bc814f00ea04341f68209057a30fc35b82990886458a35bc44d087e3a3215ec3ed22ee10fc70e42098d86114c3608415070a0ddc010802721220cac02886c50d6e477c61f8253041e0a7404c872b104a1edc15e86fd041237fa37ec05107760f242da8dfc8d6f0fb46b59176821b31bc0868443089239e2086cc6f053605e40a7807500a2026439588250e7e04348ef86b71c3212b46bf80db0216048c70f46b7a3be35aa086cc6f053605e40a78d0b0e361adc0a78179053601d402880990e56209439f810d069301446ff84ad1afa036c08581231c0d043614d805101321cac412873f0e4e20d43bc832b0d821b1446880a5041212b4086822306921bf412843498e5620943af8051004e06fc10585ab0691043602892051c5e3604091810c84131cac412875f0e4e20d43bc87150536001c02886c10d8a38a41118d4704aa094401181bf039608246f282e9056e361c08b81149a8f0a6c15c48d1800e1b4c36886c30d9e1b04362824f04a6095400f81cb050a234422b8543015e03242b448d18e4e20d43bc829b1c52088c15c46b7853601d40bc805101321cac412875f0f6e0ee435b8e0121e238ac111820b00220eea35bc0750d6e0f3c70246b786fa014404c872b104a1edc35b471b80ea014404c814f000e1b04362829d23e229e4127825304aa007c0df871b11a230f636886c30d9e115c61e854291a31c9c41a871d00ea37946a8803100f91c6e03a805101321c9c41a871d0e3600c446880510b6a087c102471b8e4e20d438e80750e36) (ReplayFast.packedGroup 6 0x10ec0038d3108be14ba15ec4df08b210ec02d87c105d604cc1738e511c960df41fb841b057a353a175c74709be001c19d8d2284270a8c02d800705d6344c067821285d70a8c048805b000e083437e84ad05d60ccc69a42eb895a0a8c02d800705d60ccc82d42eb8d9e1b4425685650546016c00382eb0606348c199c0cf015d0bae151805b000e1b0c3628c2d015e033c699854b1a610b9e3a384df0675042e0038d15018634c2048c05b017e44d40038d1b1c3637d402a810b1c4a1124199813301220b9c04c40919c3638942248df500aa1cac3968825102a1edc3f382eb01223882175ce1b1c4a11241758d9a85cf0b9c70e43339c36042c71284491bea01546cd80bf226a36e41998e25089237d402a872b104a1edc1a48091895a38641be809107750d2671284491c42137c3d243338132030c70e42eb85d63852173c0b91a960af601e917882170a8c0038d1b019e016c10940bf817e0a4c1488dfa817f0af470a400f89be390a003c00f0216001a008c8150e71001e00880070d8a02fc153834e817f004400386c5017d055622d86fc801f003c86940bf9ac202fa007c6c10d864244007800708aa2f7c012838521aa368c1e48da4802300448be410b800e43e205fc00f07f9004600890d2812338942da8df48023003c0038091001e001c1a480bf079e1d8405f8011000e1bf402f90a502a902fe007866b0cea116c22c80bf079e0b9c6d440bf801e116c03184590876029c05f82a3000e014436186c50216369403b829321ea05ac04c8d8701a603843958d6d104a046c39f810906660ba46ff42e7a1ea12f215ec2971be9004600780070022024687c8da08023003c0038349017e02440078007079e004410d90f91b49004636086c3017e024437e909100be0f3c15182e7052601dc007800700a20af405780630022034404c8727106a1f341bb83e71cfd0dde05f800f0f2e0fc423083e71d2e153c6e940bf801e001c05f8349a1f236a2048c00f08b6018c22c843b014e0b9c1498077000e014436186c501321cac412873f01220ccc1e78da921ea05ac6c680d301c21c946b84333801e001c36186c51b4a05ac01191b481230b9c03b8293001e116c031843b00a2026439488370dfe116422a8333079e38140488e78866701dc0078797000e014436186c51b4a37fc735816b038e0fd406980e1002600bc6b642e7801e001c17391df21f2366a173c2a3000e0b9c37e805f190e38741f38e2285cf0d24151800f08aa116c22c833302160b9c031829701210d2605980bf12bd024603c843b00a2026439588250f6e0f3c04891428217003c00386c30d821b146d2810b1c310cce00780070d861b043628d99021637d2173c00f000e1b0c36086c51b4e386c085d14102d5018e0be81811b1e43d46d6400f801e02f405f8e2d00c6003c05d810a85331ecc3d8835880c7001c031800f017a02cc05f82e70d8619cc33586c10d8a38b47288e8d12be0c0c1078c3118663a1c2f7861d1cf230bc84884530532172a173c00f017e02cc05e80b100c6001c36186c51c5a39444af82a306062394109c0af041b116c22c91b082ab084c106410f86060ba45e4400fa2fa001c007829f021e10ec0aa82e702aa10ec222844b05331b0c7438e7911a2150a0aac43b0d8610fc221843d00220a642a1821b11a239aa087c00f053e001c087815502f20ddc46f42e78f76434a107c6c30d8a0c0c3728c3282ab043c270810f001e477c031805100ea39440aa8e1c821f0f3c869810f0ec2003a087c10f21a50556181829301321ca441b874702a908260bc817b1cad043e007829f00ba18cc10c400f800e1b14007810d85420d3a085c00705421b141a5835d223236f2007c00f1ca2003c03180070d861b04085843b021a30740878e6f212212b439d8e8d22de0ba4600862117f9043e2268e8c821b10ec36186c1021a488474c844d0892043c485410d88761b0c36086fd21220ccc743410b82f2003c03a800700a2042c0868c1d041e026439588250f6e1cfc74682e70692042c007810d02f201d40288007183a083c04c872b104a1edc74682e70a421c0c53e410d80c61b0c339866b0d821b14056845708b6114c104810d1c0a39e42e585b519b630bc66f85ef065e342c62c82c5049d042e0bc807500a2003c08583fb041e026439688150fce0fbc743817900c614ca1fdc0070dfa0a8c02f8c871c0a387414b81c70f45042e0bc800f00c601d402886c30d821b14056810b041e026439388350e3a3a1c74686e518660c0c70e876b12bd0fbe0bc807500a2026439488370e8e018c3da833b86060552085c179001e01d4028845508b239e47028e6f06fa0a5c04c872b104a1edc1dd80918b663a2a007c00f012210ec21f8443087a308414c40918122003c03a80510216308410783cf18b5056641b87c08123003c0038091087610fc221843d183a0a62048c179001e018c03a800700a21b4436186cf0d8202442a18c1d041e0264394872b106e20943a387670f821cfc1e7815918de0d2402f9091095a1c0c3dc85691a16034411ac29d015d05661e78c3e8123003c22b845b041e02441e78dfe812301d40bc805101321ca441b87c10ece1c9c41a871d08a6115c05680630d821b141e7871b1cd602441fd83f70bde001411a400f879e00440078e3480231b0c3608441087a)) (q (ReplayFast.packedGroup 6 0x1b2190c6c506410c76362831c86331b1418c43ef8d86140a007c3ed001d001e003917287771a7c357437780ba40da1a4c0071a590cf60038d2a8677001c6934333800e3472175c0071a350b9e0038d18857b001c68b4293800e34e212dd17500c904b60c2805b025a442a11cc07501ae0542109c5850051083e3c4820990361dd20ffc6f50abd069e193827e8343087415c414fa3aa1d2a09ec7e90f4d003e01a9201006a1b141a381ff027a1e5c01a82a122561b0c3608a29006a1b141a78195001d04f601a912b1b3e00d409e912b0d8a0d1c3618e13058a279411989a2827b00d415086c5069e0654895800e81331ea43e240698082424a031c71d106a1d1202bc0071a4100d602b803480c3079c8294057a1ea19ac33a90f9031e12da01ac057006a477c1fe820f1b4a36a41e68dae80af015c71c8057006a01840a78e27000e348c06691df1c2a393402e86d30da204f403180691bc209fc01e804304ae353c04c8e48829f001c69180cd23be01743698c0f029e0a0c01e8069027a38e202bc05722f9026621b841d133d015e01a805d00c208248ef833d0132015c3698c0f029e0a0c01e80d100d9053e068829f00ba0b2c12d81a680af0c0c14f817923be44d402e80071a5a34ec0a781890d6e30f441b8d2b0e52204c1be8057000e34c405c8d0d1a7617bc22480d1053e01740d082cb04aa08e4314876d0b561fa410a87c3003247e41fc409980c2034401a91df00ba001c68d8213007a0262109c03500c2477c60780d1053e1b4c149803523be01841b48e12834f034414f805d00d2069c10c91e5152d082601a806104260822149c2830595084e02e821304b700648da421b830a02ba109c0d100ba01b2104c20f0435068600383691a410266034813d1c2501868be81a121a5015e36086c500c2026402b88f10bde39da0d0c035041e06847288e4b079a39620d0c035041e068473c8e6b079a39fa0d0c035053e084c10791df226a086c06781a10596096c15e829305d6033c02e820906910a4e12a8292857b083c22d805300ae361c0c98a9685270c0c149833302f2026439488370e8e1d9c3ae91e8834300d4107833323be44d410d86630ce60d441628c0f0b4a0af418182e703420cec1a48dc9017235121a4c0c3016a355a19dc0cf22610cce2228d6483430684175cdc91b860f346e942e78d8a015c44c88ed115e07946f241a18526033c0bc805d01321c9c41a8751236a0064034811703410af6107825ba3be387471183cd1c31086e0038d311a560f3469c4213a1a600d48d8820f88b2086a106c69b20a906ce154863882ab0164020806c829f001c68d905b041e34d205fc6d30d821b14891824e81231cb404c4035806a45f2031c04120cd00d636086c500c602a40b680911b42369c6cc807900aa0a5c05f83fd1b6247c453c824f0892365c6a08255006a053c04080b91b51053e20d8da8817f366414b80551b4e01e40b680ab01521b0436286391b5e36a42d5843d017e47c453c82531b2e35040df8221029d02fe6d38da9087a02a405586c10c7216ac6d780791b32001c689816d02aa02e405f8d4082ab366c0e3829700aa001c689861f013208843958d9f1b2e209402090930ebe04d410882e91ae9053e05c82048217010482f40bf807a0274051806c8123024472880631cb2001c691809d01460f6486f8e488123434c0488e7f1cf20f8c73d409180c61b04054809d0146001c36886c5029e02fc8f88a79049e094c21a82c500320244085806d1a31042e1748d911af60834110832d130502fe0a7806300ea02740518007017e05540d982130606042c1048d188217062404e80a3000e042c1748d11041300f4036410b838e015405480ab0d8218e42d5816d0da21b0c3628209179e2f24108843307e61d8c02487e90e5e026482f810a8427062470e8db91bea35fc21e80c30e0506ce36886c5086a06cc1818209041a0ba470282131a9108363628d8d042634fa0d9ce1d1bea352c6bf841b05d227320aac66b235a053e03186c10152027405186c5030a064c0a791f114f2094c00c806d00ea001c68c8d0d1a6a34c468a810b1a2e015414b8447083605520a7c063032606140d983b9029e096c181820d013a028c08990fe84b71b3c36885650d861b1470e8db90eb238842a78bfb19a60cd4616414f83261b440c283b9013a028c21a814f0606083408980708427106c4f0420d8d9e1b442b280070d861b1482d8d351a6234542a78c2c84131b0c36086c5179e2f241f88bc4829f1b3c36885650d8638746dc8d4b0eb238842a7814e8367018c0558bd682ab00d48aa406380c6434a048c6c513ba272419789ca80c7018c10686c50d820a74129801f190d02068a9808080c7024486981b31b4205f403181551ae906ce0bc81770412360c0aac4ad02a9024604890d2821f272419889de8123024400382a3021e084c689410f8546024412d81b300be116461e82a30666001c36186c51a323444691905b021d096e15180071a36084e02c80cf0366116405741b38cd619d40aa84bc8123434c02d82a304260344057821300b6001c0488d1302660bac08a409188b6084c003825b012234d40d983691c85096e0038d2d04b606ca048c459229610ec1098091017e44d426f82bd106e1ca43f2809905ce14bc2a2906885d7005c8c642e789be) (q (ReplayFast.packedGroup 6 0x36562b7859c9b27017c25d4d9184b201f48e691e6868b0a841a247b985420b2a01cc0390f71363e15380ae9b1b1eb41ab4d8980a6444a3c9c0d50e9305dc3c9874902a1361e0e1825d23cd0b0e16183271b0b02241404d5d88a235726c1c32b04620c626c0d0a70f5d35fe19a8d7da082412485f4d7b835e14642b44d798ada166233ac6750fe535d62ed86a69ae31bcc3704d6d8a321b826b5c519087d041607081628203041400b81009acb0e542474d61854e0d326afc46f087d09c615482709abb0e2c1e04d5b8e6e202a1dbc2e30cb616721d7c3af00360eda6abc6ef0dc1354e024842d1aa30e141d84d4f859e353638d82de9a971c0430c45578a4a141c2ab4d498a2a11bc24e4d478c1a23c26a2c7d10fea165c32c848e9a8314441cf84289a7f11bc1fe4d3b865e0c2269cc3a707f934d626590b69a6720e435885f69a6311b42244d2d898242da695c6f50ad1349e167833105dd348e3048d218dfa17e21c3c67909f6168c027838707613476236849c8ee31ac43b84d1b874e113268cc4071039345e122831e9a2b148426d4d138af20fd2688c32b0635343628b840709351fae3f585549a170e5421f4d09859a0b8266fc57d0051336e36c863c89cf14942734c878e0220c485b4c6f8d2642da62dc829216d316637b86e0987f0e542cb4c3d8afa15ec0144c3188de126a617c47509b5069615f81a498430c9437048458a12211260ed1c106ad3006383826697af1bf43044bc5848a138254bc61f0c9642da53ec83905a245a41854a7996c21a9a4afc2450631242e168830a91e7072c12648f180f201dc42448ed9056202a472cb61216d237e44c87de91a30c2c457c79b113320ac85b48498ade17e2422c46509d1210e1538315233d210606480ae907f005c0fa483d8a2e127a41dc411082a0e1483248378afe0fd241ac03d011d20b600e8164904b14fc23a849a9047062c07381628acf13d482245618ace1b5c2b0475380fa1d4c0d1482182fa0ba4084481d88ea144c29a849a9037038440cc18302c5205e8a687428f1b095c3c642138b0e084a1c6c38f071a19fa1b7c51b08650d9e1b783670dc12056236843e86e31bdc1b84811819643b21b1c3630dc1203622e8ff6900f064c08a4803a1860d52400c5790b451ffe28386068437016c10d47f98a3a1b823f3c343015d1cae0ca87e683df070c11b872b03dd1fde0d1865f0b4d1fc631780ae8fdf013c1d847e9834601fc3a9c71f0ea51f9e157906e8fc715e425147d785a20c123e7c5a10cfd1f3628090bb06091f2e28e849c8f930b7c3c287ad06a91f1e2a981a28f8b45c43e1d07f0b4d09f613e86e08f830e0c1d847bf804e0eca3dec6d90c891eee8eb91708eef03143bb47b9891603da3dbc0c10eed1ed68b8912102a51dae3b58732802300442d347b3a39a01f23d8c45907060f023d4c0df02291e9e0bb80db22e11e96019807c8f470abc1a5477785121dda3d0d0790b391e5e1c183b48f271e048b8478d8512070c3bbd137046d1dd630f872506ad1dce1c483870cfd1db6157834c8ed744cc8b847678f1e1e0a395c72b0ed11d8e09880fe810301cc040420580aa0812375c6b90dd51d8634b9190896b12d425b475f80ee47a23aec6b922b51d6e35c904a8d671a2c3594759809642323abc6c5212d1c660b88718857701cc15d47518d7e45aa3a5c6bf23291d1e35c90c680cb0f9477d405180a201922fdc6bb0bf517de35d85f68bf31aec2fc45f58d7617d22f9c6bb0be5139e35e84e689c71af4271459b8d0a166a2cec6850b39054603a8150810701cc041423780ee08da0a9c07502a501f6039807c87f301e41fc421180aa0842105c05504150426029810887ef01e41fb407f80e601fa171c68905c50b8634482e085cb1a2417244958d0e1252249c68709251246343849085bf1a2416f423b80ee08ea354c6830d511b9e35c86e6860b1afc18244e98d7a13a2272c6bd09c90c2e35f830a86131afc18443078d7e0c1a356c6830d59123e343848e8dd31ae437446ed8d721bb20abc07502ad167e342859e8b2f1a142cb45998d0a16623a2c68b20e51cfe41688208e7720b44004739905a1e4a39bc82d0fed182e41e860a8e5f20f43e3472d907a1dca2d2c8250b491cae412875a8e53209439b400b906a002a299c8350a651c9e41a87be8e4b1ecc3d8471d8f661e8238dc7b30f191c1e3d987768e0b1fc43f747038fe21f8a380c7f10fad1bfe3f887ca8dfb206c40646fb9036200a366c81b0f911ade40d87bc8d6b206c3fc45ef909217ba358c849100d19d642487fe8cd71ea440c46638fd2205a235c81508d5197e40a87568c3f2114366461990861b32305c83b0d99182642086cc8c0f20fc36646059046197a2f7c81d0cbd16a6408861888d71f3c23540138e0e004a2d3c7050025169638080128a671bec009425b8176014412d423982de08e2298c0c7007a449a281c05d2369140634491a089ff1a8435844fd8d161ad227dc68d0b4913863608606842f017410b421580ba085210cc05d04310c6e362831a893b1a3c24e44db8d8613f2251c6c10c15128636184fe893f1b0c280449b8d8613ea1e0c05f0781045602d811480e3016403844618d1a16a2226c68d0b4d112e34784a288931a3c24f443f8d1e126a1fec68f09410fee360860887eb1b04302406d80b2) (ReplayFast.packedGroup 6 0x11fc25f848b098a3bb41d8876b00ba146c0dc81b505e6244a02ec05900be34a419e805d0dc20db40de855d1b25017602c805f00b63ab406a805d1d92029c05280a3003a0d9483491710e7a1d0c8ab813d220610f4758816320ce0c041888ee71da20a5c174833f038e08ec108861d0bc216ac31c8efc887b016402f805b1d5a03548b8873d0e3e008400a83b1082e0174764809b00ea20b474f8d53011a3bd477b827504f610f476a8ecf018a4452416c0330f26020c1808255065105de02c805f00b63ab408e80ef11fa05dc74f809b002a023c7f388728ed7016402f805b1d5a0474077885882ef016402f805b1d5a03544168eb102ee1dac83748fd80be016c6a484bb0a6a1abc47e84cb120941be01980f6a0cf028c00e9066a0d3016402f805b1d5a028c00e817d02ee3b9c7589067861a058a830c67907f9417e30888e49d9f0a2c1488ece86d720bc356436386d60d8a82dc233207140a602f805b0cf219b425e4ffd8e360b92753c67109793a1635490cd05c1396e02f805910b6423c72d83cb1e05216e1e9885a9cb7017c02c908f1e09216e1e783d5205d17262e4885b1cb640a41e783c907a63a9c742901a9d4f396c81483d3079e172442d86f51d4e3ff2825c1c7040940de6fd859ea053396c76cc05f1ce1396e42d85c900be016472d90291df23bdc1eb8ed91dd940a672d805920523c041e18ed91de140a672d805907960f147778ed98dea3b627aac847236d3b667428ea78ad204e476c4e858042005424c851b0761396e02f80591dbe3b8c1e58ee09c03087472d4d6b88da35aa1a4c021002a1a3c34683b4801f003c1a44de78a12379a487ce01234523667c083cf1ef9216e753885b0d5e244c742890f0ba62362753cf550b913a9628e8814922b194417048d990b61abc48988c9122a46dc46c8e9990521e146fc4e719ce20f941f3902a9ce3409c1f490288b9339c402f80590b923a9242cc14110b139c674c83cf1ce11bc635086f1215d3a6602c8e991d4d23ee2b7860d0b31216e47d885aa04315dc27d4ecd8cf219b425c4e759cea3b3242dc85b0d5e01648108f009ea30c9c62c4e858d463a1247dc85b1ea223ec1f4805f204d23ee35788fb2043132c4464fed8dee38e27a8c3d307aa216c8174f4f8f0a0b922e4cf5107d23d3a2e2c5c90cda17127f3c51d1a393f361e48fea9eab007400a810290b7017c02c8f5510b63b7c1f38ff29f3f1a343704f9388da34e628e8d389f231a4c3734eb9880e0fd242dc85b07ce0f947aa88fb80be40aa42dcf5508ba1abc02f80591f22132c25f84cd0aa623ec482885b1d72147409c8d1c9f233d5402c805f1df13d561e783cd079601647824efb865e433a76cc01d002a03fa1bec37d07ed20b6051882c9daf20a475ec78505bd3aa60f385009d373a5476f4e9980be016475483cd1d49384e30a8e129d2f141c3754e95879e0f6c7f347c9859e1f22748c05f00b612e2746c21d043e3b5a745cdfb05bd1abe35086ae9d0f1a84742c05f00b611b425c4e819dc604847554e7f82323aaa73ece7d023e04947984e7d9e66046c7ac4e7b86621d1c73cc3551cef1c944294e75843a3b62738c3d51ea939be1128ebc9cd7378c8d14e698446087c7cf4e6580be0174730c5770b8d397600f81fa9cb70a2c1024e5982ee05e48624d91864a0c6a3afc459078113d6050809f0c710c0e216816b870a103203ec4f502d50036387912e80070c0c12c800302a200040068d9080071d348968e110e461d7c001807c9b230a246c84e5781920232729c517080220923b7c17701b604643da466b818e01b2314c2370ede19ac3144e51833a393660e86ac9c9306c42b24841908220ea2fec4550bfa0e4c2074e438c121bf42f94e3f8d621e0a71ec9bf125a03cc50c4e3b90521fd42cb4e398d8a0c8c3704e358d2a1a9a719c6f9210538c601f806e876f1f543ec86b50e360eda717c56f0b2d38b60c38d8e9c571a4c35344878cb2121c2ce42718af21f8c13883f4886f101c21b4e298aee168a6a8c4fb0b46013c6a84e278a0e14942714e258fe61ac42f94e238c2a079415a82689c430cc41ab4e1f8092024a6f9c6891be500b601680809c3b03bc1714e1b9f9a3cb412c8fd49c33132c8684e178a1a1a1c70ac2d5066a36da709c1e50b3d18163028e0f8e02123a706c61b0dd13826316863e9c0f20a43c291a29c0b0b84700c71b106642da6ffc5db20a537f62cc8dfb8d6a1e226fcc2cf05c137de28c8d1c9beb1a0c19a875a9be741dc2804df190521e142804ded8ade16626f3c4650921379637987449bc71c6c3ec4de18dfa1e726efc6090d6a165a6edc6fd0be92f5e5eb85f49bb31afc3054db78d7e36da6ebc4650a4a41626e9c6971ba53756856884c9b771c6c6dd4dd385de373e85b8dc98e2220ca6e2c475093d370e34b82d505c21d9c1774dc18d2e0b5419690c49a97352c2474dbd8fea182c32985989b7720cc3544db98d72184430e90d89b6f1844119883922d20c126d9c6d50d9e36c60eb81d90cfd36be33f81d9210d36b60e482149b5703441b482ca9b53103c20a8da78a2e30ba6d2cda50a96154c7c94da5a042153c7c84da3831a0c540b14da18d321ba26cfc0d1031202ba6cecfed07b63ff26cdc29d04d6072c1254847908e209a6ccd0510d51365e23b84ab071e19fa6c9c05b1b25))))) (q (q (q (ReplayFast.packedGroup 6 0xca691c6bb1a4536ce349861d0ae241a42fd4d638d72182c4148e2a91db23b471a47cf8d4219fa00ac4f90a2e100c36183ed087200543b08d630f9e36ca468c2d1099623426d9c23121ca2e526b1c0150ec2145c21c84f908061b0c6b187cf8f9e19b46c5cd8b0c82366c27d4d8b8db218ec15491229aef20a435347cf8db21b546d98253014a0a74014828501d61f3a6b1c76103020a5c41183ed0dee02046bb868704621bbc6b18a7d05ee050c71e8d589ac70bdc0a18d629aef0fb41188d738d0e35be4e18d6994fa26fa6b1d1b91ab33d1c799854f1e9535568418284802b09040b085170872100c6aa851708721b6420084030029125624a8de305c935561d58d4380ba00a25cacb91172a343e3428a7c850f1a2453e4015876a00540278287118500ce5b782970ec200ca430c68b0dc236c413690e704a52086162832710411d8600c801704a602a40b14297813e0274129802302c500ce28b86c3006609d6346808381061b820c0c0e1020500ce20080a30a2e2dbc36184170066020e13686448103060c0dc403382961b84345808100661914162898713c628645108a1f13ea273c2ed832f0ec100ce79a882304aa208414e8253003e008c0e880af0206060c0c08275006603cc07880830e421e04430829690430a140e581fa852f380c72788211b1502063708255010205b614e864481033cd44118253003e008c0e880af020605b40c18275030200cc04089c7136626c419a8e4f0a9e3952040cdc71b9a36fc6bb8db501721104029829701012dbe05184f90a2e100420186c3064a058412086e1018a23fe461888780521a0621c804f050f0b1c14242759ae635bc2a78d62830335546ac854f1a8503163308f36805b35cc6b78d691ace343c22080b903020a5c01640a389f2052c28b840108061b0c11883ed04aa09cc137842d04ea022c0448f3501461a0436a887d1186208c443844d0cf619b42bb8e9f050e0aa41528a3313ce21ec51b8a3113a6187419a90111f8e3d847eb90150882081c0bf80c521ad221e4408689110d22065d38b6f11fe2eaa340c6c304620fb437086810d1a21f4461888102961a343408231110f28cc51789e70c1a221a873c2a90c8522065d38b6f11022eaa461c23d02be02ba051c2730146230c230823107da240c872c689143a3e3e35d888114312186430854b0aa6373279ac2a71b46063400e80ae92072e445ca8b6f11ff1a1444048c384620fb40b082410052240c461868914fa23fc814844c94fb1aec440c60d1101028e139846101450a368148028814709bc1468f350206028c32248878d7e29f2440c56f1a45028e36a868709f2052c361823107da1bdc377888102c6028c0c180291b4a36c43488f8f21ca221a7c7c8870c1a27a451e889185a22342443c9ff148e29244f6832f216e42cc18448818d0e08f40af80af0372369444090e7110e1aec4488f8f1119439e3068886a1cb1aec41c91690d6217e432d856f061627a2870ca49203b1ae47c7c69311c93cde02d805f09792d865b086ac851b09bc27c86c3051a3cd6011816104a63a3e15486409b4b3a3c2a585531b4a122c79b4e8f9e6a40742a68f8e9b971a4c34b8b64851b09bc146864096df1afc35d8b6e90c3372c2a78e8e851b09bc15486450daa18e4430828c9a671aec69950df831612f2720c2f71c813d4e35c86bb177d3cd62458f530a9a3cd2146c0290d4636c2001c28d000539462678e509aff1a6c6bf4753816a1d4a3b0c6bf0ec11fa62e687e8887b02d421e436981a20da277ac60d1de941be06b906e886f145c21b474981b61d22273c50709cd428e37a86448eb71a0c3ad4e5b831e396a19fc18f067d36563068d948cd70cc43a342bb832a1db2059c0b3057501f60c7807c807b00f43354567831e159a2ffc5ff214542be0478049215d23c603980771112217c4788882a1b30e141fe50d58032006c869c24d015a103a868c5710bf1431e26d867d210d431603a8077121542be00d80451a7e104a856c09f01420934013840ea143116c15480aea12f19c418c509383d6099a600c1c9225d23c647881eb1802203a847c5350abd42362e881e50c2a35e2844c29f0431420e011801703f541fe06f8017004a0ed47f383b286d30da40dc50738392085a834c8ed216d419e2bc84fa9dfb012c0814e718a1239c277ac39f1b2939c62888a0690b740f44e34835906a423a032c8351e060194782483590b639c203ec0ed00f9031e06388349db3267c4d3839f13413b5623784da820b063c0824ed18cfe1dcc767c58300513b2637b86429d630d3c1a68323210d3ab60e890a09d3f36c433f860304a5396e22984f70a8538ee2c2840507e938067008e3b132e079c4d34e3b83c607944df4e0192f626340f5897c9aa7006c07f49138d461702482c191069923f6122827e90b30124046482d8c26165a3f4c6950ada38ec35444278a1e109a3b5c2cf20a917262848465091d15763739049216d10f601987e886db0704700436581de37da19fc4f702c90cf633084bc842305c410842f383ea113211dc23b03450ba628b8164847705c406a87ba80bb396c02e4211818236220dec171036b03548b8405d9db201720bbc5170869017602c805f0b92017476f413d806602d403f405d80be016477c805900be016c75680a30136008400a811d02ee) (ReplayFast.packedGroup 6 0x447e200840300ba446288ec331121944660b082410a3a230c0148089075210e288ac023004a094c0568414a22706341a547eb8fba1faa888c0ef05c129ce3448a72814f1a4c35540218042029a887d1f3216d4436673910b8d4612cc33c89128d5703cc35548498c1a2122690c68914fa340a539ca7d19ad240e34d83310dd121865da8bc11a422eb2053c0a7082900b60168a7310c2240a883c6a3096543d635d85710d2a207c85a50bba1761f5a430c68904620fb4880910714fa2864880910707da08c43448a7d144a43d48de909108ca28fc4f482d110c2171451c48618d7615c434c8860a20f440487a91bd212208c48838a3b148e29244f6910b0b9a1714520510b814627fc884c32f236e42cc3eb51078dde43d431e5103a34643348db50f588aa0aa487a490394e600b44819101a1ee094c05690ff882a43ee1c983850b4543e637790f702da094a87bc1d9039613ea481c23107da35cc48150f584a6009c20a50f38d26130446fc8df1c592206440884ca1e3044401450ef8cf219b425950eda17a1ba2875c18b01ce0592874c4c111c9439e76b86ac8bf31ae42fc50b590521aa2690cd211c5934b635d868914fa182c6918a3d1052193469649158c16181c41490a7122a1aa2855c9b10982410280ad0571c59404635084b29faf1a7c2e04fa79016429c1724f8f8f060b7a7a7c0f312693cfe2b88d2294e700b453984551536395636b863c9c9f3d3c4144e2d88ca389a701c02905b235f623c867e953711541ff80ab014e19046f19091153608f41a682d91b22039c25d4a9b84de10e4120909100522a1e0218064906b123c25f8a3280cb20d40324a73805a378c20a8393070a393c53982b104de0b1c135883b089a371c36b86db15362a1c6be4d598dd22b5e30d863c950f08c41f682f7150e1a2456b8d58950f27fc5248a33150e40540f38a290a4a3e9a6bec415004a006c0818385004208c41f683091c0638b46be4e03882a0e44848901095af29f480a8a2e950f2b5c5438abd0a4a39ea54dc41507220e4c362909115360c4c33f869f036618f254dc241047a3644338912f153618f26e3c415070a09bc21c4a73805a10541c283930b4609040168415003607ec5394ba1847a2e840574a7387da00b48488de3082a00841c88385004a006c0818e4f064a3954142842f047a02240578ca714e535663448d59059e29f45ed4da584620c246bec9c31c0626ec4e289c7136226e46d28465208242d47134d598d120a1c7eb86bb0d1227dc5008a0313f61194349856f2156389a653c3250d8a1bd474c86e11c5a371a539c325050a02245398ba19c5a06147538d9094e7090411e823121ca065c195912f05ee29cc3448ba11f1e331c6628ca7196232e48738ab697431a245d08a7d145e28fc6d284bd0d22289451e89d50a4a35f25d0cba11e82356479f8f39043a2b1a5d0c143237129ce18482311ad22e845d58a7317662ef45df90e78a4a176c7aa50e5832240466c886710965395637786449c9f00b420a8025070a0e4c1c88de30d8a0fb40a5831702ca060c727826f04d620ec22687cf1aeb35d422684390db619fc72a86910d1208c48088a7d145e0ac480aca25147e149473d89d4a02328044fd89830c1a15bc030c5db00c1395650e8691148e28ec4c885db1ca935d6012801b02060e141c9839107da10e436d867f0d2226ec4dc89bd138a26fc4be88451b4a42d46ba47cf882a0e4c1c8868b0f9d3f5e6298a7d189d3f1e53e8c5e9c9f00b420a8385072609041928e4f050a168c79b4d9d9b3a3b8a7b0c4391e971b5c3224f379e6a10526abc68b1aad3cd600d81fa9c9f00b420a802502ca062c18b839307220c943629091085e393a74fc68914fa28645128a2f147a21146d288de9d331bd42b24e4f867a1b5433f8e4f0c8139565148a47108a42d43544e4f8d4606ca6b7c231067a1bbc1848d6e9a4315bc69087e0867b0cf43704e0394fa2e9a6f1c6f71b9b0b143224dc78cd236426dfc4551d91007e00f80a504a535c63458d70805b145c0168c2e90c321842fd4db5908e42da2fdc5710c3a17ea6c5c1cb0899359e12980a5005134f638d82e096df3a6482049118dfa213c374490d983a410247fc3ab110f07cc226402d806600b2440c82b236d00ce37a80328137026c044888690c31cfc40540338a2e1004019827486131a0c3438b9684eb0a5c2b2818302c6008c00e8253046a439a062c183015d028e1628ec8806713e428b840108061b0c192816104821b8406288c3005202242b2843901a22082016c14b0462028c019802d0db2020413a86f713ce28dc4fc890b065e1e643a887ad03ba0d54158828484eb0fb411882750dee2ddc5d58b6b04621bbc5d78bad065e1a4c184871d10a61ba430e8ba90aee362a13ac8810d1209d451940818806020402e824102c2145c01483ab0871020612081610db2145c200840304620fb404088fe9043013c14245f98c1620a48db42878d1209d653e8a2e810324444648287121900b601980a30a2e1b0c5b7827508020a5c79a85170d860fb44308231110210e41ca8761030246f414b8823029608c420b825510421914040826d0dc20bdc0a19127005a46e471e860d0ade17e4405880f0e6e1c746ca81e705ba0c2c54948618d86145c27c86a110c100b669e8d6700aa00b2019c0a3002a)) (q (ReplayFast.packedGroup 6 0x3c626d9c23107da437c13590211b650a6614c880ea1bf3c3c87d840e9e6f1a1c3468f15048208c41f686d71dae3c6479b8f611f8f36945214f618c1e1aec3438f3f9e7e29145188f518d2643a279fc6871b493cde12086d71dae3c643468f1504620fb46d9cdb314213c662bb84fb0b4607cc1c2907d081d36ce5098a09141a13046d94f158dea144c6104f0f88aa190a76bc47d02c2136a041cde301053a7e37b86449cbb11d48834cbf8b9a1aa265cc39f0fd12ece5c28bb31b4a2ec2041c231002a369c1f6808308ea397465c8d0f18f6331c3098cbf2022331265fc6890d72182c41486930d52173425986a3197d32e63448c77197236948838cb69cbb11d4041823d046200546d383ed1cba343c74f84b3097619c433086a1120a36442788c210dea291c753c4c114653a7e8088d0f0d12283c30990e1148d397623a8083047a08c400a8da707da397425984bb0ce2198435089051b2213c461086f5175633fc2608ce89cbb282c51d86890d76183c69186190cb21c041cc848e9c871a244724da58c1e3cfa5d5ca0b145e183c6964083802a369c19286c50106355c2779010810700546d38083172b1bd42898c210cce09f633084b281070fb400a823101062e543438f531b4e09f45d58bb3177e2e1c26086930c26239213ec27d1b4a29f430d856b0ae2244c5d8427d84fa34ca6d3c38b08a2103a6d2cd2304fb183c6878b8481072ed46878bbc802b00540419091064a369413e402d88aa0abc016427d9b4e0054041827d0eda0d3415f86409b8f470c2304da7802a0c94041909106320c7433e82d9085e05926d2c0ab082a0e44217c42f031a06447539086885f0c6418e867121bd09f619286c50dee0b1413f82811b7e10bc13e84150cd200946bac31f1acf0c646aac18d02c9020e00a80830a2e0c942018401218e05840af8d93014b069443f81f104fd020e00a8517064a431c0af80831aaa02946b38d6f869a0c626b3c3250a2e431c02f805b09f23a9a6aac0150802145c19290c702be05842018ca7834a00b443f827f039a0c641578640986b1aec2b7860d174341e42cc4a9b859e3b5a457c2af0c8521fe0d2802910af022c14040838a2e100419286c51ea20b1416186670cd209fc14084db0632022c0af83411cba02ba019c6bb0ade1834721402d834a36140574015802a00b48808032805b00cc28b86c3005a005442b868d0dea020a42bd0f910c621d443f888f112621ac2608693115e4312420d0c510d500ce01683ed0462222401988410d1229f448048418d0e29f444140339a1e232a00ac841002a00cc010851b1536329c044883a9083005401980210a3608f474c8a9b03062102019c0331b4d1a0661a8414867b01d4039888506ee16d4787428d8aee065e351867e802b0a3436b87cf051a10ac2178015032e10541c9844d04d63d82146c197002a2a6c20a8393070a3f1a0cbc33d002a4244016828d1536065c20a808922cd0a3603a8073085e10ac78b8f1907863c520cbc33d002a0084192823d0d8a00b403a823107da2a6c6ab8dc7082a02bc012801b07220e4c1c281030c8a1b540cb8313030e19fc1468da4832f1054010823d015e0e44848868121ca065a340c415072200848488ba0867b00540408015067a1b5c340802510ab10543e7c4550c791a0619e842f1bc600546b388d1062e008412086c5005a01d40b2802901561a0413587cf07260e44215842f07da35d2340c0ab04820c9479b8284867b005446881811bc6359c18b802121220c9411e86c5005a01d411883ed1536355c20a80af07220e4c1c2818b1ade0cf436a867f051b1a4474f8888810302746aa401584820c9436284030a2e369c0b080810d1a1b8400a8273085a022c146844c802b00546d340819b4e058428b840108060904192802d04620fb442a80291186022c3404015802a020242ac8551a1e215a610c6c518412b362ef85d315992f3e1678bce803f007c88f9115226a424428e8d1d097603fc0978064a27f09b4321513d9c9e42da89dc6831a4615ac2d151398a3a44de1d3843ea23f090400f8021226a40fc88f50d9805203fc86c4971899613444b8511f803e090488f51358a3a0ea4898c08b087144a6055834ca247193c85f511f8042147421f849d07520e1401480df09693f1e22682730871242e485843e9acf060c0dc8d5582ca0284012841498c30e1421f4c358726168a485c3850052038424e48d1802e006c44cc16501561052448c79b0d2622623b0c3271ae10a5e3418685176909d640d8562803f11bc28e84db223e100414b801f04ea008c0ae80e104a608d41fe82a9074e10b432186d91aa909d628e86c30d1e3d4423784db223e10043b091bd0296100c11883ed1ace07640e58db11a361a4484082750dea1bbc891868911a229f44488fc7186a33ac676910912160cbc2e9871d19ce214c70685c491231a2453e88910d1230de53e8a3c91a323446308cf5186e33a467b85d92211234652388d113d9448e1f6912884eb11bc28e84db223e1d8420184010d1e1b0c6b38db10d22072c0ec8d1b1ea2052c11883ed0dc209d4136912322521a248988d0f147a22446768fc7186a0cbc485871d0c7e214c7064891899622444f45131948e27b4485879b10561aa485b85d9099633a2894c9c31a1e26fa891c69f036618fa890c32d1219) (q (ReplayFast.packedGroup 6 0x287a12ec2b10c81026e6d38083218e026c5078a491356185c35c825d14760bcc20784551a66353c5208a470d2a30dc22a8d4f148e21f437a8ea71c85097635c861703d60e7c12e8a4717571a1c30387370b3a15b41dd8a4084bb1ae483d85cd1755026e04190c70d0e369c1f686bb01360bcc20784551a66353c12e90d594223b665258a431973183c6b4425d88aa097461bc6f70c79097635d868707da21f437a825d0c22182437e84ef0d26203c1068a3089df1a1c5228a370d2a43a2243ca13101e283212ec6bb133e26bc4d2860f0d2608362608e428137020c04d90c71b4e0fb461b88350d76431c3438da70d8a0fb476c86090dfa4354191820d04ba28fc51e880f0d1635c451c84ef09e21a7c843831d0cf60d0400685c6841b1a1c35d88350c0e1cdc5058a13197227342b781eb090e0b3c10650d58d761a1c41a86090dfa182c4258da707da435412e8a3f13f628f440788c31472103c34f83930b82275430d8902a1ab1aec41a86090dfa369c1f68a111416284c4618033101e103c30d8a0d07263f5a76cc68707da269c4d686ef04f930de61b8ed8a1a707ac72ec2cf05bd30de35d8687106a182437e8c3704ba28fc4078e5d147130de34386bb106a181c39b861f0e36282c0f58c371b66122c6ca4ed9906a269c76c87e91cba26a2863c6871b4e0fb47a989b7138e265c4e1860f218e0bcc20784551a6635a44e050c793863d4c1f689b7137e09761cf860f0d0e18643038a7d0dfe1cdc214825d1de942b67fe861e9b4b1aec58f8c9f193235ce3088d698c121bf44074d4f8dde18f2699d0210b8a303c3204d2d83ba4082683c3231ae1230e05088c299731a1c35d8b950c121bf430f871b07da32e44078c37192a0eec6484cb98d762e5430f871b197133be343827c9973325c61bc1eb05c92e563068c3685e7009c00d82f290fb02b40508286901f15c430e85f2884718443078ade84fb2b5c019409b81060fb4118887d013609f45ca89b9143a1b2c4d08a05143207ac424880b101e1cdc3838d950846099a5cac08304fa14145ca8511142232e45074b958d161bbc71c8b9499730fb4118808310fa026c13e8511141621244058511136e2d2641590a70a22267c0f5903d09120b9213ec08310fa026c13e8a1d04620fb46878a1884fb020c43e809b0462369c1f6868704fa2d2458e89c3149226ac51d86b903d62764653cd4f0c3d2d2665c8b490d0e343c41a8a0b1a4634cc6d2856b0c363f5c51c4b49942228f465389ac84fb09f437b8687010621f404d8ead0462369c5a48b1d138629244d58a3b0d7207ac30f870704ca33a61588644969308c41f68b490a2620d435d8d0f0d0e28fc7a88a2e96931a1c71c86610cca343c41a8a0b1b4a34cc6838a38963b2d2430a861316392d265a48617192530de308860f163509f6041887d013608c41f68b9504fa1a1c61b8a4684fb020c43e809b0462369c674827d1356283c51d8617073e1fa45d5ce5d148109f61f682310d0e29f45ca8835175634b4289827c99d30fb46b94cb98d0e35a2653c60f0ade0e7c42481eb1ab616725cad0ad0dde230c207802702db05b412648c38dde02b4143c2cb1e1d09f61188da70d8a0fb461784f9062209f425986610d461b8437a8c8b19d233bc5a08615197109f614386f504fa1b8243ec023004a434a04dd0d50136009c179c393070a0bca04dc40f21ee41f2041cb950802100c04185051dae0c9404d90c702be21f44398ca690fb1414286832503fe21f4653402d805a190204dcb950802100c04185051dae0c94120809b229a21cc461514d810614345ca8505064a3b5c2018241013610040ff887d1187230c617514ba29228142878a16a29314442868a08a28f176c4c35145a3560d528a1c047011d2e566d38083172a1414502850f228307fc50b4b958a2214345ca8a08a22b06943225101a06643e66f1834c9e6f0b3c79b50e59bf60b8a870c1e71541437e0f38ad89ec31fec3fe871b0e023d84171509783ce2a8a818c2b104fd38d62e68e3481070c9400a80831bc640cc8188da7064a10ba623c60f0c1a311a828c60f0c1a2e12217c42f09660d3484b5033813e02b415f840f0502006c04750318cfa13e418f4fc78c3a240a7b0c65d09253cfe307860d19113866307860d1929373641690511c5536ce343861f0c32182c472871b0e0220a432786930d5a40f42478593147d20d6307860d14151b9630e8032884f4334353408381061a3478a80150dca109c6d98a1d04823d843728231106936ce00a824101061b94213868d1e2a08c436b8ed71e32287441ac3ed106a1a246d98c7d1b4a33026d9c68907da36cc6d28a1a9b670fb463f8c7518f217ec405882b1c3120d61848b7f1b4a2e4a372c6ef0c8a09ac27d85fd0c79109e6d98a47010636cc3468f15084e373451984c114921a4c4ff90b710661c9432282b106aa0cc44ec4427802a020c6d989c30d1a3c54120832507da1b5c37b8ed71e3227fc5248a0f1466290434984c1216e20a441987850e5e1f4439284270ba61174158863b206640c43728354884f28cc1cc845d084e20d403d865d050a3cde0ee82de9b67020c3468f150482005479b8db31ec20fb411886871e7e3f1a7b0cf19204200941358f0f081d3cfe1f682310c1e1aec3438f6104d6408479f4f6187da3c3c7b0840f004a) (ReplayFast.packedGroup 6 0x29aa5cec4c10d26237c5ce443b8106271c21d801519db14242868cd288771aec343909107da104420980ad08760e446768d0319ca327c70c85090c0e1cdc86f8ef499db0c94180903d19da323c2888d0f22b708c4217503da2b6095430684c10a1a1aec3438d0f0c0e00cc853882b052a38d4315881322ae479c0e1903ca2b7130428686bb192e183c721869109651f56306839f091e1f5435a86cd0dfa3bd4214884903ba01ec11882829b7f230c6df8410a19708c48654e4985e621f420a4dbf8a36456c74c435f86461bdc28d8e491fda3a6405680ab1b7e19a41af90a906320594011824ca2bb1304601515b9186450620a91411075456635d868719d62d2c66b914d8c2240528a4c1eb1869451e35d868722990a1e36c82869c93105400d851b1076392404651418036395a874c51b0abd432e0a582cd210d42ae338867b0b81361e0b2834d063929f630d86408f670b3c70082de884b0e7c28886bb0d0e00cc3048a7d0c461ad43668ef5085210940f68d8701721eca82fc1e714bd40a600c85029ae30b2c3204ae78a1a274a439c56d0d2a46723b8c2cf0d3a17ba134c60d0c222b9a04dc4c11751020e04d85171dae020c36282690ee228844d08a1d137218444398a1f20524502439c8730802100c6b8502987da1a4c26590b710521e14404880f143640840ee8e5d139d1dc6134809b0a2e020c36283ed137240a43778d571342287450c861103d61dc2814c269143a020c13489b9134218445108a19143e07ac2b786930bb2414a6b8ccdf0dde1a3428b8d4f0c8a13bc8e1863908721a7c1d5802908ea073a66fc46109f60eac66f4b498656432a3b8c56f0ee22d2466d4bbf8d121ae48ae486d9bf60b9242dc6b90d26390a134c09b0a2e07fc13444efa3ea1912134c083013609a428b8ed70d1a3fb434384030d8a0fb427789f913fe280c4ce886d0a1a1aec30886090dfa203c23a8bbf13f913be134885b09dd352e8ff864490b71b1404d85171aae3b5c346840308ea1a84617830f0cfe15f4814802907561184023843889df352c041826907da13bc42d86cb0a1a28d451984c50d2642dc41487851012203c518902103ba39744e9485b9ae2131442d4d718d721a1c1f68a47135a184430f86090e361bf44078a43204207748b3485b8d2642dc419872510521e1435c8e4310b618444ec83311cba09841aa485b8d2642dc4198725104e1e3c82388290f0a26ac42f89a513320b3c19890ab223913be34389af146e292c524850d097e1aec308861f0c0e13bc38d882b2042077442d4d4b813609a428b8f53138e07fc04189971386184434383ed137a143425f8d4b0c32182437787010dfa203c4e08e29072a123c32c8ea69a97020c4de89c50d0e1304349899720be270a5d5cbab17812efe2bb90210d46168c0e783ab00512eae7a98aef177e184487442698136145c0ff82688f13203c4fe4707a3c6264a240c6871a9509a6240809b0a2e020c383878904d2145c3c4868708020fb45d5868b0dde3fb48ac89f897571a1c1f6888d140228d437b8fed0a1a199c01984db0c36451a3c4c9fb229228f2383c4810136145c0418789147609a634389c3146629244d58a470a1a1ae40f586150dde2eac30f83950e0e191421c82b100f609a23c4c4810136020c8ad851707da458c8b081eb22d635c42868a3713a615bc35d8687059e1a6c72e87890f061ad42f784851b2935c60f5860d0d761a1c6b8516b8c1a1aec34386ef146a143430f871b22cf39744ed51618d0e26b48b089a4a2c71a1c4e289bd22c31bbc8ac515b8d761a1c4df8a2f147e220c4d3850d0c22187c41c87250e361c4482389d5059e1a6c1988e212157240c17782e106aa06746d9c6230c42035410844818136145c04190ab090207fc6d98a3a95372a6c8204db3946629244d5850d09821ae430a8db29ae3182435a8770890342ac04d8517010607fc240448d90521fd48ad44819ae215bc35d8687091a130451b89a513a61a4c0f582cf1cba1e243c186b50bde12046ca448d8c1a1aec6d9850d146e269434981eb216e20a43fa87851b2a12341724d718d761a1c5178a3f134e14346b8515d8d26417a855d0ab1385456e7008598a1573d4c04d8517137e07fc30691550d0e181c41590ab137943a63438b65175e1a5c28690e88ee315bc3068d95072a10e431e864500f6186c15885f30ee209a28acc50d04f9455628689bca2a7032c320515185523b228a6c60d0c0e429c41587d305ca0b8432e86510926164c35451498d163fb28a3c15f214a190a574cae915dd38965d7861d175135c63498cbf8c2243a25a4c61b1c490a6634a8cbe8137020c04d8505169228142878a170dea4534041809b169228844dc89a1143a141436586c5143215bc0f58299064635c44e78a1f0d36451c82942998106026c5a48a19140a143c50b8a1d0a0a1b2c1f689f50ade1bd4851863d1d320ac430d8199053217ca5a4c5050a2245244db86f51692453634682f31c7221f42074b49a2921bd42888a0f0a0a369c1f68b4914221a2c71c88c3081e431e1c8901096931444505856f22921bd43658b4910163a9e56b85f28137020c04d8a210d7226e43448a1d134218446d383ed0c121bf44078a1b1d4e2864179840f08aa34ca753c3ed143a184435c86890c0e1cdc2b781eb0066166430d91471a9e)))) (q (q (ReplayFast.packedGroup 6 0x21f45868cc3195e1494283875d06622fca43ec60d194232ac652887d0c3a21842a380328dcb020c0a888ed0dca328c65e8cbb189e32b4292850714a21a4c34486eb06622fc2528c611002a2c9a372d09107da104420980ad01561154013839314a218343728c4b18ae3134292886118a22cc635181fc8dcb294431e860d0d121aec3728b139952332465985250a0e20e4823866b17ed1b9636c860d004e1aec372834d162607f433883190462343c285850718e92c4e3448c7319422c4c65546e58c1a1a2435d86e5161a330c63c8caf16271a4c2878b0f89962392586c60d0d761a542e686a910522024305880f0a0e32d2372cc73194232ac652850f0dc9294635d8ca3197a32ec6568c770d26141c30784cb1c851d363a68e4891db05444dc487d8c1a203c2e688ec90c3203c87e849090a3185430548139c1e1fea315c1eb03ce29421afd0791c5d09f640789c083fb44bc2e54151810609f440981510e9a237a0a8c083102609f43778151212218ac6df835f0822104c4e189ab1476283c22a8f0f004e006c1c9838503d60e7c28181fd1fae3eac7d78f990b6a2902409c27d02a2020c586885111be00544094851810605441f6862b14921ae45868687146628a44d58a3b1c5a185482b462b810609f4377868b10a109f643080830c561bd413e86f5161e146c74c887d22812c3e37a887d082118ae041815110c228a4284862a95c715f46c54861810605441f6886115c52c36284850d199d2b8e0a88a4890c328cc51490f3148d05460a8808310c109f61af827c91bf0bcc3f0841490c31bbc848863d09de115431c84150d3e009c1c9912f0b8d214661087d5102710443f0c4551a9d1f5628280148e9b1a3437a83251842146c2088413015a02ac22a8f0f004a0e4c1c280a31b0e09ac226470b8dea18f20a8c1510dea020c212d0e908491b8e2848a2c8c57020c00a84258dea09f20a8c08302a21094179841508aa30dc84882f3082a115469980ab015a0fb443e86d90c561b8c36585090a1a3334668880f101620ac8db85d515751b8e1f686bb0d0e1b8c385874d168635cc678474d8d761a1c71685250e0621442488b4f0c221862385c6bb167235cc66e46e387da1b8c35d86870e161d343ea86110c321c0c422814b069a42a23eac693167e1f5441491b70baa295a3eac57108ca1aec34387dd1012207c42290cb0bf51d3635d8b311ae63332385d0f309822efc3498b0d166a187485b8827208e240c57c46e38d0e2184371870b1c5a1494879870317722144248470b8d762b946b98ba88dc71aec5718d73173d18ae1798415212211546998bab149633b4262862b0d76390c331c6950d2e3052315c611135d149e34a8e42884b10940a844918c3a1a643734425810610946408490884b020c28680150849124600a8083084b104c1c98d5082a31aec343808307da109433181510a4e1244315860d0ade28ac28484650e1638b427180331072302437182cf0bdd1c2e30686bb20ad18ae66b850922b1124619186bb0d0e42441f686930c5618342b7870b0a12119424889a5229241542ed82cf15011d26167881f18b51c2e51183ed098215bc30686930dee42dc41488091d4d1aae1cf8d448c571a4c35d8687060218ac28484650d5643cc59e86110c0e20e439c87db0d622114407874919ce1a8c60182cf20aa0bc42b582010b8d18ae34986bb0d0e332c599850d197d149e43086f707da33bc4df449188ca15bc34986bb0d0e38b429287df0fc21c0c39f86fd10a20b344248d83219d09f63e7841082a31bdc34383ed19da271c385815104fa340a0a8cced07da28fc51b83010982183423286bb0d0e00cc687860710720a5441587d30fb638d424884e3108a03c429185270c56054489288128e17339466c8b3b03d630d42ed8ac08cc7109435d8687010642441f686630e161d3428487d511be2c4c8a68c6291bf142435d86870d26237c30690f3161e07ac8a386070e6e365424588e491bf43cc62f47d58a121aec34387d522b2183441c87db1c5a28d23eac4650a121aec343869321e6237c306856f228e181c42d905509161cdc3ea48df8d761a1c59e86110c1620e442586b1101e443430d890318051d363a686cb0a1a33445988ccb0d2607ac2b78b9c8e9b28ac35d86870d261d34306856f228e181c42d84830e6e1cfc24587d585ba36523a6cb3319961844260885a8e17218438582690d761a1c3a6901517591d3687989bc8e17218413486bb0d0e2e6c7a88ba28cc70fb44e3870b1496119467686bb0d0e0c0451f860d0066343c8a3860710720a54078882b0fb6138c422844f02f605443a68663053218aa385cced0d761a1c6698ce519b22cec260860d03d61c2a212c083084a1bdc1628f0f11be104221dc5090a1a288a212c08308761f54212808311bf237c00a8c818a12288a5cecdff1575237e2868014884b095418083ed173a237c70c8c8119d610946464c819c32095435d8687190240542128c8499031a1c66b8dd71929237e5ce88df1e7e131442d48df8d26130446f8c810c1a216a640cc830c1e216a3eac43b01061f5400a88618a1214345cd47d5864a42441f68411082641440568391173a1f545d1915b10c12e7628485110a1a32023eac325173a2e9c5c18b9b08ca13143ea4b9d8d2613045ce856f11be2e041cf8dcd0bb6) (ReplayFast.packedGroup 6 0x123403d827d05e6103c41c845514061ac4699878884fb005428a8ed703fe12341f682d313fa2c4c501407b802a11bc28a8ed703fe123434186bb04fa181c853807b05e62174207407b8d761a0c41c86b10c321bfc30390a70a2a11bc1f6832505a6121c21f8d49072a0eb41c280ef0852103c03d82e484fb005428a8ed703fe12346d386830d760fb446482f3081e20e422a89c70d6234cc13e48c9802a145476b81ff091a0fb416989c1138e2c3c19889b0891b183c30889f31412267c1698a0d091a284c69a861d104e411c48189cc8fe707c43f9485d887e35241d680ef20fa0b942be883583ba13ea03dd07d03ba01ec3f9c24105051236349869519350b4e81081f11e3100b600a846f0a2a00b416989c5147a26b40f5848c8ed307fc5ed448d887e35241ca80ef11910b4e0168835091a1b2c00a88f10a2a0c041f68bdd05a620a459f84cb0bb21ab2169c56f0a2a11bc3fa878510121fcc42485f303c207ac0f6829510ba479c2ec87691c5e0e541cb83fd0b4a03bc16982e097bb14545ee84cb188e319e85b8693147d311e4148e010f0a39744ea4b3f83fe00b441a848d002a11bc28a84db0d96311c21f83951a9203bc46481eb0fd20ea434786c500ba2cfc485858305ae065a3f9c51508de1fca62fc1e31585311e28a81ff189e1454237843f1a920e540778e01119321b46ca47f38fea1e146ca852b05c9123636580150a2a31144df85d9138e1fcc26589bf0ade1b2c2468e2a8fe700542378515087e0ea40ff846f0a2a10fc1ca856f09b63b5c34786c507da232448585d905ae38bc3f986b10be638943518ed0988b07fc4764835805a20d400a8b0b08de145434186bb0c0e1cdc43f843f072a38046ca487f90fe132c5eec1ff145d2c2e3068611134d21fe42d8a3e906b1a0c016801508de145435d8269137e15bc30387370bb2342c2cb452b872a03bc1fe402d8a56005428a846f09b63b5c2008403064a057c02e9119034a21fc16b802d063114ae00a85150d1e3c5423786bb16161a2441a8e1917b614ac6338607214e1cdc8708d95072a2f841fe82cf1c392f6e508850f146914ae70c8689064a1aec1f686071072182c8538739208e1eb45ed8a4b13b628f4447866b0a560b3c198869b213a15bc687852920aa0b8417783570522036408c819f1b112f6e34486bb19f233ac6048d0f0e1a0cc411881dd206240ea5dfccf9101e33c241acb0b002a1a3c78a8835177e005435d8515106a311c5ed846f09b6057c1f68325188e317c3448da70d76181c0198d0f214e186c30e82312066440418c86710cf60b5c0fe8b4f17b92f6e3448c4517b5317e34486bb18d22f8c30382cf214e425c16f4835802a1a3c78a88350d962ca43498c4f0ade01844c5850f139a0cc462d85510a8e0d5c73b874698b70cc4820911d104e15248238746989f28bc2878a0a906b1a2400a8515064a11bc26d815f0d760fb441a860d1a1e181c11890a72202352418c80ef1a1120d634486bb106a2754622c607059e429c1708c1581de35225a7cb4f1bf12efe4fc850f13e52eae030898a973b103c172907d0142077412090af05052d3e077849c965328dc2878a129617005428a89c7052e11bc26d868f1e2a23b40af89bf1b4e0c941f680331a1e186c30e82312066440418c86710cf60b5c0fe89c091db26f428789b691bf145423787e1809e012c1fe47d58a4a1f7c42684e702a3433c0a58d10802b054400a8a1c8e1b1a246534083866240ea00ac083002a1f5446f87d5002a1bbc041802121221f84476863d09de115420a802707261c32476cd4f08aa18e420a802516151f8647687d5002a054404190911186105401383930fc21a7c7eb85c70c6a44ba3f0cdbf0bf61a241f68d4f0c361f82591c2b520751f860198cbd189e32dc5f88b27066236e23eac7e1002a1bbc34587d518412c3e30e880f21fa36823f0c08308221f8400a4ae395c609323a6c4110826115405182f2802b00540418de30042424461b8455082a009c01283930e9a2c2e19180a906820aa40b2831c8e9b18e4386c6f70c8a0b24281870d0ce2171a386c323015e09341a183188dcb1a2430545fb969e285212ec25d2075109638686a8802b054404183ed084a1b942fd8c4b18ae313428385250e9a005443e8b0b18a21844430474da1220fb42088c4508aa183c699886118a117ee04184250bf61b9637a874c8bf7020c0a888ed084a1b941f6887d0bf632a46648cb31982141c292801510c21844596487da12215dc69985a308aa0e8c20a45fb8d1221f40a8808307da17ec3658b0f0a0e32bc589c80f101620ac2e991b6961f1b2c3498ca1194a2c36430880f0a8e41a22fdc6890d760544041909107da00541798e49082a1b6405685fb0c22182c41c884b0d62203c6578ca50a4a19ac5f945fb964a2ca459185250922212c3ee88091c4e17ec231915a90fb1aec0a88083212232ac65a8507002a0bcc59784150c2211546998cc30d2a2c3a372d0fb0825109604186e50dea1092372c15111da020c1f686e50c1a15bc43e8c4b18ae3154626852510c23144589861b16192c4e2f990fd1f212c360419091221521f630686890d762c4c50a83ed212221f45868b4f8a0e285a59dc3310f912cd605680ab07fe00a41a682d906312c3634480330c36442a528c60d1b3238ba43ec60d0d12)) (q (ReplayFast.packedGroup 6 0x1da63b48a4684bb185412e47698e1a27fc62d89d88e1b216c34fca3b0c2a26aa243c15f064a069488c8280810300cc00a402d805a00540409091050e431c20942878d1e1474143841507223182040c01508de00b40408da720210a1e3778fed1842230a040c015005a11bc28a84db0d1e1bbc36286e1061e3b5c01983a9010107f60f581e714ad0206237868f1d0e020434f8ed0810311bc030cd5d202100ce28a8d5e805b0054464802d0066104c1c9802708221154056806121220fb40408ba317122eb45e0860f0a4a21845988bb8810300b4019841108aa020405183250d12104c01280ab015a01841f682691b0e08c40fe8d0f1c3229cc6908c9519d62c4c292888c83fb00b4019841108aa020405180ab0826009405683251b0e0e141c98391002a113413586430dae10fa040c02d006601842098025082202ac0b2826905e6386401380ad0726115484883ed050e0c8c85481fd0656020434486bb0c16121c4258a4b14861494248403380c200cc4e246198a4a19aa12ec1eb0e19020666e8b0f19c900ce00a851d00c200b435d83ed04d209743068033064a447c295861907fa03bc13486890c0e20e485387db0ed2217452585251c4e139c327814b141a1baa019c26917561a241f680331a1e186c118808108e211cc20a80ad014202ac6c386d90596190a040c3ed175609a468782310d1200cc30d802101020ea41c28415015a02ac66d8b3f166902065d5851d07fa10e40229181011a027c04080cb069a190c36c90a890bb37e460447699bf22ffa3a6c1eb03ce297212ec02d00c209a400a825d223e14ac340c51d087e18665d583a710b909a651a85071455097600a8bab00c200b43838a3c80c300b413484130722006c012802700c2008400a825d17ba10440568413004e1154051874d20a20c8c1c98025015642441f68bbf02ca42a40fe832b0d0218645878ba9173e14943ae461995de2eec2e686188d032edc5878bb084bb00544648061005a09a4340825d0ade18341928413004a104405580ad0d060fb45df8b1284bb0054016806104d21044209802507220e14340825d064a02ac0568d870ed2183c4db476988260e1401280270ed23c644df476984621a0c1f68bb304620fb489d4681805a0a1c134c015175600b43408023004e105405680ab04d20c941208d8684d300b43408027082a115405580ad004600545d580610ed21a0c1f68707177e09a44df856f19b62c4a340c015005a008444c9135207e14745d580610ed22efc88f86810b12217421f4681937e008489a832517560e9c59a868083fb234433885cb03fa3ab4155831c91a3421c84a831a913300545d58061005a1da4341802107da1c1c5df89bf0066343c30d823111e219f42388899207e105446880ad01563ac2478c0151756008447883a9070a105466d8b34977f26f428389ba80c300b400a8bbf00c12f7628c8e99035e43623eac6710fa92efe5d5841108aa30da5d5c68f0a3a3fb25cec68311c90186016806110f921fe22e855490fb104c1c283910822115400a8e55087d0976282843e80c321f40168589002a1da428e825d00c2447c5df452b8cfa11cc44c8d55063d09762b7860d002a1da428e86830d760fb4030860710721f6c12e89f9140627dc4ce846d1c4e07ac32e852a84bb1aec306868307da343c11880330c36005428e802104ba0cac66d8899063a0c6446882d7121501862b7860d10fe1a4c0308bab0a0e262243fca370a0e28b243ec0150ed200b443e80150a3a008443f8325226a447c5ce8bbf90ba20525cec51d074e10e46e3827f03e240fc21f487f90fa005428e8707161621fa43ec87d161b27dc28389f890fb1b2c1f68b9d0a0e2894516887d0d262c345134b9d87da28bc51b887d14622c3c19889d2967f0b5c6b74b139b0e08c46914a798d0629e2506c32b063923c628e843907fa01148a9808c913319f4238847311320c82464c51903fd223632c9058850f104c0138411015a093401280ab01420a1c6c3485d864a0e142168415050602b405590831b0d1e2633d83188ed314740ff47078a3a39241d382f30db210e420a80ad014202ac571808d002e361a295d0a70e6e0b8c295859c805b005428a802d0dff1a3c7f646198d0630d40f28a7685a71454237843f1a9209f61c280a5809a0eca03dc0ef1bf100b600a85151dae00b403d80a50ed2271435d83ed0d1209f416990d4890f1aec6468cf1197233e213ec6891b4e1aec1f682f3081e11546998ed91b49029603d89c5002a11bc28a84db0802100c03d802d1dae09f402e80a484fb09f434483a71c521aec1f689ad1486184441c86b1101e292a13ec46f0a2a136c20084031dae09f444680a484fb28042378515074e0ff407783ed04fa38a452189ad0d96292c30c88610f5a1524383427d8a2a0e9c23783fd04fa1b2c0778e2907da2d0c2438fa7177d121e0f18ac880f700b400a807b091a121a30cce290f0a20241728619101e26a40f1898e8c3326bc0f18994890f005428a8ed703fe311424382f3081e02b405084551ae1121e28a846f07da0c9416984871016429c21f8d49075a0e140778b9c890f2ca43658487101e143c51840a582be0c9488c80a4891b11bc28a913680f70054237851500f644dc016427d9d32464c832407b8d0600b400a85151dae1aec1f68da703fe) (q (ReplayFast.packedGroup 6 0x65418d4af186620cbc5784f8b865e0c1a7c4c5c916e90cce8bf83329dbf02b476f4f51853a0a8c2704f3f8af240843168d9b09c13c6614e824a9e2b13d431f4cb38af213ec6598f0f809e168a5eec4c517b93bd605491169dbf02841654ed983960942653c67b039a329a769c18b01ce045241fc023107d3b461c280289ac71a0c6b14ecf858a0a12758c14100b643c25decbbd15d93ab65ef80349d4f0e442064973899625ca554c61715511e1e3c382de982742fc3a38c129d17064c0a044dd8f32207c26e830686131a241844e878556085273cc2af0c7139a622b83c09ccb1a6c6934e5598860cb460c4e49865e0d5a71acb351b021402712c5791a26128c0e58db891b3236475b4e1d8ebe19026dacc61093d2a6606d82108ecf39743b38d26951b19c47328a0c92db36d44b64495978212546644a7b95162a641968aa28e832a343a08a7a9847308c75f8e691f2d383e0f18dff856a098a6fdc1e30a012b0655c85c915812ef65b88233177937b61e683e71dbd36e62518631049532ce2bc84a323ee13ea472c6830cc62392652c68321e9308e6f68db8951b0cc419a8a8c97df0ab410a47958f2a00d25f0c69319491576349855c8ab3143c2ac496d98460cd45f0455988ba1562266cbef12da13346594ded845208747634ddb85ee40026ebcee51faa088c7e14c638dd2318c3734dcd8a421f9a6e3cdc7170f13145c34c6392060cbc5e5852517912d865b08bf6978f13045e34c55967e315425f8c62967f131459f4dc7999212fc67c4c138d32304a6d7c9031b5e1ba26dfcfdf1fa60d4c7c14961865a25826dccfb51cd23b4a60dc2db0ee52f5660d833517a936d61988daf865e2f42072c0e301ca19fa41dc83b1f6a089c7694da58a020cbc85d4d8b85a20b3c5e54d899be246da66cccd912052206103909c8fd714943f547c9865a1f2241dc225045e3b1a3f3c8811f210d061a087e687ff41b441d83ff20e90b7616e84929b0f1a8c2e14d83a06e0b7a6b9c4b9100e12ca040c1eb010135c65c5850b174935be04f809d069917ce2b785f29ac30a841a64cc78d721aec6634d5f86620d526aace770dd134d637b83729a470b3c6914d3383d643946ca4d239a4612723edc6bb0a161f6a691c0ef11e1007e00f85989a431a8c33f85811d9d34461d083fc82a3119441488270fba411c0a884e49a1f1a4c6da436b86d61662685ce8b1b29342639687ac9a0318543068b5299e339745f0436b8d6a0daa677c5cd0bb62b123a4c6970e91338e0f58ce299db0b644684ce3a0be2bba66ec66b19b342f472e4911922233562b785f499a71b146d788d086bf1aec1af493983ca24e2668c4bf073a172259bc6bd0d762cda667ce8b1bd9332e35e86bb19a932fe304856f1bb532e66c082e0972b081c2dc4b1d972a2c7261ac685186932d635d868720f23bd2657c4b70972115c2a14cab855a0032653c5a3009e07d22ffc6c50bfd329685b90490dd13286341901c8fd7141c3f584e29917114c2084c83a1821722640c65d10b931ee02790db076131d68438d61063531ce287850d16fd31a635c86bb1a093186229840e988f0b3c4784c458aee1132575c69715d52cae262839915d7321c2e447ed8fda42da54bca970c2e183c5954a9798f6184458b442388462a5c5754bff8032009c1d847698d761da2461c8c30e360b7c32b865111c92d065a0860f0c222c625a0cc8b0c2e2d025eec5d317b92fbe263896c97bb177c55a4bb38d2e1a545f94b97a12212ca5c3c4cb196925be65a84cf12dd2d8625f8c0896ab0b3c34b82ec967f132c6264b35856a0d52598cb31175a12fc5cb4b31899613145c74973898a2fba4b6c973097e25b2589ca0d0631198e3498662961f1a0c5b04a978c2e2e1a539ca0d0635152e2a5900f0aa63e322a5c54d0a963e22514cf8b201a153c8094a0d85ae0b6401448f18d1242e2461c833152d17fe18c85ff0cfd1f6e41c87db209922661d38385081d22363498e0490fb1a3436282d70afa19fa3f9c7f30c1e184458f47f396a6185c64e446388c619743f948619cf21ba242ec1e305bd1fce88883fc8fd307748af47698d721af4671470d83c63972383c6971c851a06362802905ae3b42243c38508250a1e3498697182d02068db8061a0a620a432d8ebc803f19447454015802a2324030801f10f9008672786ac803f00b44e1801500c2020489a8021005a0a1c243801f0d0114ae28e843e885f079c4c84287805a28ca040c689010200b400a8061050e14ac6718cf71a0210bc5aa86bd0a0e181c0f590a71cba305a295ca471466132c38684878a0e28a20ffc0ef1a39020603080150a3a0e9c0409135087e0086010852b048240fa040cbab0e0d018600a851503fe020400a846f07760182217cb550c2a3402040c0150102145437f4081805a270c00a8081090e0c946d3851508de3b5c6a4843f009a0e1420780ad20fa09042174487805a291c00a802d08de14540408ed70ed2369c21f8395220e121a3b4c51500660e141d6840f00ba00a405090af0ed20c943f94769806601741c283ad005215f423786c50d1e0b5c33f8691148e28cc2658a491356283c35c86170a1e390a246cdfb1af1121e5208a3b0fd226aa040c02d002a2eac237851509b601742008403091a28cc040842d090e270c52487690996291a3f4c6150fd1) (ReplayFast.packedGroup 6 0xf8c7314dd78db61a3434783af009e10d41c283b492a718b4876422d845a3ea47e1821f1dc908b6116822704423afa116cf97045a3b1a41dd08903a23eaa18fc31f031a0c62276c83b1bad059e0c784ed02cd25464a889529e9f3d3c4e34ec5994e07da737ce6f12312f2e1978331179539d628689869cdf262c0ce8982845f39d4762822f1cdd2a7e532862b153d3b1673a822b045a088476251b58c2e099a8d9c0cf2363010c03651af9aa20eba885c42b09d6442a3edc60f0fb5065e2368196a167410485990389cef39dc3354f959ef2047c7ad4cb985a232e275dc6d90e8908be113822f045a3e52737ce6f1d7546b68e186449c9f176c0f38e4f236d4186013802505b534f628e83a720c2346a328c8fd14a21ff43288d3ca34f279c28689e2a343009423d883d21e6126a8cfc32504de0a84843818d015d467650f850d1469466e3658fb98bb63ee28ccc50d1431465e4f2850713cd4656014816114e546462bc8025048a0b645e287e3063e11540b0840c910f0eb4443518f848a0c943d2918d8506032c047518b8afa07c468d4d55865e35547245095865e42547244e739a6e39cc744517787c20f9c1ea8e5f22ee39b2739c3cf1ce5461e309801ea30b28fc0f38994a3031a5c6dd8e5ca2ff1a2c17b8e44976b2ed453a81e515d9317e5368ba703ca2b920fec1fd18be2cf28bec1e7132545ee32d82dea2f31b6c695511f8c2a447a8bbc04f0f2d082e145820aa2eb15b46ef51738db61b540d4853d0ac545b636d86d522d945be00a849a86bf18341af4c1d8d2e3072675ccbb097e33aa748c6d50c7a13bc74886610cce41c4057845909651e5e346868f0f2d45b629d855ea2d7287c07989c4a2cf0b3c1988dd4a2c728642608a2e9d2319843338e9085470a8c31e46358c6a18fa8b0c1e71b112e5634e8b94855b0ab4844863ea2b70cb481c8355206308c481847cd85a21f321c8c39109e610528acc83d229b041424d511f83d6007a6a2cd451aed1efe00c87bea0cb447c68e4fb983ce007a151c45b0545372619a86970baa3b0c6e491b68637063c18d4fa388ea3a9a7cec51709353b0e10390649ceb3e7473a8ec29f3b3e74111821f1f453e767ce82291f714526144809081031a4c30a8080a28f1a3c36185150dc145062928f90a277144c0b251379d5a0e1401a476388da34743b1843e95d7130457551359bee146488fc04d087d422e19a82d506093eae2bf8faa816f097c05b908a906f18b441b47319fb216cc7dd40c382e6030c39850fd8d3a081c7174f5d873620b273bce771c4129765678a7503d62972740c1e303ca2ed25afce8116be078c57d4e8183ce079456d4637806243f2095ce810256047c7ae42478c6e091c27051198a321be488bc1990ad11d8e06f804d0ec544366d8824aa217114c0b5510189a6059287ec22900a128a600b8a28a1eb0b5418350f3831e058a60dc07700ea3c42514c02507651f1e0138025183506ee06681850375152e06187c6854b152c51441d183a20a948974cb799ce32dc2608cfa926b280c51b819d12691f0e1c9849f09b611341c28c608aab113c221855485e3014c02a82f082fb0bc40be80530f8543c6203883c855b0ab410c406181de440a00fc0610c9a007a030c0610d5136b61568dac8e931a243a44b4394a61abc2ef8b1e928f16041de85c6872719e426d849f072631820bec2ed05e205f48b849438cfa19c425b44cf899e250c26089408fcb2cb45a184c3128d133e26784c9164914be2978153224a1f92876c57f0b85213e37d884ea1cb102c24d50e18c36028a2fdc56f0d6a1bf42fd85989a6b0c9c1628d34972f41d45cb4cbf809e3b42073c685197d016e02d8a7301ce00a23b3c69b0ecd16d62da85b11fe5375634d8dd50e8d437e70c83f521b733fc3098c9c836b05fc0da50d981ae05bc0a9424f849e092c0ec83f4a1ab15e42705095a12a1eb276ac5151da9432e2bf8bc4911b0b4444650c785ee051a85ed0bd234543063358e771c9142ee17b8fdea1730cb483450af8a1e182a854c3ed07e9425e300840ea12b1e64834c2d1060d419616a82eca0bf052c3a55059a0f220b2231c7850d7e0b442f7860b0a0a118a717c2d5065a0bb22fdc5fb03ba08c413f495f864a257a66acbc5048a1e220dec119037917ce30685f28bf7183466a443b887617ea47ec60d1c5d1e9619288fc816b02d43d24e7f8a2639fa619c6b91865310635c8c40852f1a2414b476b8d121daa771c683236539660b78e589af71be46bd4e2b80824322428c68510a136f63428dbc9b3f142c3034c1d983a1aa2151c2a31b3d32e665c8e489a97352c31e4cb1898a132c658411b9e923b8c08d8f5c908f211c71550578a4a1d1a82ac04300dd244e1df8633122541462bd83a50b45000e05b8002a09b118427d857b076140f68928716a06f119424950338a42158a4a8c32f12a12d860ca834a92e725cc5b0501d882600d280ac57d03e213ea809d1bd0b8618b431a82529cab395463850118afa13ea807c283050a0afc1294fd7865e43b42804fd38c623d443214fb58466099273fc535185d39f673e8eb71cfe3a8a71fc2331bf638fc2fa4faf85a23e2a620c6bf0d763102619c6bd0d7e30ca613c6170c22309a7d5c62d09c13e9e32890be9f3308c43eb4d7d8d4635f271ac32f1c693e362a18e5b0637)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f562a0805d2229250e0d284218db2190a0c0d135082e11d436f83250da630bc24d8823097641ac4a184512372060419288231b2644540c187bd0c260c9c13d82f7028638f47a3842117a9445636c9114a18f1b6489f84e083030c9436f8c2f104641ac23a8943064e12ec24d84510da646e40c08101007e206c86351358dbe0c946a4841708ea0b4c78442759cfe14d413a416982d2127a848c3350e8d3ed607d80fd00511aae30986aa908f1a6442341978d1e065a785c403234111163088fb482f3176c8b0400382f2000a1bec44506f9344637b8f0a8b031a8c2c04b15819e2c522c1c51d1a21091e2c18246834f0b140d341bb826606ea4a3c6a3128d06d608e81b4986314546184c1b80e6306a725c46d226938ae72586c3006a1b0484844dd8d7e137202cc0591c55181634386049f1b114c7c64c13a19e304a488c60d1221333e3068cce91871a244614cb58c2632d2849c61521253b3e1938ecea193146c2b4402d8bc200b280cc5d91599405e06485f09def012c8644eed81fe0404026803286c301241c2842d07650d6e1ad83610dc12f1e27b907491e70aa430088f287932f1c1e483d307960f147774bc7978e3bb41ef83d71ded3bb680b83e51dd92f1e5e390189d373a6c7f850e98dea43a2155c2ab04313b0e498819d13fd3516287839f0982351234ec69d1d85215e18b88571419476637b82c90c89475e12090868d57144435545f98d0617e28eac1af0ac5474e2b68b94a0f31a142e7856d0c2641e47ae4d6d8d1e35b28e8d1c11c91473637a851b0ac9472e2118b9ca04f0e9c71447638ec612e25e3cbc7204d471e1d783b5009241b28e2cce31af13e567ca8eda816f087405b51bf8d4612e2423c5710c3a16e20b9c17502e6211a8dcc68b0d423e8c33f42a38546191288dc077223546962378df70a6a20741c284b5025a15828bdc83f1df94186830838ca2ef12e406f8d7283b709240ed515f88da347421f804d076600941c184b30972064c0988114a187430c176514f8d2e393634191a490b7079c2cc475d8d7e0b5440f471388ea343216ec7d10d120b7440f45498d121ae4305875d10b61eb42a683568a8f3d542a385491c991ad634982d10a02413c3c387830a9a1c4a2ccc6890c12187c35a871b0b31453630a81eb0fea1e142ccd17b0b3138362b5864d1c1a1382893c9510cf243c286bc32f194231bc68788330a92435a882c2d10d721b7c24e80ef1972154447850ed865e1a4c86590bf1a1e214c2a890d78e4a392283bcdd51096214c3c287990e4a41dc8d150cb8a421524617814b2129349e34d8331059e1a2435c860b0c3e1bac47887910f5a1c742928d2720ef39243b78f8aa09f37c4637420d8a1a0832825c213094521fe287887ea05305c40d150138c761b822a5c1270a95360e1688d828e9f11bc203915907f910de2bc8951183e10dc0e5804704e61d3a7cbc5cd0d2a457a094c453025105a60b18169031e126a798c023004e2ffc66f83b49e1b1be471c4de18af213ec2d1804f23ed194e30386530b2d35d61928245232235d22fac5f51bc20c1273cc1b31cf20c62785c327228d3c268a68dc49df30324763c045011d3afe37a8e6c860724d40db8f8284a3128c14184550605092e013824b04a20aa471d4eab898229e2751c58712a10106020806e9d13091419282829d071bd48274d6d8dea35b2073c60d01cd39ce344903a9cdb1b043704e678c5a432a3f8c6310fe1354e32990528b0316041de85c082530e1420a4123804a354a08dc11b02463cc40948eaa8247048c08e8ea297df2fbc2704bc787920f6c77c4b0985222c22095c12b178d398e23691388f87419c3e14e5fa0ee1c3272ac0c121ad053e845874b046e053c0a94e418466422a68acd151a1d375e1988b349b033cdc8104d2f848a128a692c02912b7161c1248951880e128a3a7c08d013e427c12646378dae10ca220c0c11a4902e64a8895906620cd44ad4005888202e420d84df02a61d3c89680990e460fdc002807e8213042488286369a53010c8934d25851e453a60fc5790899110e20a840f0a2e136a14dc4430536453a5eacf0b1e1a0f8c7844257817a18da10dc0d10435068612b81a0962b40a40364629852a18a21c8c45307212c2603b904a95ff13dc8484af3966a360442e43c987923bc41e7901a87930f0c1e48f00899b13344b4c4c509a2132c4b4492b924e24ac260893295e308ac3c649658c2a184c590496192c22bcc57f8335162925865788afd065a2c224acc95112c225924a8c95112b12f1e7c18eb702463d62564c96d1ca9246e4b6891b065e2f2c1988bc692372f5426087e597b20cd460f479788ea12da18fc325063d133e26787e48db7246c4d080f3132d0d263458e4084a7079c564405f858e094c1a4805f1d12397c73683d5236234ba02fcd291a4a0d2412986db0d1a1b7436a868f058e0afc31e8d2f1cbe45dc1d787970506017c21a4d2984a63a22692c253058e01b40218e5f0693094c74483dd1d05094e12983d907ae3a4a129c253007a0d243cb8e6707ce34923cbc0490f2d0d2673983cd07ce34a2129c6d50c7a1b6c34686690dba1a3c16382bf1cc60ebc6eb8435050618041a4838508aa08d41da80191d7e094a02fc6010cca198433486dd00be11641c18797015e1d7c00c90131d7f0c6c00a4e639cce) (ReplayFast.packedGroup 6 0x741928ebb01661a44351820d146a28c44e98dc91315083651b8a4b041a149e35f89f0841b271c1068a20803b3aec1938325016611d436f801d09b61484350855114960c244e38a3713e2280c51086bf0a1a1304106860b1be62c3c293864f1096077452284812042164a2a8c32701663aec36f86a1149634740778a03064a28dc4e389f113ba1afc8d181d305a21a5c47887851c0a15446c646a1803a3aec19386a10e2e280238ac71513dd1c5e36f8475064a3aec26d852113de134c38ac9c504ea276a350c6b90dbe11d400e84db0a420c9c05986d90d061a8438a82990c16212c56b8f908e2b1a84193832513be305438a84cb0d420c9c44689b48e2b1a8419389f88d431b7c23a801d09b6148419383250db21a8438a913516d6214c197872519d20d5238ac6a1064a02cc4d984cb21ad1a8636f83250d421c5487684cb18b6272238ac6a10dbe11d400e84db0a421c5477d82d122c2212c3c282e101de12246a48a168e2b0c944f346a18d061ae436f8475003a136c2a0853f0a4202cc305884b1f22017438f401d864a02cc0a586a10a4214fc2a0810502c6007438a86830e2e1ae438c860b10963e4438fc61b12851c6619383250dbe1c644de89e713f23bec8ed8fae8e331c646a482988e33143438c8d4913711c668768d49234d1c5e19286a1020a1c5c51b850d1a92288238bc32513e20c9c5018717138d164e2c98f468e2f1afc05987150d0620e48b4814b03a641a238acebb14960c9435081050a42052c75d83270166352435c8309233a182c41c884b22d227bc500832f1f4e3e2a350c32510461e5a2d4c9c506fa271a281d0cb1a4d13fe27f8697216e20a43cc850313e242e450145038e96316c4ef44ff9392277412b89ca896b0cb487a437d9366435c4da42b785320cbc8d342b385a2079c66741d588ea075214cc9f50a1a27e2143cc510c3a314a12bc8911f5d074e19682b2830314d42b2417fa3a231ba0bcc69b066a1b7c68790b70a4220a4617879920bd03fe4f180f3124102ce0598181064a0c9c12a834701fe05e40e989df13c2162436f84d30db23c2c729908f0d5e26cc16789e304ae397417081dd02fe40844f685a913e2279c1e084070e4e0cc425f900906fa402a12bc71b026e20cc6218dc7208105fe16789f110d6279c4f78869066212fc6e98be11a1e44740bf81bd0c42188c0cf876483a705e419283270dbe0d1c05986d903a6280c19a908f0d5e0bdc62a8fde83a705e407f8325064e1b7c1a380b309a60cb40e982570a4214d413a86af1b8e42ea13ac32d05aa41dc3354257985e052c411875120d620d20e9c179065a074c0c086df04ea1abc0bc80b308ea1b648478257175a2cc468a4275975e04ac5c541d3938e05e42a286af016611d436f82571662136c290866b109a20ac82089c482f30c944e489dd064e272c1928181016605e44e6832f0a8a1b7c785847503a6075625a849a83a7148435789db12e6343a0bcc6df0db2423c4e940ff864a075413a80ff02f227543068e5308ea074c4e188bb222a34320e9c47513b227242038d0d21e20cbc41b852102963ebc75d871d10a6304a095c53521d103fe13a81d504aa04ac0e9860d050e1484335884b109a214c3c287390e4a03fc4df42878dbe0c94617825713d1074e23a83250dbe09544e1813713da095c0e984da825709d40ea81790dbe0c9412a8475080e3434878812b106e148412b866b1d76212c42688530f0a20ac39c872501fe2db414c8b7084eb07540bc8327064a11d44e589fb13be183412b90f113fd095e34d814b0db20cd43a5871d10a635620eac1d50c1a28fa0eac1791ca62f5423a8d0d149105e60c08a13064e06044f98181141627340c089b70662095409b8e5d0b2205e40e9c5210cd6213442987390e4a03fa0bcc18108ea1b7c1928c2f0936208c25b906b09761a846d390c70c361d6c508413786621a6c36c87830f0a411c3d691450dd104ae23a849b093e14840a589d50cd6212c3cc874b13d103fe1678e5d0662399473d8357213a0b840de80c1043a034e1458816816711d436f83250db202cc68e84ff1e120eec6ae40b3864e0bdc1928327068e04ac3b184750dbe46e420380b3022e03fc21f8d491dda4154069907f1f2903fe8f6860d1386074c524899102f227b2059c7630dbe0c9c192818102561b648dc8407068e02cc68e827501de03fc8f6860d138604dc0e98287099638144878bce83a725b4682413799ee2b1c7278cf481ff3f7c7ee80ff1ef204dc1f28eda81ff154c517860d146502ce36f8327064a0d1c23a80b91fce1d647d280d31ef202cc7ad882301be201c26d40d3836e206c73f40b39c623b6c36982550176074c38a871722661c7c38c80b301a63c9404580fe83a7095c15b8fd11f76422428181d303aa065a8dcc47522b23f9a3b1c12b064a1b7c16984751e1205a451483fc89ff1a843b184fe82571b7c01983a5025640548d0412b8db21b7c1928033074e0eb43a28181064e352413a8eed036e037c17c892500de04aa8d0cd1d1b2701747da44b588ea30bc41184b48303060420b8d9308ea0c9436f86d9185e126c41184bb2342369a85ed0bd1df507be14481eea34344fc8335161865e343a89fc2770c8944d65b58b771df62eba40cce7f0a6a20642b251158a8244527a3cefb147d06060c08d938a7e)) (q (ReplayFast.packedGroup 6 0x3bc36f80d31a3a2cfa069c097003a0c9c0538b0d0d7e1a5c06989f7136a119454d87070e9242dc0ee858d0ad620a44fd87d11aca1132069c6df064e029c0778d1d13e9029e16a869704aa0cb409b80a7208224346e98829104e20cc08c80d502e206f43cc87dd0f1e1c9439e87430f0240e487a82ed06aa455c39a87090eaa01dc3b78291038e0304108823703460fcc28384e308ca068454d80f8814f029c19682d50d7e1a5c07786a50d06025c00e83270dbe095468e843b01a61e143cc860b207243d407b8c1d06ae37043d787ab023a1e9c39c873d05da455c14881c7046e17a42f78483130e088472e8b3081ef0b5434b832d01a61e6487a8e5901ae40e43c286a5024e24ac0a782ef0e221ce441987af0d520d54060828902f20ae43be877b0efe1ca4892865f007243640d18aeb137203dc01b8e5c82f308ac72e89c6829f0664077810705ee050a069c32d05aa1a5c0694137865a0b5434b8255026e034e3c887ad10523b8c17682ef06ae0d540de80c101a504de00e809701de1b7c09b8d1d08760cb416a86bf0d2e1a0c12a87990c1640e487a80d71cb2053c1ab8dc10f5e04743d387390e7a0bb48ab91250522071c11b85e909ba054a0a7c09701de1b7c09b8d1d0a9a131450b4137865a0b54820890d1ba620a4419811902ea03540de87990e4a1e0481c90f506aa1d5403b82890ede030410885230345029e19682d5014e05fc8b08c6f1ba62f840ba88291066014c0de844f0f321c943c090391abe01dc22040a7865a0b5412a80a71df639dc73d8dd51096213442980c1037a1e6441587390e4a1d0c81c8ee30e120a2415c40a7803a025c07786df1a3a10ec26280a7142e14841968d270d6a14942a681dd183a37042c88107194641ac27d40a7971e14945c64097803a0c9412a854509fe029c3788c33026e0e0416a832d02f203bc6fb830904761a5c3a887590e7e1e143cc8e5d207243d40e180d71cb216b413a852f142a025c244848309160b740a785e90c1516b6196873f0f3243d406b87851cba40e40e180370d2e0b543b187651c9239dc39284d509ba16b430f47658dbe1b640cc81270ac603dc29087331baa44cc0de4763865a1cfc3c28e5d0f3240e40e186970dbe1b64244846509160b7430585e90b5a06642b185211cf63d540608af08b5b17a434b832d1aaa307473b844f0b5a18a21a5c6df0db20d2a3acc6d90dbe30cc0778df7061208ec3a88697065a0b545168a21091211942458569033230741ab87870eea1eb40ee82dd0b2215ac27d8a3e8ea313144dc471988aa103211dc0ef1bee1b6436f8c33138a292c059811706120cb416a869b0476392484a8d551cee1eb43d587250f32411c515903909aa1374118861f0bc63834523423b865a0b542a281990ac6148473d8dd5018205c411d4179826e029c1c0832d05aa0c9427f86f102f2271417087830f0a411c3c791690f5a40e487a90c514961a6c65c8daf0cd639948f0844f052a048454c4179826e029c1c086d90dbe13fc378825501b6271c2b4819902f21c6239fc6df0db21eb44258357056e3bea06dc697065a0b546e182e10f061c6c3c2878f22d220cc3d68b5521ea3b8c1ab83550516396406d81210182205c8b84381826e0c9436c86df014e27c41a5c55f0a42445c73b41798a42157a09bc0a7064a007427f86f1139230cc4ee81370a4226c40bc90bd13b505e64d8854501de37dc1688309065e2744433886513b6273c3498efb0992122423280f101ea212c42688530e7e1e143cc87dd0e4a0b7c2718e4923c20e040bc42a186960a84457472786ae47048db471f898a288238cc32f19720d5c3d59047219e271238bcf4f14411a8611f83fa8a93009400d8102814f0c9c19280a70a921c5c3788df701de1a8450082e10e3620cc8db8a028e2f0b3c1688bc28d431bc4350471584623eaa350c3271402177c4c145a98bb227ea2c9ce691d99152619389b4814f04dc00e83270a92280c37880a68a931b6429e86df0ad206b42a44551821e3d522a4c6d90a8f01748384503857e190a27fc325064e1bc436c86df0ad206642af852109fe277c2818bd317a21a4c2ae91ab221d140e73b89f089ff066427f8503065a24348608a4a8a0713fc4ee916113b513fe4e58a031afe2802087c10f03a7074c5018335139503fe07f894886fb176451f42b7833240ca0bcc0c102f108367358de682f30c1c182814d03861fda053c9f713ea28044da80a7124504de36f86d90abd02ce8b58932803b1b6436f908f064e0c9475d80b308ea1b7c00e86a3041a0adc27f86b9026e05e41be8503139227ac1988d230ba6151a281d10521ad0df6265837c82f304dc27f8327064a02cc75d82b713be272c2658178826f13fc1938325041a140c09b89f88a0713fc193832501663aec00e82b70d462ea45b58b5d1b9229b209bcd8b13a6352409b911089ff28dc1938a030dbe0c9c19284d308ea02cc75d801d0d22083415b84ff03a627c227fc9c7140627c44ee86bf05a2348c265890f09fe24343b78dd2856f292c51a86df138a2804269871513de140c4ed420d803a1a8c3488ebb064e0c940598551041a1b7c2c986a10a920adc2d446a1a33a28044f78d2713b5152635c85490a1a1304472454993c627d487685488b531ae44b6891b11c9164e4e285a9098226e22a8c32513ce) (q (ReplayFast.packedGroup 6 0x2f3c24e843f0742364a5e7c51d08e2193c6c983a908952f168d881408b2709fc2c98280952b176454a4bc3834a19025d6c05f1de90dbe8e3836e973b1e9c50a4b6d963a182a5a1c6f521d20a8c58447ed8d26141c29287ec8b8719e42e14b3f8a1e143463b4b31864a33524a9c9032356357a23bc47712911fa616787e886830d0448642b78eea0adc375483b9076254a578c525059e1a5c341905715e23d5442585911d792c56290877a9627415c2ab832b033234d2586c1af161120d6232883496131bd486445fb8c1a17ea575c40b07e9244611989108e8f0cd482391690e8e148457590f495e3149474b4aeb82963b52569c1d11b0d2b1e19a82d50d260fcc82091211052209c4198d7f02ea1e643c78725089e422c17691e101822c2254cc281039e164a539c2c90c8528361678f96883f193c24e441b813e418a20cca0d083e106c20c8f26883f3fa420f8f28941b3cac7fb841d1fd527ae8cd885a93c711d48b74497834a191202ec05d092d178e02e85e293c3017485040c580ba031223dc05d08f511f602e847c89870174261475180ba1d424efc05d1ded02ee02e80ba85470174151485780ba215a4b9c05d209525b602e8f309293017469047f180ba1fc24a1c05d197d248e02e919e923701748ca491580ba30f2487c05d1c05243602e8b1292170174768434180ba0d02472c05d141922ee02e8a728d03017434048af80ba337a448c05d121508d602e8234905b01746c741a580ba0692395c05d0e55204e02e90a4815f0174057464f80ba40fa240c4810c9e2e723bfc511073e1dfc326864f102620b243ec6ab1aed21ee0f3856d059e1dc47c7458f8b2a163c8734859846e216404648658a3643a42b483ff0192395c11b8859803641d241ac75d0b1617223a1c3f10e850c4602e8579080e128c124831108f60eac400431180ba101c2bc84a3049243c418a909f06220eac1d191948f130ea440d431580ba43c40b08d0d080e0c5482583fb0e56021c0bb43fd848a1e2469740938126387c02283fc808f024c70f8047183d00a602e847b21ca00a240dc05d076643c40b08d248427017410948178a2e1b82084c3a10a5502f605e810890070b3c0778e848e6f1cdc3d347f98a263afa3fbc5151a7d1ebe269840c8f5701e403a8f568f4f1af46cf4179859e05e23bfc6131a891df6309856d20b11dee28c855e8ecb3ae433c8d0c845308a476547638a3234aa3acc249210d1d563aa85d70bba33ea3aacacf0b9e2b4a33bc6950d2e2a122e3c67b0ce219dc33e85c7195642aa154c3f509460aa488647518d1a1b1443e8e02892f1a3c07284971ded1d162be81c909f51d0e47e8d5b0be51cfe8cc8a2e8b7f16fc58a864083fb07f462f45638df2158a394d021076913ce27984531d4d1c2619283188e0f1a143438cba8d6b146422545e3a07e0ff223ecfb5089111ee23e847b005116b669784551789164e02381fa8a5b143c4c545298d721afc621402fa1b240f401745238b0e090c27044ff864a091414044d588aa425a087c10f03a627c2261c5850b0e3ed2246cdf10d4d122634787f888830c8c18c43f3a08241244814381802a30c21b8c371132617344c743718ba2176c521435f8b2641aa148cce314ee0a260f281e715dd09d635c907884af40142da8fc28477287c2888a10832333242618cf881770d1c5068c7480a306440c283711de900be01780bb024a01420b3c6f50a36191421a80cb046d041612290d480fb01f40828167093908de21a8859086508ae1158c950c2e2d2a115c6150c262c7a110cd011696184467f41c78c2a184c5a141c583ce3aa42e8848c83871b6489f90208347173c2b68f5c834344e433c8d1a833f0ac43de417f872a118209bc6990a4a42fa093d0c306ad036e196880321f9025e342835e803b007404b80a71d7628aa04bc6d9012e029c06d87451469036e36c80a701b61d144e240db8db20c9c19280a701b63aec4c982f713de276c196834714963f8c2928cdd045639ea06dc7451401029e04b8327014e049c09b80db13f2260c703904282f31a5c7424153898a1ab206dc127014e04dc12a80db012e274c09380a7026e468c38d883304aa036c821897e81b7468c38d883301b641020a7c683122904de04b832513ce0c9409380a70996053c4148785026e0b820a7d041139104de16789c8824f025c4de84cb064a26cc19389b512fa1a944d882f70d2e0cb4820882710661e3c3928e2f06aa089480040f7819a0552053c0f7014e26c207bc0a7064e03dc4e540f98d2a175435440f781de025c36f80f91a3a2e1c07786df1a3a03dc00e832f024e130435a8987026e149450a4137865e3bec7aa88530e4a08ac8f04127812e029c4e940f981ee0b4435f8683012e007412a812701f221ec51b832f0d2605fc8b08c6f17c214b4827825702de20a441984d50f32182c26e8725060a07142f191e10512030488d40f9803a025c07b8127014e03e44ee412785a221dc43c8a23145a0cbc0bf916118de14a412b819b033e20a441980d702a61e64392912d060a45248f040f98a4a458207bc3251392029e04b8325014e03dc07c84c113cd03e607b80a7003a0c9404b919713ce27944d98aeb0d7a119454d8707072a16543a481dd13d215ac22640f78dbe0c9405380ef1a3a278a069c5711729029e04b8327014e) (ReplayFast.packedGroup 6 0x309c5824a079726281a13cc51304f10d7e2bb835e8eff13043bf4ca78d86205a3aad0190ea92f5e3258ca6915f1c1c45743fd864a0ff2383c57b1959160e341870688c711c42c1428b8d12118a05bc28b016d243e35d8bd684a3094427046538d0a194a42bc6c5121d0c3e18788568a5f1434755417b82f614ba073c6bb01cd329e3638d5292db00644b6474f8a2e1d3a002c17b0009328e28b91588ee31a243b84c878d7e37ca639c51119690cf619e8c1a98a327ec496819d145d310e37a8c20964b13142658b2490fb029c507887d14391216341856f14a212142f743438d860d0a618c9cf0a12274260bc6d904fd0fce30e83f297f31c6c3864bf394da13045344bdf81de1fda50dca1b0a1a28c25c9c50714112e464dc8511136d2cfe50e8511141d2b9e1928c748edb06343b64ac7974e13045c84ab782be2adc250867d06352ade0af849e956b0c9c65c81a682b70c940128017121a22ec11e815b015d171e33485c68f731ee432248c9967e314464447638dea2324151876295631aec66384c119ed2a5666184c119e52a460b088d08137026c5c94a8d980a13045f94a6382c233b251bc9850c1e26424fac9cd0c1e27624accab50d4a310c4ac498f88ea30bc24d88231b4e12ea4acccef18612526590850f168917166398b8f0a222e0a2e1c5c51b4e126c33785c2928f27d428889f291332b9c4e7452d8a5a261240cca190a22282a13cc1ab04f11a7e585869e86830c8c1a047ef939a143c4e947738d721dca3cec6b90d76305a3b9c6bb14911da64e78511139914e629c89868843108473a8ab08c9f14d43bd463382220d7a053c0a7131d0ba61ca82e88bd7032414045c1982a35222d4c839208e19ac198854d0ee911061f9833119d2343a1e8c5770d4611b47258d6b074a1d421bec36516dd08266e78b54814f08242f58441014e378c31940a7841217ac22085ab1bc6176434785190dea30848f683470bbe337c1be8a950b522b1c1e88e2b014e35b2220c5eb04120ccc2bb901520a2221c2e08a8d088117062f583330d4a1da417b9015041215dc44390511a86193c2ef834720a2408471485770d1e1a8c2e0913700ba19fc0748bdf196e39bc0db8f791cfa1d044ac47699bc617aa1eacded1dc20f547f846339c520eb482890210aee1a8c2368df70b8201743a88347226d17ae19982090bd638a41d690510aee4084351846d0b821d4444c8347006a329c0cb45eb8666082471483ad204215dc34786a308da3a7c2e0810b1132329c41f800f129112a6512850b141512062658a2e85d312a42404209866640840ee82090c6617ac2ef84cb05d22ac2319c4c50c6518d63c1878f213918ce199820920420774714839505d2177c319875685d340548108e29009e1bd40e1863505d11d5e5458a9b14ed18ce210869318de321c414865d0f0a0b7c4be42098c660ccc81082090aee177c26590dd15622d0c3f7465597322a6c5fc46338666408410481dd0bd7177c5348a9b14fd12a632a848e88831b148108e29009e15dc34686a30ee51086286898a8413131410442eb8a1a28da104c2eb0d8a0ccc8108e29009e15dc346917b107e47dc65390dd03ea1fbc0e48d870c66082467c834388ea2522104c63304120ccc35282f7204238a402783950d1a1a8c4a48e6108ea12a43b4841508762f7c7a48fcb1ff212042f591ba85d70ccc10485df098a4084714804f0aee07d40e489951b0e186c3a08be08413378c10442e9928e0ec2104c33305d20d0c2ef833320423b6437b81dd0d062ae46518a7f156e29545488693066a3904308823305aa1e7438e82eb1b6e0824429850504ca1ba47cf82b10c3610821a1c5df098a2062174d0211c52013c2bb868d1fda0c8c41f91f7194e43743ab84410fde0d0c174415d88f6057441e434f869e0dca31acc0f0c6a44ba40ccde3066640847148819009e298a3b9c773121d298e19186c50d1a20fc8fb8ca71292421c2208475031a411240cc3330aee1a8c2e086f7204225fc40c8a6299f30e8c20a8166903320fc86e87ef02ce146c40c841494c70ccc81081dd1536270c5268a7714c6385c5364cf5997209fa674c62319cf4104419872507e6113c88e8d5f02ea3952079c697059e03cc2648e0499bf177c541496b89a213144b5421586ee085266ec08908692fbe8aa89b88f2b0e9c2d1456588f6126a29cc5111309085610a829f04fd09ee28982798a7215920e1c6f50d1a1c2c322851b038609e422a8d4b20ce09dc75f4279858a41b43ca827b1d05070e37a8645058a1c2c3468e29204218cc0e183a31d0609e4756429d86ee2fba126c24d053a3a3a66ac62f02d5321e643848e8fdf168c3f784fa999f06343d14cbf98c2005265cd143050132ae33d8caa996f010482a8460995b0e8c2d14cab994e13ea651c10b1d3d2f7e0a280f702850d7e2bd835e931f177c2e9898e8543028405581b884f31b1436786d117be0a84322843504f23bd262fc60f07e235a262dc5130dc1310e2608c43196d2ad62e685db19de130455a4c438baa2aca61ecc3d1885314e0d78d2a986330c45614c518a2232b2621cad10baa33f261ec5cd0bb62b52618c5d519cd093e12783fa982b11bc28a8f088b8318cc1df85c0982719e424d43338bbe17644c6400f801e0cca5ead0651a852f4e36a8644912341944484bd18a3a)))) (q (q (ReplayFast.packedGroup 6 0x1a5c35488270f1e20a435d84c10a5e03744cd416f8d2e1aa441487990d76184482d91a7229d03763cc832d096a44840b780dc82b70dec01d802d014e0044009815b04aa045c0cd801d021e30740cc8b090d2e1aa4419872510521e644de817d13cd066e34b86bb0a5e130435488270f1e20a43c2810f183a066c06e89b310d621a44f885a7088103763cc869705aa12d42f482ef01ba11943da417d8eba4602009c011007600b41bd82050026179c73180a707e61844592817d132d0fce73186bb229e0fcc5f740139cc6029c009420586f600ec00886c50d1a1a5c01680a70d52209c823801d1d06056c10283f3175e240c30e8ba90d4638a4810857707460eac0f8885687e713140be4205814e0dec01d802d002216040ad41df802a11d47ce417d8d2e1aa44148785230237e40ee80f101ea40840be9181059e1a5c35488330e4a209c3c7904710521e141988d5f0e4e240c84e83f302e6169c06086230c420704442820482fb077481086970d520b3c413878f022e224c5228ca508ce26540ef820702f9160635282f18982376a0adce630027045c34b86a910661c94413878f208e20a43c28875137228846fc83311abe1c9c4818db31cc90046016803b06f6004c2f38697014e1aec08b858100222c2c726401380761a5c01680a70d5220cc3928827208e056c0098b090dea06644a98357065a27c20adc37b0076004c28d8c4316121bd409590e90cd245cc02f916d035a190c15d8ae702b60592009c0a706f600ec01682550d2e1aa4413878f10521e1408b85810022004c42c860d137e0bc45e78a3e85e31a5c16782f1145e220c51f84c10881216608b85810022249a009c0a70d76453c3068a1880232fbc39f80110025160634b86a910521e14236851d093a29447524287a34a35aa016c03b014e00b41438e630b02179e37a812b10c916063528c5505321aec4ce8611161d0a1e016803b06f6029c143851b161204ac87481ad10b20ffa143c92f129500b601d8b430d4a251c01d8e630d761a5c0538299005a280c3548e4d1052209c3c287d10fba411c14385e70b0216ac714898f18aa0e547c445e78c3a17944c78b771c5a2dd2143cc4b189a0a1c8a04581905e1bec2c08b7b01a629922c0c82f0df620a43c2898f01a6260a016c9470076029c34b8e6305321aec3548e4d1052209c3c28799208e280c0168581021e1ba22c0c5e70c3a422c4c78b66805b145c23a8581005a3e422c0c61b0c3a263c5bd86a31c5215dc2c083ab0ea1263e72e81dd204227f2143cb7318ae3604143402d8a4200b424d494780760dec053894716121bd487481a90a4214ec0d286430c361f9c5014947928e029c4a5c2990d761a5c726860d13f5251e053803b125f1474236892f093900ee552837b140a1aec34b80a70d061bd44c789470d52209c41590470076252c5b68e71172227cc696918096db029c35d8cef229d252e34b80a70d52209c82388290f0a37dc3bd80ef0a4237e433584231ae2453a01dc697014e1aa441486bb0d062db401d894a925f03bc49749f393e631fc7e38c78973b15c430e8b94954b1a5c4a380a70d5220cc3928827208e281437a898f090e2a94663895314252a9634b86a9104e1e3c414878510561a0c4f98c7f16fe2f3c55249f38c1e2e72243c4871ad5252e08b80a710322e44008894a890f121c67c498f8a26207429a8015131d251e67d80a7128e1aec34b89f31c9933f66d3910699f728146fb80ef014e24ba67cc51919e71a3c00e8d6d188628261a38034940b121435d80a719e6452c8a7860f140a13045044cf38d2e029c35488290f0a1aec2368b4f229e183c50484cb090933be3088cac969f14145a788ec890b1a9417b848499db405c0a44a5181de0e546fc8a51137d331e35d8cc693e7183c4f94ce98a1e393266fc6f510c91d760ee915a8bd31a5c34190b30bd21d72580c60f1601331e3078511229d32e62878a22979f0cc42d342098d2e08247e0832b2112086420d8dbe96ab26dc28589ba9297029c0098697014e1aa44198725104e411c37a8953147d24c68c58bcf227124be34b86a910521e146fc89b489af11bc6da8ed486f7135c1bd893080f737dc03d89c289af135c1bd891e8ca32944328869316c924ae29090e8924f1a5c424c6bb1c99135e26b80a706f62124495891d0d2e1aa44148785059e46046fc81dd002238f449390210906329449740118d2e1aa441487851bf24604413878f059e0bc4008492b923a1a5c05388fd859e0d94742484986f61a9426b80a712561aec42485050a3a453c43ec60f124900ee3c287f51ad637dc1ca80ef11fa00ea1bdc4d109ad004601b86a91052202435d86830ade351c52881e1103e03641bd8011007121260ff84cb129507fe34b86a910521e140ff8df88e93079c72e462b8c1a27521b5c9b113aa25fc2b7860d03ce0daa2f9c577032d169e34b8e5d084a08745aa44d9a0ea005226bc6a505fa12160539000807737e44df40138d2e1a9c41487f511f623f4404860d104e1e3c3cc87850d76390c869803b002511ae3158a9f03ca2b7214ac87d147500ee3069041104e1aec34b82cf090a390a009c03b1a8e15bc35d8697059e37e40f0874905e20dec06c80130b4e384423584d709b217cc42484b5052a479a65bc6110c1e2bd265ac50f229d32b6307899e9727) (ReplayFast.packedGroup 6 0x2d52264c4c109912c0e73c8bc28f6b1bd43da4a139426185c4d74af58df21ed2314c4c50b9112a6309861515e90bb6309861514a5080e8db88270d261ae41768e4d163a2c0c1018afb0c2e2f9a101c33504050bb625489e910321d1c4ea4203a36e209c3c788290f321d6c7aa844f0d2617846e482d521160bb411882031f5618a430b8c909607309430b8b02838f071c5734b178d261ae48db8e4d10522b9c428861314a52c065c98c2716012c2e83380a695d718b43854ae794b2185c5554ab9998632f455c908d165d2b4e2608b2687271b5c1c940e78c36039a558cd5d0ebe0fea132c2651a122cd218fc31f02c927ce4f98b0e955b386486d49f393e63932552c98d1316261c3bf8984951b0c2c422823107da1f8a53cca2b0a1628423bec39f0ef928763a2821684e3101c138466f8156058a153c66d0cde0a9c50e47a18d0a1e82532c043121529461218834948b2d4c04b8b4a9483463c0228e88946715ac61f49918fe213824b2c965132128768898b6109b525ce6a1840b12e5283e1098aeb1a850a9e15782a709c12816326875c93ff15ac32945b98ada16e24fec2eb14411b8e3718a2093eb12d42e0903893e71a5434b8a8c8fcb0e543a7432d865a2f2c3f249ed8c26185458c45c18462052c89342d385a617024cdca01033b067451a4991992e185c5a6498f8d721af467249838d0a45d24bcc5210c361d924a9c319069a252e18c818d210d251e6ae87b107e9219628988649263147473648938c2e282a127cd5d049e009c4494121a0023e1c0908f5e925f02b48944927a29e066a125c58504961012196cc3918ca0cb460548938b0a194a444d16319d5220611584c510d321a43098615162d20d68c6827e8f9f1f3c41a8cba90d32c9c30b8c76870b0e1450f48658a6a075242cc6b90a4d20d61cc839d19291f3e1cd839d18f9110e1f787cf08851ed63618c5a8f53403477583cf20111d763428ba0849f0f043af8d5d015a093a393cfe3079b3f641e68fdc8413082475b46539b720fd2328c16518e918ae35c8ab0880b101425144c9899225d22fac61d0be906460c889788c47102441246218d7e30ea14fc29f045117a63d8806488231b4436186c1006a44dc20843e187c212da2f3c3bd0b8d16ce3088a78853f11041da400581ae0012006c29f001916be1c1908087d3137c77f43d780ca1f04114c3d704520fa41ee83e31ddd169e2eb89928b031b042bf84779afa11dc6a143df9aba1d7c68943d7845216041ef83d71e05160677983e5203d0f8605587a887b700941da422984520f841ec83db1e090f8678083e1205d14be3168ad31f55121e28c8e32890b12142d885b31fe912167de85af1f89119e10984e08453408c80d83e71de1088e1148e8d1d82088c7d042299f6e08a47cd420984123e02208c439082111061c1806487e744647c343d587aa0fca1bdce9b06f63f3477043f39dca3ffc1e78ff2870b1424515437b9d2a0f0c76e436b815a4592104c3db1ef508167fa8fc50b6640120f7c50f0a16288a010c46f09ae0e1424f4011804200444ec412b8a6a207423a8cfc80430084104801103de04ac3b441ef8042004405382050bce32dc0f74205840a00840e180a7002227d40f742098022081401086bb014e398c6fb8d6b01de469414a8209090e32da178c5f916c90a564e6850b13a1081600889d5014e00440108205052a0bc4095c12b18610bc60538011004208143b482959bee35ac07783950ca1081605380110c5607be2fc89dc8043004410282f1052a07bc0088899014e00441bd83a706d607744e98507136227445ef802086d734f468d80fb01fa2452178c011014e08141b542958022274c14a8011090a13044e7429583de398c0f78011014e0a542658c03012e0e54752429580221aec053862b161d07be00887ef03dd08260a789b083df00440f782058996274a0f7c0a700221aec4fa8b0e833745745f8402d943a14345194011802200b44e18697014e1aa4414878502fb26ac386899082df447c4d5407b8d5220a441587f50ca500de3e88834805b01ec12a8011014e270c0b785890d1a00b40be851b006e310c4f640378d2e1aa44198725104e1e3c41487990f0a46041678e85006e0cb481c83550b4e07ba0bec01106f601ec4e1816f1262287451984c10a1a0b3c0538697005a3a1407888890d5220cc39288310e0a209c3c79047022e29244818d5f1cca44741478555042105be0088a3b0d2e029c35488290f0a270c06ec749132101ee008802d00f6037434b80a70d52270c8c081dd059e209c3c79021132229044408a4881bb1a5c05386a910521e144e18a0f1bf21fd44158b3f014e0a5451d8a1d0916184c329407b81ba1a5c05386a910521e14008807a81bb004405380dd0d4a28cc1788a1c81bb00445078011005a037405389c32302077434b86a910521e146fc80ef1a620e5441786b70d4a28cc265845d20420fac4c882f7043e08220adc44d0cf2112206ec01101ba056c00880a713861a5c35488290f0a324c3a48aac82b7184c51d40dd8d2e029c35488290f0a270c6fc80ef01ba32c414a40dd8d2e029c35488290f0a1fd4415846d1a9234c45a78395229e194c665403b8cb2124a016c01113fd004e69e83a7231607cc2f14011805a029c01d837b022e0044731801302b6179c0b789a1134a)) (q (ReplayFast.packedGroup 6 0xe044d381c704ba17e21c0d1b710521ae41c0825d10a10e0640c88930bf109768cd8b90833704940cd8527187a1d8c1c0862b0a5a1ae44c685cd14e20974542462b94b2173452d43818d72049434185db0baa313c5a38c910c2e181c85383808a4f0494293862b0d6e1bfa117c081045e29b237fca5f15a2447c53b46b78a5a2c5a355cac31556143c58b464f8cee2c72315c663024a18ac4b2864f051221cc5dd911f16a1193e5db8c1117262d32315d1b710521e14293862b038e193a315c62b024a080a315c19b024a18ac37f46778dee39b2327c5f91f7223b2315d1b710521e1435c86830a0a18ac0e3860a8c5746dc41487850bf2269c30b85c5970a1c345f34565899621fa293c1250a4e15945688ad5151629dc6718a0c8acb04942938663147e26bc2b290b48a4f149c092848fa36e20a4247897b229a25f22b2c7f5229a42344e04559838e17e2293c19b095312a48db88290f0a071c37c85f91f72193c5aa44a9824a123e8db88290f0a27543d989be8703176c2ea8b4717621c34606419b824a0e040cd444b9192466c2e241c78c2a12a430985268337452c0cd8c3d12b231bc6508829038e1e142ac419ba296198c247844b1b32066c2b28bf30bf2471454a45658bf22a541448d78891f452c33186a710521e1455285591ac6123a2acc4231416185425485278e922b7a247c7f5157228fc35582891af2326a23ecdef1c16087c69b4381824a11f424785270d4a1d54440838085db0bb45734527903214e48cd8b54891f049435287551c023eca23ec6f907e5117637c91d4833723240cd86a910521e14563845d0e1a17e4568445d95a62cf2225c8690d52130441481fd13da1e140cd8e5d174d109e2fc8a3e8847184c30b89a687e7144c84743eb921615921b9c61b21510d3e236847c861715e42518cd521a90bbe1af84fa85d3132c5a0423f83c63622117d0af14cd07a616a830a835b30b42e48c2a82ff13040f44125824a05fc4e78b43045e0ba4810812502fe2ecc58581ad0a722e4c4d041ad824a05fc0d68a97161617e451041ad82fe04945a18c1f047e40845d98b0b035a1aa2174cb43045e04940bf8b7f172240845d98b0b15c2185c8338849138506b64148785035a261a117cecf23b217c4230417f898a08bc8109011042e2d0c0bf82c51d9e031c111897e82ff0ba4092822f0ed24084585817f05de20a4353869513ad0bbe3c287d1091e25fc640899885d326c4117c22f20ce25f481089c1040e1a5c58589c3098a1a9c41786fb108e271a117d0212022085c5a182e920ce08ba11fc6f7064e0b1459f8ecf034e08fc2f89017013a0d3a117cb0b0d2e1aa44148785146e1c3417782c51d9e031c11742ef995a26aa174d067024a0bbc8a5837316161a5c35388290fa20ba42304373a29618ac1b943818bf21c7a177cb43098a2c2c34b86a710521e143e884fb08c2378c38583950bfa172440e82ee86e72c2c8a742ef93461c344c442e78d2e39342fc852682b7033c1424125824a2d0c19383f316161a941c082e720423b3c0d386f7058a344401e81d118460bec1f5815b06e60cac177842709961a0c5f28bcf180e108c35444278d1a109c73642ef8d2e0b3c35488270f1e0bbc08388030281056e80b8ef902b50b9e4d883f307022d0c092832716161a9434b86a9105220241f58b6d20423b3c0d386f7058a34445b0803d046207446118b53040e0bec1738f9f084e270c30783f121a1109e2bc8c1f0486221c1d2901709323ac21f5c38116860fac09244238c1e2d3a1f5cecf034e0b1401e81d104450e061c084cb130a2d0c0928d11070211744c487ed13290e061f9898a824b0494265902116860e0409283f316161a345e786a9105220ac1f58bcb0fdd0fae3418b6d157a185c5b5438187e604945a18b0b20421bdc33b852d0d061aa441484cb15022a4c3054125824a266409283eb1742267c58586970d4e20c4382850f10fe14845858381229d0fae0928bc3133d04965858423024a07a41f988c30c2e18448338be883d31a5c213870c824b25ec4bf8b4307e6108c58590210cee1a9c4148b050f0a37e40778e5d03d220c4382882f0d6e1bdc296835108961af435f86bb15520e545498125154e2cdc547412588ba156443f83eb02ea049412d4a938d7e1af455d8a93166f0c8c8a34b058c2e2612211cb0b07e623b42118b828fdf2ddc582864b0d2a1a5c3f78b64960b1aa441487850e1a21743f786571c990e0683386bb0d7e2c141c08b36979f1a5434b8c0491871ab486688c297071a0c35688290c161aec83389c296d723b45c18dd90f4e2dac5cd85151fd92f2e8338b409787183c83389aa97430fcc4d24423a0ce108a5c9cdbb0e192dde26589a4957b132c57248c383c61c343f788c29553307c3fb8abc95032aa452b444b961e453c2658a8087e72ddc1f98519019e01c48d8844b00d92dee48a84fa87e72ddc5a18d7b0d1a146458586a505f6015c1b383f2889703f42254b779d3e2d0a0d8c1b10fe12dd66e58e4c91fb1a5c47e4b6d89962e0a5b2d14f099630125b0c4cb17512d4e2658b9a969f20ac3d388290d7632e43054b43a0ce0042128c325048a09421e7cfd91fba0f3c76d4b3fa31e012474449b98d46215a0d6c9b913421c344e741a9835206b43f84b2783c64602592d1b1019a050a58cc2951bf2) (q (ReplayFast.packedGroup 6 0x1a5c3068589230a414a0b7cbef16e9028e00f8a4901461a3c0b7814f0a3a080a051c16f06e6028c4ec842f2301028e0a782c50846091427f84050586022c1a0862f0145108e0a7822f064e1bdc2118c33003e10ec4ee8697229e007c01bc6a910522e1c34289f11442277401b8a2c8847145c2038ca70cce199424d883d1d72063c66e87f08703147423784070e9e05a41ca802313fe165a0b7c16f06e7007c4e3416f803e447c4d740dda23e2bf200fd1b7003e05bc193882f058a112a00fc01f13b2270c8db88290f0a03720b7c01f236e20a43fa85891c0223ec0b789c284f309e428d84711d9208dc2008812862b45041b98e2684bb101c69783fd0cf20c5204dc9d30a0e274200fc1c70dee09740a786c1236e20a435c8685003e0c9c2448423013610ec305409b829e1bdc00f832708460b1412e91b710521e643c2809b070246043a481dd034e1e94118908b13010e0616286f707022742296d0e122810e068db8827208e0e044e9409b829e1bdc19384230d82122416291b7104e411c41786fb0b9617ec04d83810b162e3a04dcbf30a5a026a2c5d1b710521f4416286f7104e411c41786fb070217245d48a6d0b1643845ca45fb8b122e7c535856d1b922e545b4861b048a164e29185928b972d741c08b5a8847329c33386650bb5007e12e91b710521ae40a786850b12172c30584231c02007a211d1b710521fd45df8bef08de176c5d58a330e9d09761178aeb04b9059e203816684bb172c2c4825d1c02020421145db9d72343430d8dcc8b97162430a825d9332265c700918083630e7431441ab835606c20a7c25d029d14de34b87e9033514b6051861b0b95108e43989c084bb097421185db1329108e211819b03ba461a211c9c704bb17640cd81dd0c2646dc41487f50b3e0e543c2801f1b7a097431588ec833704940cd831f1415076e16b81da8813214c481431f884614dc18f84088a131ae431044098a5a066c0928c4f0d0628bc4ea8a3f0a12328218fc52d081214dc0cd8125145e275418f85398996410218fc8330e4a20a43cc89d50bf6007418f915b13d114de3b184098812108e0bf80108813108c2048125033620645178a190982328451f4423881204940cd88190845109e884903123c1108e29b8426881314b40cd81250812108c00e8539145e275450c84c1208220a441987990e4a456c4f48e67159917562ea898c8a73007429c45ad82f2300a29cca2f13aa286426086ad105220cc3cc872522b627a43d282b11abe28fa204c4090336049429bc98d0baa2bac51c4409833604944ea85fb0d2e0074354882910661e64392915b13d21e94204805f0ff11026204918f0cf6006c247452d82fe04940cd89fa892700741944487873e124a204ce89231e345c4af87a50a4e005c0c68165227616b429b840918250bc64af8b490f4909763098b910bf2121c03d419b8336053e0a785db139a1a5c35488290f0a1d244db419b85e2184c0a7819b1f72176c0bf801104ba2d544d889c7236e0cc441388330e8e1c944d98b35063e265a178c613029e176c7dc817f0d4a0bdc1788e47229d066e0a7817f0336466c4da419b8c26053c7dc852d0d2e053c0bf80110c26176c0bf819b00f639340f2839f0d7e2b745b9831f16cd14b6309814f02fe3ee45ac414f930a17644be814f0a7214b447e897e829f25f4309807b029e0e541cf80ef130e25fc3fb914f0d7a262203dc68300f619343258dde8c571ad401980ef163117ee44989a6829f053c32586571d09172e2e891d283b7161c0ed41ef83de281a010c5150041135e28a84d682bb005c0ae43f38dea0fca2d4c68f126109e637c827888e31bdc53944058b0a1012084c47102110ade35c82b68a131ae42d441518a1205422e2c6bb18bd0aa636082a88ab315dc319452f8d1221ea293c0cb124512a64938b0e863f09148c78b3f1482005c00d87f7091e19ec18f8d16891f34bc2d6840c82ff378c0bf4487873e2e62225c0a30c3617ea0fec68f03f90e068d4914085db0cac30d8b308513186c6fa422f858a428a101c3270ced07f6360848683372f5c5028e4c82ff066c0bf80a7038f15fc297417f82fe123c0cd81250d06080c0e382ed0dfe1ae48db8829045e1ae452b8a53196a293a0e3c1250336123c0bf8203038e2594144852717ae25242cc8aee838f04940cd848f02fe071c10191b71052020435c88ed10a1071e092819b091e05fc10191b710521e140e386b903fa27ac56f41fd824a066c247817f040646dc4148785038e1a4c35c8ce903fa007c572420384061aac37f42038c5646dc41487850406171458d4203a36e20a43c286930d72080c30b8ce903fa2e9c72e8c0284072cf4287820315f62cf48db882b0d72453c191868f163a193c2bf88370c5a3eac28a83ed20ba074459987d50b9505fe247812502fe0bb437f86b9236e1adc41486e5229a299c536877f14d105fe2478125070218ac22585cd0952323c5f6817f171512a61cf877f1c262ebc6058bf90ff9112e5a28b210efe2cba1c0c125091e112c8db88290f0a15641c089a6891f12a4092848f0dfd1b965298a4d14aa144437246b795562acc2888b16895312a435b871f935e149e293914d138d149e41485268d6f12a4092862b976e30445938b4c8b9b447c5cc45278d52447c6e544a9895204948db88290f0a) (ReplayFast.packedGroup 6 0x24cc2358191123913ce5838617185113260f981f11a85058e221839309e21b0c346816304ee09ac6ab901321aa369c17b810b07a9058e221839309923bd441f8162899312541c9850b1cb600542bc8d50892b110c1c984f10a16396c87d88df092a3b5c48a8d430b4600540e591b31562019224ac443072613c4361868d092a336c2fe85a30f62042c26484eb86c60f52264c277065112562218d9b072613c436190fb0d1a1b8480986f721aa103c24a81f11dbd12561c984f109f22242221c50b056243ec1f684fb08c2408409290670ad615f42fe840f1a9e18f466d80a10dee110c1d6891b0be22f6c80787f3092a19243448b7d13862d8c5b88bc117722ef419885f4892b31a430586090f5a1bf424a8c6d18e2203c6354495821e0d52221d0fb20ce103c05584610726142c72d909b002a058a1c9c39309f60e4c24a86d90dbe13246174393a1f619e42bc8c610726110a24ac4eb0c76451c6a84191a09e2a6c4e441518e2e271c0c88151227906460c8849489d743ec2d1804f1176366c86a80211aa1132627b84f309d61f0c361863d1f3e09dc479854109910c864728320899309dc22984c8818b144c27b80c51d31142e37a863d0bfa11542d183f302d5132640983291d8a0c8210ecd9b0c7d082e4008da6816f070405b821d041509b61368a9f16f2078c58844ab8ebe18f2253cd170cf634ba252c50b0b89041623683a5075a1d42040c3250af2041412288ff080a243447282af0101120e34490ac88e307ac1688d0a88d725a429a85130ac5118e25384af039d112e25584a5039d11261a3842f1ef110ce4ba89550662258a217c74114f5109e77383cb1dd1099615a826487b7005c1ed415b8a62056c03841a1834204921bbc3771d0e0c62211d0151a8607cc45744098bd633d2175c1cf05d50e0641f91ce86e715e475c434183920a72196c7cf075e3eb218ac7f10c790a3e14789a485730ae449b81e712790c3e091846285e31a14288877c85db1f2c1d9844885d736c441a42e78a3a10ca15cc1eb12710a3e28689a084db162423541b1964a05120d6c0a9015618e2062c0d1018905fe0e78d4282a313244b7414f9c7613841248d4281bb009c79a407b83ee05fa01bc9f5006e3ae2005c5d9001500de38e861b0811007e19282450f4a3a24202808b11ca24344978526801701ec00f8011029e162406e826d006e1a3c28e81510016399c33186a9104e411c0d8832b035a0a3c21282b10f4a07748c089d113ba04dc4eb428f80f6037413680370b12053c00f8151001606b4008868f0a3a06c41958e670cc61aa44148785051e2f8c3a48aa2851f3d5429289f6835b053c00f80110d1e14740d8832b1cce198c35488290f0a06b421282b10f4a07748c089d28363091420283250d822cc44af831d20260c3a0d6cbd90e922a72005c589003e01ec06e826d02a200dc005814f0a3a07fc4ee400b803e0954008814f0d2646dc4139047001606b4631861b0a46043c7aa8e510a4a2f4449441ada36e209c823801f021e27dc82b89ca801746dc419872510521e1400f80110bc20cb46c58f550eb60b7c22781e713f20d541ab80c1051e05d43c682b922121de447588e9001505466e586a9104e20cc82381ad1b961aa44139047137a0bac4e3403784da007c06e807b0022053c01b82451cce101433186a9104e20cc8238725036205444ee91811406077416ece8905e2022c4724151803e198c3548827208e0c9412a82e705ba209c8238151142a18644e74151904e411c41487dd0f0a007c00884c105da149423281510cf60c52176c9d110ee21e451389030e9219ac3138ce685bb10ec2fc86b90d5220a421d89d3144628c450b91810ada11942ca82dc85cf00444fb89f90a4a45041768f548363007c2c481ad938e1c940088245064a26d40d689b10c3226ea0d6cb5d1206357c30d82b10b2500de06e826d087601ec0d881ad13ba1a5c01b82e6835b0074619801f068e10ec8db85f910661c941a081ad021e3d541ab83730a9a40321b9d1b710661c947aa854f06ad06b68db88330e4a20a43c286930d0a362c0d68e8505be07742c68427103e120c6154341803e27dc4fc85250aa106c64e3826d01ba372c00f86a91052209c82387d103620bae08789b120ae26ea161c4c50996285a0d6d1b710661c9441487d10f0a362c16f858f03ba109c0d641b1973606c45c7426d803e00440a7807b080e145c23a8e531b8a34340c78435011202bc3f886a08433240c4bc866a84071bd4360862d1f56190c02f826d1d0505be2b6877081bb007c0a7801100f6028e360801d1d06017c8514081848a254a03dc71f029e01ec00f80dd01461aa441480110b1202040b7801f043105be008846f1a1a176c29085851eaa25840b3c789213d020635c87f50c2a02044288bbf08de0e0484f90f10bb60ea40b0821280f7007c06e80a30022053c0b38203213e0e544d786150b9a0bac03d4167803e0374051814f0b12059c0b78219933226744d289a3132e0cc4578416f8022145c2038837086a08dc8c1809f01961a9417b81f70432308c4bd41678d721854040816e81bb1a4c34b80dd1b95028e051871f0dea1c2c30d8b150fcd028e00f8011029e059c05182038dc61aa441489af223e214435e8ba48147053c385861b12561f9a00fc5d906e6028c00f89dd0ade))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec55b8177011609040b083af078e069413f82050e0e1322102c325075e1b5405d851702ee2adc0ef83c7034a09fc04582410ace1b0c10286a3153108163618517064a355c12e86f7075e1b5405d8177156e077c1e380111486069413f808b05ee07ec83980db039a112c73c8204878f145c05d8824875f02ec28b8177064a2adc044823d104a02ba120c325107a19f48eb847a8177077c19285170d8613dc20080bb075e090437043af864a19a402f831b1b22421c4168089075d090620081df048215040d243b781b6081452142418176100c0ef84f70a2e0c9412090991a86250c8984241864a0a1460b808b0482350a05dc1df0806100427b83250046005c16c891b0636421c41681a501120a141db86f701750ede28b86c31f3e420a0efc25d03bd0ebe1928281050a10e4120894287331f7c3cd8a8c83e315e469781f103e646442058d42872712944e1400f8aee09c4007423f9f4608fa1c5c6891cbd0d664a2894d03c624ea1a0ca4315920cfa102c5b504090cfe3988fe286772b247bc40ff81fe0b920bdc0d702f50a6620e843c851f005c16c8d17011903b61c58451210203b419f879702c903b61c5845121023574011801701da03ac25b858115fd09c6322810b09f508fe82e84b2833f0b3c31a8df881b73efc7e083e31f8500de0f18e34805b00dc39f800b233a00b430d8d4e805b00dc39f800b233a27f444c843b0d86141406d802d033e0a643b0828f047e341c8d3423f8d360cd4488419f93fa2264481819f051e007401b873f00160cec8ce40db806e1cfc005919d13fa141421d88990d86452c06d91a704ba0a3c68382991206067e429872513fa22646eb842081b71a6c19a86e910961e6484585c10e9500de44c89fd0d3610ec361914b0a0a1a3401b80db233a1d84379828f1c72469c19a819f0dd2212c3cc908b0e963904118814b224e00b20cfc03722961a3428280db233a1bcc71c91a708761b0c5f78761051e27f444c861b06e600b4720879b214e1c3421040db806e1a344fe88990a0a036c19a8fed234d036e01b914b0d1a27f421d86c30a0a3fb437b8f9f01b6186c3ad8b0b04e2029a06dc0370a0a10ec36186f71f3e0c9c147914b17de1a347f691a713fa0dcc21080a7047d00de4fe8899229610ec14c80db233a00442bc80370622469a06dc9fd11320a641988bef059e0cec2108af3051e0c948d3819f01b50cee282843b0d86355a06dc8990f92036c0ee9021143502fe33988ff0e0e13ec2d191ad0da60cec03691b3013e02fc140433b8d861b0442a800e865b08f414042e382c225ca01dc2e31ec21e2c2ce870100750996197826481071ae404142f98d12376212cce3d001602ca0d5c7a901ef0be421340038ac21bd48748003033603dc3bd81ab009e0f5a0d5d0e90ac2000c0cd80f70451000e3788002834717a41144003a1d228444e286f50ef643a400185890f9e0c240d581dd0abe144c282856104b202cc0d18c730352291a0d1c61319521cdc0d142598c260edc12c84870cb23d842ce425990da068e6ca81a3198a18b46604003938a1bd43bd83090abe144c28290e90ac228f400183951c520cb412c80b314860cec1cc8a10867731f40d48a470b8a332212cc6f50ef6287c87486f50ef6157c2898003065a0e5471481ab0ac2186c1cc8c9904b21f644028de7098e0f141ee89670352327464f85710d3216da196cca907323212001c6f50abe144c51586bd0dea1dec18481ab0abe141487485610332186c19680b3035e280450f8465142206a4523860f07e2182c41c86090fb61eb435886cd06b20d5c2fb800308510cb628282590fb240dc50f425983ba3ff20d5c33b0de228f42b090e90dea1dec2af833b0de21f3c289861b065a29d45d18b890bba1d0c4e181a903560bfc12c432da1d21bd43bd833b0de2264c2ee81e706590cee810846109f61ec487742f987ca0f4c803417b89be05ea12cc101075e066c3e780b31e8909460fb8def041f29741078e810e9a2bb2107cacf1d022d2a0eac00b0e9a2ed2012c17720da4212003c01b03aa003c00d8025004e0fb4485800706760f1c14941d58d8a00f403680a121c610420dfc5e708ed06762bc8245183e09444a88b3e8323184471f41639bc243520a8c1e3088a083c6fd409393b6290c103899280d343ec0348413081a200483380ad014202ac22a830b062a190413586f7059501a687d80690c8211542fe840f09f618b41a080690c8a1b5c37787bd0c8217f42d181bf21f6135422a840f0c5a2ac40a884fb009e243430d8e9f0a16024c0f8840905020bdc01e91a109da39bc22440939daa148423781dd081e1784049810f0322008c0ea86ed1096214c39281630eb635246c982f90799058e011878502c633c45be416397b61e1442c8357033a182c3238162833b067427985012342253a0eacb29138e27c45098c86837f01a432085fd1aa10646027890b05ee06fc7e88fc91f763f747f18f25044a09643bb4163949627144f78fd71401054628580690c8a1b5c3de864121f617f427d85a309aa013c4868e5b03a901a687d850b0726396c278844300d215dc60781510c5a361a0a8c40f08aa170a034c44303ba0e4c27884f90a161b0c346849502c6378c37b8fed06c60d9c762917b0c7a208c2fe85a30cfe050c1ca80690d5e39f4348914b02a2) (ReplayFast.packedGroup 6 0x29c14691b7104e09ec3fa88fb03ba15bc2cb83950d76066c3498545123a0a2c132428d84f61a0c35d828d215e2492146c27b0bc2151435d891d04ca0be4016892d00c3247405380611f250996341860b0a0e0994490428b85f20a2c016427b8d26178405390b484ef1e6413b8e41123d09de49086830c221aec305850f0a0e2494132c00d125109663448e73190e187c15881dd0e3a3e6413f416d8c2205b212bcd3d024906060c08cbe849b038c77e415d80460572120c6850ef908de1578502837f1b142bb868d202a02340df89b8800f1b043618007203908d634b8b3b0662077411a40bf8d9e02fa11acb0b084908ce8418164810f021c833422784d61912110c5791a5e250c0409190843b20dc2bf8d50840b0c9415f832c83f307c40ce41d98e0e108a009c51d0025075668d81248387105c18f4181801a13620bbc2f509f9059e28d8c20827b11bc1c3400f87e6003a07bc61d173a213c48140cb948e28ac1f88a10811b3c3c27d408981ee291c5158a1107e2402a007c0030a76032c04486f5011a322c0078d4a80bb0d4c500400f8d4638a42bb9021011a1bd40078c7b1bee414402e40cb8a7614f437a8496811b04f48e6851b01121a3437a8167204202343da86e10ce602fc226812904690236044813d239a059c81086f50a36007411a8177040a114c046801b019610520bbc13d0dea473404480cb07fd059e09e91cd0a36022437a8177030210d41ff845304f60034851816710260ca20c0c6f5235905de09e91cd01121a3437a87b5235a0ffa0b6c23304c9059e13b80bf1f3d000e37a80030c7904f637a863d00061bd415140c58af6113205dcb8917820e4c5d14089a146031405d80890a361b0434683670af21bd47e990b0818b070c04440bb961202262bc8089017615e48518f51027a144c73f8623018904f637a813d014202ac18a413da1f61032065c513030102ee6978cb2811315e483390a30b460fcc6cd830a810f087486a40259e7e3822006c00d004a427a006c089004a145c09e8087046e003437a8025027a006c00c86ef0dee004463480890db202ec184802d002a14845e388d1059a19ec0b382210c0e182c853884b041e0b7c0658a4b0cd62df2043c0870871059e7148157089904f6012800d027a18da05dc517004a1fdc05d8045087102ee012909f027a0b9a012c00d01760ea41d080890db211bc1d3816703b2239436a813d0686009205dc00d0dea00b41ca80890dee1bbc36c80bb077207542c181f90032006c024822702ee00541268bc711a20c742e3832b00221d540b642278a2e101c21a41f983aa02240fc840702ee460c14f40258112145c11b849b09ea00920fcc1d503f2009c1da41f98112003436c81d903aa02ec1dc86f70dde242c0fc82270b8e0b8a113c517001a1b6404486f7046e093404f895283b3008c53141d58112003436c831107460eac47281d512da2a4445741d5801a0eac1d1808906221b648fb81d51219075e242825683ab04f4044851703aa08da09ec00d0dee1b6409e41d5801a1bdc6b740bb801a022428b86f70db202ec8c18043086a101c09ec1d7002902ee044800d0dee1bbc09e80bb00360eac027804d0092076411382f703a9089e23a8089001a1b6436a86c30d4619fc2bf8cd309ee05da0ecc2f703aa071c2e38011095a083c0a282591e71075673487551fe502ee044800d0db21bbc37b813d08ea1b5436181d7107a075433d82d7062e239476282f7037e085c120822d01750756044800d0db21bbc37b86f5027a11d436a81d7107a0584361834303b2009c3838d9703f21d547d881d52055076600686d90dee04f423a81d7107a05846a1895b0a2e003404486d90dee04f423a86d503ae20f40b083431ca639e4012808d086900968a9802483af15042038403178e239463a416d844229146348a011646264a09ec4750a2e34348b7400d8112145c00681f70622278c28b800d027a19148e18434827b1b0c006808903ee0c4420083910279055e008907301760bdc52180cb040e036a09ec1f71d8a352c06bc68d051900be0e5816c801b0034188802e819700444ed40bb8022264a017c00d1ca640846a5400d8d86075c12080bb080600545e3802f03b200541c882ad0c8a00342de863c80ff2d7c5308a4f03d62a0a017c0891c0200ba031c29115a22d340f18bb6805f032c1ac851703ae090405d801508062f1c0ec8fed0602134c20b84390c7a0aec190802b009a010c15185470162018c03f802f1e760f9c750407f9ece0f9c757402f81ae055c896872300fe3c8478e8e9d044e00ba031cf3d1eee3da479190d900c604f2065c1d7048202ec1ac8015075e032c2a343af83ae090405d85170d8600542018bc703b21ef4370435983ae090405d854100290ae615c835885c70bdc3aa801104e7083c7d442418a2e101c8938ea309460fec171815f0cf21fc424d8087004908d621a8237040b032c78a41df82122f520ecc6dd0cd2421a0ebc0890176101c201801502da10043228d4b03b2075c00c85170d86150411a80cb032e1ca421c40bb817605da0eac1d5111102ee044851718ba08da044c5170d860c940ef80bb156e0814370805f04820a1413f808913c2190a120c0bb0a2e0c9436182050dc2077c120827302ed090602f8669064a0a0438480890e56190a102c517064a)) (q (ReplayFast.packedGroup 6 0x40e40f888be830b105c3c28089120204940ee8181918a397446a417b80e601dc8da416b8e5e04c443a41398112011c1a8801082530224349816a808f011c0448129001e04e40bd86970d2623720bdc04702d7022435480f9014e071c44241398112225c29c88a482530224005804711b61a5c09485df114d04a63548088808f21bc0238129110504c603c80730c263502094c00b01110476044810f8016236c72e88ca8197232c86288ee814b1f743cc807500f202e405290c5019502963ee879911c6431405c4047814a20a46f186f706461f743c2810f008e00342d480b910ce39740ee9066808f15e434686f71c7201d40398077008e32cc179811d051a13c4788411d9966022402381250492180441f89431c52082c08e884300d1047603a80731e2e0cf478d410f81121bdc087811d025200bc09241298dee1a3471c8089021e0474053807900e63cbc2188ae30582454208ec089014e01e403b8fce821f0bcc0c040a5814a21aa07ec8b10fba1e14396807500f201cc03b81dd04ce0b7c36586110c2e197447a88e109d2389420388e6814b20a43cc80a48197211447340b980ea01e405c40c78f3201d403b80bb117a07a445f40bb8f32210205cc8c5108a231a052d0c510c50226357888e80d71a940024061848a0ff4253876d07f5013602680a51036101c6514043801e010a022c4c914a2350a021cd6b003a14643478005050e43a475f812919e5009e3628a08800b0014022849904fa33cc0028027008a010c03581b702720f52022c005004e01ac077804508da35ac0db80fd027200cc13d8061001602246ce841909963222013c2f7004d018614b898f147a02ec03089bd181202e464640bb9832327c05c8bc080c301842928a2a80c3276c0308c4916fa02e63098c4680c31a6c19886eb0c262842013c00500c2009c24c827d19e60014052838904fa010c23682f5017202ec008800b1a5e0d1c8f6872681772f6c5258a3d142209d452140b9808646fc09783d4804f0184002846d1ad60bd407e803304f60224013898f147a284483c839b14863fa441b80ca804f00cc07e80110336009c0fd4089a0ba0dec09784bb210a01b2030c0051f0201847be83cb1f0501867c080431ef60f647c3404387060292002cdf708da34c424e8d490a0a018400284bb01760192002cd311452352423680451bee01840028165093a14143df801d022a022415080bb096619c463a80b9008629940a440b9826a02e205dc92f05420e541c183bf20ba0ecc027819b131e290c05d8ac907fa2ab414f825681770a9451a408985ee022205cc347021e06aa044cd311a9205ac514846d008a37dc0308005022a1efc021841b0376086c17380bb05d9010e6988a291a92059400e846d0292010c1768383096619c463a82c5021e3dbc7ef8f791fc23f6c7a1854d088e05ea002c0ab02d601940898ed305ea061417e8f331f023e1478f8f63000a3dfa032c4bb0b5e12da030cd491a6237dc8428061032606240c7819500ca050c17a8f331f063d8c7bc8f59023a074c3c94065978a0bf2030cdf71a924214236849d1a62442c3df8a29008a00740b28543231224bc22b8061195e3b3433883f518ea00448078ac902aa0222030cd491bee150c22b91891a6228a4236849d2216201c0308a87076501861c483f50022018409a806480c3032c508880d1469011606380611df204c402281a71ad602e2022c0610262031c02281a7814a02ee1c183d4808b01840988ef9018e051c07d80571d8e028402280ef003a11b43478d6b006609ec84281a709660bac11f8d43077a41841c780bb1a5e004205dc98f052e290c1e0838d20c20e3c1668d2f155a02ea0d3c4b106f504c6063822905fa0a5c0988ec71ade028400e80a506c2126489b83890706457c3388d6d0976148423691bf0142007484282d31a5e39e400890df17b6290c634860b148e212c2488a4a80c3031c03082fd1a62069c3df80490882350a030cdf7018e01846768d3080c3031c0db806101730bd41044061836e031c51487bf009217c41b08d43013a35bc1c48383022a39f41e788d9017210cc13289351a5e018476142579306095a17cc2fd036e3e1c17ac26500163142173c01d003620841a742e3868e0cea013c0270b0e090c14642c5a1c60dac08685f1105a0a02151c011076d0a7e2e7825685231f840fd40bb91e202ea146c4e10e32128a132c99b126501760db80b31e663d0c02e8f40824709940918101078239a423683e084cb0994080403b8c260e7c01d428b8c3613820d3c1a7145109ee282843f005909de207816884cb11b48bb4257852e325466b8cff094a340a111c70701b9069e0118bd107b5056e5d583a710020042043c0871a261bdc07fc34700d102fe2b6874903ce17446fe40618bc2029c132860f051a01840cd828b12b90186132860d125a178414680bf00c2248205fc5e1051a029c13d878504ee099430682570d4a151405f82ff099a400205fc919017e247405386a5064e1bdc244815b03ba362407f415b864e02fc37b8489058a069c0ad84cd237a088a12bc91d128a24fc280910303ba03bc12b86da851b0a3400682650c1a09ec13b87d10d4a15142f08291128a24a414f8941099e1b6c6f3429f861e0e9c0c082e6852317846f18010851b21f4132428b923a07746c442658bc2) (q (ReplayFast.packedGroup 6 0xc9413f82851c3a08f402484bd00b7241402d4093819606fc049809f015a0814063857b044617c42d140c783e60c944728e790c81024e06581bf018e089c3778092818f07cc19290151bc61a344a980c70cfa19c433d90510446168c3e08f4b097a030448290eb0639032e0f98325202a378c34682bf04d6254c33e86710cf6168c06383830965031e4a9867b0ce2215a061ca8914ea2a8466c8ad881833b5c1f540bd8d323f5c118828a8127378c17b8011012502ee5b1820714e902e60068f8d002902de17b80938126036a05ac579048a35443f14079920619ac2278331059e1c9438d871106aa0d5c72e909d018205d403c40b18d7a1ffa01fc1eb007d029608591b308c102568e5848d16022c3a004c0090f890246004829a81130024061407980120db203bc009042101d6004809080e700242d240719cfa04fc499406f800213b2036c9bd0f9a279a035c5130a6a1172033c47501ad014e1918ec5063100fe30a8598807318540f58dfd1cb900ae0058a24800300f4796802b0162033c0668fff1faa01ac08b8067007e04bc01c8f871ebe40042a98f2d02e21d4c81480010f7500fe015806b00ce014c0668f87019e00f47968f4d007e02d4390878100da06f47af406d9e5a3d3405a87230cbe3ffc800854b02ea12b4801406b80a600ac0678fd50142027c01e8f2d00de010400c801b1f520f042d580b7225e036a029cff31ffe0f2c800403f9faa3cb401cc25504be386c8fb8fa8805746c47f7802b1fe60f14800402b8056400c036803f002e46c40aa8071007a3fbc7a690010916045c7968e45007204cc7af81b50e7a056439a906f1ee2060c0b280ed09a63fec20e8379088e0fda01ccfef1e9a40042458f2d1f0e05d42a6843d0532105c0e18ffb20ba1acc3fb8a1e80570024036803f1e9a46c47f781551f5200ac00d801900e2045c0358ff3095a39a41a78f5f200231142df805301aa122c01c8a1901b61ccc0e083970a6501ae7ff91b107863fba023c6a31cc1004e86e883f04ed002600988970012212c41487ad0112011c820806b0cd6148471081990a9a158400988a480d722a4009c0091052022400986970bbe1aa2009c009105204a446e40098012077403580c70112066c09c804706a2007a004c073001204e40358785030201d445e8013023901d63c28009030201d409c806b0112397400588cb0af207e4828848e80eb01cc03587850272011c1a880890102043a039c7990f0a011c03a8073096a431445e400980ee01ac397813900f2025400481f110e204c44414009812a1cbc3cc8009019604c40e94009812a11fc00481390112087400788850d2a03e485b84c1114902560d5806a80f301e403a87dd108a11fc3c280b91cba235a03bc47f00d604e40238351034e06ac00f80a480d70024396806b012a01dc0bd8185032603f405d409583ba01ac004872f01121a0c04a80bb030a04c428881ba817702245858152812b077404488b5120e23140f591b71616240203bc785115639744564073812a22fa035c0c70272022400588830af207540ee87850e5a218c72e815b00e500264318077001202ec3cc8139017a077403580cb074e307a035c009017a1e64862806a817b1e648628785012901de0048799218a1e1403b80959cba233a03bc799218a002404481dd024a032c035c1e711350026004806b0112066c3c2872d03ba3974039c8d302f622b2004c06b0176002403983a703ed01ce05d8785008e00240ee82e501de0b7c32e806b0e5a01cc03b87f7012a22dc6ff88a2812b1f74396807500f201cc03b84e90d96099c42f4009817604e403580090752307c396807300ee220c849885e801302ec0848785017601ac0b580090a3a04e40fd8249083d002609c81fb0492350c1678009012a01d403c80ef01c2037c17282092326460c40881e91eca1eac7598f6d023e02f20f4c1390112180c0f44209827209246a180e11b26011c1a880890d4a01d403982fd1e2507ee1678089027207ec10582091836038410981e983aa07a2105c13900ea01e403b8f6b094603841094209827210b460f81e983d202220fdc2cf011234f40f4c00b11b505ae05d8827208e1e1409c82e101de34f40b5867908e6053c30d80470112002c46d8903122d05ae05d878505c203bc3e5406b808e02ec41987250f0a04e4122806b080a0b7409c832504ba004c12281dd05be0b3468b894b046501ae09c87850176011c044801306a201aa009c19d03ba0b9416f80ef059a004c0fc8d74817721d40b580bb0fba01d403c884510e206ac43c41d391c2431446041ab8272097406340bb830a02ec0ee819310be03f603c80750fba21140ee87990e5a011c039807704c60ad444a889d1146431400680fc83271cb4023807300ee22d413182b5114106160c2872d008e01cc03b885f2126388c44a40bb90be1cb4023807300ee02ec4628e0f114102ee3cc8193119a431405d419380ea1e6402380771a7602ee03c80750fba211404481250176003443c40bb817622fa0c2c7dd0f32011c03a807900ee240447c88451212003448b8d3b11dd05ae0448683082e05ac0c28511032606ac09281bb9172185c30586b9122d06ae39681dd02f6217a0c9c417034e07740c941a7833602220c9c4170f0a064c72e886683271f743cc8139008e01dc46588bd0172) (ReplayFast.packedGroup 6 0x1bdc1a6403d806200a4833901519661b0c04d813d039e1b6436b84f721321bdc01e40298062026c09e807d0d5e1b6436b8579011a20046a1890b0052283c1d287e3093e148430d863b031e1bdc00787f102d2368c69783170bfe12bc0d180cd0206050c266805d0aba0c0a03ec09b027a15e436b807d0936200426d808d0046030437b8069199e021a03ed067107e026c09e88012136020c03e80831a2203fa03ec6d700fa127a04dc6d70af202348338707080e0dcc4a881cb08f6350c8788d0d02ba05844f08cdd0ca5020e12e81f880ef1ae434480768057020c0078a2501061bd406780d100561a1404d8ba314d62d6c1dd8a2d173e1ae4198869b0ba203dc4e186c1017e2e045aa82f1056e14645c640bf8062038a04dc02b01361abc55f409b805628ac1dd8a27145a1ae404180c301a2026c05f85d1038a216c5e4850518620a5406c8bd081a30344357802b01062ce430a80d281a300c401580830d5e034466b860d0c26338464286c1003a3a0a071c34b1d0500ae041800f0055030e061892881b300c43628c431d06337c58481a90031030e06c80c30105036600580831456045c04d817681a7003c66b40d1801e020a061c00f1449020e35780c280ef020c03b40cf813627da061c09b13ee288c515802b018627940678579137603440ea81dd0996034a068c9bb005a0342069ca9b13a1034606880d71345034651684cb1942274411a82611535033e04d8010818726ec06181dd145614043c287ad0f06411c516904f1c92153477d40c3813628ac0089067005502de018816681373794515802b1bca28ac4dd809b0336077400789d123022a6c05381c70ba6132c666409b945a1a4c35c89bb1bc6003c05b80a70186029c04d8bfb15f22ff426585b2816f15e43ca80b6818746044d181e3131102de07189d0815f20042158cb280ff002c4ea40798b0e008c12482d701a625446b340198b0e008c00c8523029e0ca2031c00b13f6002c51f80630022002c0e38a3880c7018c385861b06621a5c43082b12145018e00585d500160cc434b80110d523d5441488270f0a411c5178525144a086406189be80bf0e7c3d0403197a61a3402f81f70062198434580631c8a3774107883b014d018e03182c9058219940188913015e1a2c34782fb22e6071c03c80a705863a4a03cc68d00be07dc345820f00f237a41f18dea80c7017c5d6868b05ee1a340fb8ddd04da01fc6b08063066238da055c0d1037101e6346868b04a100c603c8031019e3a4203cc05f00f202ac33086690dba1b5433384b709720c6c1278d4a80f31b74345811305f60142018c05f211200c4345868d03ee1a3c17d8d1f1bba036c107807f0572087c0058ab301e629ba018d08900be1a34345868f022e01e41a882c103ee1d5469b847d1bde00c41078063001639145598dab098a37440b9825a80f3017c36a84ef0d1a1a2c34781f722fe0bdc8588ddd22f2083c4ac834880ef182c30f884b00f100260f38699016e081c167833100121d9c59d819f00ee049a004c331059e1a642b686851b423364425884d10a607b40f085910f0a207c39c873b0e4a16dc6fc80d91cca0d5c1bf811902e20022041c6850c3e1c6c305884b0f221a642b6876b120637e41988e650eea020c03bc0d90c4e189408c807681c715e427d81dd23022a6c0e38bdc81af378c80a801701ab0674110880081a70b5c3ac40cb801600b425440c7801626fa061c19b1e6e275205bc52f0d8e02fa054c1f704e50296816903509be3dca049c9c30c22293405389c31382034c56d40678c2221744e1405b92d637dc4b840138a2a11bc86e883f002619bc26b40578d861a340068329102d012602b912b000d011e00d90dd20a21c1c826403d854e01a201ac32f003a096200bcde3002a405400b834705ee085c06d80111486007456483411fc6011c2d88fe511ee11640d2827f1fa2077411280c2802f378c17b8011002e005480a868d0aee38a481086a3122602340ee8347159244dc7f087c7099211dc23c80eb01c603a41668da907de3dbc7a18f5b1fb6137c5008ba30ede1e1a00bc015202a378c3468017007a02a405581950a8243fc01a86af00222b2417b912f01b63f8c0238577011a11da023c1ad148616c47f2403d802e003c01e85771226150c3618066807b1abc01e84fb0af6007400a90151bc600441a3821505ee39a41a0403d8d5e378c0ab40179bc61abc17b80170cf6168c00a901505b6044407181b0802f1abc6f182ff002a003c0db801104ca0b8a00ac017002a19f4338867b05b2168c04681d9020a1f046b94015864a00540df831b007a116c6a7801508b6115c80a83251bc606fc1bb801705fe0a8a01ec3251605005e00a8047007a405400b40478312378c0078047210a06e2023c1891bc6003c29f81a5037219040df84f4807b00541928049007a0294023828108ae06fc0d98640808f011c35783251bc600f4052828500220bdc0aa8a4309ea075a024c0490d5e0c9480a8de305ee08b42768147029207cc15f805b20a21522024cde30d5e005429082f7028e0044544810714ea2a848b38ad8802b405400a8017837e085a00acde30022005419290150126408427d84610cf219ec336857b00920afc05b801721de12ac1e086d70156209432840b78af619b433c805b097a12ac37780b68093)))) (q (q (ReplayFast.packedGroup 6 0x2a600080a880e30004038413f800224ca09ec00104c904ee0008a4282730004107413580022ab2099c00114f104c6000898e825300041c24127800214a2092c0010475047e000822a81670004059411d80022b2208cc0010fe5045e0008268821f00045ed410b8002222a083c00118f904160008bea8207000458f40ff80022e2207ec001189103e6000899281ef000450840f3800228d2076c001135903ae0008b7081d300045fb40e580022cb2071c00116ad03660008c9e81a7000458340d180022f02067c0011401032e00089ee818f000452540c380022aba060c001138902fe00089da816f000450f40b18002291a031c51b00c5029e1018fab0c5a1bd478c8642807b146c360862d0dea190c2b4803d2161026e8108fab0c5a09ac32040998a421c4c015409586a20012049c51d0bc5022624d802a810f3b540154083a2fa2712010c0210fed01b60368253137900be37b802e80ff3f9c002407d827638c2018c03108c501ee018844a80eb00c43da406f8062310a035c0310551019e01889de80c700c4786405d8062404a02cc03100b1016e01880e480af00c4340405380623fb2027c03106c501360188e38808f00c43874041806236c201ec03106cd00ce01881ce805f00c4370401383fa010a008c031022212c40bf400b981e1d140e8912f03ea027c55a400180161a940078013058600b400080a7002e1ab441786fb002215dc01989c31ea62c3c308802e8067029c16186ad105e1bec4148785005a029c3b98b0f006605f44ec40338c2200cc4bd40298a2e00aa008c00100161a9400b80a70026003c1618011204238a441f804f1d8a0e5401e80290d5900f601883428023002c3528001002e029c009800f0586198c353882f0df6004422681dd007a270c4e0897d138e2e744d8403d8586029c33186a710521e1401e8e5d12fd00f616180a70cc61a9c41786fb007a0b0c05386630d4e20a43c2802d0e1a1e744f9861113b100f64d58033935e26a45ce8998805f1a9400b89c315d2024a014c8310e0a209c82388290fba1f443c2882b05861a0c01585c9142e02c402080330c22019c4e182cf17e900461ca800b001e004c1618001014e198c3538827208e20a43e880110dee1a9400b808d008e0ec40148ad7005d00a600886f71ca6352a000c00b001e004c16186a50052378c0e382f700fa000401e403395ee2b844598033165d010601585c91582227c5348a7f006701345b7402f8056172450b9141005e2b0459781e3173100a60e380310016200401485790d82004c00782c3128e058c30d80330dee3a7c13880af09d500ce331906703ba20041ca800f006642dc0158829104e1f44823802e8067026c02b402f8b92285c8a086548053002c2bc86a50026003c16181250052013c1d891af1a261f8c41b861b1b5a43740ee8de3016a09ac17b80408053200400540138016016c65580130aee071c00880a70dee09c414985f28027002c82886a500b6068401480110dee12ac02e801302aa16841e440138016016c35281a10052004437b802f20a212ac05381dd0cc6003c3ca8645056200cc0298013188207bc04a84cb13ce0ba44de85f915962d140a88cf680670d74019900080bb1bdc1648f14805300c43608579100232cc3ca808d00d247dc185851500521bdc1ad8644805332cc03482f71ade00a43dc405b80161a946f1801705ee15e44009067038e035c3ca81dd143a251c1a3808700d2186c3f1826b0066010602e807d00dd00ce005804107a9002e005803300c62752019c0c70066016c005896b18ce20a43c28e3d1bf2275202dc033018e002c03584d100b6255c07781790ba6029c0e3897680d702dc063837d00fd01362928d7f0a0e149482b91410fda155c2b28339066e155422f808900ea0264896823909ce13942f2846907f100ce0058033017e01ac03d8517018e34740778b6f13a900ce05f806b08de002c03d80c7099604240198d4901de013405382870b5901ae05f808300d60b0a041c0bf001601ec03f8083001a27a46bf8a3e8107148403f80bf0016020c03d800d0666030434f876513d20a2451f40c18016003428489e9147e37d430d8279019502fe00580bf018628fc16180c1005614942ae861b186d030e586807a817f01ec58680b780f614740638d1d001612045d580ef00162dbc608888d179901ee03d8083818e002c05b80bf0336077406184cb1806020c8c040c38016066c0ee8a9b13a903060058a2e817f002c05b80c7017e14740618c1101822b42061c0c3016e02fc0678d110055033e2658c6f104e411c29640c3818e02dc05f851d00162b0c60180c18bbe07fa05fc00b145e0b0c0058a3f18de20c43828827208e0c9c4ea80bf162600aa05fc0310d86145c62c40b7801628fc05f80c7014e002c4ea8a3b059e46dc4148827208e14dc01887990d261be41938683016e2bd44f4802b1bea424419a908b0bda137205fc0310df20c9c00581fd1cda2bd428d802b147e1a4c50c8b2b141501062658083001e0b0c0d08155008202842368001026a04ec6a48d31210a0192041c6a50bbe174c05381c7158a003c3aa407d80fa174c2d3407da0ce077452185df150a2a6c538405d885e264c5f08756807b15e4400894707a900a604d8029202a32cc03486d7013604f401e84db005243dc86a818d055e) (q (ReplayFast.packedGroup 6 0x542d086df0da20444089802100121ebc01380c9008a3892013c6d71a95002603791010dae4144255813b0b4209c436f83ad08fe028483e86450396426407c810d1322175c03480b102a2029405c800907a64092010c03120fa02aa00ad02109f612ac2be855906be43bc83e81130155002e36b800b002a408482a82fb055a0082005c2fd0015005636b85a104e204fc6f182fb0dbe046c41f811500a23a7a003c6af018a001c00782fb0016378c1c0400b836e04f47c38f8307c6036a003c0071d3e1abc0038e6300b6205406280530b421bdc138804b00160e940248015009e04ec2558026800f031402d8815074a03ec35782f7000e02b405084c918020b2c8d884ed010d001e35782f7018a016c40a83a51cc6012c2368007025a04bc08980d50022364c01886af08da441c09d9073004f068c0eb40078d5e0bdc00780c500b620541d28e6308da019406e8d93013e35bc0e681cb0392001c03480270fc601ec09d863903ad031606282ee81bb46c48e48146804f11b48df80270be5036e17e81b7027a3e0206ac375000d031606280df075a2dea062c81500b7126402d844d018a19b42be85771b26048a02dc05b01be126402589150b45016e1af80d4802b11b435185f300b6005206ac4990b45033609c907a8193350c1248467094611543d740c381661be417d800f03ee04e479c810101021dea059cde506ca02dc1b28de501f202cc37c81af017e08bc07680c10e1a429c86480f70c2e1a1c62987a700d502ee06e87ae81733c1c1f48eb4804f1b046d38026812f003424180c0811b378c00240899ffe022477283e5200102267ff84fd027e34a406690010ac204841e584ad1fe500fe07f810301b21ae401f4023812a00a432980970112008c87940878d5e03e2021c0430af2168c04684fb196607d465591f7012a2ffc86a806900de18c4029895305760c34043402b8052025401540b589a6147a055c4d30a8500ae250802a812f127c0154095880e00aa049c15f0055022e205802a810713c401540818a6a00aa037c515005501ae289802a80af11d401540438d5e035a00bc6af002d010600b81348073378c08c40139bf203fa006c039001a01bc6fb8e4b08da35ac35180830212004c36288e500ae065c07d91770b761c2a009c00d00de02040a18d6b072a00e40658041002602c4035804301da11c4060406b80de003401c80cb0082004c0588081028635ac1ca8df701de03041688d331bc603b2009c6a308da15fc009806a808300340378083050e042401c86a308da37dc2828b970d8215fc02d81df00823eaa041c08100721a8c006806f1ad611b47258df7026604ac361881d081615fc02d805705a50206006806f1ad600e41d383a502660f444324039801a01bc01c8287026500e60068e63010204ec0a1856d0b9e03b40608039017d0206006806f00eb378c021400d81f201bc0418081016200340f280ed025201bc00e8074810304940378d19025100360638125025201bc2b78075001a032c00e80ed02da033c13c861b03220302037c06f022e043c01683a7086e02c42378d3901de031c365800d204e032c60a813b07da203c40590a723460302037c10f022e00340a1810f005a045c36580cb01f203042ee81e70566360c3f280b080c3025c05840558a02032a019c61501d9008611680f8802b00cc16d4009882e0fb41f8802b182a0082001c0090102000c0a780810012378c00a80048013020403780031bc6002402a8005202a035202acde31f5604ec0068131003e077406b81430ada173c08b875c8013020403783251bc6002428e8405003e015403080d700f2022c10289530cfa0a42045c32500f2022c2168d43012603841474055858e3612004c06f1f561b1c09d8de305ee0aac06d80550176035c0a1861301fa03640618009020902060408095015606740a1815301ce000c6f1806f01563eac09d8095033a0c9413f82b106120204016832b0172050c01680f90ba2090405b40ab864a01bc04a827f05620204001832b0162005409a80aa812b02040378003012a02d4073814302a60322073c6b9018d03260a18fab027615b40ee802d06e21d7204ac1dd010202c400a8094817340ec07e4095828603dc63980b680e30bdc03840819bc602540a1808100290256006802b00de000c6f1809501623eac09d85cf0ada02e405b801f03ba166c3fd870119a203ca05cc39d016d025600185e1012901be064832500de09bc1228003062602e421a86d7016200540a1800d022e08c4073863c8193091400a813500de0ac40588003065602ae6f186bb052e043c81d80ce812b0034015811701621aec00a814f02860a5c30686070fa603cc0a18cd1016d01be12280b10462000c00a8143052e18342b7806f001a045c0aa406f848a02c400a81430ade183414b82310006043c0aa80b08007000c03781950ac101be37a823721f1000e0c380950192378c055806f0ab6000a064c095030e378c1a24095830e378c04a87a30c81025685181871bc60c940dc80c9050213fc11880b1002a050c2b7860d052e02540aaca7d121d02566f180cf012a00b20a9c61301ed054607b851d016d02560a780170129053e00b80b10286147440a800d022e0e5404b81498bba03e2041c00f02850006000808280db00040364143800228f205dc0010175) (ReplayFast.packedGroup 5 0x462bc8010802715e4365852508ca1fac64183ed072a3894226401180ae008a001c0d70286000c058860d002a0302001c00301ae0c94362824507fa2cc44af831d0c5e19f433882d90032004c00881830316024c05d840500b201c2008cb310c5e1fc40d2801109fd004e3178245064a1b1413f801f1d120b1c02e801301050066001895f0032007c520401980020932009c08f00361eba008c2450e120b64192831d07fa0274042910101162392002c0c10022003c0a1800500c602fc019800f0026050a002c011001e050c060811f000a005605f8013801a033c03b80c6800b0044007814301821a2400080b3000a1af400a8105020e036400982cf08ca1a6c3c185ef02de15bc09d81c70161005600780ed0d7a047c0a1800d000207ac00a865b059e017c0744015828607ac059800d000200ec05b40118022002c00080150072047c02980b50085005606080bf01ce0052008c0c1001602fc00883230d8a00bc01486bd002b0034076838b01f10046362800b064600bc07686150c22050c05780b0801702fc06082cf01da033c063833115e603e2004c0b10c2203b2003c03302850016035808108ba030a000c6af000e050c0a480091bc61abc000800b000e0be2000c6af0012003400e800103ba001c0a1846d0022001403f8ea5074203ec61a80b10d822f4403382f70392148c03c86a30f6204741a3833f027500466f180088017002435780748013001c0fb80018d5e001c0a1846d001a00540008395073614ac01f4001802a0024357800702860034000800b20f6167c35c86570ffa353406840018d5e0004010800d000e050c00a8009186a02c4360846d0a3a3a941d091a10022124c00c81db0c3618b4100804702761a442b685b90cea166a008c6af000e050c03c80330021005635780010042001c0a1800d000a007403f8ea517a20e5400a40218d5e001c6f181390dee3ea4010851d1fce01f415e804f0c89000635782fb0002001c3578de30151000635782fd004e06dc09e8f750d5e001c00040278d5e0bf40448d6a800300040a14015802a0182010c6af000e02340058143001a00841cd803e8043003437b8143019a1af4093806f0099005612184c3050610b425140118d5e049c0068007019a050a005c0070d5e023408f40098d5e04e4003c0071a620eb482880071bee1abc68e86d700de002c00a85a104e200243518913002202ac0c48e8a8023001c6fb90511a3a1b5c03780150da211b425b8011096500260038d1d0dae37dc82883ad00de1abc00580150b4209c425580090282051425d818906d21912004c0071bee41441d68d1d0dae01bc3578f930016))) (q (ReplayFast.packedGroup 4 0x3b2003c00701ed002600380411bc6000c0658de3019e001c00590670011002e00381dd01ee031c3098143018215e410e8da5017a04ea004c1530285001e063801101820b4400583010012050c30680b10d96001c009813b1f5620dc11883ed012a01b418285250f3e1c7438188532246138a003c011000e378c19780ce80271a6406080071bc6002c00883010012050c30680b10c2a004c00b90bf1096214c3c287990e4a01543eb80cf06aa39240f081e70f6d005e0a585210056149407940138d32004406082d1001600240a1860d01620c1c38e885301e604dc04c90be80170044180800902861834058861500260394071824b06de025400584c7161204fc0d4870a801711940a1839d0602183405886cb0d8e005c09d856d0d32002c3024017814e091c01e40138012050c30680a30161004600481430c2a004400280d28023378c00180ca80170b440604007800e002600490150e0e035c6f1800b016215e404d829d02760f7c08e834705ee0cfa005c0090bc2005a004c00500160044004400b800a032c063800b0dee001406080ed0c2202c40078025027602dc16880f3021603e425f801308be083407a80f1003237ec07640198a4a119434c86c70d921e0c85390470bde0e6409b86e70aea15cc0a6807301210056065803701f1) (q (ReplayFast.packedGroup 2 0x187c19a8e1505aa1e4438e869d00120c12006c00301f2378c076800f03c60032007c011000602cc0078de30272049c00380968023000c6f18004801b00b40038c870195000e0678003018203b406380050029002e00281268007000c09380c1001a001c0658035018d002609d87150161001e00480070c2e) (ReplayFast.packedGroup 1 0xd5e00040018de3001e00b41848007000a002c07680c7001a03ac05f80f91bb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35229 : (runProg 6 (evenMask 217) (s35229,get4 s35229 0) p35229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h36 h64 h69 h78 h84 h90 h91 h104 h107 h108 h116 h118 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35229 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4989 u14 14) u78 78),Z917,Z917⟩,⟨Z1899,(R (R Z5487 u91 91) u127 127),Z1899,Z1899⟩,⟨Z2761,Z6428,Z2761,Z2761⟩⟩,⟨⟨Z270,(R (R Z4098 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1126 u118 118),(R (R Z5095 u84 84) u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2138,Z5725,Z2138,Z2138⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4567,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨Z2346,(R Z5859 u127 127),Z2346,Z2346⟩,⟨Z3321,(R (R Z6874 u104 104) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z5365 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R (R Z7448 u28 28) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z7812 u108 108),(R u65 Z27 65)⟩,⟨Z974,(R (R (R Z5020 u14 14) u78 78) u127 127),Z974,Z974⟩,⟨Z1940,Z5517,Z1940,Z1940⟩,⟨Z2839,Z6484,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z322 71),(R Z4151 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5125 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,Z5761,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6734,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z553,(R (R Z4737 u14 14) u78 78),Z553,Z553⟩,⟨Z1499,(R Z5267 u127 127),Z1499,Z1499⟩,⟨Z2401,(R Z5992 u28 28),Z2401,Z2401⟩,⟨Z3375,Z6946,Z3375,Z3375⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4927 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1743,(R Z5393 u90 90),Z1743,Z1743⟩,⟨Z2596,Z6260,Z2596,Z2596⟩,⟨Z3596,(R Z7518 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R (R Z5047 u14 14) u78 78),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R Z5583 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z6554 u28 28) u108 108),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4271 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),(R (R Z5171 u84 84) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,Z5781,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4774,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1581,Z5294,Z1581,Z1581⟩,⟨(R u107 Z2440 107),Z6040,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3427,(R Z7118 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),(R (R Z5417 u90 90) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2660 u116 116),Z6316,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3663,(R (R Z7593 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4058 u14 14) u78 78) u90 90),Z141,Z141⟩,⟨Z1089,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1089,Z1089⟩,⟨(R Z2054 u56 56),Z5634,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2949 121),(R Z6612 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4379,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5198 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,Z5833,Z2313,Z2313⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z644,(R Z4825 u127 127),Z644,Z644⟩,⟨Z1641,(R (R Z5323 u90 90) u91 91),Z1641,Z1641⟩,⟨(R (R Z2502 u104 104) u108 108),Z6104,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3503,Z7264,Z3503,Z3503⟩⟩,⟨⟨Z873,(R (R Z4968 u14 14) u78 78),Z873,Z873⟩,⟨(R u36 Z1834 36),(R Z5441 u91 91),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2719,Z6368,Z2719,Z2719⟩,⟨Z3738,(R Z7738 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7778 u108 108),(R u1 Z12 1)⟩,⟨Z938,(R (R Z5005 u14 14) u78 78),Z938,Z938⟩,⟨Z1911,(R Z5492 u91 91),Z1911,Z1911⟩,⟨(R Z2769 u118 118),Z6440,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z289,(R (R Z4107 u14 14) u78 78),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2149,Z5732,Z2149,Z2149⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6682 u104 104) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z514,Z4627,Z514,Z514⟩,⟨(R Z1471 u30 30),(R Z5234 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z5930,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,(R Z6896 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5371 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6212,Z2560,Z2560⟩,⟨Z3568,(R Z7456 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R Z7825 u104 104) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,(R (R Z5032 u14 14) u78 78),Z982,Z982⟩,⟨Z1949,Z5540,Z1949,Z1949⟩,⟨(R Z2848 u56 56),Z6508,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4187 u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5141 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z5766,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6746 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4743 u14 14) u78 78),Z561,Z561⟩,⟨(R (R Z1547 u78 78) u90 90),Z5272,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2409,Z6002,Z2409,Z2409⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z791,(R (R Z4932 u14 14) u78 78),Z791,Z791⟩,⟨Z1756,(R Z5398 u90 90),Z1756,Z1756⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6276 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3613,(R (R Z7529 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,(R (R (R Z5053 u14 14) u78 78) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1993 7),Z5606,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2937 57),Z6572,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4286 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),(R Z5176 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2258,(R Z5788 u127 127),Z2258,Z2258⟩,⟨(R u62 Z3188 62),Z6811,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4785 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5299,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2458,Z6052,Z2458,Z2458⟩,⟨Z3445,(R (R Z7133 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),(R Z5423 u91 91),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2664 u116 116),(R Z6332 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3675,(R Z7643 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4065 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z5078 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5642 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),Z6628,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4393,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5203 u90 90),Z1358,Z1358⟩,⟨Z2320,Z5839,Z2320,Z2320⟩,⟨(R Z3233 u64 64),(R Z6851 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4861,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1649,(R Z5332 u90 90),Z1649,Z1649⟩,⟨(R (R Z2506 u104 104) u108 108),Z6134,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3521,(R Z7318 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z881,(R (R Z4973 u14 14) u78 78),Z881,Z881⟩,⟨(R u36 Z1838 36),(R Z5460 u91 91),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2726,(R Z6382 u104 104),Z2726,Z2726⟩,⟨Z3756,(R Z7742 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3810,(R Z7790 u104 104),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5010 u14 14) u78 78),Z943,Z943⟩,⟨(R Z1921 u69 69),(R (R Z5498 u91 91) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 Z2781 62),Z6452,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4118 u14 14) u78 78) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),(R Z5105 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨Z3018,(R Z6692 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u107 Z523 107),Z4658,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1481,Z5241,Z1481,Z1481⟩,⟨(R u62 Z2365 62),Z5964,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5376 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,(R Z6228 u116 116),Z2573,Z2573⟩,⟨Z3574,(R Z7464 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R (R Z7846 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5037 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1968,Z5562,Z1968,Z1968⟩,⟨(R u120 Z2855 120),Z6524,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z334,Z4199,Z334,Z334⟩,⟨Z1182,(R Z5150 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2235 107),Z5770,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3120 u108 108),Z6772,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z575,(R (R Z4747 u14 14) u78 78),Z575,Z575⟩,⟨Z1560,Z5285,Z1560,Z1560⟩,⟨Z2425,(R Z6012 u104 104),Z2425,Z2425⟩,⟨Z3390,(R Z7043 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z804,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z804,Z804⟩,⟨(R Z1760 u100 100),(R Z5403 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2620,Z6292,Z2620,Z2620⟩,⟨Z3619,(R Z7550 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5060 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2016 71),Z5612,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z6584 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4319 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z5182 u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2262 36),Z5821,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u126 Z3198 126),Z6822,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4799 u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨Z2467,Z6076,Z2467,Z2467⟩,⟨Z3469,(R Z7156 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1826 36),(R Z5429 u91 91),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2670,(R Z6342 u116 116),Z2670,Z2670⟩,⟨Z3708,(R Z7688 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4079 u14 14) u78 78),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1107,(R (R Z5083 u84 84) u90 90),Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z5652 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6644,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,Z4405,Z450,Z450⟩,⟨(R Z1365 u28 28),(R Z5208 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z5845,Z2330,Z2330⟩,⟨(R u126 Z3302 126),(R Z6859 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4883,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,(R Z5338 u90 90),Z1655,Z1655⟩,⟨(R u57 Z2518 57),(R Z6152 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,(R (R Z7360 u28 28) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z897,(R (R (R Z4978 u14 14) u78 78) u127 127),Z897,Z897⟩,⟨Z1879,(R Z5467 u91 91),Z1879,Z1879⟩,⟨Z2738,(R Z6396 u116 116),Z2738,Z2738⟩,⟨Z3763,(R (R Z7749 u28 28) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7799 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5015 u14 14) u78 78),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1925,(R (R Z5508 u91 91) u127 127),Z1925,Z1925⟩,⟨(R Z2795 u56 56),Z6468,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4133 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5114 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z6708,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,(R (R (R Z4733 u14 14) u78 78) u84 84),Z547,Z547⟩,⟨Z1495,Z5261,Z1495,Z1495⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z6927 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z758,(R (R (R Z4922 u14 14) u78 78) u91 91),Z758,Z758⟩,⟨(R u36 Z1723 36),(R (R Z5381 u90 90) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2582,Z6244,Z2582,Z2582⟩,⟨Z3591,Z7493,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,(R (R Z5042 u14 14) u78 78),Z1047,Z1047⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5571 u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2877 u127 127),(R Z6536 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R (R Z5156 u84 84) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5775,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6786,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z584,(R (R Z4752 u84 84) u90 90),Z584,Z584⟩,⟨Z1572,Z5290,Z1572,Z1572⟩,⟨Z2431,(R Z6024 u116 116),Z2431,Z2431⟩,⟨Z3417,(R Z7085 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1765,(R Z5410 u90 90),Z1765,Z1765⟩,⟨Z2635,Z6304,Z2635,Z2635⟩,⟨Z3647,(R Z7586 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3974 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5067 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5627,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z6596 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4342 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R Z5192 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2302,(R Z5827 u127 127),Z2302,Z2302⟩,⟨(R u126 Z3203 126),(R Z6837 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,(R (R Z4812 u91 91) u127 127),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5314 u90 90) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z6090,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3488,(R Z7192 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4962 u14 14) u78 78) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1830 36),(R Z5436 u91 91),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2680 36),Z6356,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3715,(R Z7734 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4091 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5088 u84 84) u91 91),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5712,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2961 121),(R Z6656 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z463 u14 14),Z4531,(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5214 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2339,(R Z5852 u127 127),Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R Z6865 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4903 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5346 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6176,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R Z7444 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4984 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R (R Z5472 u91 91) u127 127),Z1894,Z1894⟩,⟨Z2744,(R Z6412 u28 28),Z2744,Z2744⟩,⟨Z3780,(R (R Z7755 u28 28) u108 108),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R (R Z7766 u28 28) u116 116),(R u1 Z6 1)⟩,⟨Z919,(R (R (R Z4990 u14 14) u78 78) u127 127),Z919,Z919⟩,⟨Z1902,(R Z5488 u91 91),Z1902,Z1902⟩,⟨Z2764,(R Z6430 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4099 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1127 u118 118),(R (R Z5096 u84 84) u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2140,Z5726,Z2140,Z2140⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6674 u104 104) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4574,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,Z5229,Z1461,Z1461⟩,⟨Z2347,(R Z5862 u127 127),Z2347,Z2347⟩,⟨Z3322,(R (R Z6876 u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5366 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R (R Z7449 u28 28) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R (R Z7813 u108 108) u116 116),(R u65 Z31 65)⟩,⟨Z976,(R (R Z5029 u14 14) u78 78),Z976,Z976⟩,⟨Z1942,Z5519,Z1942,Z1942⟩,⟨Z2840,(R Z6488 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z327 71),(R Z4159 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5126 u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u108 108),Z5762,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,(R (R Z4738 u14 14) u78 78),Z555,Z555⟩,⟨(R u126 Z1530 126),Z5269,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2403,Z5996,Z2403,Z2403⟩,⟨Z3376,(R Z6957 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4929 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1744,(R Z5395 u90 90),Z1744,Z1744⟩,⟨(R (R Z2607 u116 116) u118 118),Z6264,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3609,(R Z7520 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R (R Z5049 u14 14) u78 78),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R Z5586 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6560 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4274 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5172 u84 84),Z1222,Z1222⟩,⟨Z2255,(R Z5782 u127 127),Z2255,Z2255⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4777,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1582,Z5296,Z1582,Z1582⟩,⟨(R Z2451 u127 127),Z6042,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3428,(R Z7128 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),(R Z5418 u91 91),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2661 u116 116),Z6324,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3668,(R (R Z7595 u28 28) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1097 u30 30),(R (R Z5074 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨(R u121 Z2950 121),(R Z6614 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z5200 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2316,(R Z5834 u127 127),Z2316,Z2316⟩,⟨Z3228,(R (R Z6844 u28 28) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4831,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1643,(R (R Z5325 u90 90) u91 91),Z1643,Z1643⟩,⟨(R Z2503 u108 108),Z6110,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3505,(R Z7297 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z875,(R (R Z4969 u14 14) u78 78),Z875,Z875⟩,⟨(R u36 Z1835 36),(R (R Z5442 u91 91) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2720,Z6372,Z2720,Z2720⟩,⟨Z3739,(R (R Z7739 u28 28) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R Z7783 u108 108),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5006 u14 14) u78 78),Z940,Z940⟩,⟨Z1914,(R (R Z5493 u91 91) u127 127),Z1914,Z1914⟩,⟨(R Z2770 u118 118),(R Z6442 u116 116),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z292,(R (R Z4113 u14 14) u78 78),Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z5734,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6684 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4646 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),Z5237,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),Z5942,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3331,(R Z6897 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2566,(R Z6214 u104 104),Z2566,Z2566⟩,⟨Z3569,(R Z7457 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R (R Z7828 u108 108) u116 116),Z35⟩,⟨Z983,(R (R Z5034 u14 14) u78 78),Z983,Z983⟩,⟨Z1955,Z5544,Z1955,Z1955⟩,⟨(R Z2850 u56 56),Z6512,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4191 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5142 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),(R Z5767 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6754 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4744 u14 14) u78 78),Z564,Z564⟩,⟨Z1553,Z5273,Z1553,Z1553⟩,⟨Z2411,Z6004,Z2411,Z2411⟩,⟨Z3385,(R (R Z6996 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z794,(R (R Z4933 u14 14) u78 78),Z794,Z794⟩,⟨Z1757,(R Z5399 u90 90),Z1757,Z1757⟩,⟨Z2613,(R Z6280 u108 108),Z2613,Z2613⟩,⟨Z3614,Z7539,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u69 69),(R (R (R Z5056 u14 14) u78 78) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1995 7),Z5609,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6576,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4291 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R Z5177 u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2259 36),Z5817,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u62 Z3191 62),(R Z6814 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4792 u90 90),Z599,Z599⟩,⟨(R Z1603 u127 127),Z5301,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,Z6056,Z2459,Z2459⟩,⟨Z3446,(R Z7134 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1823 36),(R Z5424 u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2665,(R Z6334 u108 108),Z2665,Z2665⟩,⟨Z3677,(R (R Z7648 u28 28) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4067 u14 14) u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1103,(R (R Z5080 u84 84) u90 90),Z1103,Z1103⟩,⟨(R Z2105 u43 43),Z5645,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2954 121),Z6632,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4395,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R Z5204 u90 90),Z1359,Z1359⟩,⟨Z2323,Z5841,Z2323,Z2323⟩,⟨(R Z3234 u64 64),(R Z6852 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z651 u69 69),Z4862,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1650,(R Z5333 u90 90),Z1650,Z1650⟩,⟨Z2507,Z6136,Z2507,Z2507⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩,⟨⟨Z882,(R (R Z4974 u14 14) u78 78),Z882,Z882⟩,⟨(R u36 Z1844 36),(R Z5462 u91 91),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2729,(R Z6386 u108 108),Z2729,Z2729⟩,⟨Z3759,(R (R Z7743 u28 28) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R Z7791 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5011 u14 14) u78 78) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1922 u69 69),(R Z5501 u91 91),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 Z2789 62),(R Z6456 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z4119 u14 14) u78 78) u127 127),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1143 7),(R Z5108 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z5739,Z2161,Z2161⟩,⟨(R u57 Z3019 57),(R (R Z6694 u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4666,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1484,Z5245,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z5968,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z6922 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5377 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6232,Z2576,Z2576⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R (R Z7848 u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z5038 u14 14) u78 78),Z1032,Z1032⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5565 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 Z2857 120),(R Z6528 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4213,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,(R Z5151 u84 84),Z1187,Z1187⟩,⟨(R (R u107 Z2236 107) u108 108),Z5772,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6773,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z577,(R (R Z4749 u14 14) u78 78),Z577,Z577⟩,⟨Z1564,Z5286,Z1564,Z1564⟩,⟨(R Z2427 u43 43),(R Z6016 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3412,(R Z7072 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1761 u100 100),(R Z5404 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2623,Z6296,Z2623,Z2623⟩,⟨Z3620,(R (R Z7562 u108 108) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u69 69),(R Z5062 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2018 71),Z5613,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z6588 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4327 u91 91),Z387,Z387⟩,⟨(R u57 Z1245 57),(R Z5185 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z5822 u127 127),Z2295,Z2295⟩,⟨(R u126 Z3199 126),(R Z6829 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4800 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1614,Z5308,Z1614,Z1614⟩,⟨Z2472,Z6080,Z2472,Z2472⟩,⟨Z3470,(R Z7164 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1827 36),(R (R Z5430 u91 91) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2674 36),(R Z6344 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3710,(R (R Z7693 u28 28) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4082 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5084 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z5709,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),(R Z6646 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z456,Z4406,Z456,Z456⟩,⟨Z1439,(R Z5209 u91 91),Z1439,Z1439⟩,⟨Z2332,(R Z5846 u127 127),Z2332,Z2332⟩,⟨(R u126 Z3303 126),(R Z6861 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4887,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z5342 u90 90),Z1656,Z1656⟩,⟨(R u57 Z2521 57),Z6158,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,(R (R Z7393 u108 108) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z909,(R (R Z4980 u14 14) u78 78),Z909,Z909⟩,⟨Z1885,(R Z5468 u91 91),Z1885,Z1885⟩,⟨Z2740,Z6400,Z2740,Z2740⟩,⟨Z3775,(R (R Z7752 u28 28) u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7808 u104 104) u108 108),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z5016 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,Z5511,Z1928,Z1928⟩,⟨Z2825,Z6472,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R Z4135 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5119 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u108 108),(R Z5746 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3031 57),(R Z6712 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z548,(R (R Z4734 u14 14) u78 78),Z548,Z548⟩,⟨Z1496,Z5262,Z1496,Z1496⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,Z6931,Z3357,Z3357⟩⟩,⟨⟨Z768,(R (R Z4923 u14 14) u78 78),Z768,Z768⟩,⟨(R u36 Z1724 36),(R Z5390 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2584,Z6248,Z2584,Z2584⟩,⟨Z3593,(R Z7497 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R (R Z5043 u14 14) u78 78),Z1049,Z1049⟩,⟨Z1977,(R Z5576 u127 127),Z1977,Z1977⟩,⟨(R u120 Z2913 120),(R Z6544 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4254 u90 90) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z5165 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5777,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6793,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z586,(R Z4762 u84 84),Z586,Z586⟩,⟨Z1574,(R Z5291 u127 127),Z1574,Z1574⟩,⟨(R u107 Z2432 107),Z6028,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3422,(R Z7090 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z809,(R (R (R Z4944 u14 14) u78 78) u90 90),Z809,Z809⟩,⟨(R Z1791 u43 43),(R (R Z5411 u90 90) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2651,Z6308,Z2651,Z2651⟩,⟨Z3649,(R Z7588 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4042,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R Z5068 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2023 71),Z5628,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4347 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5193 u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2304,Z5828,Z2304,Z2304⟩,⟨(R u126 Z3205 126),(R Z6839 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z637,Z4813,Z637,Z637⟩,⟨Z1634,(R (R Z5319 u90 90) u91 91),Z1634,Z1634⟩,⟨Z2484,Z6092,Z2484,Z2484⟩,⟨Z3491,(R Z7248 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z859,(R (R (R Z4964 u14 14) u78 78) u91 91),Z859,Z859⟩,⟨(R u36 Z1831 36),(R Z5437 u91 91),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2681,Z6360,Z2681,Z2681⟩,⟨Z3733,(R Z7735 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4093 u14 14) u78 78),Z247,Z247⟩,⟨Z1116,(R (R Z5089 u84 84) u91 91),Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z5713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z6660 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,Z4546,Z470,Z470⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5216 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2342,Z5855,Z2342,Z2342⟩,⟨Z3317,(R Z6867 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R Z5347 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R Z7445 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4985 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5481 u91 91),Z1895,Z1895⟩,⟨Z2745,Z6416,Z2745,Z2745⟩,⟨Z3782,(R (R Z7757 u28 28) u116 116),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R (R Z7768 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z922,(R (R Z5002 u14 14) u78 78),Z922,Z922⟩,⟨Z1903,(R Z5489 u91 91),Z1903,Z1903⟩,⟨(R Z2766 u118 118),(R Z6432 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z285,(R (R Z4103 u14 14) u78 78),Z285,Z285⟩,⟨(R Z1128 u118 118),(R (R Z5097 u84 84) u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2141,Z5730,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6676 u104 104) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4582,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5231,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,(R Z5871 u127 127),Z2348,Z2348⟩,⟨Z3323,(R (R Z6879 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5367 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6204,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,(R Z7450 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7821 u116 116),(R u65 Z32 65)⟩,⟨Z977,(R (R Z5030 u14 14) u78 78),Z977,Z977⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨Z2842,Z6492,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),(R Z4163 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5138 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z5763,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z6741,Z3071,Z3071⟩⟩,⟨⟨Z557,(R (R Z4740 u14 14) u78 78),Z557,Z557⟩,⟨(R u126 Z1535 126),Z5270,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,⟨Z3378,(R Z6992 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z783,(R (R Z4930 u14 14) u78 78),Z783,Z783⟩,⟨Z1746,(R (R Z5396 u90 90) u127 127),Z1746,Z1746⟩,⟨(R (R Z2608 u116 116) u118 118),Z6268,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3610,(R Z7522 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z5598,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z6562 u28 28) u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z5173 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u36 Z2256 36),Z5784,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6807,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4778,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1600 u91 91),(R Z5297 u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z6044,Z2454,Z2454⟩,⟨Z3441,(R Z7129 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u36 Z1820 36),(R Z5420 u91 91),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2662 u116 116),Z6328,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3670,(R Z7596 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4061 u14 14) u78 78) u91 91),Z162,Z162⟩,⟨(R Z1098 u30 30),(R (R Z5075 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5637 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z6620,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4390,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5201 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2318,(R Z5837 u127 127),Z2318,Z2318⟩,⟨Z3231,(R (R Z6846 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4837 u127 127),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1644,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1644,Z1644⟩,⟨(R Z2504 u104 104),Z6112,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3517,Z7301,Z3517,Z3517⟩⟩,⟨⟨Z877,(R (R Z4971 u14 14) u78 78),Z877,Z877⟩,⟨(R u36 Z1836 36),(R Z5457 u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2722,Z6376,Z2722,Z2722⟩,⟨Z3752,(R Z7740 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R (R Z7787 u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z941,(R (R Z5007 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1919 u69 69),(R Z5494 u91 91),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 Z2777 62),(R Z6444 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z4114 u14 14) u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1137 7),(R Z5102 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2154,Z5736,Z2154,Z2154⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6688 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4650,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1476,Z5239,Z1476,Z1476⟩,⟨(R u62 Z2360 62),Z5956,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,(R Z6899 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5374 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2567,(R Z6216 u104 104),Z2567,Z2567⟩,⟨Z3570,Z7458,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R Z7838 u108 108) u116 116),(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z5035 u14 14) u78 78) u127 127),Z986,Z986⟩,⟨Z1957,Z5559,Z1957,Z1957⟩,⟨(R u120 Z2852 120),(R Z6516 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4195 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5144 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),Z5768,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6757,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4745 u14 14) u78 78),Z573,Z573⟩,⟨Z1554,Z5275,Z1554,Z1554⟩,⟨Z2415,Z6008,Z2415,Z2415⟩,⟨Z3386,(R (R Z6999 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z802,(R (R Z4935 u14 14) u78 78),Z802,Z802⟩,⟨Z1758,(R Z5401 u90 90),Z1758,Z1758⟩,⟨Z2614,Z6284,Z2614,Z2614⟩,⟨Z3615,(R Z7544 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u69 69),(R (R Z5057 u84 84) u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1996 7),Z5610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4311 u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5178 u84 84),Z1235,Z1235⟩,⟨(R u36 Z2260 36),Z5818,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6816 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4793 u90 90),Z615,Z615⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5302 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2461,Z6060,Z2461,Z2461⟩,⟨Z3447,(R (R Z7135 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1824 36),(R Z5425 u91 91),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2668,Z6338,Z2668,Z2668⟩,⟨Z3689,(R (R Z7650 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4070 u14 14) u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1104,(R (R Z5081 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5648,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2955 121),(R Z6634 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4397,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5206 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2325,(R Z5842 u127 127),Z2325,Z2325⟩,⟨(R Z3235 u64 64),Z6856,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z705,Z4866,Z705,Z705⟩,⟨Z1651,(R Z5335 u90 90),Z1651,Z1651⟩,⟨(R u57 Z2509 57),Z6144,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7347,Z3524,Z3524⟩⟩,⟨⟨Z884,(R (R Z4975 u14 14) u78 78),Z884,Z884⟩,⟨Z1871,(R (R Z5463 u91 91) u127 127),Z1871,Z1871⟩,⟨Z2732,Z6392,Z2732,Z2732⟩,⟨Z3760,(R (R Z7744 u28 28) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7795,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5013 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u69 69),(R (R Z5502 u91 91) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 Z2790 62),Z6460,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4127 u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5109 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,Z5741,Z2162,Z2162⟩,⟨(R u57 Z3020 57),(R Z6700 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4670 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1487,(R Z5246 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z5972,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6924,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4920 u14 14) u78 78) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5378 u90 90),Z1712,Z1712⟩,⟨Z2579,Z6236,Z2579,Z2579⟩,⟨Z3579,Z7490,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R (R Z7849 u108 108) u116 116),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5040 u14 14) u78 78),Z1044,Z1044⟩,⟨(R (R Z1974 u104 104) u118 118),Z5566,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 Z2858 120),Z6532,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4215,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R Z5152 u84 84),Z1193,Z1193⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5773 u127 127),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6777 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z580,(R (R (R Z4750 u14 14) u78 78) u127 127),Z580,Z580⟩,⟨Z1566,Z5287,Z1566,Z1566⟩,⟨(R u107 Z2428 107),Z6020,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3413,(R Z7077 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1762 u100 100),(R Z5406 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,Z6298,Z2632,Z2632⟩,⟨Z3642,(R Z7578 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5063 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),Z6590,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4331 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5186 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,Z5824,Z2299,Z2299⟩,⟨(R u126 Z3200 126),Z6832,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4806 u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5309 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6082 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3471,(R (R Z7165 u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1828 36),(R Z5433 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2675,Z6348,Z2675,Z2675⟩,⟨Z3712,(R (R Z7695 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4083 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R (R Z5086 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5710,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2959 121),(R Z6648 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z460,Z4407,Z460,Z460⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5211 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2334,Z5848,Z2334,Z2334⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6863,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4888 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,(R Z5344 u90 90),Z1658,Z1658⟩,⟨(R u57 Z2522 57),Z6172,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,(R Z7401 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4981 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z5469 u91 91),Z1888,Z1888⟩,⟨Z2741,Z6404,Z2741,Z2741⟩,⟨Z3776,(R Z7753 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R Z7809 u104 104),(R u65 Z25 65)⟩,⟨Z971,(R (R Z5017 u14 14) u78 78),Z971,Z971⟩,⟨Z1931,Z5513,Z1931,Z1931⟩,⟨Z2836,(R Z6476 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),(R Z4147 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u108 108),Z5748,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3033 57),Z6717,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z550,(R (R (R Z4735 u14 14) u78 78) u90 90),Z550,Z550⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z6932,Z3372,Z3372⟩⟩,⟨⟨Z777,(R (R Z4924 u14 14) u78 78),Z777,Z777⟩,⟨(R u36 Z1726 36),(R Z5391 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2585,Z6252,Z2585,Z2585⟩,⟨Z3594,(R Z7499 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R (R Z5045 u14 14) u78 78),Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z5577,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6548 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4255 u90 90) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5168 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2241 107),(R Z5778 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6795,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z589,(R Z4768 u90 90),Z589,Z589⟩,⟨Z1577,Z5292,Z1577,Z1577⟩,⟨(R u107 Z2434 107),Z6030,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3424,(R Z7093 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u107 Z1805 107),(R Z5413 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,(R Z6312 u28 28),Z2657,Z2657⟩,⟨Z3656,(R Z7590 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4053 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨(R u36 Z2041 36),(R Z5631 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2947 57),Z6604,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4367 u91 91) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1296,(R Z5195 u90 90),Z1296,Z1296⟩,⟨Z2308,Z5830,Z2308,Z2308⟩,⟨(R u126 Z3206 126),(R Z6840 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z638,Z4815,Z638,Z638⟩,⟨Z1637,(R (R Z5320 u90 90) u91 91),Z1637,Z1637⟩,⟨Z2490,(R Z6096 u116 116),Z2490,Z2490⟩,⟨Z3498,(R (R Z7253 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z864,(R (R (R (R Z4965 u14 14) u78 78) u91 91) u127 127),Z864,Z864⟩,⟨(R u36 Z1832 36),(R Z5438 u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2682 36),(R Z6362 u28 28),(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3735,(R (R Z7736 u28 28) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4094 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1119,(R (R Z5091 u84 84) u91 91),Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z5715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,Z4562,Z481,Z481⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5221 u91 91) u127 127),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2344,(R Z5856 u127 127),Z2344,Z2344⟩,⟨Z3318,Z6868,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5350 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7446 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4986 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R Z5484 u91 91),Z1897,Z1897⟩,⟨Z2757,Z6420,Z2757,Z2757⟩,⟨Z3783,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R Z7777 u104 104),(R u1 Z10 1)⟩,⟨Z926,(R (R Z5004 u14 14) u78 78),Z926,Z926⟩,⟨Z1905,(R Z5490 u91 91),Z1905,Z1905⟩,⟨(R Z2767 u118 118),(R Z6436 u108 108),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z286,(R (R Z4106 u14 14) u78 78),Z286,Z286⟩,⟨Z1129,(R (R Z5098 u84 84) u91 91),Z1129,Z1129⟩,⟨Z2145,(R Z5731 u127 127),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6680 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,(R Z4587 u127 127),Z493,Z493⟩,⟨(R Z1470 u30 30),Z5233,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z5918,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,(R Z6881 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5369 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6208,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,(R (R Z7451 u28 28) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R (R Z7823 u104 104) u108 108),(R u65 Z33 65)⟩,⟨Z980,(R (R Z5031 u14 14) u78 78),Z980,Z980⟩,⟨Z1946,Z5538,Z1946,Z1946⟩,⟨Z2843,Z6500,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5140 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),Z5764,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3092 u64 64),(R Z6743 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4741 u14 14) u78 78),Z559,Z559⟩,⟨(R u126 Z1541 126),Z5271,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2405,Z6000,Z2405,Z2405⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z790,(R (R Z4931 u14 14) u78 78),Z790,Z790⟩,⟨Z1755,(R Z5397 u90 90),Z1755,Z1755⟩,⟨(R Z2611 u118 118),Z6272,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3611,(R Z7528 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1062,(R (R Z5052 u14 14) u78 78),Z1062,Z1062⟩,⟨(R u7 Z1992 7),Z5602,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),(R (R Z6563 u28 28) u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4283 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R Z5174 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u36 Z2257 36),(R Z5785 u127 127),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u62 Z3181 62),(R Z6808 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z597 u108 108),Z4782,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5298,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2455,Z6048,Z2455,Z2455⟩,⟨Z3443,(R (R Z7132 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1821 36),(R Z5421 u91 91),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2663 u116 116),(R Z6330 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3672,Z7604,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z178,(R (R (R Z4063 u14 14) u78 78) u91 91),Z178,Z178⟩,⟨(R Z1101 u30 30),(R (R Z5077 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2091 57),Z5641,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2952 121),(R Z6622 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,(R Z5202 u90 90),Z1352,Z1352⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨(R Z3232 u64 64),Z6849,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4857,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1646,(R Z5327 u90 90),Z1646,Z1646⟩,⟨(R (R Z2505 u104 104) u108 108),Z6118,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3519,(R Z7315 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z879,(R (R Z4972 u14 14) u78 78),Z879,Z879⟩,⟨(R u36 Z1837 36),(R Z5458 u91 91),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2723,Z6380,Z2723,Z2723⟩,⟨Z3754,(R Z7741 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R Z7788 u104 104),(R u1 Z16 1)⟩,⟨Z942,(R (R Z5008 u14 14) u78 78),Z942,Z942⟩,⟨(R Z1920 u69 69),(R Z5495 u91 91),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 Z2780 62),Z6448,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z4115 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1139 7),(R Z5104 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,(R Z5737 u127 127),Z2157,Z2157⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4654,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1479,Z5240,Z1479,Z1479⟩,⟨(R u62 Z2362 62),Z5958,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3337,Z6919,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5375 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2572,Z6224,Z2572,Z2572⟩,⟨Z3572,(R Z7463 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z989,(R (R Z5036 u14 14) u78 78),Z989,Z989⟩,⟨Z1959,Z5561,Z1959,Z1959⟩,⟨(R u120 Z2854 120),(R Z6520 u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4197,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1175 71),(R Z5146 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2234 107),Z5769,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6765,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z574,(R (R Z4746 u14 14) u78 78),Z574,Z574⟩,⟨Z1557,(R Z5276 u127 127),Z1557,Z1557⟩,⟨(R Z2423 u43 43),(R Z6010 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,(R Z7025 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z803,(R (R (R Z4936 u14 14) u78 78) u127 127),Z803,Z803⟩,⟨(R Z1759 u100 100),(R (R Z5402 u90 90) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2619,(R Z6288 u116 116),Z2619,Z2619⟩,⟨Z3616,Z7545,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1073 u69 69),(R (R Z5058 u84 84) u91 91),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1997 7),Z5611,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6582 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4315 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5181 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z5819,Z2261,Z2261⟩,⟨(R u126 Z3195 126),Z6818,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,(R Z4797 u90 90),Z618,Z618⟩,⟨(R (R Z1605 u91 91) u127 127),Z5305,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2463,Z6068,Z2463,Z2463⟩,⟨Z3449,(R Z7154 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1825 36),(R Z5427 u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2669 36),Z6340,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3703,(R Z7676 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4071 u14 14) u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1105,(R (R Z5082 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z5649 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R Z6636 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4399,Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5207 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,Z5843,Z2326,Z2326⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6858 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4867 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R Z5336 u90 90),Z1652,Z1652⟩,⟨(R u57 Z2512 57),(R Z6150 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7353 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z887,(R (R Z4977 u14 14) u78 78),Z887,Z887⟩,⟨Z1877,(R Z5466 u91 91),Z1877,Z1877⟩,⟨Z2735,(R Z6394 u116 116),Z2735,Z2735⟩,⟨Z3762,(R (R Z7746 u28 28) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7798 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5014 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1924,(R (R Z5505 u91 91) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z6464,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4131 u84 84) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5111 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z5742 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3022 57),(R Z6704 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z546,(R Z4691 u127 127),Z546,Z546⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z6925,Z3352,Z3352⟩⟩,⟨⟨Z754,(R (R (R Z4921 u14 14) u78 78) u90 90),Z754,Z754⟩,⟨(R u36 Z1715 36),(R Z5380 u90 90),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2581,Z6240,Z2581,Z2581⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R (R Z5041 u14 14) u78 78) u127 127),Z1046,Z1046⟩,⟨(R Z1975 u118 118),Z5568,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2864,(R Z6534 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),Z4223,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5153 u84 84),Z1203,Z1203⟩,⟨(R (R u107 Z2238 107) u108 108),Z5774,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3124,(R Z6783 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z583,(R Z4751 u84 84),Z583,Z583⟩,⟨Z1571,Z5288,Z1571,Z1571⟩,⟨Z2429,(R Z6022 u116 116),Z2429,Z2429⟩,⟨Z3415,Z7079,Z3415,Z3415⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1764 u100 100),(R (R Z5407 u90 90) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2634,Z6300,Z2634,Z2634⟩,⟨Z3645,(R Z7584 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5066 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z5616 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),Z6592,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4339 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5189 u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2300,Z5826,Z2300,Z2300⟩,⟨(R u126 Z3202 126),(R Z6835 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4807 u91 91),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5312 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),(R Z6084 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3472,Z7182,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1829 36),(R Z5435 u91 91),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2676 36),Z6352,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3713,Z7704,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4089 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5711,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2960 121),Z6652,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4467 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5212 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2336,(R Z5849 u127 127),Z2336,Z2336⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6864 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4889,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5345 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6174,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R Z7409 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4983 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5471 u91 91),Z1893,Z1893⟩,⟨Z2743,Z6408,Z2743,Z2743⟩,⟨Z3778,(R (R Z7754 u28 28) u104 104),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R (R Z7810 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z973,(R (R Z5019 u14 14) u78 78),Z973,Z973⟩,⟨Z1937,Z5514,Z1937,Z1937⟩,⟨Z2837,(R Z6480 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z321 71),(R Z4149 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u108 108),(R Z5752 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3046 121),Z6724,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,(R (R (R Z4736 u14 14) u78 78) u91 91),Z551,Z551⟩,⟨Z1498,Z5266,Z1498,Z1498⟩,⟨(R Z2396 u78 78),(R Z5990 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3373,(R Z6936 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z778,(R (R Z4926 u14 14) u78 78),Z778,Z778⟩,⟨Z1729,(R Z5392 u90 90),Z1729,Z1729⟩,⟨Z2586,(R Z6256 u28 28),Z2586,Z2586⟩,⟨Z3595,(R Z7512 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R (R (R Z5046 u14 14) u78 78) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R Z5580 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6552 u28 28) u104 104),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4259 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R Z5170 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u36 Z2253 36),Z5779,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z593,Z4770,Z593,Z593⟩,⟨Z1579,Z5293,Z1579,Z1579⟩,⟨(R u107 Z2438 107),Z6036,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z811,(R (R (R Z4946 u14 14) u78 78) u90 90),Z811,Z811⟩,⟨(R u107 Z1808 107),(R (R Z5414 u90 90) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,Z6314,Z2658,Z2658⟩,⟨Z3661,(R (R Z7592 u28 28) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4055 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5072 u84 84) u127 127),Z1088,Z1088⟩,⟨(R u36 Z2048 36),Z5632,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2948 57),(R Z6610 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5197 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R Z5831 u127 127),Z2310,Z2310⟩,⟨(R u126 Z3209 126),(R Z6841 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z641,Z4822,Z641,Z641⟩,⟨Z1640,(R (R Z5321 u90 90) u91 91),Z1640,Z1640⟩,⟨(R (R Z2501 u104 104) u108 108),Z6100,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3501,(R (R Z7255 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z866,(R (R Z4966 u14 14) u78 78),Z866,Z866⟩,⟨(R u36 Z1833 36),(R Z5439 u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2686 36),(R Z6364 u28 28),(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3737,(R (R Z7737 u28 28) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4095 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1124 u118 118),(R (R Z5092 u84 84) u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2136,(R Z5716 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2964 121),(R Z6668 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4566,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5222,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2345,Z5858,Z2345,Z2345⟩,⟨Z3319,(R Z6872 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),(R Z5363 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),Z6188,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,(R Z7447 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4987 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1898,(R Z5486 u91 91),Z1898,Z1898⟩,⟨Z2758,Z6424,Z2758,Z2758⟩,⟨Z3784,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35229 ok35229)
