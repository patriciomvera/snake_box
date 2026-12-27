import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s40932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774702701744422923) (lf 5460866824533992112136) (lf 90117)) (node (lf 126456052375714) (lf 9150593950447406153752) (lf 126456052375714) (lf 126456052375714)) (node (lf 1843401) (lf 1117019159478976564) (lf 1843401) (lf 1843401)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 100059182432267) (lf 7969876222341210996748) (lf 1269899)) (node (lf 1369129474381430800) (lf 125357211287616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950553) (lf 954868679756480570) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 1130494775867523092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981044251920580612) (lf 1008916277022687304) (lf 122052770775072) (lf 10182981044251920580612)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 8412670166292385923136) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 137999715434528) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 8412490000317058220056) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 1116987273641803820) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 1026932872340865100) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 1130522265135022122) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 11543085063) (lf 828753600028393480) (lf 1597579)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7527136373262611120182) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1130500272620437512) (lf 8121147447) (lf 8121147447))) (node (node (lf 139271) (lf 126453166161972) (lf 882786895388737556) (lf 139271)) (node (lf 100067571941522) (lf 123158993305676) (lf 100067571941522) (lf 100067571941522)) (node (lf 52233044189259) (lf 981896874993221690) (lf 52233044189259) (lf 52233044189259)) (node (lf 3285391) (lf 137999044263958) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 116555346771979) (lf 882806693175001126) (lf 10256632915856606773254)) (node (lf 105565935550638) (lf 94566456180780) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305049) (lf 9150620994035402981440) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 134705073340448) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 7084369463003828371480) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 125351036928052) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 1008922871877861460) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 1130534360165761072) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 14630871130) (lf 6493920523659648335884) (lf 9463472261)) (node (lf 846773498580123812) (lf 15435874356) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117112149942421) (lf 7822338321638029361206) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988130267224) (lf 1130534357481406472) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433759) (lf 100064014286859) (lf 6979584022) (lf 1433759)) (node (lf 105015777091763) (lf 14630600794) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 1117012562409111610) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 134702925594646) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 123153758814219) (lf 972870984980430890) (lf 119309428007061)) (node (lf 1153027620231151792) (lf 900814491930394668) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 954873080621727816) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 1103503965503078436) (lf 3473723) (lf 3473723))) (node (node (lf 15235080355) (lf 7379562404179991855128) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 981894675969933364) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 1026940570264436826) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3309935) (lf 1130511271360757822) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205138888510980100) (lf 819749699509993516) (lf 765688905285763084) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 12885426234) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 8486484158687564480566) (lf 1777753) (lf 1777753)) (node (lf 958557) (lf 1103489670241091596) (lf 958557) (lf 958557))) (node (node (lf 1543675923) (lf 136347495383051) (lf 7010528444612839030810) (lf 1543675923)) (node (lf 136352328261814) (lf 1032298) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 8043681241621995257920) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 1130494776270176282) (lf 3277079) (lf 3277079))) (node (node (lf 14698143899) (lf 105563317338136) (lf 118759604682840) (lf 14698143899)) (node (lf 46734412128323) (lf 8412697176895033917484) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 8265096220299510841420) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 1103492970520854566) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 900803496814116888) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601153092) (lf 1026937269984591924) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007667) (lf 1035953267077333092) (lf 1007667) (lf 1007667)) (node (lf 3219847) (lf 1103512763743715396) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 83566776221707) (lf 828743704423596040) (lf 155659)) (node (lf 58827026571307) (lf 1026904286380720152) (lf 58827026571307) (lf 58827026571307)) (node (lf 123158994157712) (lf 136347898544180) (lf 123158994157712) (lf 123158994157712)) (node (lf 9224480056518695862450) (lf 137997836271624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887652990688889487364) (lf 109960491499572) (lf 8191264172823892541452) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 12885934144) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711884953) (lf 1035933474257109050) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 134702523645972) (lf 2105593) (lf 2105593))) (node (node (lf 14295408787) (lf 954875280517398604) (lf 765702103586127908) (lf 14295408787)) (node (lf 35738356211759) (lf 8412535047308448284716) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269373598) (lf 8265123235300205346880) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309863) (lf 138000118136864) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 83566776451096) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 954863182198259764) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361843598295112) (lf 1035940072937799756) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3162463) (lf 1130534359763107882) (lf 3162463) (lf 3162463)))) (node (node (node (lf 873787397950750852) (lf 1138740) (lf 855785093397463048) (lf 873787397950750852)) (node (lf 59926403964965) (lf 11543593004) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 8486367065097252634678) (lf 51132995624981) (lf 51132995624981)) (node (lf 13798732086666477748278) (lf 1130507969201946632) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 253963) (lf 8456142859) (lf 855785094202769428) (lf 253963)) (node (lf 11363716796102272647188) (lf 136353133035596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398212635) (lf 112157300195386) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 90168208162838) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346069) (lf 1008926172627337306) (lf 101166210678822) (lf 48929945346069)) (node (lf 105015575691422) (lf 8043645201829859950636) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1116998269160849472) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 138004682096672) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207516225552) (lf 8043600154838469885976) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333745161) (lf 900825483422728244) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742797) (lf 9150611997831264501844) (lf 7315742797) (lf 7315742797)) (node (lf 3309929) (lf 138001864130628) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 7453151215494289850380) (lf 10000375941)) (node (lf 846773498580074636) (lf 12214288438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834406036) (lf 8486421108292781178934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812229816) (lf 137998104707084) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214731789) (lf 109960491499578) (lf 93465468026902) (lf 2214731789)) (node (lf 105015642841255) (lf 126458870415456) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 123152416636986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 138002265882646) (lf 3162383) (lf 3162383))) (node (node (lf 118759605084308) (lf 125353654730852) (lf 882809992917844030) (lf 118759605084308)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 1008916274808094792) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244351) (lf 1071946879522947108) (lf 3244351) (lf 3244351))) (node (node (lf 29140078338083) (lf 8265006119719660945432) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979639883) (lf 1117002666804314164) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248936113) (lf 119855224012890) (lf 17248936113) (lf 17248936113)) (node (lf 3391859) (lf 1130522266477199422) (lf 3391859) (lf 3391859)))) (node (node (node (lf 110511187370117) (lf 900814492802809900) (lf 7453232280287582666764) (lf 110511187370117)) (node (lf 11745452199) (lf 14630469690) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 8486511180285328752694) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 1103503963892465676) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 954868679756480523) (lf 7453340374375221149722) (lf 1812127763)) (node (lf 136352328261784) (lf 900814488306352172) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843421) (lf 9150485886046581620800) (lf 1843421) (lf 1843421)) (node (lf 3162395) (lf 134702523695130) (lf 3162395) (lf 3162395))) (node (node (lf 12684845205) (lf 119856968712216) (lf 909831585313407038) (lf 12684845205)) (node (lf 55531042086981) (lf 981879285223211052) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 9150539935839179931724) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 1130525563401519142) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642884) (lf 918817893981454360) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980237) (lf 1008926169741606964) (lf 13758980237) (lf 13758980237)) (node (lf 111830139851395718072385586) (lf 126452293779558) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 134703731245130) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 981868287690473483) (lf 101164196741128) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1116976278928293912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 981884780365168694) (lf 1745107) (lf 1745107)) (node (lf 958549) (lf 137997836353544) (lf 958549) (lf 958549))) (node (node (lf 11611021453) (lf 116553870114827) (lf 81366008119316) (lf 11611021453)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762026697) (lf 918844280247222330) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105537) (lf 1130514567077117972) (lf 2105537) (lf 2105537))) (node (node (lf 14295408773) (lf 1035940073810214988) (lf 101166076461092) (lf 14295408773)) (node (lf 69823216672815) (lf 918828887084318764) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 981890280339488832) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 134702925594656) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 981868287690702872) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 1116992771199516724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930565173291) (lf 8265123246295321624660) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375457) (lf 1130507971886301232) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 1138746) (lf 8191327221019652587528) (lf 2483101701)) (node (lf 59926403915789) (lf 475188) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 7527172402059630149686) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 1130514566271811592) (lf 2023655) (lf 2023655))) (node (node (lf 647199) (lf 100064886734902) (lf 8191237155624174780436) (lf 647199)) (node (lf 34638307680279) (lf 125358553464916) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1008922871206674490) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 134701583253526) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 1117012562409111563) (lf 792726999885283370) (lf 18143619751945)) (node (lf 175926223028256) (lf 864785693569187884) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 8412634141893413404744) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 1130500274499485732) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 819738702179123224) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 1008911876090232884) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 116556689129556) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 118759604838488) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 868363) (lf 8781316788803793485836) (lf 13221666949)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 8265096208204882935862) (lf 14967054547) (lf 14967054547)) (node (lf 1040507) (lf 1103472078054785036) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 119852807700491) (lf 118759604551702) (lf 3288604689)) (node (lf 1107986675685277862) (lf 126459138850916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321755) (lf 125352782102586) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 138003608223766) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 136348770959466) (lf 1071961177267748926) (lf 1269787)) (node (lf 14161584323) (lf 918828890439909420) (lf 14161584323) (lf 14161584323)) (node (lf 107598678058756990325784612) (lf 9150611991234194735176) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 1103478676869480486) (lf 3375425) (lf 3375425))) (node (node (lf 55528357404677) (lf 7527172385566955733016) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 1008918473160097844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 9150612004428334268512) (lf 958563) (lf 958563)) (node (lf 3375481) (lf 1071961173174108222) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109961364447364) (lf 981879286095626284) (lf 8191120057635816423436) (lf 109961364447364)) (node (lf 16040452263) (lf 868410) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 1026920777712959542) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105533) (lf 1130534357749841932) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 1026926274868150283) (lf 93465468026912) (lf 14161191059)) (node (lf 32439015923739) (lf 1008900880973856812) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 8265060184905422045248) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 1103489671180615706) (lf 3293467) (lf 3293467))) (node (node (lf 14832279693) (lf 10201415704) (lf 14832279693) (lf 14832279693)) (node (lf 117111478853827) (lf 9150593961442522431532) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012188368934) (lf 981896876067078220) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3375445) (lf 792727001160351786) (lf 3375445) (lf 3375445))) (node (node (lf 10847144912192639614982) (lf 8486457120597125791768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 1117012562409111604) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 16845283360) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 1130525566756962392) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 1026904287253135384) (lf 101164196823048) (lf 1335429)) (node (lf 95669055742090) (lf 105564659515436) (lf 95669055742090) (lf 95669055742090)) (node (lf 1794259) (lf 100062672142390) (lf 1794259) (lf 1794259)) (node (lf 2007253) (lf 1130494775062216712) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 119856096297012) (lf 999880487445118996) (lf 112711552835717)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 109958276907066) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195139) (lf 134700107366420) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 112158642372619) (lf 8781623046772594769956) (lf 10256524826167014998022)) (node (lf 96114251522628260181950494) (lf 1026915279751823404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401323098144) (lf 9150593972437638709312) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440941) (lf 134703730999328) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 83569997676568) (lf 14966841503) (lf 14966841503)) (node (lf 15503794371) (lf 112155286782004) (lf 15503794371) (lf 15503794371)) (node (lf 61030076604459) (lf 9150566961834990714964) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 1130522265537675312) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 13422911560) (lf 666609712812425228) (lf 4630618117)) (node (lf 97318390292621) (lf 14227767348) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 8412616117599299239990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528440295513) (lf 1130525561388253192) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 12348293142) (lf 1302673)) (node (lf 11437512784544503578662) (lf 14228111444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 116556688949306) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 96765278027798) (lf 3260681) (lf 3260681))) (node (node (lf 10330573011789929414664) (lf 1026943869671735392) (lf 7969849217236121141290) (lf 10330573011789929414664)) (node (lf 141300197744825) (lf 8043681230626878980140) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 8265096218100487585864) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 1103489671851704356) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 918817891968040984) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1116998268757737524) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 9150593986731289870426) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162479) (lf 16443179112) (lf 3162479) (lf 3162479)))) (node (node (node (lf 319495) (lf 1032203) (lf 7010456379322219577356) (lf 319495)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 2023641) (lf 9150539923744552026166) (lf 2023641) (lf 2023641)) (node (lf 2056411) (lf 1130500272888872972) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 125353654517818) (lf 107759119400982) (lf 11879456905)) (node (lf 136902151184567) (lf 15435907174) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 8456585274) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 134700509429786) (lf 3277077) (lf 3277077))) (node (node (lf 10404368998033136959498) (lf 94568200896536) (lf 1071964475802632260) (lf 10404368998033136959498)) (node (lf 1859779) (lf 954857686116761644) (lf 1859779) (lf 1859779)) (node (lf 134155788370116) (lf 1117002666804592712) (lf 134155788370116) (lf 134155788370116)) (node (lf 3547567) (lf 138001058676774) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 8412616101106624823320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119860392116362) (lf 1117004865827602484) (lf 119860392116362) (lf 119860392116362)) (node (lf 974931) (lf 1035951068054077536) (lf 974931) (lf 974931)) (node (lf 3473785) (lf 1103500669115629636) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 94565113888779) (lf 972878683977744396) (lf 221195)) (node (lf 35737416622125) (lf 112163071557696) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368585) (lf 100064014712886) (lf 14564368585) (lf 14564368585)) (node (lf 1153058959936684220) (lf 137998641659924) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 972881979022753824) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1116987273641361452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 9150503900445091135552) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 1130522264061280282) (lf 3277089) (lf 3277089))) (node (node (lf 120958896783500) (lf 774702702684110872) (lf 120958896783500) (lf 120958896783500)) (node (lf 125908377182403) (lf 1026915281496997932) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 8486511192379956658252) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 1130507971483648042) (lf 3490133) (lf 3490133))) (node (node (lf 127005875298467) (lf 9150566928849641881624) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679561) (lf 1117015860944044084) (lf 1679561) (lf 1679561)) (node (lf 2023635) (lf 138001460928574) (lf 2023635) (lf 2023635)) (node (lf 3506559) (lf 134705073422430) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 774702708119928856) (lf 828739306377019400) (lf 155653)) (node (lf 126456052433063) (lf 8486529178191163850776) (lf 126456052433063) (lf 126456052433063)) (node (lf 15101141137) (lf 126452293746740) (lf 15101141137) (lf 15101141137)) (node (lf 1859795) (lf 1103463281693196296) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 3892740107) (lf 8191237151226128269324) (lf 1400971)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272217) (lf 981890277923356730) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529086) (lf 1103475377126588436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981059645284720644) (lf 109958276907019) (lf 828753601907441700) (lf 10182981059645284720644)) (node (lf 35738356244535) (lf 7527091331768779194412) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 954868681233039424) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 134701314785312) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 8486276976612030644248) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 94566456573996) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 9150611993433217990732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473755) (lf 1130525563669954602) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 11543085067) (lf 6494019600652427411464) (lf 1335443)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 134702523547656) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 9329000500) (lf 972858889278324756) (lf 253969)) (node (lf 29140480991253) (lf 125358016593996) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 1008918473160097850) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 16441933846) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 1117009265149542484) (lf 909828290939273254) (lf 1253401)) (node (lf 105565935550622) (lf 7379562415175108132908) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248821465) (lf 1035933475868033088) (lf 17248821465) (lf 17248821465)) (node (lf 3260721) (lf 138003608223776) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293649) (lf 7379517368183718068248) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745221) (lf 126450682773556) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 9150593983432754987092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 134702926594110) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 15033171979) (lf 828743704692031500) (lf 10000343173)) (node (lf 792728653582860428) (lf 868404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 8043699250522946633782) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775325369) (lf 1103463281961631756) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95668115996810) (lf 105557411708935) (lf 792724797103849494) (lf 95668115996810)) (node (lf 101717107957927) (lf 136354072559706) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 119855223881786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 138001460477974) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 1117018059967332363) (lf 972878686393663536) (lf 119309428007049)) (node (lf 1153027620231119024) (lf 7822338316140471222316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139264549) (lf 8412697192288196706376) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506491) (lf 1130525563267301412) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 7527136356769936703512) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1008916274136809524) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 1035947768177016922) (lf 16040911023) (lf 16040911023)) (node (lf 3342703) (lf 909831586185822270) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205143286557491204) (lf 94561892663307) (lf 7453223273088327909388) (lf 9740205143286557491204)) (node (lf 11879702695) (lf 13422362682) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 981884781439172662) (lf 53332287332425) (lf 53332287332425)) (node (lf 893021) (lf 909804098395127820) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 136348770959418) (lf 7969759136447480545306) (lf 1812111379)) (node (lf 1116998273120780440) (lf 16644030584) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810651) (lf 8265042170506912530496) (lf 1810651) (lf 1810651)) (node (lf 3293463) (lf 1103475377529241626) (lf 3293463) (lf 3293463))) (node (node (lf 14698111123) (lf 109961363914776) (lf 1071975470918910040) (lf 14698111123)) (node (lf 46734412161093) (lf 8486484153190006341676) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273482279) (lf 8412670172889455689804) (lf 57731273482279) (lf 57731273482279)) (node (lf 3260747) (lf 1130514568285077542) (lf 3260747) (lf 3260747))) (node (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 1035944469373550644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 1117018059967381604) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 1103500669518282826) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 83572212318232) (lf 7969660047360073564168) (lf 286731)) (node (lf 58827831877675) (lf 1035911485635477528) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 864791188308705334) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1103466580228128776) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 112155286732807) (lf 8781559983183671934988) (lf 9887797105876965343236)) (node (lf 12953460909) (lf 112163608428616) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493385) (lf 105560230330426) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018081) (lf 138001058529300) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876933) (lf 981896874993221643) (lf 7453277329477995986980) (lf 10268876933)) (node (lf 69823350956087) (lf 819749697295401004) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 8412697187890150195264) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 138000520839200) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 900803493190074392) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 981884780365135924) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 1117004865827848268) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211615) (lf 134702523875376) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 972878683709308936) (lf 1089541)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 864791191127326774) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 1103489669972656136) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 9329164340) (lf 972878684514615316) (lf 385035)) (node (lf 1387172460461588500) (lf 13691240524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905995) (lf 1117004865827602490) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 137999715434518) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 1026940571136852058) (lf 1071957877524906022) (lf 18143619768329)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 7822338331533634011208) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 1103473179177041956) (lf 3424565) (lf 3424565))) (node (node (lf 87046201075363972919787536) (lf 8264961083723387158552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1477237858288345096) (lf 918839882200645684) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 7315742765) (lf 1026937271729553492) (lf 7315742765) (lf 7315742765)) (node (lf 3342697) (lf 134703731900490) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 7969660049559096819724) (lf 11074117765)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 918834386655871030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 1130488178260787212) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 112155286781963) (lf 909823886718533654) (lf 3288473613)) (node (lf 855785096552530086) (lf 15033253984) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029609626) (lf 1117015860944044090) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 134704670638102) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850651272) (lf 1117019160754192486) (lf 909831590682116158) (lf 972878684850651272)) (node (lf 5570601027) (lf 8486421102795223040044) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 9150593976835685220424) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 1130534359360454692) (lf 3277119) (lf 3277119))) (node (node (lf 55528357404707) (lf 8412580072309605793816) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979607107) (lf 109959619084340) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958065) (lf 1117012562812010586) (lf 1958065) (lf 1958065)) (node (lf 3424627) (lf 1130525565012131902) (lf 3424627) (lf 3424627)))) (node (node (node (lf 83572548509828) (lf 954857684640038923) (lf 828755799320117260) (lf 83572548509828)) (node (lf 12819226795) (lf 15033172026) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 1008906379203444790) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056381) (lf 1130525561656688652) (lf 2056381) (lf 2056381))) (node (node (lf 3422773267) (lf 981890277923356683) (lf 7969903251635556663322) (lf 3422773267)) (node (lf 34638576115755) (lf 918828887084269612) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 900825487046672448) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 138001058578458) (lf 3195163) (lf 3195163))) (node (node (lf 12684845197) (lf 123155503644696) (lf 8191327254005001420868) (lf 12684845197)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 954875279644983372) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490125) (lf 134701315325990) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1026940568519524404) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 136347898544234) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 138002266128458) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857349643) (lf 855758700152012808) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 11543150636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1008906378532044854) (lf 14698586323) (lf 14698586323)) (node (lf 958517) (lf 1103472077786349576) (lf 958517) (lf 958517))) (node (node (lf 13758505101) (lf 116557561364532) (lf 101165002047508) (lf 13758505101)) (node (lf 3691421747) (lf 125357748158536) (lf 3691421747) (lf 3691421747)) (node (lf 119311307448473) (lf 954873077803057210) (lf 119311307448473) (lf 119311307448473)) (node (lf 17248821441) (lf 1103500665894404116) (lf 17248821441) (lf 17248821441))) (node (node (lf 954846693886673028) (lf 112157300195339) (lf 7969849213937586257956) (lf 954846693886673028)) (node (lf 96111964126363120197550110) (lf 954857684640153644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555800609) (lf 8412724209487914467392) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 138001460477984) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 1008889885857579032) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 100064014286900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 8412697198885266473044) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408225) (lf 1103489672657010736) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 8781623031379431981064) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 12885426228) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 7822320307239519846454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 1103500665089097736) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 864791188308672523) (lf 972858890352525332) (lf 647215)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1026937269984591930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 93466743095318) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 1117012563684425818) (lf 909828291207708714) (lf 48930482233365)) (node (lf 175926222913568) (lf 9150449846254446313516) (lf 175926222913568) (lf 175926222913568)) (node (lf 106993846205060452603936802) (lf 918844282260521032) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3359031) (lf 134702523777060) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 819738703521300504) (lf 2886000675) (lf 2886000675)) (node (lf 1777865) (lf 1026926274868150324) (lf 1777865) (lf 1777865)) (node (lf 1957999) (lf 1117009264277127252) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 138003206307928) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 1138794) (lf 909804095509020684) (lf 13221798021)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (node (lf 1777875) (lf 8412670160794827784246) (lf 1777875) (lf 1777875)) (node (lf 1007723) (lf 1103473177566429196) (lf 1007723) (lf 1007723))) (node (node (lf 9731940489) (lf 119856096297018) (lf 12348882966) (lf 9731940489)) (node (lf 1107989974287311014) (lf 15301689444) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869909) (lf 1117019159478976570) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 16442523670) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 8456585227) (lf 972885284000301124) (lf 50031738740763)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 1026930674659786824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 792724802137096230) (lf 3408193) (lf 3408193))) (node (node (lf 55528894275589) (lf 7822320290746845429784) (lf 55528894275589) (lf 55528894275589)) (node (lf 981896882577490058) (lf 1026932871938015284) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 1026943868799320160) (lf 958547) (lf 958547)) (node (lf 3408249) (lf 1130534361105285182) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109961364504713) (lf 1008900880973791243) (lf 765688909446594572) (lf 109961364504713)) (node (lf 16040583343) (lf 16643981370) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 1026920779055136822) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007261) (lf 134700106694676) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 1035933476740448320) (lf 104465953177632) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 1026915279751774252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 8412634137495366893632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 1130511268944838682) (lf 3178785) (lf 3178785))) (node (node (lf 103364428988556) (lf 136349643374616) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907571876035) (lf 1008900882987483180) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911075) (lf 9150566957436944203852) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 1130500274902138922) (lf 3391829) (lf 3391829))) (node (node (lf 10847144912193109417990) (lf 954846691000483864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 119855223881780) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 16442679328) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 134704670769240) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 83569997447179) (lf 855758700152094728) (lf 1597573)) (node (lf 94569476931722) (lf 109962706092076) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728707) (lf 1116992771199549494) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1103475376321282056) (lf 2023543) (lf 2023543))) (node (node (lf 13758734477) (lf 123154631229492) (lf 81370839957524) (lf 13758734477)) (node (lf 3959840787) (lf 13422805064) (lf 3959840787) (lf 3959840787)) (node (lf 136903761928345) (lf 1117002666804314170) (lf 136903761928345) (lf 136903761928345)) (node (lf 3219847) (lf 137998642249748) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856673923090) (lf 981901273039798283) (lf 828755801064947750) (lf 10256632915856673923090)) (node (lf 106115691372719) (lf 1035922479140782124) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321437) (lf 1008911878103760960) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 138002265882656) (lf 3457325) (lf 3457325))) (node (node (lf 122058542669978) (lf 1116976278525083672) (lf 122058542669978) (lf 122058542669978)) (node (lf 1892553) (lf 116553870164020) (lf 1892553) (lf 1892553)) (node (lf 58830516477995) (lf 981901275455766612) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162467) (lf 1103503966308384816) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483200005) (lf 13691347020) (lf 6051198665889813790732) (lf 2483200005)) (node (lf 95119232770189) (lf 14630469684) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 900819988146356278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872496543863466164312) (lf 134699302060040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 104457765650454) (lf 1433745)) (node (lf 11437512784544503578646) (lf 123159932829786) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825607806998102042) (lf 1008926169741606970) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 138000520839190) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421438472) (lf 123152416636939) (lf 855777394668585002) (lf 10330573015638421438472)) (node (lf 869299194305118384) (lf 8265042159511796252716) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007363) (lf 8412670170690432434248) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 1103492970386636836) (lf 3359035) (lf 3359035))) (node (node (lf 15235063971) (lf 954846689523875864) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 105561572507700) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 1008926171754922074) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211631) (lf 16845832296) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1122313) (lf 1138814) (lf 7453178237092054122508) (lf 1122313)) (node (lf 4228243495) (lf 12214681654) (lf 4228243495) (lf 4228243495)) (node (lf 1827027) (lf 954863185017077814) (lf 1827027) (lf 1827027)) (node (lf 1007725) (lf 134702523580428) (lf 1007725) (lf 1007725))) (node (node (lf 1187977) (lf 126453166161978) (lf 118754235842582) (lf 1187977)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 136347898544186) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 137999044313114) (lf 3162391) (lf 3162391))) (node (node (lf 10404369013426501148682) (lf 10200973336) (lf 972888582535184458) (lf 10404369013426501148682)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370084) (lf 109959619362888) (lf 134155788370084) (lf 134155788370084)) (node (lf 3195205) (lf 1103486373450989606) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 8486403077401597247512) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 112158642372660) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1117015860944126048) (lf 974899) (lf 974899)) (node (lf 3506553) (lf 1103503967650562116) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 94567328989228) (lf 101164465848332) (lf 352267)) (node (lf 35737416605713) (lf 116561118134336) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885013) (lf 1116992771602710582) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 1103472078591655956) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46732801122323) (lf 105561572507659) (lf 999906875724562464) (lf 46732801122323)) (node (lf 12953559213) (lf 94566456131628) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 918839885556187200) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 1130525562596212762) (lf 3195173) (lf 3195173))) (node (node (lf 990895282450497676) (lf 7084324427007554584600) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 117111747322053) (lf 1035922479409578028) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1008918473831350348) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 1103489672254357546) (lf 3539285) (lf 3539285))) (node (node (lf 127005875364007) (lf 8412724187497681911832) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843405) (lf 123153758814260) (lf 1843405) (lf 1843405)) (node (lf 2023603) (lf 138002266234954) (lf 2023603) (lf 2023603)) (node (lf 3539327) (lf 138003608305758) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 83572212269080) (lf 666607513118081032) (lf 286725)) (node (lf 1035927981531652258) (lf 1026904285038542872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646737) (lf 136347495776308) (lf 1646737) (lf 1646737)) (node (lf 1859763) (lf 1130484879457419272) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 9328607284) (lf 882782499758440460) (lf 1663115)) (node (lf 11879702701) (lf 12885770304) (lf 11879702701) (lf 11879702701)) (node (lf 16711885001) (lf 1008911876090232890) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902398014) (lf 1130496974890811412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10268876947) (lf 1117002668079775816) (lf 828755800930730020) (lf 10268876947)) (node (lf 35738356244527) (lf 7822239236948668891180) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 9150539929242110165056) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 137999849668640) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 774702707247513624) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1116987274044571692) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 1026932873683042380) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 134701583761450) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 11543863340) (lf 828755799051681800) (lf 1597587)) (node (lf 59926672416811) (lf 125355869110316) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933972369429) (lf 8043645207327418089526) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 138001058430984) (lf 8523800631) (lf 8523800631))) (node (node (lf 385041) (lf 136347495333899) (lf 81370840039444) (lf 385041)) (node (lf 1387172460461703204) (lf 126457528238156) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398278219) (lf 1026932871938015290) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 16844587030) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 116556688949259) (lf 972878685722574886) (lf 18143619768341)) (node (lf 105565935485086) (lf 7527136367765052981292) (lf 105565935485086) (lf 105565935485086)) (node (lf 1153045214564942040) (lf 1116998268758081600) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 16442523680) (lf 3309873) (lf 3309873))) (node (node (lf 10625612834976808763408) (lf 7527091320773662916632) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166948361) (lf 136347495383092) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 1008922873220038740) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539301) (lf 138001461477438) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 15301640199) (lf 7010429357724455305228) (lf 11074084997)) (node (lf 846773498580123788) (lf 16643981364) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307415701) (lf 8265060179407863906358) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315284696) (lf 1130484879725854732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 105557411708939) (lf 101166210138134) (lf 1187857)) (node (lf 105015777091751) (lf 14630764634) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 1026943867054456890) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 134703328296982) (lf 3260685) (lf 3260685))) (node (node (lf 101165338624136) (lf 1117018061242564708) (lf 101166881767472) (lf 101165338624136)) (node (lf 1153027620096901296) (lf 8043699245025388494892) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 55531981545509) (lf 981894678385999944) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 134701181108260) (lf 3522875) (lf 3522875))) (node (node (lf 15235113123) (lf 7822284261949826400280) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1026930672914726964) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 1035947769519194202) (lf 16040902830) (lf 16040902830)) (node (lf 3482023) (lf 1130514569895690302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 94567328596012) (lf 738667311682322444) (lf 9740205143287027277830)) (node (lf 12819243183) (lf 13690830906) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 981884782781349942) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711434936395595868) (lf 1130514566540247052) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3422724115) (lf 8456192011) (lf 909828290133966874) (lf 3422724115)) (node (lf 136351858475160) (lf 94561892728876) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305045) (lf 8412616123096857378880) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 1130496975293464602) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 112160387203096) (lf 130854232637544) (lf 981871590588432522)) (node (lf 55530505183301) (lf 981879283881033772) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 8486457149184428113996) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 1103500667102363686) (lf 3293515) (lf 3293515))) (node (node (lf 125355399856260) (lf 8412634115505134338072) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601103884) (lf 1117009263874179124) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 811059) (lf 125352782151780) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 1130522267282505802) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 864774695634010123) (lf 666607518621007880) (lf 286739)) (node (lf 58827831894059) (lf 1116976278525526040) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 900819985864540214) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 1130488177992351752) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 112159514787892) (lf 972854492306014220) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 116561655005256) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 1116998268757737530) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018049) (lf 1130507970007253012) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295441557) (lf 981896878281670732) (lf 792723701350400036) (lf 14295441557)) (node (lf 69823350956063) (lf 864785690750566444) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690051161) (lf 981890278997311552) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 16443179040) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 918817891967991832) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 1008906378532012084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084331) (lf 112158642618444) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 138001058758704) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 101164197412872) (lf 872488965)) (node (lf 59926672416805) (lf 11543756844) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133264076869) (lf 9150449851752004452406) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040055) (lf 1130511267736879112) (lf 2040055) (lf 2040055))) (node (node (lf 647179) (lf 100059450884103) (lf 7969849205141493235732) (lf 647179)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 112158642372666) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 134701314785302) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 1035947770391609434) (lf 828759099868315690) (lf 48930482233367)) (node (lf 35738356162593) (lf 8412580083304722071596) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 8043699260418551283784) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 1103475378200330276) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 8412535036313332006936) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 954868679756480564) (lf 1646789) (lf 1646789)) (node (lf 7315693645) (lf 1035944470984310868) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 138002266783818) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 15436177510) (lf 8191020978444014092300) (lf 13221601413)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 918834387998048310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410180837560) (lf 134699569905676) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2214731785) (lf 112159514787898) (lf 1071953475719790614) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 123153758814266) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 138003205521430) (lf 3244303) (lf 3244303))) (node (node (lf 118759605084296) (lf 126453166358630) (lf 972881985465417790) (lf 118759605084296)) (node (lf 1614019) (lf 918828889097732140) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280644) (lf 1008916276150272072) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 1103475378334548006) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275619) (lf 864774698452910104) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 954875276826345524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105521) (lf 8486529217773582450784) (lf 2105521) (lf 2105521)) (node (lf 3162487) (lf 134702925938750) (lf 3162487) (lf 3162487)))) (node (node (node (lf 900803498022609028) (lf 954857688331354156) (lf 7010528436916257636364) (lf 900803498022609028)) (node (lf 16040452267) (lf 15301640250) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 9150593966940080570422) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105589) (lf 134699570495500) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 1008911876090232839) (lf 101166210138144) (lf 10403094675)) (node (lf 34638576115739) (lf 954857684640104492) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810645) (lf 7822338327135587500096) (lf 1810645) (lf 1810645)) (node (lf 3244315) (lf 1103486372645683226) (lf 3244315) (lf 3244315))) (node (node (lf 14832328845) (lf 125354526933016) (lf 8781623064364780814404) (lf 14832328845)) (node (lf 97926681079912863791333380) (lf 8486511174787770613804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012188368994) (lf 8265123241897275113548) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3277139) (lf 1071947979034574886) (lf 3277139) (lf 3277139))) (node (node (lf 10846928735012479320070) (lf 8265096191712208519192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758931085) (lf 1035947767908483124) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 137997837049864) (lf 2056437) (lf 2056437)) (node (lf 3506557) (lf 1103512764146368586) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 1008889888743620632) (lf 972852292208476168) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 1026920777309962294) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 1130493675550572552) (lf 2040053) (lf 2040053))) (node (node (lf 11610988677) (lf 119852807651335) (lf 855765297221779476) (lf 11610988677)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1008916274136809530) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 1130522263658627092) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673875) (lf 112159515033676) (lf 8191327236412815376420) (lf 30238247673875)) (node (lf 96114251527134608856825886) (lf 981879282807029804) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457348696) (lf 8486511185782886891584) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326251) (lf 134703328296992) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 1026904284635496472) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 105557411708980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801099) (lf 8486484175180238897236) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440993) (lf 1130514568956166192) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 666609712141336588) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 13422362676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632852) (lf 8043681236124437119030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023607) (lf 1130522262853320712) (lf 2023607) (lf 2023607))) (node (node (lf 81605370723245044590002182) (lf 954863185889493046) (lf 999880488116797460) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 14227947604) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357961242) (lf 116555346772026) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 138000118136854) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 119855223881739) (lf 101166479114282) (lf 48929945329673)) (node (lf 106115691421881) (lf 864785694911365164) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 9150503904843137646664) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 101166076616740) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 864774695634288664) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 1035933474257109044) (lf 1646729) (lf 1646729)) (node (lf 69826438324327) (lf 8412724223781565628506) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506539) (lf 134705074077790) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 16643981323) (lf 693631310576697356) (lf 73735)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 1827033) (lf 8486457137089800208438) (lf 1827033) (lf 1827033)) (node (lf 1007707) (lf 1130494775330652172) (lf 1007707) (lf 1007707))) (node (node (lf 11879456909) (lf 123154631229498) (lf 972881979022753814) (lf 11879456909)) (node (lf 1107989974220161190) (lf 136354743648356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869901) (lf 126452293746746) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 16845176854) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 136347898544139) (lf 999906881764573252) (lf 50031738707987)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 107598678076773038304034852) (lf 9150620998433449492552) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 1130500274633703462) (lf 3440961) (lf 3440961))) (node (node (lf 10773132750418740527108) (lf 8043681219631762702360) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112163810721930) (lf 1035940071326974004) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007735) (lf 1035951066711900256) (lf 1007735) (lf 1007735)) (node (lf 3424633) (lf 1103492972534120516) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 1008900883859898412) (lf 792710507210866700) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1032250) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426767385) (lf 1035927976967716918) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007229) (lf 137998641578004) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 105560230330379) (lf 118759604551712) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 1035922479140732972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 8486421113790339317824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 1130514567479771162) (lf 3211553) (lf 3211553))) (node (node (lf 120956615032972) (lf 10201579544) (lf 120956615032972) (lf 120956615032972)) (node (lf 117111747289283) (lf 1026915280154820652) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 981896877409255500) (lf 15504007335) (lf 15504007335)) (node (lf 3424597) (lf 134702523826218) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952352403462) (lf 9150539907251877609496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1026943867054456884) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 137999850315814) (lf 2056439) (lf 2056439)) (node (lf 3408255) (lf 1103512765085892696) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 1116976279800709144) (lf 972852292208558088) (lf 1204363)) (node (lf 95668988559498) (lf 112161729380396) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728659) (lf 100064014319670) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 1130496974085505032) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 125351036878859) (lf 1071938082556788756) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 116561923440716) (lf 12282388643) (lf 12282388643)) (node (lf 9150593986187708924056) (lf 109959619084346) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3252619) (lf 1130534358286712852) (lf 3252619) (lf 3252619))) (node (node (lf 10256632912558071889926) (lf 981901276328181844) (lf 765703203097755686) (lf 10256632912558071889926)) (node (lf 106115691372703) (lf 94565114003500) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321433) (lf 1026926275271098432) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 134704670638112) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749209) (lf 83571339853848) (lf 35736342749209) (lf 35736342749209)) (node (lf 1892547) (lf 119852807700532) (lf 1892547) (lf 1892547)) (node (lf 109412288176133265261609034) (lf 8412724220483030745172) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 1130525564072607792) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 14227767303) (lf 6124985642184786214924) (lf 4630683653)) (node (lf 97318390243469) (lf 15033172020) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 9150485880549023481910) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583272) (lf 137997836943368) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 100064887128118) (lf 107756703186966) (lf 1302667)) (node (lf 11437512780695877238806) (lf 125358956118106) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 1026940568519524410) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 16443179030) (lf 3326217) (lf 3326217))) (node (node (lf 101715094446217) (lf 1117015860944044043) (lf 7969903260431649685546) (lf 101715094446217)) (node (lf 9445602264933595545776) (lf 8412616112101741101100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 954873079279550536) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 1130514568150859812) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 1026904284635545624) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 918844280247222324) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 8486529214475047567450) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3244399) (lf 138004682702958) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9739988966106397196292) (lf 94567328546860) (lf 8191048000041778364428) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 2023647) (lf 8265123229802647207990) (lf 2023647) (lf 2023647)) (node (lf 1007709) (lf 1103486371706159116) (lf 1007709) (lf 1007709))) (node (node (lf 1450129) (lf 7114014731) (lf 122052770775062) (lf 1450129)) (node (lf 136902151184537) (lf 15436071014) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305051) (lf 7527172407557188288576) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 1130493676758532122) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 100065759117336) (lf 111063023288394) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 954857687458938924) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1117002667207360584) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 1130507971215212582) (lf 3342661) (lf 3342661))) (node (node (lf 125905692565637) (lf 900803495471939608) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458688581) (lf 981901273039798324) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007715) (lf 123153758896224) (lf 1007715) (lf 1007715)) (node (lf 3539321) (lf 1130525565414785092) (lf 3539321) (lf 3539321)))) (node (node (node (lf 614411) (lf 1116987274916986924) (lf 7231979437793722482700) (lf 614411)) (node (lf 11215908654132681342992) (lf 119859653066816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368537) (lf 900825483422728250) (lf 14564368537) (lf 14564368537)) (node (lf 69826975096895) (lf 1130493676355878932) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 46732801155093) (lf 918844284475113544) (lf 107759119400992) (lf 46732801155093)) (node (lf 1581245) (lf 819749694074175532) (lf 1581245) (lf 1581245)) (node (lf 12913153249393756454942) (lf 8043735284817523802176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260709) (lf 1130534358689366042) (lf 3260709) (lf 3260709))) (node (node (lf 120958896734348) (lf 7379472332187444281368) (lf 120958896734348) (lf 120958896734348)) (node (lf 125907840344261) (lf 9150620983040286703660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 9150593979034708475980) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 1130514568553513002) (lf 3359067) (lf 3359067))) (node (node (lf 100067236438178) (lf 8486511163792654336024) (lf 100067236438178) (lf 100067236438178)) (node (lf 15101173905) (lf 1117018059967332404) (lf 15101173905) (lf 15101173905)) (node (lf 2056419) (lf 138003608412254) (lf 2056419) (lf 2056419)) (node (lf 10200743947) (lf 1130534363252768862) (lf 10200743947) (lf 10200743947)))))) (node (node (node (node (node (lf 548871) (lf 819738704393715736) (lf 666607513789169672) (lf 548871)) (node (lf 1400875) (lf 9150611964845915668504) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 8456585268) (lf 1843345) (lf 1843345)) (node (lf 1728691) (lf 134699301388296) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 105557411659787) (lf 8781532961585907662860) (lf 1155085)) (node (lf 12953460911) (lf 136352327729216) (lf 12953460911) (lf 12953460911)) (node (lf 14564270233) (lf 1026926274868150330) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544365527102) (lf 1130500273425743892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108257235091) (lf 109959619084299) (lf 7453250307880231714852) (lf 117108257235091)) (node (lf 69823350956091) (lf 8264961094718503436332) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070879) (lf 954868682575216704) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 134701583253536) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 819738698689445912) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 900819985864507444) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353597059760200) (lf 1035940071595622476) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 1071950178057830442) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 425995) (lf 765686710423339016) (lf 1597603)) (node (lf 24741897609229) (lf 126455380754476) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 8412580088802280210486) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 1103486371437723656) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 136348770959412) (lf 828753600833699860) (lf 647185)) (node (lf 1387172460461703188) (lf 13691076684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398278171) (lf 1035940071326974010) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326211) (lf 134701180551190) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 1008926169741606923) (lf 999900283486847014) (lf 13745439023113)) (node (lf 864796144030826654) (lf 7822284272944942678060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 105561572851776) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 134706147213344) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884619280) (lf 7822239225953552613400) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259970569) (lf 8456192052) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742821) (lf 1026937270387376212) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 134703329247300) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 15301640203) (lf 7231790286609372577804) (lf 13221568645)) (node (lf 846771849111306380) (lf 1032244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 8412634131997808754742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410315284664) (lf 134699569823756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 109955995090955) (lf 792726996127137814) (lf 1140957193)) (node (lf 135802505339063) (lf 125359358771296) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675210) (lf 1035951066443415610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 134703730999318) (lf 3293453) (lf 3293453))) (node (node (lf 118757524668552) (lf 125352782102539) (lf 972874283515314224) (lf 118757524668552)) (node (lf 1597507) (lf 8265060173910305767468) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 8412724213885960978504) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162431) (lf 1103512761596231716) (lf 3162431) (lf 3162431))) (node (node (lf 1351717) (lf 8043645190834743672856) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 109958276907060) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105583) (lf 1117012562409242714) (lf 2105583) (lf 2105583)) (node (lf 3359091) (lf 1103500668712976446) (lf 3359091) (lf 3359091)))) (node (node (node (lf 84122371432581) (lf 864785690750451723) (lf 828753600296828940) (lf 84122371432581)) (node (lf 16040468655) (lf 14227767354) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 8412724203990356328502) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105595) (lf 1103500665357533196) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 9329164346) (lf 101165405372442) (lf 5570207763)) (node (lf 1116998273120780440) (lf 864785690750517292) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305037) (lf 900825485704495168) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 1130500273828397082) (lf 3490073) (lf 3490073))) (node (node (lf 10403094669) (lf 116558433779736) (lf 7969876249829001691198) (lf 10403094669)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127207) (lf 954875278302806092) (lf 65427989127207) (lf 65427989127207)) (node (lf 3391821) (lf 1130522264866586662) (lf 3391821) (lf 3391821))) (node (node (lf 1026915284114751620) (lf 8486421091800106762264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980293) (lf 116556688949300) (lf 13758980293) (lf 13758980293)) (node (lf 679987) (lf 1117019159479009382) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 1130525565817438282) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 900803497686532120) (lf 74768938352648) (lf 548883)) (node (lf 58827831861283) (lf 83571340296216) (lf 58827831861283) (lf 58827831861283)) (node (lf 12470404363979179180050) (lf 918834384642457654) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 958565) (lf 134699301470216) (lf 958565) (lf 958565))) (node (node (lf 9887797121270128132100) (lf 116553870114823) (lf 999876090070286348) (lf 9887797121270128132100)) (node (lf 12953460881) (lf 119860189937736) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493337) (lf 105561572507706) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105569) (lf 1103489670777962516) (lf 2105569) (lf 2105569))) (node (node (lf 117108257235077) (lf 1008918476045942860) (lf 855785095276511268) (lf 117108257235077)) (node (lf 69823216705591) (lf 900814488306401324) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051105) (lf 9150566950839874437184) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 16845832224) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 954846689523826712) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 1026920777309929524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930565173323) (lf 1117004866230616140) (lf 59930565173323) (lf 59930565173323)) (node (lf 3318163) (lf 1103486374122078256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 475147) (lf 7969849198544423469064) (lf 1409359877)) (node (lf 59926672416781) (lf 12214255668) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076821) (lf 864791192469504054) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 1103492968507588616) (lf 16712130743) (lf 16712130743))) (node (node (lf 385055) (lf 100059450884107) (lf 855765300040679444) (lf 385055)) (node (lf 34638307680295) (lf 123159530176596) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 981901273039798330) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 137999849668630) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 119853881704459) (lf 7969786166841337839658) (lf 48929945346057)) (node (lf 175926223028272) (lf 8486367059599694495788) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 8265060189303468556360) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 1130496975964553252) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 8486322012608304431128) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 981890277923356724) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 1117009263874359380) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 134704671424600) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 868359) (lf 666609717644263436) (lf 11074183301)) (node (lf 3288719399) (lf 112162400469046) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 8043735279319965663286) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 137998104789004) (lf 2056315) (lf 2056315))) (node (node (lf 3288473609) (lf 116553870163979) (lf 104465953177622) (lf 3288473609)) (node (lf 1107989974287311026) (lf 15033417824) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1810525) (lf 125351439925306) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 134705073340438) (lf 3260687) (lf 3260687))) (node (node (lf 972878684850651272) (lf 136347495776267) (lf 104465953521726) (lf 972878684850651272)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1026930673317609544) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 1130496976098770982) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 864774699795087384) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 981896874993221684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181819056) (lf 1026943867457142880) (lf 17181819056) (lf 17181819056)) (node (lf 3252619) (lf 138001460822078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960827576452) (lf 981879282806915079) (lf 7453250294686092181516) (lf 109960827576452)) (node (lf 12819226791) (lf 15435874362) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1008906380545622070) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 1103512759985618956) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 972870983906312224) (lf 12013707411)) (node (lf 34638576050203) (lf 981879282806980652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 8043699256020504772672) (lf 1810637) (lf 1810637)) (node (lf 3277083) (lf 1130507970409906202) (lf 3277083) (lf 3277083))) (node (node (lf 12684796045) (lf 126454038577176) (lf 12684796045) (lf 12684796045)) (node (lf 97926681115941660810297348) (lf 1008900881645305900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208364209916567371814) (lf 8412697194487219961932) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3342675) (lf 1130534359494672422) (lf 3342675) (lf 3342675))) (node (node (lf 10847144907794593103878) (lf 8412670144302153367576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 119853881704500) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 137999045009434) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 1130534361910591562) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 1026904284635267083) (lf 74773770190856) (lf 1204357)) (node (lf 783720904639398026) (lf 11543199788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 1035927976698921014) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 1103473177297993736) (lf 2007269) (lf 2007269))) (node (node (lf 13758472325) (lf 119852807651339) (lf 972858889278242836) (lf 13758472325)) (node (lf 3557187619) (lf 13422641224) (lf 3557187619) (lf 3557187619)) (node (lf 123709622395033) (lf 1026930672914726970) (lf 123709622395033) (lf 123709622395033)) (node (lf 3187075) (lf 1130525562193559572) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 1117004867103031372) (lf 972867686445547556) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 1008900880973905964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738600517664) (lf 1008911876761583680) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 138001863180320) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 1035911484024455192) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 109955995090996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076801067) (lf 981901274113589332) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490145) (lf 1103500667773452336) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 12886040640) (lf 5682263784414951669772) (lf 2483134469)) (node (lf 97318390292645) (lf 13690830900) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974708232082422267924) (lf 8265042165009354391606) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 1103503963624030216) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 981884783653765174) (lf 1071938082557460500) (lf 1187979)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357895706) (lf 1117009263874179130) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 134701985955862) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 1026943867054456843) (lf 7453340383171314171946) (lf 48930482233353)) (node (lf 106115691389105) (lf 7822320301741961707564) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 918844283602698312) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 1130507971080994852) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 900803493190123544) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 105560230330420) (lf 14564270217) (lf 14564270217)) (node (lf 61030076833871) (lf 1008926170412744794) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539307) (lf 138003608961118) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 16644137080) (lf 6272586616372495335436) (lf 188423)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 954863183674900534) (lf 16577716441) (lf 16577716441)) (node (lf 1007675) (lf 1130496974353940492) (lf 1007675) (lf 1007675))) (node (node (lf 1187981) (lf 125351036928011) (lf 999906875724562454) (lf 1187981)) (node (lf 106115288719513) (lf 15301853284) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 136347495776314) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 138004682096662) (lf 3227925) (lf 3227925))) (node (node (lf 10404224882845061103626) (lf 136348771008632) (lf 107764488405060) (lf 10404224882845061103626)) (node (lf 1728707) (lf 8412670155297269645356) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 1035937873914544200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 134702523793446) (lf 3522881) (lf 3522881))) (node (node (lf 10773348923200854310916) (lf 8265042148516679974936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860459298954) (lf 112157300195380) (lf 119860459298954) (lf 119860459298954)) (node (lf 974947) (lf 9150621011627589025888) (lf 974947) (lf 974947)) (node (lf 3449251) (lf 1130514570298343492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 94565113888775) (lf 909828289194442764) (lf 106507)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 1035927978309894198) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 134700106776596) (lf 1810621) (lf 1810621))) (node (node (lf 945853788618653843) (lf 105562445267008) (lf 12348882976) (lf 945853788618653843)) (node (lf 11585104751532957843482) (lf 94565113954348) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701903) (lf 918839884214009920) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 1103500666297057306) (lf 3244321) (lf 3244321))) (node (node (lf 120958896783508) (lf 774702702281457688) (lf 120958896783508) (lf 120958896783508)) (node (lf 125907840311491) (lf 9150611975841031946284) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 8412724216084984234060) (lf 16577847527) (lf 16577847527)) (node (lf 3473749) (lf 138001058709546) (lf 3473749) (lf 3473749))) (node (node (lf 100617059360931) (lf 8412697165899917639704) (lf 100617059360931) (lf 100617059360931)) (node (lf 15101173961) (lf 1035951066443415604) (lf 15101173961) (lf 15101173961)) (node (lf 2023651) (lf 138000521404464) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 1130534362850115672) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335435) (lf 83571339624459) (lf 74773770272776) (lf 1335435)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 7379562420672666271798) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 1103478674856214536) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 125353654517812) (lf 101165002129428) (lf 139275)) (node (lf 12282388627) (lf 119860458373196) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 954875276826345530) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 134700509380630) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856673923078) (lf 1008922874092453972) (lf 828759099599880230) (lf 10256632915856673923078)) (node (lf 864796144030826654) (lf 1116987273641410604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1026926276613275712) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 138003205521440) (lf 3211569) (lf 3211569))) (node (node (lf 35736342700049) (lf 819738698957897752) (lf 35736342700049) (lf 35736342700049)) (node (lf 15436677314) (lf 123151745237044) (lf 15436677314) (lf 15436677314)) (node (lf 109412288176133265261609002) (lf 8486511196778003169364) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 1071953476592713776) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 6272559594774731063308) (lf 4630814725)) (node (lf 103915460010125) (lf 15301640244) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 900819989488533558) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988264583256) (lf 1103512759717183496) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 118753161642006) (lf 1433739)) (node (lf 11437512784544503480342) (lf 126458467762266) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 119853881704506) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 16845832214) (lf 3178765) (lf 3178765))) (node (node (lf 119307280490633) (lf 1117015862219309152) (lf 909820590197129258) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 9150485875051465343020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1035953273856082082) (lf 9150539933640156676168) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 1103500666968145956) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 83571339903000) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 954873077803057204) (lf 14564270217) (lf 14564270217)) (node (lf 13503584176538449985582) (lf 1026940568922259546) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3285391) (lf 1103489673596534846) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 819749693805658123) (lf 8781343810401557757964) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 12214845494) (lf 7449600047) (lf 7449600047)) (node (lf 135254830153938) (lf 8412697182392592056374) (lf 135254830153938) (lf 135254830153938)) (node (lf 958573) (lf 1130507969470382092) (lf 958573) (lf 958573))) (node (node (lf 1204243) (lf 9329000506) (lf 828753601236353050) (lf 1204243)) (node (lf 105565532897432) (lf 16643981418) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832853205) (lf 7822320312737077985344) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 1103473178505953306) (lf 3227927) (lf 3227927))) (node (node (lf 10671579283) (lf 10201022488) (lf 999917876880851032) (lf 10671579283)) (node (lf 55530236715075) (lf 8265123224305089069100) (lf 55530236715075) (lf 55530236715075)) (node (lf 134155788124324) (lf 8043735291414593568844) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490121) (lf 1103489671985922086) (lf 3490121) (lf 3490121))) (node (node (lf 94569074278532) (lf 9150485864056349065240) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1008922871206674484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 1117015861346893920) (lf 1007699) (lf 1007699)) (node (lf 3187075) (lf 134703328591940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 94566456066059) (lf 7453340366678639755276) (lf 1155211)) (node (lf 1369121227842879504) (lf 123158187999296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101272265) (lf 918839882200645690) (lf 15101272265) (lf 15101272265)) (node (lf 69826438225983) (lf 1103473178103300116) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836929063844724740) (lf 981894679258415176) (lf 118754235842592) (lf 10182836929063844724740)) (node (lf 1548461) (lf 7084369473998944649260) (lf 1548461) (lf 1548461)) (node (lf 105785658228184424664121374) (lf 8265096213702441074752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 134701180551200) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1035922480751755308) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1008918475173527628) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 1103500667370799146) (lf 3391835) (lf 3391835))) (node (node (lf 126455515504802) (lf 1008889886529028120) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679505) (lf 125352782102580) (lf 1679505) (lf 1679505)) (node (lf 2056403) (lf 1103458883646619656) (lf 2056403) (lf 2056403)) (node (lf 10201686040) (lf 134706147213416) (lf 10201686040) (lf 10201686040)))))))
set_option maxRecDepth 524288 in
private def p40932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488e7949295041a08f47d0865924a2034493e826f1ede01649388e41253a048c93b82ad1f7a050c76b8ff72446045c36d86970de6069c285851124a549de93e826f1ede49c4720929d0246016494a820d047a3e84068925106420cac0d28ed70de6488c34b86db023149c694a820d04763e2493e826f1ede08f47d0824d24e249dc1905271a52a083411e8fa104763e240d9824d055a49c476b529da52a012c945806aa53709f48dd81eca5331f7c380527da52a083411e8fa104763e24025928b0cd6199c1948325068a0b5c93e806b1c814a563358669252a4a5e0ca8178a52b0834947826524ba0c92949c7e10dd54a4609181a4a51f19ac946c2450492020c1359286a517083433580b7017202ec192828901ae0914944c249250f06dc10e47638fc21b2a003c1590dd61bbc34d86a10d961d8c05a8007079908361068fbca4f71a5c93ac6f3034d48c633586672461083693a820d1f420cdc1928e7181720a42106c1e91f1208341108f4b044639c493a8f2924f6390493ec05501a24944126807b24fa06640ca8ffd1dae3bf4922812b250b03a4941c0b525031b3493fc69d0dbe046293ec24d064a49de1959276a4f7012c335866901a6077c0358023027a05dc93cc195242d49d610681e91f1219ac33480bb0182092c1328fa10442088c7a58e71009649d4190832b1e5249dc720806b03be04f4011921702ed49de93b812b1dad49de0689251034a1be43508723050149d605d81e91f1208341328fa104423d2c1118e7104de3dbc0d9824b01820ab493a8ed6a4e301640f687010d2e1acc067925124e204ac001805ca4eb012c0ef8023242e3bf40c480e924da3ca49388e4124e704f4035527180b204ac08b81ed24df1b843df8706a4db19ac3348176a4d7045c02e92698db6499e3ef86b2a4cb1bd4931c7e10da9497619b8fbc83d3020c0f4524987d20f5a911c0df01d2488a909c08507b1083e3528708841b1964510820d033206547fe8efd095e490a106ca29142e20940f48f89041a083c9098a250b4e14ac41088230cb228845169257060249241908325055a09bc1328f6f1f4207b4382869d0d9a497405a926181a23ca292fc04100d54976327924507921a1c2ce925b8fea1ebe3f387aea4933ef41958a29142e20940f48f89041a20844119257066e3ca49248fa0a4b31c2405a86a50da107a6135821883c3078400c81e8a4af49447945255836607b2929c5091ff949460c18ed6a49f09f4926c0b50e3a492e3ef86c8a4931964068827d0e3a1c8c34b86a10d921be405a92451ffa1424923c50b0351491632c83f1248746fc7f752138cce484c916c2650b9d484e909923b065206640ca8ffd1dae3ca49168e41025648fa920d2371e9548fe32c85ff0bea28b4510895909ea288c241845ea45b48b40358fbd0cd619a491ec13d02ed48ee05c80bb065148e61379237836a07f291ac26f246706d40ff523181760364917c345064948b62fe85ed008a011c2ae522ba2f218ea914c01b244f009c0ef5225808e4682911d2171df94886069806ea43f188c90ec68324371fc435892198fc6199290bc659242b02040b25213864617f42fa85ed0ab215f48d2517b8c3a45ea191c2c51f790c8619180c10641484613985c4a41f18d416b829d059d1ce630c837b09d6111a357c6af0e7147968f2873aa41b186423d8648838306fc0e0860881270bf427780928d5b10d43bc863f0d5a1f6a8ffc66523fe1f92905c61f0b0618ea904c61d23d1481e2688514a3af475c39d52058fa61ca63f387288d571f543558755065d480e13b832ea40318bc30a868d05b219228ffc6a923fb1e4c28a51fb8c6a47e630a86890c8947de0dd8028a3eb1ac43a851f38c4a1a128f8c1a1066147be19882bb0ea21cce3f98732a3db14543b987e70f2547ae30c841108fa13b40868448a3d31944342472b8e560cc43558754a3cf1fc48f2c7f30e4d478e2768678a3c30a9c8d9c66523661caa8efc60d0c7d477634691d48f971f2c2f447758fae1dd2373c6ad0dcd476e3c287990e8547663b8877d8fe61df28ebc7f30fa1475630a8644a3a71aac39b82baa3a31f5c39551cf851e0a1c0614093812605e28c8c5fd0bde46428e6c2fd0cf1472e13482168f2b14543ea87d70f29472630b8558a38f005c012838ea38b09ac10b51c381b201aa8e0c35507a546fe042835507b146f613f91bb8e021f7c38e464b8c5a192a3a3c7df0e8d46e617d8678a36f1efc37051b58cca1e7c8d9c7d70fd106ee0dc81bb0c1146c6318839ea35f18b432251ad877e01b28d5c5f70c06117a3c4c7df0f11193630a864c8a3f036403743d3810a0f4a28dc51f0a3619e28d4ce31095e38e28d3c45f0c6246928cdc085069e466a8d2c3ad23470d341cf51a181b60eec037519f876a0e7a8cec0db077601b28cdc3e707a54666332832f0fca1f9c3a951978c4211cc31f519589de0bfc33c51938bfe17c48c8c2fd231f13bc33c518d89aa19541e385a9231712cc332877d23131fcc3f1518784da08628c2c60d0c7a153c8c1c7d30f3b1f9c3ce51818466199438d87c50fd545fe2738678a2fb195426a83c7097145be2bc916ea2f718f434191798fa245de3f987f0a2eb1834310863e882f105420b8028a2e7183431f85db054945c632b829906060bca8b7c1bd04d2081231dc60d0c75) (q (ReplayFast.packedGroup 6 0x4c2c10680750d2e1a741f992c08d3b083403a930b0d2e034434e8e1d00f64c2234ec08304d6086410e821f004606b493c922300f2383234bc0d10d2e020c1358219043a4a3c011802724f21a7498680790ffa04ac750469d8cb20fcc1fa83d91fce035c0cc80c28d2f1a7434b83f325d23b2409589750b7225c2989c659262346fc7be469d80f61ff40958eb48d2f034402c8253016a1b2436686970d3a1acc38293091d6a04ac02e897512e200142da81eea613016412980b50d9a1a7438286c90d2e1c74984530b80ea083432c92fd25ce4c2c987d1bf1e354c2e02c825300fa0fcc05a86c90d9a1a5c34e871d0e0a4c2c784930d810609ac10c821d043e06b4911530b80b2094c984d255055a0c841958280a60f166456053058f9e1c12981c0e90e494c060938116864715f419152fda5fa4bfe06d806aa5fb19ac334801700824bee93c8178a5d71bdc970c7cf0d6d4b0632c91bf1c610ede02c92e080eb001c03a92eb1d5e0edc0c18f0480eb01d403c807b1dc23d3c0ca92c0a5d7034478243b7800e3abc02b820d25e6094c05a86cd0d3a1b7c78292eb024604ac092812d1c323a047b38043076e01c2975d2eb25f3015c08c52f78b323d8a97ac12b03494bce32c83f325e346fc7b1472580ae1c92975c0df01d24baa977c2a523ca0bd2976c7f30e754bae93c8ee0a5d319648df52e781a2033c70852e58306062476d52b18e1e4ac413f52e38cce173a970c02f00b94b7e3f086c0a49b493413f52dd855a49528c4c5e90cca46243e352dba4361a1296cc60d24364822358c6b10fe247a234dc07d00b21b2c366869b0d3a1bac38281ef001a056296bc7e10e1d4ae695c8704a5ab016496252d39ec638c496280cf23794b4605a808b259f1b243ef86bea59b19ac3348041008605ea965c6cd01694b26352827ea58f06b410e52c5836607ba924c07f0cb24922961c66b0cce18042fa82d1068a0c82960d21704d64ad6011821ca54309ac10e4f8d8cb20fcc437d1bf1f29001e003928f03d221bc7bb820d000e21bc137866b0cce01ec7c6834506420c9415680b902fe06640ca8ebf1e1e4a8495a8123024a01ac0218e8aa57f46fc77a52b780ba000c08b52b18fc21c7a7c6c00710de3e3294bc04300d548be04280c290df09bc3358669058a4a5c194400784de001c0da922f000e09bc106866b0cce21bc958817f033206541a28321055a4ada95dd2bb01694ace95980b4a57b1f3c36f52b780fe4a6c9538f8d256e012c03581232543094c75f8f0f1dd6015c07480d1022e4a8495dc6df25731f3c36652b7a54e3afc95ace2500ae094c0678f0f1dd64a8409580e925671b3c8db8116a56309bc43792af80fe030a392c0b50d9a1a7436f81208d4b1a9439252ada5563bec0c88ea0a55706240c68ed0a553166476452a780f201ec77252a58096077a003c26f0cd6199c00392a3864a0ca47dec2c506892bd62da8af49cfb3b940c48eb481431f7c36d4007800e09bc03f929b041a02e40bf8199032a3ef403d825901423cc47558edd1e023d0c06883f5250a048c092812b1cfa3854024806a81430834137807f2536001c7de825900f606540cc817f017219ac120865901423c2c7738ebb1f3a0fd494f8e21008202741f48f950b3212bc560528580ae4a1294fc05700620334095924b80ba1aa605a924b0d650286106826f00fe4a6c0038fbd036206540cc817f0cd60904110922f253e01fc32c80a101a21aa49248f1aa53f096403d929f0e3a1a5c36492a19d7e3edc02b83f501694a7e12c827ea52b09bc917c2c503f93ef613781fd058a3dda377c7bf0ddd1aa612c807b0cb20fcc2cc8b6504261c3c34d86cb016a034476d84af1e45001e335826f00fe4a6c120820d000e07e4354486f8cd6199c05c922e8d53009c00c807f01ae02741fc839e864728a451685b5144d001e0119279004e0064335826f00fe4a6c12081eb0cb20c04190923b06520cac04e817f03320f6c1ec80071d763ad47528ed11d563a84764825300f603441fa84af044221bc92740078cd6090402b80070d5216641918a5a8d53096403d8f951e7a3c6c7f3822101a20fd492743238cb2193c2cc8a2914e22b0457082990c4a0ae439a86a90e7a0bd42578f4304423e72003cf091ee63b947c18f7d01a2094c03c80e907ea12bc003420d8cd6083494a807f06461a841378fbd04824a6e0de821c9f7b1a8492b8fbca5170eb41c852618656069292bc337058a0c82350d2570d414976156832b25351a867b7929500fe4a2c9308fa104ca1a84061820d252a08e47c4825500f601640cc8ffd248a02d4366869d0e0a4954156925c8d433dbc106929524c23e8411c8f8904aa0c8c7948f4b035e4a2c0668e4100824a740ca8ed71dfa03a4350925da4ba0c82350c059055a07b4383806b0d42048c3708116a53b099430085f524fb0ca41929277866e0b42930c3231e963dbc0d7929500fe083410f866b04ee0904135821d004649e477e807924ee4984911527784d64a5403f928b248a030c0cc8ffca447093c02c80b5249e1b34195869d06421c1415681ec86474a54106821f047608f47c48fa100f60934911817f03323ff476b8f29248a015c06880b50d9a1a7438283231ede493c92a927186560ab41905267a4ce1c02191c26f036a0c8c0fe52538312045a928c26f05a1) (ReplayFast.packedGroup 6 0x6549b9c26506494dc603d821090431834410536f8cd619a41318291017203549b6d21701da05f29b5c66b0cd24da6027804b02f94d9e183832ea6cb17f42f6855aa6c71e3c36880b507e24ba478d53618af217129afc7f50e7b1f9c39e535d80aa03340c181a5022e4d6e95e86f6a5fb485c07692fd1cea4d660988ea48fc717d42ff87e2a6af1acc3ef86db023d4d5606a823d05214d4e31f8754a6a306f4134821ca69f050c22f534d8e26004c3c786a2a697098c0fe53498c7a4d1e33287d30fce1f929a2c1a5268749fc37b533f808205f278fcf1f1d4a04dc7044f1f825e04b47084ecd9d9a3c7c0958e34a64317d42ff845ea5e319ac333813d067d4a6e05c92969d2b172c76b46ad8c1a103423684d30d5921461319236909f0cdc19048218c3a18f203ac0751ea91dfe3f3877e8fc713c422f47d5a57a1c423a8c2770e7716cc2e7463f8fae1f5227cc6d1016912ee5388ae10cd6199c25d8301060e0c3c5428a5b06820cfc16c82d715be290c4b8860d0c3a0a5427c873b0ea20a9c39887590fba18fc23984751596100454b475192e219ac33485ed0bfe03e407e8131156a11340be804d01aa01ac704473b85b22b7c30682d712e2290c4279205253513e65388ae109760c3c52d866b0cce0c041838a85067e290c14a82d915be187430682d70cb22b043348edb1d4a13e473c82a701da1cc490b8759032e1f74791863f09ea118441044f992e219ac33485ed0bfe03e407e8127156a3844226817d008e1f8a25dca710cd619a432784bb09f23b6c41192791d4a39e400b817d0fc61cec3a847e392e24c2c0938e108e7712ec27c8edb032a4c8c139826525c513e625d8ae10cd2199c27c89710fc64c845218adf0c26187499f873b0e8a1fcc3ac87d10ff618fc90484610a2213c4410c52515951f8e27c93468ea3208497844f9824613e425d866b0cd21d4407c81311d42382493c80170ee74c2c0be47519d42208c73a44f9897619645608ae10fc613e44b881a1025a049456587510ee520863fa87e70e7a20823b9cef910463a523a8c48108ee2b7c55a860d0c3a18fc20684d30fa610d4342c7e70ee513e625d87e306560c841568a7115c2060c32c8ac110a218042fa864f26860c94125826f05a20b6c99f8adf14861cec3a2860d0c3a0a543f987590e4e1d443fd82a7065e1a1407080d109f14d0e32c8ac115c219a4333819503324d0c77d47e389762a143f19345268f25c497887f50fce1cf499f5345824a3bac4118e8aa5e319645608ae10cd2199c9788adf241213c49a1c4f515964d062418524a5e317b42fa86670912192294dc613024a0a9a3f1ca71267e1cec3f187f315be1c9c9908971148604946fcc613052a0a9a3f1c60d25e2290a25dca710cd6193c3338df91e263b0c25d82770fc62a1419f929b05ba290c56f92f1052a0bd2978cae114e217f42fa864f0e761cfc3a287f30fae1d643e887370ff6213c52d82990c4a0ae40f592f10d0615942d9857d15b14a6e4b8812b024a38a474680d9252d213e16c82d715be25c430e812d0c7d1f8e538864f23ea208225dcf131dde37e432c8ac10c9e3e4425d821f26523de4112933f0e761fcc3f1866509a2135456583fb154d12ee7c880d11dde3b0c0c1865915822b84428866b0c9e28a44278f79048a09340b38e8d01c24cfc3a284bb0eb21fec94d533f94e2193c410529b8d061a1c31284f989f21c92427ca7115c2214c30085f50c9e081c17b87450eb21fec25d8fd30d0609b4312929b05aa296a25dc7450eb21fec3c3865915822b84327884f07ea0fcc34285d90975213e1298851109e493299ec21d1ef14cce19593352666336299dcb1d17060c1c5985339a66a322a99bc3371dd54cd699a8303061e349a99acc79060e30aa8fac32f23ea1cea999c30b18311c7e10a87110e1e1f3c3f087050e3e4cc692a830b05014cbe14a82a4a65b3f141f98fd2a6530204994532b832a0ca2994c21b0432008c0609216a64f0e9c0198060a64b15fc8c2531f805a00bc72f81671d194bfe14c830f05e94bf609581271cf1208617a829514851fc63f987f124111b5636a87e10d690c8e13b85fd0bea2084106800706454bc6306829505ea1cec3f987d10c7949b677285991de948c605c9230a35346a470644fb82a613ec77d482184e6208413b85c50af24b0a91fc24d049e3d3a7f8c3f125e120867f8827725fa01d41398959104249b40ca92790652005c16292ff1d5e3c140958e18904319ac3348823104201240bc482381da49e2410c27725fa01d47f892ff25ce03e441088230cb2288450b8a2d0b660c043278a130c260a5415387310e4e1d643f987fb0e760bcc17a824d02a6493427c86869fe309dc97e807504e619ac334866702464c849918195033205dc08681410a4a287c515923f144611947f852fd8cd619a498a8273263e4bf409e9323032a05da977c61325dd4c8616e82db06414bf697e931fa62a09cc9908123263e4c8e19482d706494c7e973819903d24c7c91f8f82a64307a498a92e7263e38747848eb50256256298fc273049e01642e28561237a4b1298ecf1b03063b22977c29525dd4b969728ea103023a9298dcf0903063ad298cd1bf25a51d8e10980b50ec61c3a98bc7df0e194c5613b92e2a617034c035522387e64ba47329221876a1a7602092208d2f))) (q (ReplayFast.packedGroup 6 0x154935805d049e095412e800500623cc40f893970ac217147c446c182560334104817f018249ac12782551dce4e5c77243058cd619a41048179025603340bf80551dc201e407493790dc21b7c3df87cf0d9e1bb40ab8159060a49247b1430580f205fc30085f5095e3da40cc82d51eba4ccc18283c9016908260bf80c1017a19640ca81971cea4ef4360820927223d747b48f05279e4f447a79329043a087c01383d91ec601f4922832d1eaa4edc9cb87bf1caa1b14044524582564f3c9c881a526ba1be49c787bf1d021b140b380891ca90826060938b275239e492282089cf3196403d807d262108269c5819502fe01541048f791e1203349308e79016949869c580c104be4d847c44e79a77a4e2c784812b278d08269de819502fe0154930820926b204ac7898e7904ae00b405a86c90fbe1afc044821f044e4f647804209a4c21b049de819502fe01541048003263e045c12b92baa4c3016c06692e7018e4984785420980b608249b1819504124f5c0bf8055278e02d29ebc257049a3e42104c19502fe030402a820924c24f1c05a93c984ae09649b08fd2a78f1b049de817f00aa4f1c3664e799c9e059c73c526182a212ec0668e4f24924f2478d4209a716054425d817f00aa021c06393d7043e082411380b50d921f7c379926127b306d49b581dea7af031c36093bd02fe015404486c3278f1f3c36f811ea7534e2c36093bd032e06540bf80b9018201547e58f231f060334095807b04ae4f1c05a86c90d9a1f7c3e786bf0de61b7c9d4811706560cb400180e11f3a3a5c1488167043e022473553c7832e19649e946c1a77a39d40cb819502fe196415686c11ed23f2c791938b1f0601ec12b93c71e864a7c9e9d3d327ab46fc7f353d381820fcc9b08ffc9e5f16647f346c1a77a39d40ca817f018202f402a86591e5e4e447ae8f0502563fc49e793d11e9e4ca410e821f004e0f647b1807d27a61f8436080891caa4e5c7aa832d04a2493a9e9c6cb0dea02d418481a4a7a339d49e78ff1277a3c1409581951eba4e440bf805500f6095c92553cf805a00bc72a81671d014f3602a8033074e017a7f8c6591fe13cbe0608f2f248b0fd49b09244a797097c7c453c98b324eea9e2c6670af2173a920c32d05013cbe15680c11e5e490491b8659237e3cf2920cf2f27160ab49de819502fe030405e865903fa009c1ec8f1b1f8a3df403d93c49e5f4e2c15693bd02a212ec0ca817f00fa49042cc8f791e12097c9e3929f1e5d4f1e0609236a4830ab49e393c90af20ab40609240a793030410285c5036a3d2a9e3c07d27164ef40ca817f01824d847e98f291f124f1612b929ea77b065c76893ab032a3b0c73a8eaf27163ad412b8ea5019a05fc02a807b016a1b443c787c102a212ec06080bd0cb24ecc76b85991d920f6401393af0ac207fa9d9c0c126c14ebe33f85c0a6af026c1234e75832e06540bf80c100aa39d49ab8ea51d863b44066825b27564ecc9d780b50d9a1f3c38292c7818202f492a81ed258e3ad29d9c19526ae3b0c12d8ea5019a39d430085f503d60b5402a866b0cce0d0475d832d11664eca9abc05b277a4d5c9b1c0cd25ce3c2a9abce75032e05fc02a935704b649ac9ac812b1cf23c8c0b38e4f00ee4f0c9b18708a787030405e925503da4f069638f08a4d7015495b878f0e1207b4006800524d54ef673a819702fe030405e805526ae096c9e093bd1e4604ac95b878f0e1249540f692c71f054ade02a86bb0dc64ada9e0d35704b639d40bf80c100aa03340638e4f02ce4e5c73c8f09024e038492a926f022d4ef69ab825b1cea05fc0608055277a1efc367870703da07cc0058561016a17149dfc3f524894ef69ab8e75032a18042fa81eb05aa4edc9de8a5ea5734ae40f953bd8cfe4eee2e58f28a6af39d40ca817f00aa4c7c78980cd02564d5c02e53b98cb231941838c10a76f1b840bf93b580aa04ac08f53a982fe4bd273ad3a9032a015433586671d4a3b0c066825b1cea0d049d2832d2766231418788faa7673a940ca8ec3065a065c76893ab02fe4ec605a86c90fbe1c741404e75832e3b449d581951d86096c75280cd02a212ec0bf80c1017a015432c93af016a1b243ef86bf1cea3924016808b01120f6c10f83d726523b2475a85991d2939d60cb8ed127560654761825b1d4a03340bf805501824ebc05a86c90fbe1acc0b38e75005e04c402e53af80f601dc75a93ada72e39229d5c65907e246fc76453a9832a030402a82b3263e3c4c066812b00ba1acc35a87df0fc21b2436d86c1275202ac12782551f223de49949397043e022472f53a9832a3c4c095817f00aa4ea474680e102314ea60ca8f13019a065c7e5817f00aa059c72f8077016a4e9e1f892e91f894e967c882b31d7549860bf80b9018219ac1238f0124c20a429d1c26526554e86074818900f60bbc159815726f24e7e95e86eca73b4ccc64547138f1e1c4a798cf311ee64a1e0419286a70f06dc9c3539b83c207949ccc1b704894e5e03f823904314b3e96780b4a72b012c11d81b703bd4e4e36580b4a7230334782538f81c23aba9c6cf7305de3e429c5c08326a14e2606a8290a70f020c11b821aa6b3049c9ac5385a5d606929c1c28b04894e060da92949d9b3c7c766537f82564d729bec055018e022402f937ba5c21b0a9bcc0e9022d4dde1778210a6eb) (q (ReplayFast.packedGroup 6 0x1b343e786df27c94f9e0f8938b1eed13fe36587e10ec21bac953817f017219640ad8159001e13fc1778fd3237e0f447e244ff8d9e1efc3c686cb0fc21d847bc93131e123e0c7c483cd0cfe0f6c27f850b0a223e041d984089e5f19fc79752a99da212bc764527183e205fc060865924e206649e492a927ce46fc9b0932d05de4fcc15a93f0a7e73b5c1f98ec8856b015415a53e7a7164d849f753c9a7924e2c7bc936127954aa6938820903e24e2c953817f0182015432c80b50d961f84375870f237e4d8479893e702ae0034074821525523b5a9f3d2711e621b343e786df033205fc0aa82ef27ce3c4a798c6cd0f9e1b7c36487df0de606640f8938b1e623de29f8c6f11e514fbe98983f31f114fa69e593e8a4e34e3c10481f127164a9c0bf805527d64f4c0cd92c7041a096405a86c90d9a1f7c3e786f30dbe4fbc76892711e454fbe0f8938b27d608240cd92c7041a09649c793d3254e05fc32c84af237e3c6c764812b25094f4e32c85cb277e4f4a921c65924854fb632c8fcb237e12bc7e253eba62612bc7c153e99ef209647e953e7a7be3b0a938c12b034a49c49bc53e5a7be3afa9f1c67f0a014f860938118a7bf015409581189e633cc478453dd83e24e2c10493db897649b477e43d18b320f42798c20903e24e2c772817f00aa3ad409593791e620c0c0d253cb84ae4f2a9ecc66b0cd205e29e8c2ad03f94f1e92b8fb68797095c177800f002205741e58214856b04ac79842b1856a0ac48c45303a6063ad29e1c215001a055a112c22523114ef60959378a7771b2405a53b3a4923f129d6c32d05de2c329d5d24902f14e3e33392c70b9d4d769eb82511ef14c3e05a924d0d921f7c38e92411ef2088479b52c7a76607c2930c65907e24afa76aced504ba097c7ae4ed59ede096c7e94e95843e09fa363c6b324c10c562cc8e9483e30c540f8820902fe030402a8ea11d5e3b4403c86c727564b1c75a930f1dae097476a9259019e031c9d68eba9dab159476a530f83e2082475083151da2030475793ab0d8e01e40bf80550b8a15849ae9259049e4c3a92cd25903dd4b1e0f883151da24eac75786c704123a8403c817f0182015412a92c71dae17142b081ef0e121e3c36880b526bb033c987c5cb1d754b1e0f88eaf04aa0c5476893ab04123a8403c817f00aa4ba476484af0b323a9406680b50d961f8437587611d2b0f440078158862b07c475781991d863a9430085f505aa0c5499993430d8e0824750807904b603340bf80551d2a1c243c786d1016a0f249748ec89d2b096c0f683031cab0c2c53a431583e23abc36382091d4201e40cc8ec304b63a9406686010bea0b540bf80c100aa196418a81ef0ac23a542e28ebb1dae46fc76483f3016a1b2436587df0fc21afc3878e551d6a0bbc2cc82149d2b1b1c1048ea100f23a940668ec302fe0154335866704ee0d0499c93b71dae16dc9dd46c7818202f40d681b3043a3ad218ac05503e2066476182091d423abc75280cd258e096c38087df0e3a0c5414093a4862b07c475280cd04123a8403c8eaf03323b0c12d817f00aa1c243c786d1016a1c143e787490e221b1c72a8eb503660bbc18a82150b723a5272ac2091d4201e475280cd018202f410c9397043e395472452c780f2096c0bf80c1017a196496387090e021c143c787df0f9e1b4438e8749016a0c4c1778eb5043a0864013821f07b209f47648ebb07e63a52378c65907e64c3a0f8c1f126ba1bc412d82b3271e4ef29e0c21f043107ce06085c50ac246ec0f953bd84123b6a378c6f103e23c4a9ddc25d00aa033c9d853b7849e03042e2856103de46ee8dd82808de307c49de8f230de24d741048edb27764edc12782551e163c2414581e8a76f082476d807902fe030405e80551e1e0cdc78580cf276e3ca42e2856105021c843e7870503de4b149e053b79e160fd498693091e111bc60f88209276e4ef43788edaa77b066478946f183e24edc791832b26ba4eec9e186f1049e09749de93a4a4c30e7c1d080608de349840748055278e07bc384878f25d23f1425786f0a78f03042b085c51fa615947e746f180f205fc37881588f931f9c3e485e8a7874984074817f00aa4f0c9dc81eca787093c12e8f91277b172c7e953bba6ba07c419082ad271e093c12e93bb1e154ee6384878f0dc604829dbd35d0c0217d418082b305aa4ea652f9391860e29229c7c0e902fe015409086e10f7e1c1c9e153638f9e1c140f6535d83e23c129a1c65927720c0c1858cc2984b19646128d11061e320a0f8c1f10256033402a93430dee1f3c35b86df00ba04ac0bf805526b3000c08c5343825603340bf81a4a67b0154018805ca63f0a2c1a0531185de0c4a93fd2e10e413d2e10f8e549e6303a403c8e7483e30cac0f88f4b1e61498606080bd035a06cc99e4f4b84120ab419082b31dde03a409580cd02fe01547a59245a686069a7a5c66b0cd208240bc82ad06420acc77780e9033604ac0bf805502321b6c3ef86b31e96491422a8fc8a48b0e8428580b9074a10241f68fc09e9704ac066806580aa0192798c32b03e20ab4190812b041205fc02a8ee11eba01e407483031ceb055c93f86ec9cab00b404446c182560334127926a860b3e249c38f4a83e30c143358669041205e402a812b02fe1b049bc86db0fbe1acc37087bf0e0e04ac066817f0182) (ReplayFast.packedGroup 6 0x54c0f88f171e86239c1f993ef01064d449f992f305663c6c3608f4b1f29239e7a1825f0316054c03c8055016a1b343e786df11ce4e2c75a80e908aa04640978f8091cf3d0c2b48f7702a6062c12f807900aa02d436687cf0dbe239c74ac0551d5e03a422a8119025e3d9a473c08304be015405a86cd0f9e1b7c36487df0e3a0c0422a8f9911ce3a5410d48e78d9a1f3c38286c90fbe1acc02a8027035a06dc0f781ed0ac20acc1cf8eab0742239a7ccc055274a3e6475d812f023d3dde04181f11e970984386456984be01e40c585689e87054c78b83010c0217d47c48fef01064d447b78f4307920b5476b933301d20acc9bf8f289e873e2404193511ede0c0476a8f3d831601e41128ed6860b1b343e787051f12020c9a88f6f06023b5402a8305035e07b41598ed69e2f3c5c798c27126c13c5e0f8818b0b9637ec22a85631e9e3e0475a8e6b825e37f6159926a9bf7094412d8f548ad7062c03c85630ad33d3c1128eb48ac709b40aa422581d20acc39241538cb246fc1128153019a3c8a27dc261272d054e0a982251ffa3f9c1f985691f9615ac7c1859909f63da49e3800689f7054c1128ffd0ad63e0c03c81510ac63e74570930909f629c22b1c1f104ca158c192456b80f207c402a808326a209ac7b4821d065209740d682ad03da1c243c786d1016a0604791456982a608947fe83f300f201540c5825f016a1b2c3f086eb0e1e15a49c58f830b320bbc9e1456982a608947fe83f300f2062c02a825f016a1b2c3f0870f1ed215a47c1859905de06cc10a4569844a3da40a98ffd07e601e40c5805504be02d425484b11bf63e74041825f016a1b343e787051bfa193c926821f043606b40db925903da3d0c2b58569055e08b48c44dfb81061b243ef86bf044a01e4130939704323d2c73548e78062018238fc0850e1b037406142258cb246fc1124597841a3f4a256c02d011908962578153277e063403c8fef044a239c7be84ad1f8a09bc132871f0e1912b625788e71efa089412581531fde37ec25184ad277e063403c80550c9e0bbc33f8cd90b1a165c78b82631f2a033c05a86cf0f7e1d2c18c82b125513c5e0a984af1fde19fc4738f7d05de0894125818d1ec606cc78b82b325513c5e02a831926c61d22473c153277e01e40c682250496015425782611f2a033c05f93511ec63fbc1358fc50cfe1b1c432c5651fd51b1e05a86d10f1e1f042e0422582a612bc7f793bf031a01e40f88055044a3df412c88651f8a0ca4156871f016a1b343e786df0d8d21967be82ef0cfe239c06180dd1e2d1c7e0668f1a844b054c2578fef277e063403c8225019e031c7ca93971cc91c367b193091f291b1e95493bd1e35089602a808326a208747b18027035a06dc12e8f3d016a00c436492590fbe158436341538cb246fc112815300f201547f3870d0496099c138827304da3e747b48fcb1f06033c0d9818b10ca0f2438f8cd890cb015405a92590d9215843ef91a50d663f749938ffa8e1b08947f3815300f207c42e58f9d02aa3e0c955824d019e17142b0805526c23da40d992c524b21c141e487cf0e2208522b3d1bb24a9158e19b8fb6844b219413993ed10ca128c25684af02a601e432c91bf04da09c4133824b00aa193c6fd8f7d1f2a3d8c06781b30b863fac8d28fd700660e9c03086b30fbe1c0438692c503da08442b38563055e0892104c2090169219625781f100aa21942e285cb0ac205541eb8fc51efa3e5419280cf049a0cac14087210f9e1c1496293611ec52196257815303e2172c0aa8f3107ae07c42e581551e2e030c7ca866b10c93cc6257931290cb01fc73282450446219278bcf951efa0c04335866701ae3c6c1a08f0f9cca091411193ac87af19641eb41558cd6020c10c821d018606dc15a415382aa054c78782731e2e3f2a787ced103e23c5c7e58329064a0ab4195937f1e45054e0a9807900aa3cc47bb824b04ce09cc1368f0f1ef24e9c7c880c7005a088c96780889eef07c432c92a507af02147bb83d6a54b3cc4257815503e24aa47e28329064a0ab4195937f1e3549c611083229e2f07c433582ef1e2e3e0a7bbc3ff01853cc60f8866b05de4fac78bc08304da086410e81b70186172c15ac0d70491082636692e100c107c610482b5019e031c0f88ee71c9649242e593dc9e1f3f2c72f84af27653c067c18e57095e0f169248f7c83e30ad406780cd03e23c2c1e292571e1d0f1615a80cd018e393c9248f1b03e24e2c78492c71e52166432c8f131e020bbc1a48cbf1e2e0f141f68ca89e030ad406680c71c9e492478d81f127163c249638f290b32033c78580a504124a9c78982ef1d4a03a47988f01036a08f49524f3180aa00c40d8934d04290ad60f880c10cb20ad48df936127b913fe76b8fd301d20bbc0ae42b5a4e208240f8938b254e05fc06080550cb213fc0cc93c9258e46fc7988f770dd61f8436580b527e64cb41778cc3197e0ad42dc8f289eef05640ad80e905de3b0a798c0c103e206649e4820927164a9c0bf805527de3cc405a43cb87960f4227fc1f1271613fc96380c12792083412c938f24ae3dda27fd2c703e24e3c9e9927104124e2c953817f00aa02d427f9257041a08240f8938b254e05fc02a80b50d961f843b092710cb24f9c8df93e5001e03a41e88ec8a7cb3c3c10481f127164a9c0bf8055016a)))) (q (q (ReplayFast.packedGroup 6 0x1e402a92a51ed206349d8456782b60f0c12681f1062a13fe1398329055a0c9419583cd80aa159a1e1c31504e64d840ad81f102a60c54139870f0b8a158419482ad0b660c0403c815100aa3d3c952923f255a3dda18ac15b02a601d403c80550cb20f2c1e6938b26ba02d436587e10dd61d8427f878d0786165c8df83151f890f0e1e583c28f1b0f349c58f790796056c0a9935d00ea19ac333878d10df4d0c1a08c248f1b4e2c03c82ad260513fe79883cc878701e41e143cd8796056c03a807900aa19644378ed5016a1b2436586cd0fbe1f843e7871d0dd61d8438283cd09fe3d742cb91bf1f8a4b141e88561069215a68d28fc089ff01d476a865905de32fc97484ff25ee3dba27fc3cb00f201d417786591986015496292c309fd0f361e5807900aa21bc76a80b50d9e1efc3c686cb0fc21d8436487df0d66056c0a9807503e219642b48f5d1ef246fc0aa8fc501763a548d28fc100660d2403083cd07420e941ed8fc90812115428584fd1f953a560418561255d15a61e5807900aa21bc76a80b50d9e1efc3c686cd0f9e1b7c03a85691ede3a547e74569879601e402a886f1daa02d436487df0e3a056c03a86590ad24ae479e8ac5258719642da8cbf060e0a022b4c86f0ad23e2295cc083016a1b243ef871d1eee496415681ad2686086c10f827ca55f4964955c1ad043649f610f924c9f9f4f8c7b4486f8796054c03c805510de4f5c05a86c90fbe1acc93e8f5d03663d2c8d28fc1264e3f3a93ec07900aa02d436587e10dd601d41e14f9980aa02d436687cf0e0a1b243ef871d266121be0a981f110de158c7bc486f8796056c03a807900aa18042fa8251016a1b243ef871d05020b549a143cb83160604789415b82a601d40f8865902b60f2c7d0886f0e1e4c1c7b9470f84d605521e5c15b0602054c03c81f100aa16cc1398155065217147b982ad0ac24d847aa92a504aa3e740c68f7682b7054c03a807900aa3e440c5815b1f42097c05a86cb0d9a1b3c3f087cf0f7e1bac38787610dbe1e344378f9927160f2c7b94f999f223e840c580751eaa3e649f18f9c82b73cc40a98f91031601d403c81f100aa37ec05a86cb0fc21bac2b1938d02b521be32c886e9fa708647bc4f9988aa3e62350ced51fa61a82182d23f04aa3d520a9c15306093fde32c82ef0cfe330a182c1f10c0217d4182826524f93dde95c80b49e3f095492a43058cb20c1478f85cb258d3c7e182807900aa3c4c0c085cb1daa02d436687cf1d861b7c991430580ea07c432c86010bea062c18292ab0a12172c28591bf08aa0b549f993431e3e4bcc1598c650b72318a78fc05b1eee3fdc36d8f1f1e521f7c9ac52ab8cb2172c9df8ffd07e64f52182c18b00f2015418285cb1daa02d436687cf0dbe3a54182818b00f201540f880750b963b5405a86c90fbe1bcc32c85090a16016c30085f5044a147416a8ea51d9a4d0c0d54f2f826e069a182c18b00f201542e58ed5016a1b3c3df878d00ea19648df830525560bbc65f8f2f19854aae0f892ab031601d49f152ab9c9e3e0a182c18b00f2015405a86cb0fc21bac03a8304a5471f843b0527b810609840614e4f84c2393a8ddc055016a1b243ef86b300c2001492c4e4f8106086434bc28d01850c1618283c385de056a03ac1f1078601d406280cd019e031c7898f0b1c9e0994957407583e219ac33380750d2e49ec13792a28d2f01d40a9c1f102a219ac33480dd265a3aaa03ac65902a607c4284850b02a2016c95585b323764e3c7e9851d237e4b949618ecd00ea1a5c3788f8d27e603a436093df055a1b6c19087df06564d6637981aa8d2f16cc03c8055016a1b2436687df0f9e1acc37986df0d2e09ac9cb930900ba4d6475a53979e163aec991c0e927bd1a5e0f8805b064a4c8c195869703563c2a9c7d1bb26c707c40a8866b0cd2099406e934d81864cb603f8178a3774aac2d983c30cb246ec963d1bf26594aae0a983c30b2e172c93d92a58b2e09cc0f883250cb2142402d866b0cce1474203834526463b343ff80c2a4f7054c1e1865903e21424285805b1ff63c4c78f81811d8603a49ef927b0db546ee76a8153078601e402a84551d863f240748189025e4a0a7fdc51d1f913fae06e8eaa9fbb19649094fd384a609747aa4fb78b6a329a1e1c1f10c0217d418083c3018a033406780c71e1639d41778e4f00fe3aac9748f1b1e0a32b416a8ea51e523e061598f438b323062755c263018539d678484fb1c9d239e375870f1e850f0e75588e705de062c0a9807900aa0f0c22a8ec91fca03a40978e7491631b7c3e786ed02ad0f0e0a988e7116219640f8850905de0f0c1e483fb195132b6133870c9163239c12b818b02a601e402a80b50d961b343f087cf0dd61c3c36f88b11e863b240748455023204bc7f248b191ce095c03c818b00aa02d436687cf0dbe054c7bb8cad1d2a22c41128ec8995b09c42e28cad27893dde02a8ed708aa03a408c812f1fed32b61319360916319640a981f10a12239c12b80790316015405a86cd0f9e1c1436f86cb0fc21c3c17783010cd6199c74a81b3042a0f1c1128ed711620fec1a08cad18fe0c2c92a4f4b80aa158492c48b184ce22c2112c18b00f20892458c30103e218042fa85cb0e1a0b5476b82b311613d0e1778257031601e42cc93c291cf239c755c1510cd619a49d548e78316) (q (ReplayFast.packedGroup 6 0x1a6c03d807d1ef91a6e03a84bb02b6054c1ec856904d609cc157820d00aa02d436487df0d661c3c2cc93091ec515a632c808103e2059406f802302a601541928329043a0cac15692fd1cbe01ec05a86c90d9a1f7c3e786f30dbe069408b8ea487b3056c0a9830100ea3b9c77a8ee107b20fc41f992a51df50f6603a8ef500fa054c0f88055016a4c343668e751dca1f3c139870525ba0ca20adc15303e24a720a9c07503e219640a98eef0102059401283d900ea054c25d815b1eba4e2c7bc85991e62165a1e6c055016a015436687cf0dbe4f4408b415b82a63b0c0ad81831e25056e0ad815300ea3b0c7778659010207c40b280ed1d1a049c73e83b70d661f7c36d80df00aa04620a9c659237e01d425d8153079a4e2c2b48153079a4e2c73a8659010207c40b280ed01be056c73e807509760abc9e5805500b619ac333869b24863b247488f7d024e01ec35080b5277e16e47f383410de211541968147139d1a8602a92808d37054c1e6938b1cea196404081f102ca03b406f815b1cfa01d425d82af2796015402d866b0cce01f41eb869b016a0fc41f983c91d3a3ff4093845506823ca40a3832d138d1a6e03a84bb27160f5c02a86cd0f9e1b7c34d85990dc11a6e36687cf0dbe015443743cd9e2e056c0a98ed51cd6196404081f102ca03b473e8fbd02a63b540ad8e6b00ea12ec34d83cd0ace0fcc1e486a0879b4ca403e8659010207c40b280ed01be39f402a80b50d9a1f3c36f83cd00fa015493e43cd80aa3aec74383cd1ea91a6e32c808103e2059407680df1d2a1a6a735c0751dfa39d47738ef51dc201f41f98865019e020c03a8055016a1b343e787051d420acc95581ec90df4f8474e46e1a7c23a121ebc3d71dad0abe7ca8f730b323e820a9cf311e2e056c0a9808103e239f432c816501da39ac13680df1bf601541578f4f1d5e3a047b1807b024e046437087bf0d9e21bc05a42af8cb207c474b850902b6054c0408165004a0abc200839e855f19640f8815b02a6020473e816501da39ac13680df1bf601542b082af258a01ec0d987091e961e3c371886f1d923be6159812090df18042fa82d502b601d425d866b0cce0f244374e9782b6054c04081f11cfa19640b280ed1cd609b46fd80551d2e3d3c9e78eaf1d023da403d81271fe2492a74bc15b02a602040f88e7d0cb205940768e6b04da00946fd82af1df23a5c7c64ef98bea17fc1cf83b308bd3a5e0d9807b00aa15847a592c507e21c247688e970f1e0acc09392b69cd707c46f7c0c30cd619a47e042af9d0a3cf475a41539bf601d47738ef51dc2033c0a984551d423be40c78e6a82a701d40f885631dca06cc25d85930b3601f477380cf1bde015432c864f02a63bec9309259016a3e6436687cf0e0a493492a820b0c4e0abc66184ab895612848c44fc181ae05f27decf631f1b3b247488f3d8566049c9354f17831e06147524e7d819a033c785470f8cb202040f8816501da3a1475a870f1e9d21960c28eda8e1f049c1db415b80ea12ec0f886590b961c3c777859701020594012815b0b320f661ec8fc482b71c3c0ad82611ef11c3e2e581f110ca4e2c13183150e1d219632c91bf0b963b5403a84bb03e2015432c8e7d0102059418a80df01da098434d8f170b323d8c7648e9103660acc093811d0dc21efc383886503e93c5e7be8eb5031e3a5234dc0551dae3e247b7818f05661a6c37087bf0e0e495274ac659010207c40b280ed01be01d425d805500fa0fcc2cc8f4f1d0a3ad409382b3022e1b843df86cf016a03347844e7d83e2393c73a43158cd619a432c83149ceb01d49ed4e5f9d6a4dfc784470f80ea12ec0f88efd0e3e49b234dc0551dae3a741e68f6e8ad3063c76b8ec907af166475a43cd85664c021e1c25b1e9d0c56040816501da030c06a817c82b701d40f886591dde3de404092b502c9054e0c781931da101d60a980cd019e3c2c9b1831500ea054c063815b0cb20f0c72f859724924c1c7e243c38cb201d474a831582a6033c0668f0b02a6031c0668e7482b7054c067807503e219642e583151d2a3e420a9c07503e2054c0ad80b307860f3410680070ace1c3c34d93ee879b0f0c0ad815303e219ac33385b304e60c94194832b055a15a41eb8fbd060202cc9528e7d079a3fc47b44e7d9f2a0fc47ce456984e616cc18081f10ac60f5c7be83f1254a3e0a1e1c15b02a601d433586590cce0f0c2b485671cfa0bbc65f8cc30b720d04794832d190539f60ad85690cb24b1a2b4cf310786056c05880b300aa016c73e93a71eba3f2c78984551d863b3407493df0db61b843ef87bf0d661c1c02e92c5006615842b44e9585de29a273ec3c305de01d432c8a68984b19ac30085f50cce0d043c6c2d50ec34d0c61243c382b6054c03a866b0cb218042fa86670786159c35083f327de020c9a883410de246fc16a8fc50dd70cb461246a18cd61964333859706823ca41968a7c8acf3e347d043c382b6054c0f885631ef24c4c1f88f171f050c562b18f7282b7054c03a815b062a0f0c10680070d42159c34dc05500b619645348ac5158216d410585992631159e0a983150786001c350820d00ea01e40a881f100aa19643878f4f158a2b042da93131cfa1a6c05a43c3862a054c0f8866b0cce09cc19283291f7a0c54139815303e2056c1e1824d0ace0c9419585b30602) (ReplayFast.packedGroup 6 0x3dbc176c059249d0abe30085f505aa1d842588f551bee3e849d2822526664634157809b181d0abe183809b189908963b084a90962193c1769338842318042fa82d50cce19ac1a08dfb042208947828f091e523a9415983c2844b1d840c58079065a034499c83c907ae015c05a86cf0f7e1d2c1578599044a3d3a157c18b1ede3e24159931084230abc9c6939c83e7199c33580a30682159c25541a9814604646fd818b00f201d432c81f31c623d8c7ca8fef1e36016419680d103523f9c9ec80870a12491c37c87bf0d9e488c05a41a980ea38c478d818b00f219ac33493bf016a1b243ef86f3259a05e40d481a501a6144409191ad1fc907ce051811900ea07cc2b393d90422488470842ed8b2a162c60582ed185d08466fd818b00f2196419680d104223dbc9798509248e1be43df86cf016a015c757421181a20cb40c580790cb2016433d83f3042202d233dc05901a20cb40c586590a12491c37b87cf0dbe3b5c0748ef88acf199c33580a3068204649ec922100ea19647208e11235238e4196867f1a2107ce6fd80751c423d547858567244207ca106c0d30ad507ce72c80c90cf5046e041866b2512086208cc0a30232020c136821d035a00642b180b90b8a046c2b580751c3238449738059065a4eda08dc561035a00646fd818b00ea38847aa8ebb274a016407481f50e120ed43c7806d0dc6048c08d4119823202e4051866b0c0217d4333834105aa4f640f982ef041a16de020856b876a01ba106c0751c3238847088e09065a0acc60541f39bf63dcc7a78f091d6a016419680d1056607ca08cc0a3041a3df417780751c623e5433586590cce0d0478d832d0ad6034c02081190a12100403741198cb2320c64780751c6219a43338fe709ea321408c85248ad73df47ca866b1e1d08360518dfb031601e433586590cce0d041068f4f1eaa3c14177832d01a2230c6458c83079212bc05a8f6904231b2428487df0a161bcc0d4420d8cce19ac05183411bf601e432c8059041a14249ec80d70ad60bbc0d986a10d9601042db86cd0cfa1b6434d827b04221c443e787051caa07b236cc2251d491b361968c8b078e31fc1fb806e8d9701d432c8e1125ce0cb46458c830792089470446a1814601641068dfb0cce19ac1a086590a1215ac1778f0b0b6e19f433d869b033e4e8475d469b99160f1c1fd8c7e8cfb18042fa83c919160b54999467b844a3aea2b5c6590a12142c333866b068237ec7b98f09065a03442db867b19160f242b5467b831601e430085f503521be43df86cf016a0f2416a933485d71b3c05a420d80b2199c33580a3068237ec0c5807927b2083417784ab184a12bc791832d01a2322c1e480b50d9e1efc3a582eb262116de30085f50f1912ae30085f51f3a12bc3c6420d810e199c33583410c0217d47b98f091e0207c616a86ea8233120c23f806c8147028c05e80c102fe04647778ef51dc201f402c825b0b964f6c77e938709f6086410e83f31dba392c10f8019006e07c40ad80c91db507c603a8e0d07be468477941198232028c05c820c8233028c06080bd0c0217d42e581191ec60b5476482b309563fbc2fe85f505de307460c85b50afa305a08cc66b0cd20f2c05186010bea0b542e580b9023207c227fc0750cd619a472091a91c723fdc1e58e1c89573df410c828b2752292a1ecc659183230441e38c0e879713ec0bc43c385de3d0a0f8c0751c3a0bbc0f840a39c9e028a176c2ed0cf646220add2cf0119028e05183cb10ca3bba051d2a700ea172c9ed815b01460c5671480d9041b01d47148119876a4b3403740a38c0217d416a80a305de04647b18ec91fde01640d980e90566307460c85b5277207d208cc2ef0c0217d416a80a30cb2083408c8cbf07ae16641598f6e82330bbc0f8820d05d6115418a8f6f1d5e3d9c473805701d21f8436e8119025a3c1218ac0d900b20acc76b93f311ce1f8436580b51d4a0ed4064806f00823922175c4af25520acc7b4420d85de22b460c83d701d222c409041f180ea38647048f811c81056e2e593db014601d470e8f791efa3d3c75a8f8901b20fcc11283b51e12032472b804100dd054e33e82eb0955028e051825704aa3d72051c3c31ef101d60a9807503e209bc19482c5064a19ac33383450146054c03a81f10629028e0a983d900eb19648df815303e21964051808102ca008c95080a302a6056c03a820c860b1efc36c4075860a01d425d931b0b324c720adc15303e2056c18085b304e60c94194832b055a4a9432c808103e2059406f830509fe4dfc0c88f2289ff3a940c38ed08147056c18280a3015e054c03a81f100aa3b8477384ff010607a4135821d043e0c9419481ad24b913fe03a8305014602bc0a981f11cea13fc7724305a5d2054c18281f104de0ca416283250cd6199c2db834503e2054c18ac26f062916de0a9830507b307c41378329058a01d4775430582a618042fa830507b239f42b4d37524ee4e8a1ecc0cd00ea3b6a182c15303e2196430085f507b2092c192832906560ab42b4808102ca0b4401180df066e08741828e5e8ad3054c0f8824b064a01d4770824f266e3b9a1ecc15303e219641ec808102ca008c950856902b6054c03a84bb00aa016c34d820d055e0fcc2db85b9262629d410592d28d370f6404081f102a6208c1398dee8ad30f640a9856904d6))) (q (ReplayFast.packedGroup 6 0x1d4708458b80ea38222b4c0751c01159e03a8e0c8ab301d471e44ffa70a0172255c6b70f9e1c8414043d98f8a1c6a1dbc0cf076d05d617d824082e705d433b817287af12148d743cb84a20344196827c8687062c02c82b326f10cee284841909990ac695b82118f1e1d320f8c25b00b2062c98881f124a9083612d818b05de495418c81f18e0a1f3c3a44165868619c419d40b5814618042fa8569016a4f64051884f04ca0ca427d8041033248ec03783bf264102d605a85f50c020b420a9c045238502d60518265066e0c9405c866b0cd202d410893d8816b02d40518265066e0c940cc80752352196456040b58cd619a41e580b482371f7c37440b5816a4f640518265066e0c9405c82b0816b01d41ec40a3816a3eb405a8fa50146046c05a84fb02ca0f5c0a886010bea0b3c25d86670cd60cf4040866903e24e2c0a99217018202e40cb81fd00d606d4120809d02fa04fc990415387ae008c07681fd0ab2052405d815282cb028c1eb80b502ca02e4037806b041a059c2b3420d8cd246841f7416581460f5c05a80810cd619a432c816501da05f42ac814901a6054e1df806e806f01dc065822b006e022205ac0a300ea12ac08d80a300ea02d47188f951e3613fc068832d1d923a4407080751c62156409180571e364c749a240b5823602d49c586670cd60d04051815309fe028c08d86670cd60d049c5815307ae19ac334820c82a701d471092e71c1238440c7832d02a63814070812500ea382402b934482a701d470e8e211bda19ac32c864f02ce03b47008245242e088c99d8b29032e2cd458685930b36054c71c40b5814601d405a84ab9c520f5c27f866900ea38a4335820d841a05f205ac0a30c0217d416a86670cd6046c1a080750cd217b42ff80b51c623d8c7ca8f1b1d920f5c27f82b3065a1564748814308923f94611843123423f5a05ac0a3023618042fa82d50cce19ac1a080b509fe15640a185ed0955069637981a48ab30f5c33586690ee513fe076813d2536485a05ac76102a212ec1e4807d1bf60f0c03a8e2125ce3824708818f065a02d436487df0de64a4416f44b181c2049408b411b8236028c2588fa500ea38a41eb80d900d6098c0a184ff0fc63f2a258c11b2716028c0a8866b0c0217d43338559067e0b3c9b784bb10a24d2c12384b10032059c06a930b00de159e1df81488ab3046c05181510bea17fc2ac84bb2696006401192170172065c258934f00d512c608d938b0961156608d82630ab2036405183d700d6050c2fa85ff09fe117a2acc2ad0236098c9c580a300ea38c47088e091c3a01f40c2805704ae172c72083f30b3213fc71c867f0ab24dbc693821f0b7e1ef43e087c30f9e1e3c3a786df0da21c5405a8213033e003408b45598b320fcc12b80751c12015c708818500fa0b5c2ac8a0f016a04940648e0502ce380227fc08109fd156636787bf0e96095c03a8e11030a0ab4040832b062e19fc71c84ff832e1c3227dc0751c4912c603a8e3107b338742cc85cb1c81046e051811b1f8a01d471483d701b219ac334806b07b213ec0be813d1f490f660a884bb1ef216642e5859683e312c43b0411b814618042fa82d503e20f5c06c8151097619ac334806f00d6046c27d817d25e204f43b083f909fd046e05186010bea0b542e5866b0cce0f6419f81f101b20f5c037815109760fe408d43d780860f5a08dc11b1f590f660f880d907b204f42b583d78cd619a499f411b8ec20f5c1e3811b05663d3c2cc8f6e89ff3eb4258c3c71d7e046c1598f588237046c61044ab8c8a0b821ecc0d90cd619a4035925f008605f21e1c05700b23aba0f8c1510976020403a86591c3238c47088e0900b2096c03e81850566172c72083f30b323874994938709f6098410e821f1c2a380401180c9006e056c90b83c7032e319433f8e388147028c9c581f11e624f6a0f8c66703e2028c18acf310b9d0bb60da81e483e3028c03a826303e20bb418a8e2885db07c4051826300ea0bb418a8e3085db172c0f880a304c60bb418ac0d90cd20ed403780150082011c38683ef0a0a1022176d38b27d2098c03a85ed0bfa390470e83f30b320bbc47387e10f7616f471e856103fe46940da8e2d0ab238542a58cce856319ac3348211a47a497a0f8c075062a172c27f866b0cd205e408cc0d90b6d028e08c8ef501463bbc6fd8ee70cd6199c1a08edb1dde3b8425d86010bea08441e481f0842301f4068818500b20842157c083230d084605a86c90fbe1c749204155808e467208cc11901463f149718f911e2603447ae824f00b201d4714815501b60ed40f98f37035e084405e80c10b8a15840f787010fbe1c7413f821f04423f4a112c26d0b89084606881810cb214242858ffb1d8603a4096924483e7011403741559e26060403c8fcb07e207cc136819b02a907ce03a8e2901b63e440688059049e4c3c0d4c0450ad5046e1ec83071899046608c80a31bf6062c03c866b0c0217d43338341035202f4060811b1ec63e547f78f1b00b20cb406882d51d924ce41598c0b185e0bbc2dc8f7d2782493a08dc1a9018202f4333866b01460d0408c86010bea07cc27882d50422086408d82af1e0a37c47948ea505664ea411242af843e18042fa82d50ec212a42588dfb031601e432782af065a034499c83c9078616542c582ed1bea3abc15882248787) (q (ReplayFast.packedGroup 6 0x18d41674f9189e213227c6cf6f08693e261ae84469f0318d423e845e9efb0dfc8e44f798a7200a27bbc4111ee713b422344b789ea12da7b7c7690fb6477a7b4c07900fa3bac20687811ecf1dd421a4f638bce0be27aec5ab0b453d5630e91de9e9f09ac1924f4b8fa6477a7a1c6910cf13cf631f84350bb2477a79bc11108993cc629c853700513ca6232843501f205f2791c41909911a5e14286969dd7134c7754f1fa6a60cc278dc4770a493c5e08684489e2705040bb4f0f8cca17548ef4f0ba68e18ea784c74f0f053c1614a82f8892312448fc4f0184da085e0db82169dfb01f403d8eee9df74d1c8ef4ef98f023bd631f91de9de7101c0614eef8a56168a775c40d09713b9e135932a9dcb01f41f9876e9dc3005c0ef409389de024c17e934c9dbb013c0f24edb806a015c064808909621afe05086be8627094419683129daf185c0f24ed58066033c1d380609da313a40be46f581121bd40d34ec9865a061427f4ec3831e0acc08b4ebf8832137428184c69d774b2437147ef84421fba75ac3bf00e515de2b985770c113abe29f860886b30d641abc3570c113a9693381ee86870acc1a1926f03d93a860898e9d89da05e274bc411088d1f563ea82149d2b10342594e91835e4cf493381ec9d1b0cdc1484e8780be3a169bd808a8b93172433c4e8181b239d273ec337063d39d602192729cd74af408f4e5f89a21b7a72cc2670521395627586789c9f0bbc12b811b262e393c00682149c9f0bbc0c581569c97173433c4e4984ca06643864e418332303a71ec4790e73104439c4e3985fe091a71ac1a701161bd696f86f49c630d4c1c94e2d8e9e0f82714c4db0cc9389612785650b79388636b86c29c3b0a541794e19877a01c270ac6b31c230284610423f847e19e2706c34d071d382601383909c0b1ae437c81a686730ce433c4e01a6b64be26fdc24f0aca46f40f74df784e6173a6fac431020137c63b792749bdf4be49cf81589bdb1c142df4c83860a1a7a178c2f1231131fe0dd81e698cb499c36c4c2f8c2a0b8a612c5e90e4d30860c480e925f1303e13980c2981700d404447ed849a1fb2473d1b50aa5230e1be9191239122c636c926f0da122b6195831e90df035c1f6809c90cb0d341c947f3a57a4be23f7c24d03621fb695882128fd719943ab833086a70d4c1a886088fd3017493486d08fcf01743f2c6b301424be23f1c7330e4d1f863b685148fbf1d8437547d7a5be02223e7c707236e04823e6c12b0da11f2e31a82d485a74af409042cb859617ec16947c7805a02223e2c0e902411f0e1fa93ae831b0634942415b80ee056a3e0c05924b11efe02c93b68f7b01647bb47bb8ca24b6a3dcc183253d1ece8d8845e841b016410647ad80f64dda3d5c25124810f4603e83d08f53194496c47a780ee4df23d0c65122f51e7e30a91ae8c97185432544b1830612c23cdc18327bd1b060c186c0895b01dc25647998cae4bba3cbc65725fd1e3e03a91a88f1b013c0ef47858ca247ca030c05500c1017602a805c80c70154031405f80aa017a2d2c6530b49168632985a08b47194c2d1459f8ca6167a2cec6530b3912de32a84b68967195425945518c1e15422a9c60f0aa5055e03c815683db01640f6408d80ee0232047c077011d084e03d821282b301e40ac415d80f20572044c07701110f3e03e83ce83eb01640fa41ef80b207ba090c0570241047602b811c823f015c08f411780ae045a045c07701150aa630982a8854f184c15342ab8c260aaa21bc611086d10ee308843a8873184421c44358c2210d2152c6130549085603d82148c7b183431e46818ca21a02179c65705e512e632a84b8896b195425a42f98cae0be217bc65705ed0bd632b82f48c83183432044338c2210ca341c6510d051a1e32886868aab183c2aa454d8c1e15322a7c60f0a9d0f5e30a83d68ef31f5c3e547378fae1cda3b9c7d70f3d1ba63f386e88ecf1f9c3b347178fce1c5a36bc7cf0dad18a63ef86288a671f7c299476f8fbe4eea34ac7df0d291d663ef87b88eaf1d643ab47458eb21d12398c7590e611db63cc87968ed71e643c247698f321de23b0c7990ed51d7e3cc875e8ebb1f143d9475b8f8a1e9a3a7c7c50ed11d363e287a08bd31fcc2f4474b8fe61eb2207c74f081d1c6e3a787c28e1f1d3c3d547098e9e1d72382c78f0f811c063c787a88dff1e3c37f46a78f7e1a9a37cc7bf0df11a663f086988df71f843ad46f18fc21bea332c7ef0cc91bae3f686648dd31f9433246e18fd6199236fc7e90cc918a63e686288bd31f1c2f445338f3614ca207c76f081d1a9e3b6840e80271a9c00946a38d46004a34fc69f00251a6634c80128d2b1a5400944ff819a015427f46db84d6087236cc0591e3d1b46074805724a51b3e069925e8d9b184c99746cb8c5a4832364c08323951ade04191c4813b01fc04e455b8c2e156a1eac08507a90876041821c842f020c10b42198106086210dc0830435112630c84488993196426444cb8cb2132a266c6590999131e32c84c68abf185c2af455d8c2e1572227c619089d112e30c844a888f1864223444d8c321132323c6150c8d192630a8648816b0f0405a46a180ea4b0234dc62b23f1147e022851e8cfb01d471c467b80ea38d2327c0751c61191603a8e2c8b6f01d4710459b80ea38722cbc0751c31165603a8e148b27) (ReplayFast.packedGroup 6 0x1b270cc0471c311d9605d85c48983130490a43cf879e16f438287648f8b06243e253d3898647029e7c25503e94f2e0c781209bdf062407481251bdd1c5610987150e3616f29e4c1a1278f3c7c32053c585fe05e476880ed24294f0e3a58726a783054417a49af935e15fc4d653bf8fa61e742a653bd8b620f829ddc411277318d430453ad8b5a4eb28dcc69323714ede0218070872f0d9c1cb84370bc6179c2a9935b054d0e5e3bb877b0e9a1cc41cb53b386ce4ec6295854ca75f17642ed9320a75b0d942c2854ca757187431d53a98bc610ac2a953a782f205dc024809ca74b14d48e447618ec21e8a8bdc55b2392014c8bd53a38dc21d3c1f244b389a213d425953a185fe026c122539f86e60e0c014539d86160cc29cbc48f1fed4e3e309933ea6fb4c0c04952d98d1a191a752d1d1054922de37485df0869215e75280608127024c41848078ca6237a049d34f0126215c96d8085010622dc43e8807263224cc96c891726fa254296cc4eb25b14e36313852d2311201e04988b7127e201c491887d12a2255c9c2c4d70c224e0e14c830f25f94c8e34885ce917f08ac83548b98b524c8a45bc8570d1a22d631686469127138c26548078126215c45f934f100e22dc430c4e325d1201e34686cb10c222d417e88b90d1a02dc962864d100e121444988bd89de1022449c61109a222f432b807f010205ec07c8ffb266121b6240864c81274b6c4368893269e22e49958092a6fb082c1e39132a6a31da4219489390da4b6c449932b89da4b6617e937c91274b6428580938532183432b80bf017a01fc04082fd02f205cc04984cf09c603e444982a70e62199448ac5b112294b66285860d0cae01fc04088bd05fa4b2496c88b509ae1bac3b4817902e6138c07c932aa5930bf474ec07f01023a72436c861259221b2438c48708bd21b6436862105fa4d3c4388874a593218403f808126a213b4964535189da200c306807f01020bf49a7817b10ea03e48cb885d26731f4c3948df8a5930bf4086817a90af4ce442b92c926064d429bec6191e854de615393778e621f748ef535190c2188417e934f26a221d4436887189ae11948ef87d30d0a01fc040817902e6138c07c932f10e14dbe2d4887aa6c701fc00a8083003e079412353618916111a9aec54f26b71d34396530385f64c0a9acc293054d4b269648830a6a301fc04084ed02f60434172534f85fa4b4a9a6c0f902f53fbe2728fee8d8f0fcc3635345a3a21b32964d3392592215a9a1c60d061e1e8299fd1b30d994cee3e987290d994cd6295854ea5b702fc05e80850652028a79ec4d70c1a119437586df0ed23cf248ac5ab12294b2617e80bf017a01fc04082e525a605cc0bc809301f2043426784e3112637e439787310ed24b2496d8909265e2432964c6570c1a4cd2449c6570c1a226c4468893113216c4964533985ba0bf47505337878e167299ac5b10cc94cce1e384b2a663119c997c40d08694cae21a840d116d168610585a0a633021404084df26314c9e26c86dea64714ac10583c70b454c8621a931d854e4c6e398877a9d4301fc00e801501023a840b9531988261332989c07f0106091a988c02d00b94c3e76b8246a61b1d743a0530b8dc21d342a65309848e4c1e00a801f03c94c0e03f808327054c0632b86e8a5ff21742d588a2a5fb195c95352f78c424bda8e9d1d30fed4bce97982baa5871cc496152f78576477c979c6af0fb922f62d588bca5e30a548f052ef89ea12d2974c08501024b9620c84cca5bb188414c82a70fc60aea96dc90f08ca242296cc8b508ca22e2969c07f010213a40bc52cf8c420a6418191eea59b0bec1458344a59311942068f679ece1b7a963cffb08654b1631684890d1a1922961c7dd0c794b0613481bd03fd4aee1d392b98a962a4a95ad3cd256349a408b52af84c648ca955c04d01394aa65588a9d06ca2a32118c6130e521ba411882aaa43f19442d585b5243d4a9e2d5820b24324bb417941c38386071430452a580f6093427c52a185fe461a94fc3d524261384791529d80fa0fc43b7419384b6064c965529b825e047a948c6230d051fc63f887d0a513460c31e52838a56154a940d04b025e40d215fc2df0c910ade15b85db057d49f60278112a4ef15e4102527584ca0a42939c40d231937d601e8df48b7f16642df526d810609ac061526784de07f236ac3a508621b5402f526181c203a481b46d58daa04023ebc7d70d69497e02b9282a4bb14ec3198608a4b3060c95d811e863f0654135831ea4ab11dc23f838ea4a7035404e5249a3a21d52923c30f22ea45e48f4524589de026c0be524384ca0ca2920ce49068948f628b876d0ff1488e24c920d89d214928f9c68d0cf1472e2728678a38b139422351bd8c5e1a2432351afa3920d7421951ad8826111a8cec615233946a61aa839ea343026c1244397855217942a9438d871a006c1cb519d8d1219e28c3c0d7013945ee1a7838e9ffb0a4c39882a49ff71da43754ff789be104c2244efd8b4e3bf27f8c6850f3a15342f1843287c7136c1b483e29fdf104423b84489fcf104c2264fe5860e0bda7ebc5ab24321d2c2d04fd386fe3f3e208844a9f970dfc2274fc985260c2c15d4fc58dc21d742d143518c06156c8e4805306a20e3a7e0c41108913ef61c2855c9f431cfc7ced1d11bf13e6634786789f2b))))) (q (q (q (ReplayFast.packedGroup 6 0x19942ef8438aaaf16b49df55558c263bea7fdcffb0875554e1aa83d4aaa329045238a430b6a4a42aa7c5a70dd15536329852b0b4e46d42a7540985265022aa5c5350c621822aa4c58315a1551ea0c91deaa8b021420b844708920d3caa1c109005148169028640aa831dcc941553faa7e351c23a89faaa7f11bc23989d89e6f13ac1c38f369deb1cfc30e8ef4aa7b0bec8f94f8988c23e225fec60d0c1e2ff2a9dc30329cd54e618594e6aa6f00949095509818254229a6d215269954d60ca8324aa67036c0374f0582a23c12a98c0250036044aa97c4651e5219026dec5b51b7954b607c82a6aa570a4c154552981fa0a9aa93c0fd0d593bbe2d38eeeaa4b0ba479955238c4a0c2c34155218c4218f2a8fc0f902a205eaa8ec35b24253ca627787d30d0a3ca2a7fc6530a5a187c3e494feaa3711a46a25519a3ca3872978c61325e15386329852d0c465382a8bc307104254568eb8e1ca3b7476c77555138ed21e8aa88cdf9240a2082a87c26d2a115436909950b86b60d3c8e441c5838a06dc2ad5509843a009c9094ef98c3a119477c84b2a9cb53943fb4d4988ca11a46a45507a3ce1a0aa82c37d2749540e8ef94cd8fa61ca434294cc886b179c21a550186ba1572a6dc65129b553fe3e9863ca95f1874a5787b0a9fb1f4c320542d8dd21b7c3e991d1285a18f2a7dcffb087153e68e882aaa83350643e944b3881a12caa7bc41d0c1147662068eeb23b210caa7ac41d01ed53ce12f815aa9e3006c0f254ef851209228f9c61523e553b678291e50d995386a7085a4a9d71fc48ef45a58a5a16d42d24f8d8c3a3e32a74c731054d50aea159174a9cf3c7c8ba54e58c7e2082a71d1d1054d53863bc87b0a9bf18343088be4a9bb071c15554db8dd253663e98820a4b3015c92c4fc58ca63f12a6bc3070f31535632886e90fa64eaaa69c46308ca3542a68c46308ca3562a67c7d30c75532e21d931b0555333630794ca998f331c2da8ccca997194c2d394caa99b10d42f382a6a99714ac7e254c98ca2531e30e8efaa68f4d1c32054c585c23ebaa61c46308ca2f22a60c651297f194c603499b88ca119c4cd43cf87e60f3a9e2c4e927894f2623993c8a48f189492346f581921bd29dfc57f277d064e02c81929e5f0334797434384b60d0aa4dc5a729354cc62699330a767169c9d953bb8c324eea25bc4d1096d1eb612b87ac8f5703443d547a7805a1e9a3d0c60d0f414d862729360a913065ca4452cd8d224b32941c5a7250549de1389276a97b0c2c3c24f6989a63da2258c057096112b606384aca57f01e432c807d257d465e30691968983065c260486d8d1621b29b7c5b126dd201e32b8806a58b0b7496254bb88f23a5aa5cc07900f63c12a5bc6510dc152d63288655126952ce30986570dc152c60e78234a95f18fc31e54ad8ca63f5aa55c48b08264712a54c023002e0792a53c1b50401529615285e70865506e095941aa94749a402f54a1826200bc76443cb84420f2aa4fc1990a114f3e0d993cea93b45748b285992269526e1b49282a933139422454978c6a0b42a4ac36906ce2a2aa46c02d2919130607a84c0a927104c26454918c120d4ca47c53d005148ae30e922b0d011b260de86c8a91b031c3eb805ca91703d42629214a913130c284548789d20bfc7cc548584c607faa41c5ad0a994efe30f8529277e18f2a40c293231151fe294857f0c7a1f4c3ce87c90cb61532a3ec4ef02f951ee276844ca8f3134c2068432a8ef1f4ca34c4d3081a51a2a3ac68122f2477aa39c1af27b551c607c8feea8df077c2ae546d89de0fba700c1a703060384700546b855a0c7aa34c6850865519e07c81728dff1bfc0eb54658306518e07092f8a8c3064497c545f8322045aa2ac4ed28a951760c7941aa8b70c1ca1c45238a42148aa2cc0350192022a710c03501923882a2bc60308995156208844ca047093c81145238a4619e2811c255204538160668e04a8a713bc226545185661b02702c12b1c09513e3ec8640a89b1a1421b544b84ba056aa24c20b22e1511e39882aaa88b18f490282a6a887033c12794418ede497c359800300b950fe0d987c09c0b381402e543da6b61552a1dc56527ad4b5612a92d4a8731fc44105437a60a07baa1ac411238950ce9619358a4e349c42cd40b5816a193aa18c4d3265d4dde9bb8df8a85f13ac74b542d8bb60a9aa15c7d328531ca49ac54278fa61a1421d54258c5a120434591d4a84714ac2d3854ea84314d42ad475f8ebe1f6aa0fcee50d655076294854ca837096c6fe54198e520aaaa0bc4eb1f815056016924aa827185c33c5411a77e1902a07c61d0d0150360a084450939502e1839208a50b062494254098fa6501e39482a4a6734ce43205405839e16bc2aa54038d224732710c08b1c420402a00c4d70a2d4ffe34488b4a7fb0db437d86b4a7f713443dd53f98c5e0b6496c53f781fa10ea8eec62d23b9309661282a4a7eb4d6c15253f3a4fe09fa9f8c62d23f14fbe34683d6a7db40ac0969010a7d70494808509fa13e04ac0989092a13f427c09390b88f9f1f3c0fa53e986161e149f3c32f27cb1d5c3fd47e18ff213643f0524585fe49129f1c4e30cf14f8698d8df8a7bf47b4219530f8cea4c3a189c18506254f76934811ea7b7093c3e051ef8312062c8f753d989c605f29ebc1af04ba07ba9eac04101a6) (q (ReplayFast.packedGroup 6 0x167aa7cc1cf29f208d2ae2c6532b895ade26b84d117b95ad60e793f526695ace8f896b1a4920a9ab57d35b0aa526668f58998ad5b0f1c1f056ab8342260224dc49b23f12dd65a48b74aa9b183caa656a98a12117ab53c1772d4b05e4b51c04902255a8607e94caa63b0a4c98e569fa3925a7602981dead37477c8bc8682ad3311c469f56978c1a5322b4ac68907ad128625094aeaca3118cb28569386c6118c8f69478ad2301340bd531d81fa4c74998568f89c64672b46c363258d5a2e9cf91c8a44f014c913838ead1313bc8ce568789b2135c5e648b78ca2194c6f5479389ae14543c98685116d5a1637487f50d0d5a0e20c8608ad03194c374567f89e21452b3ec0fd266159e6b1494c89adb11b4ad54d5f9ada357ab28c40d06c659e4a3c83c70d0a59448fe567b88c659e61b1843307c21d3c3bb4f6f8c423dba581cb030b6216a45854b03989616ac5814f6f9ede51e2b26c36328f11e563ca91deaad755ac2d885a916b155ae6b385ab16852bdeab5964d15ed59de5a0858316fd59d600c8027071d59ce32a86531b6d357eb3984d909a2357ab39cd6109aa3642a34d4692c5159c62ec92c69df30f1c77c56238ca6588a787cf0f0e620a942f085db1df558a6b1485a90b562d12977c40d25dd2dbe5b785a90b562d1a5b7cd7b0b622dbab37cab30b062a32b36c4f51651598eb3189deacd71194234846d13ad59a629c81deaccf013c0bd566589de006c04b83892c89598e233846b1a9559866d2846f1a81597e63684631879597614986210571596e26b84d31b715956b2a8cfeacb3187c60156579b7210346d154c3a9862f245fc846317c9530eb2b94c308de2efab2bcbc308d22f7ab2ac46f19bd34266288469186d27d626b84d31a11277e50089df08c627d28ecc4d323b1594e30e86210c3e31dab28cc0709ea2fbab27c6550ca62fba9a3c60d268d59362d88bd6ac9713642688bcea3c3184c8f056498caa194c6314f0f8fba3c3ab23c4d909a2310ab22d21307dd590e26a8b46a4cb040493281a6a2fb48643be917cac830e14b1fc34f07a958f630e9378ac771f7c9de5639ac7216a42d58b50ac732e0c2d88d8cac6f463469b563588e611bcb19d1eb13c158c630984d9299158be239846f23d62772b16d62d0b5216ac5a7562d970216c46c5562b89da0434249844eac532d942d88d70aa5b102c2f3952cac4f13b4afcc4112bf1537607c94dc8943160c41094db0fa245dc25095b6a7cf548c18593e6aa5b54b4226562582a212e2a7cd4f90e31588e32886551b9158863109554ab6b1954ada561f8dd258763a98332ac3714d42ae5619a77e2deab0bc22b055558561a783d2ac2718743108c789b7736ec2ea85e126f1584630f8f0aac1f2084b06d1850fa61794a03560b8bb64fd2a0cd4190c81582626c84d11ae1581e230960581f23f02b01c5af277d58062d78d80abff13642688d6eabfb11ec34d55fb839e288aafcc47b088d57de13185ceabeb57d426a84d11af957d66dc84d91ae536060e78d80abe718cc29e8608a9c7073c5154be997a213545f44dbb8c1a538a6bacdbb09a213646ba55f198ce134462f55ef8c1a3bea6ddcd7f09aa36eaaf6d5ed19e2135468455ed89a213646774db59aee13546da55eb8b0a29daaf4c1cf1441579e2d58b609e17183478555e586ba4a22af1d1830c7552be2c194af2ad9578607c9358a9c7555436f85db29c5577e30e861f1b11564eac99282abbb18c4a4855a78b4e569a9aed35d0555281e23e8a06a8e70344a39451386165774289850d06624f943c255dd861645d4a9c87d10a1e576e8bb8784abb3374c26c8d84abaf014c027844c9b03184c6c04d659b2a13546b2525b8b6a55b492d9290abab366c26a8d6aaba716a42d38d6296a72d4c2688b54aba3184c37455cf839e2ac2355c6ab0c7957363ca93aaa513169c94493b0ab9716bc3745351a6a21e8aae4c1cf1431571e26984db1add57168da93b0ab87134c26d8bceab631cc4ad855c18b5a0da496355bf8fea56daadec4d309b635d2addc053072556e630f9554ab6f16d43118680ab6b10349634f4b85261f247a555b386d23fc2ad8c5db054956be26984d717d135b626984db09ae35b2ad6c4d309ae36eaad5c0fd2a0556a61fd91c0ab4f16ac596443ba63a10eaad2c0192695568e26d86e0ab3f194c308959eab43071caca559f8b3a1ec43ae91d10ef21b8421482a6ab3b16bc0e793258a52187c992559b8526189c2f455998b4e16ac579559788ca2fdaacac55f0ab60e247bc5593a6b60aaaac8c6510c3a5552ac7c63305a15636293958b838e156aac4c4890f3d480e90185ceab0f18148e452c78c224b1aac2c1cf2b0750248ba55818c6a117aab0cc090b6a30025ddd561177555fe2c293b295eb2bd457d557d86b60f52abdc49523f1556e30f955aaaf31194aaa5577839e55d614982a4a88f511c33255738dc21d74ab65571838e5082ab7c1cf05552d262d38b4886b7009c00d835aaadb14b42da859caad716ac2d48aeaaad3173ca37c2631ffb03741484d819ffa19925bacb750b5e16b45a64b7596ea16c46c04b498b5616a45a4435b86b60d3ca3742a9a6b60aa2ab3c277048155962329502aac716a42d38cf2aa074ebca8155618b6a2ed2aafc5a90b4e35daaaec5a90b4e360aaadc57f0c79556639787310ed2) (ReplayFast.packedGroup 6 0x18ccb5d8608985b5c7c6165745aea621bab9dc307181945a68ef8c230fa65d1434291692e7659ba8b4d4d10cfe13d48b4913b0b323432611c61d23be51d43e987d109e21a148bb97610d06308cb9dd47914f95c9e30e91df28ea1f4427891772ec25c9a6f5c6cd1465372e308976a9b9335046ad8d571a9a2f2c26b86530b5656e46ae445788ae5d822e9d4772b5a37ac2e985d91b9236cc2068dca9b93588c3208efb0fa616ac3428db128f23722b95cbe728f22fca9c8d7592722292aa68cc192e75487e20997149aab118ca68921f1aa95b36b2a83072d9a5cac665570bae162abcbb7c46f19255da696385ab15bd5b366828307196d37aeb1195ad2d9a37acbb48db2ad9b1834320976f0fa556b6b6695acaedf1a1421986e90b5636c2bb6c0bb01720c92bb5c307243d5da62d592c6ae6f183441094e52e7e1f4cba28bb72e6e1ca4152822929aa136453c45158c821f6c3b68acf2e661452badd75b10dd5d96bb28a2a88af114422b81baaecf18d4a7b57658b06289ab3bd67717095d8e59d8465166d516ea2d9474aebb1834b298efaad770a74bae486f809a21bab08cb3f16e2118c5ad545bad76516c5e3cb1b0b6a2c725becbc717091f86b0887e12d765cfc5c085b516f95aeeb5d8b308fc348ac5a786870fc22dc2b08cb2116e62e145bf96390cae5cccb0854ff8c1a53fabb0c4192e295d7e5b884f516cd5d7614f8028aeb75d4c1bc839eaeb30c2c1878a60aeaf09c40ff575381365d4abaad21101455d4e0268e0caea35d444e984731a715d46236846513ad5a6e30e969aae1303042e246878d021a1c3118cd3060e3482a3ac61d28e946ce26b86cd0b5246caa21c0592885323e64797091a515d3e2ec8432ae9b14e42ad574b85d213eaba4c1a109b21462b4cc091081130b6646830f185928462388a10acc713c4b8a49dfacc6277cb4c8da2ae8f057c0bb57459a2e16d468a521ba43633eca728bb9052a323267dcbb7052a2eea647cd29191e33ec68d8d270c1a195c26c85a91df55d0e18391e926be0bdaba0c5a919e15cfe410922b28721f6c183876d1f6e331c26c8514ae7b0e3c29b855aae7748aca1c9739061e2eeab9ccc2b0b6a30a290dc6512e6e34945dc8d191a4233e430995b709b216a490d5737904248ac3e9873d05f22eee64585b519112ede5dd8bb698332084a1c87d1060e0c2c8bb8c192b6e305a663ccc719913ede7db8ca8ae6b335c2da8cd2ae67135c26c8d6a838b071410e573194e6257c2398a6aae5f0b848b057278d065c9c340572d89da105c014810908915cae2318c9aae1711a42328c94a417357c9058d18acc32a0c2c18a76a2e71dec3b487310fb645cc5235427a3be509cb375477ae1651dcb305729a93e1f2ab8dd71b196d5c9ea918307182613d4608571b99560d8c64d565facbe3162b2ad65519d234142318d18acab5954234846519c55c2e6ae8db308c6377aa3bc46908ca3532905d71b2e1534466948d2319d6341c688947724155c9618382f2ae470c0c4df572180a2044a611cc81061e308ab8fc30b060e306ab8eccb7198232ac665969319355c6e68784f51a3103c607780f10c115c66276817c8f2718443c95717a42a05cab8ac4e3098d5c4e63d8c3f0b0631dab88c6cd060e546260ed57518395c3e99d8820ad7b5af4a91570dad12467427183d2ae1733e46878d052d2633a2b84c61f1a453e662748f98ae0f02440bc570588421322b81c63d10425962a72d4e5281d546ea8d8d9aae03024412255d585fe02441448244ab7b56f4aea56ff8c3a183c944842d29b54d760e7935c978f2d0423a91eb130926665e384751331283e6ad847523d6283ab7ecbcb08ea47ac4ce497f92fe11a4236897c92ff2cdc23a897eade75bcc234846d13b95bce69e847513e530963108c24ac9f18c42be543da87a0a925f7c52b27592f5eb278bef2de62f5ab07c1cf2c1d5bee10383c10b455be617482d0adef14ac2ce56f589a6136c62156f389aa3bea193c265064d5bc632886531b615bbe185832eaddb0d749df4d3586d234d2b75c1cf143d4c6e98d9478add31fdca91557b89d246726ccc62f2af535ce6b984d309aa35a26b9cd9909b635ca69ac3671a690ff61fe80c2adcf13b4224451789ea145ab70c691068156fe37495bea5070a4cb7096208553073c1549282adcb1a448e78344adc31184b708448adc713546bd517d8ca613548be56e181f24782b05d60b0a9d523e31886090a7714eca4756df88da25aab6dc5af2db553ae30e94eaadbb513c2a74f8989ae2ab2612c1cf0b5e183c612840b039e188414982a50e5a1cc43a687dd0aa63e248ef53f5a7ea4a0ab6dc60f039e1b7cb61c77323a20aac15280f90bca5b0c22653358b4e4cd2b6cc4611f81576e23c8fc08ef30a4c3128778aa2716bc2d38b808ee313d4aed87708fd706843f5549b86d2526ca899478a89f1d34a275183a3061902b6bc57f15913d2e3108f4a96b316bc2d38b58a66b18ec8c1d183266910e698d8438adab1a24b624c2585263092ad6d5ad1b495b4e55084d515755b4604b947caa530a4ca9456cf839e28b2b66c4d709a2366ab65c15102ed5b2623d8fc0a47b48f48f456c785b6191ab62c62d08f6475221ac46701fa1b7c8f0877508695b0e1ae8552ad83135c5a956bfa97a5af68f39574ad7716d459756b98a56))) (q (ReplayFast.packedGroup 6 0x77c00f81b504ea030c0b08178978f0fbc1bb855b0c06133497481632b291f861a8976f178e1f827bcc08506b60f54a4483e702f6157c8e4804f1dc23de28a0cb6723525d8288bc6710b9d301e8a3908d0456088c88b979122812d9eb36969906461874603833b0f1a59b4b4c87651abe19c45b3976f238e157c8e48ee10a724854b3381dea38f0d748e3934d284d4c7e5ae8b7309ae59fcbb04cc389ae2ae25b4c6592e09174eb36969919860fbc1ae85d316d1330eb36969907820d6cb22835d1986174c0a8931e95fb0c2c1838afcacef0c1c17a54e5a9ca2c5a88ac67f222952be5428a83295e29dab30c5b7014649c42ca516d94ca136c5334cc3ae56330ca338df896d32d74a3c8b689987330ca3c8cb89ebb2c343668ae69cb302dc05f82908677428c72c90a32cda5a6419d8c07a34a0fba19dc33b180e477c60ec61f15b9301e3c6833b0782428cbaf87d30e521ebcb3081c7255e5a7c60386cd0f963072603cba71806301c57d852d04163d7219dc78d0676428cbaf82771eaa1f743ab9661255e5a7cb77832f060e1f2c524516ba2d619fc8b6566187ce157aad0c30317250cee851833b1cb34e94a1085350712077c0da8deb8b96593a688c4192bb90cee3c68a891a221e348518e712cda5a646f583ef06ee037414880bf2cc21964bb084f106765dc40b195a09bd702143c68f550fa61ca472c90a32ebe39c41f380dd0abe472475581c72d3e17dcb3b8deb2ec959debb897452efe19fc8b24d119a22428a5e3c17902fa03b407c92152e2a13c45e385151b9359dc6e4858315b92f1e3288f550c3a5cfca3a87d12cde45dc8f483071f6e2f1c66385b11e79323e27897608fc3323c7aa87d30e5205e40be815101da03e490a971509e251d43f09799976e37e4bb25705ad7645a2b32c1632e094ee61308218a2d310649dc4d118f1a5d7c738966d2d32599419183ef06ee03742e5829124f602fc1318d110a6a593a688c35d1a2218748b496bb0f954db633c936d02f1132e19d84caaca3082c179522b8c1a51dcbcd9651245559b633784ed09d213bcbcc87651baf4e9491394208ecb10243b285ce96cf30acb3694df16ce0c1cb8d973f0cfe375ab8dd62d196e5c6cada8cc0af3759bc2328469152139c60608e70af3313a427790a2aebf5db493a4e598eca396298fcb5d1dd62da245ec60d0b6253223c6d6990c2e0bf434888bd09d23e640bc817d0f1a208c98f48bd8d220bf4b4c8617117a13b433c97990d2213b43c6432386b6484a0f4c1e90646088c2cd478d8c2e0bf433c85fd29c21e342ae48bd8d220bf4b4c8617117a5d7c33c878d2f330a2c9478340af2306dc10d478d85fa05e40be978d0f19375e6eb922aad3f18140dc969eaebf22f434882fd2d325e4414581db2ebe0912bcbc0bb08115e560ca9214af2313bc45e8ee12f2249f408581df004e14e41c791c8af27082ca76579189c613bc45e969902e65e2677092152edf02e42044ee180463b82b3cc61d1eaa1f448bb873b0d05595e02991c8917b1a4417e96990c2e22f433c85fd0aba53860bc817d01025e34076882300a2028c953c34f005148ae5b794da9baf48ac27a962929b5371e232976e9b731834a6a4bf189e250e25b3d4df16ce2dbca6a8ddb19962dc46dc8bf896cf588ca6f94e12c5a2d9c6f38dc717e136e6b2b8d7d1bae36e41058295254d5946232956b29b52fc65f28bd917e259445e454e1a87213d4b3c48bda9c250843b288bca9c31a4427785cf214703742044dc799825e246e3500ba9c2428c805812b212d5c761458248a9c3407480a8131217d407609281272039310e62185a918c54a9e1e394e09bcf58b45b384f52e3a1eec2ed8623254e379abc2c69105160904bafc6db06812d9e5a78b6716b65d7cbc254e5978e2c5427a94e4af1f2dbca64527183d249c298dcda31afa2fe46a58db919960d8c98d86ccaf1b009c01192792f173f740515789852a4a9abc3cbf116ce3304b938dc69a133424237975aaf0b5a4c59f472b8e560a926f4d5bd2c46546c37487d30c7a1764aef861f231a37a2bc1cb650b6a2d8aa6fc61329bd5e061fd9186ae6f09bc0ff5419904250643e891772aa11f863f0921ba43633ec692820b191933eea3a8cfb2e6d5dfe16a82e0aeef041407b57659912160c63e415f82be03daba3c53923915d1641097650f415ce6ba28b5a9f9318947e44c7b99b60c0c63d4c2ba8ee30aab36d6552c46357c905861d2e8e1f8478594d18b6229e29a1d66d165530aead696232c724d1c5714bbb860e0cc257fc7d30e52291c3668a748b43138c41094d10fa613c439e971509920f040a885a12e721e5c5dd45a190421f4c3d785a1161a3224645852d0b5616722d0c8210fa61ebc9a18b031856168457f54af8b5652bab4cd7772d324e941cf577b89c65deabbed15f0cfe458abbdc42102c65de61ea84ccaeef5a64bbac53723911f8eaba87e31f915dce0b084c8aee31904a3a97658fa62edc39486cd17755586366956118095d6e6198c3708ca30f2bacd76514355d4e30e92f31ea95d1e53f84f514f95a66026807f2eb65084b4c84e90d1e21bc17f809103b608f4ba985cf06f2170c01480c302125d1aba2cd05196e36bc5f2972784165c42611c61d1eaa1f448bb868306020b54b938c22a2e745cc219569990de5d141c29698ae3f) (q (ReplayFast.packedGroup 6 0x184c2da83c709aa3f5a30dc78d04ea1a3cabe861b2d322bd475f8f550fba1d5c60e8b3fa95e29e453e83c715092bd67aa87d30e7a1874306975928b613c490f8b2315ea12863068b1d162a2c4458d84a1161d2c8e3068b23165e2ca45988b25094316a4250461b84ea186c57fd57d1d7d15a614a8ab71552136c68841e98b6e07a42b4461b8c361e3413a868f2d322bfc6028b3e95ff537c30e91df0fba1d5c5eb8aff183b379c183969b0ea20cba57fd4d115fe53225ebc61d23be1f4c39e94df2eb230746158af5860e5a6c45f8af715ea2f5a615cb2716460d8c5924c1d96262c441b18b0e8c371e3430d8a2b180b35cc5438cc12e35186e13a878d2d3255f430d8ebf0c3a477c3e986852cde51e430696292992136c54f461baafa3afc30d4b17852a59da30dc61d0c1a186c57b94c917ae570c6b28bdd09422efa30dc61d23be1f743ab87d30e52183460e861b162e30148b64c1d8c3a477c3e986850e7a307461588bfaa220a5445f967698572c4ca3c8b14984704349cb4b5b89060ba259fcb5b169e0d8c59f4c1d964e51e45944c05860e1b34a8b8b8184420cba58bd4d50b6228dc2d88f550fa61ca453286cd0452545a30dc61b15ff29ec26d8a788c375344a6a435b89060d46281852484eb09d41ad93a506a250840e3838b070a185c770969f03be007c5c08ae32c7218346ba8f0f148d0d6e1a882752cda5a6430d835b15c658e458b8413089a47242af81112cd1186e1a882752cda2b8c1c2963907160de430b8b170cb24c642099641099a058c01485390ab6071c0dd861b15fe477a600c6570ca6336258bc60d2c4635d460e8efa86a309d43c6861706a24e94a10835d070a0e2c0e38ee12d3e077c00f8b171703196420995dc962f194458b8a872f0e57d45c08c23180a30aa5c0d62d15f22e045a78b1f29660f1c7164b178ca218347aa861d0fa61ca46008b1719f61b3457b8a3d1476134477d4cfb8c1a334c77d8cd7998e32ec26a8ca299a716c42d58ca8998f134426c8ca0962f3d543e891770fa61ca458b83070d9a482457884f515dd2c5e58e8b1115ca2c5c2d4963098033d543e9860d0ca257b460094d10dd10d4613a966d2d320d441c2835b87de02141ad96450826113479b81092e8e00a21a8c78d06a22ede5158a87159a30145394afdabea330453945a186b60f4a1a8c35104ea1e347aa87d122ee2edc2d08afd2afa487c278947524120c1c3068651198d2bf62d0966d06a209d43c68bb70826113407c955308263d543e98729243e1334278815128ea5e6490d45a1acda0d4413a878d176e104c2268111021203e498c86172eb2516c278921f06b600a429c855d16d2071c2d08afd28312ede7aa87d122ee1f4c3948bb719a6379c2af8307038e3722669c60d2bda334a5dbd7591b464d0ca2d43518ca209d43c6835d176e28acb168a8719ae0d445668c0599821364554435199962e946558c050c2613641e086e906a2487a66bc6512bea308c660ca450c260a546884c2399ae332c6558cc1078e30125dbc27507160de4328878d2cda18347aa87d122ee308c6bf93190826487c26684f102a2058ca3a9209005214e45db973f060e5d64663cfb7198e16c426c94c6976f51d47aa87d30e52286467d8bb72eca562c3664d7f9eaa1f743ab87d122ee1f4c39e87291afe368c6f38307065e55443668f5d844238726f3c60d14e229bc5318a690b5612826ebc67121461d926e4c6cd2aa1368e306975928b65394183969b2f0613d4b21978e9aff1834af68a1919a75344a644c23ac8209d2602cba51956184c2d884d92c7530063e987291eb91f861038e1c8d0f18c4a7b435189e247f213ac27515c60d4413a88b70f1a5a6430b8c01274a50841ae8389038e3b84b4f81df2e72007c60287e10d0d301658f8b7116662be4183879909ae22fca654c0186a209d445b878d2cda5a645158c050abe0fbc0e383c11801301645b94df06ba2b345438ab709ae5da42f38d109803537cb9c8c231856135c6698ba518025dac6024cd395be16ac90c86df0e964744ab686cd19a534465398adf060e4bf2615cccb17f25c9c6ed4c239a4a2ee46908c8d0b560a54311852d0b6a567a343d7392cb65da420697871a1d0d4613a8ae304ea22dc3c6962d29be2f1c36f91d10dd21fd46eb957d06a2308c2af81c718565c5427886872ac25cd2615cbc729be482cb8d978726360c1c6f34c239bae59b4b4c92270ab614dc1c7805121461d94603c67102f92f1e5e38da309b235a25e3c4d709b635f25b3d0632216088c88348bf82a2519a3efc4d72cf60f842ef87de8ba745ac8b34515a25a22fc8824457a292455433f915886775ccc6d284db1afd0c8e04292a684eb59b4b4c861704ea0cec9d294211bae0d741c481c71dc25a7c19184570ba6102c20c85148ba7077c00f8ee12bb91456ad691731571115e33592fb01450cee13a833b2cda5a6430b8dc90c8246a43e987db0e521a143bf876d0a2a0fbc2e983890cb24c7c6038bc708ae077a28acdc906a230acb8a84f10a2909d63c68275274a508429a8dd707125a7c0ef81b50646593c2d9835d0c62308a191d4211bae4e941c481df003e5a7c770861706461f8632c8d1084eb1e347aa87d122ee187419d966d2d322d9c8a084f128ea47a42d983010b9e19c47bc87e107fe0fbc1c48bc72f22) (ReplayFast.packedGroup 6 0x169cb7b51478b4e5ae28a0c5a7276144b63459222981703246054afd89ba2bf288cc4e32cc930063288c00a22b137c8d64bfd8c262ff274bc62f0d160b6c74b510ba37e028a883c613290142ae329938c8fe704a43f947c384be1f0a84fc60f28fd1b1e03e86c6a0c7015c9594ffb830247ba0c6c07903193f5e38386b900ba00140f74fb780f24a12199c3fb07a908c602291f6845f0ccc32d822f04625872199c6e90dbe1d4c8e8961706653de630795ca9e3f18447fd428385120a0c0614f0f89aa1b7a77dc04300d93a5e24c86489c5b123ca4c4de99e3e18f26f3c48f0a49375eb588bba9b93140c6a4cd491a7a11bc6d04dc5a15640ac09390d08fe31fc49d54da389ea1e126bfc09129dd35d602380709ae7020499643ef80fe02141f74d65810202142664d55ad765d9a163c2c70c1134a6040807f02e534960af96a89a430a54183872a97d3592c5f44d118a6e0de48e4461b8c3633bc26d8cfc9a1f134c26d890c9a135cf42af4cfb89a656d240ac0bf0051203e40a846f08e6203a40ac81508ea240266cc6050bee0b3a660d2930d6931ee17e8ed0933f0c1c4cf4c1d8fa651a4ab54b7d83320c9245fcd092cbd155e8899115223109d613a969905fe2df445f81db0aae3a740ee84ed082e1134084977500513066086971896fb09d417f85571d3a09d4b4c82ff09da0de4591838b005204240be4b238a72076c2ad45a1a71626642be455784ea0bfcb4c8557284214d40ed85a1048a26649c5964e9333170c10e45a18aae4e942d082752d32185c27782ff29c2392a2d0c557274a09d44cc94208aaf09d417f96990aae16842778b23142305f40bc80ed24f91d96337876493330774706478d98f634a22abc55704ea0bfcb4c8b7d03ba076c3c6824501062664a3691c90c06181429b951d0052058cbbb49998aae0ddc1cf478d8aae13bc13a82ff0c2e1e348e485fd1c951e36b4c878d04ea155c5be861703ba0ddc957851f050a13bc17f899909f6392a4ccc2e102f2266404096ba941f47040514557942209d417f96990c2e155c34784830a4a14149b645578aae2bfa4ccc2e1133205e22abd69904ea284417f8b2303b6185c2ab917b141e091428f92af016a392a602d40d02f92846274827505fe5a645be81db142209d45f8c28d08112df613a82ff2d322c8eba685688b43168457f4af5aede1422508c245141f5e5c10e4999aa6a1f2a45fc24704921574142853904390d5e31a83568b43168400d8e0c8b4309d417f9699071e00640ee8569848e0924142821c89430434247852502e61304224427589424e9413a942100a659b4b4c86171dc2077cb4f801f1982538460e427589424e94a10853504ea1e3402981c7244e077c0da83fb28ee15a4b9c8a9908c62b322b4d4c32caa51dcb27861d2e1616cc28ac3072a0e1b32250c56907f6128457185690d1e09d4230966d06a21e3457a84a18ad20fec2b4827508c259b4b4c86170b422c8cabe84a108263fdc0b484cc89431e3413a84a10b425a64b3684610ad2185c591866b286a22fc6009639141e5bf45be846106f20e2c912899905d228441058bf10a72155c10d972d1cb214525f8c2951fde03e46fc91e10e4e1cc497687dd22e22fc431e97130ab65a7c9dd4bf1abbe187c26a8dc49423327423a89be933304340a348bf99d611d48f589ce8b4312842b4868f04ea59b4abe8ebf2c72118459f951b0c1a37a4b378469081a58dc6ad44a18ad20fec2b4827508c259b4b4c861714222c8c25084131fee46b40b483792ef112863c6966d04ea11842b48a110d1e168445f84a11bce1494183868f09e248243fa87fb0e521d5c19782770b9e48447f791eb01f20ba46fc914b133228ec1e38a36976f082c1194b3f89e21492591cf9929c217fc8e24a1194222bfe8e48537073d28462b48aff14212bf62818f229423489c2b4868f04ea1184b36878d2d3222fc5088afd05d2156c29c821b164659bc236846912c52c8e888907b044e44d257ed225028e0144b9e4a1188c21286bac84a1060e2fc429248bf967e2c8a30dc4d309aa33b22b4c27508c259b42b488bf28ee0e1430d844f1bbe35740868a10917f15a413a84612cda2bf43c696992cda09d42b488bf15322b342318ab6917f118445f8afd870a3a5a2b4c2750ad251dc571861bac6a2b3a2b4c78d04ea1184b3696990c362bf48d69655117e58442b48acc95fb1e3457e8bb68ad3530ca6f8bc72d9a15a46aa8cb695fb186c3c682752cda5a6445f931908260de41c59641243e1334278815115fa11846024afd88c23fdc086861d0cb2185c2ad81c72d3e45a457e8c192eb25cc4a6b97430416266257eca7f08de11cc4e048bfacaa530cbcd88210fa61cf445f970a8c371e3413a84612cda2bf474b861a95fb375c3c682752cda5a6430d838b06f211840bc808115fa301629c972c95fb5e242ad461bacaa357c9158afd145509d613a83fb0c3650849d280530c2e09d4b369699244e3b840ef969f003e3014660c66b183930ae84f901927d6402260ec4112bb93016a708f988c3709d41fd82750c363004b1c957d15c63afc5558a47180a13545624c05ab722b7257ad62d15ea28aa30dc78d04ea55f430d962d14563afc57a4bd7a786167a57acaf514e60c1c5548adb15be2b0c1e3925a95eb19446928bb91a42323467c8d0f0416)))) (q (q (ReplayFast.packedGroup 6 0x1344486492989aa1364494533f8c1a4cfc418536f91321354446505580fe020c71c4d0f891652624a5c1df284124ce31b891d880209d2484c91526de2872449cd0f123a1354484479fa73a52f2117c79f112608bc43e8932927f05cc491d319003a0054089487da632207600e8015022634a2117c79f2c2e224c471893f09a2195440e807f0102229c309829502e63a84b2080f905fa21f447c81a12d6608bc82a490586fe52ea449d1eb0f3e585c0428081120a248c278889292471e7c4a89617120a132c27089228997196405e80850102132a491c93f12ae194449184d70c22245c2d493df073656fc4a553df816e1022482c951127e255c4918611126613d42068905231a245a482c923081a13d427783ef27be0eb42318904a7bf135c1f7835d27bd1e7e010879f2d335a541cf479f802a18acb58807f010205cc00e96990f3e11ec08956b189124754b4cc66f0ce235cab0bd4252c2e21f49a783fb122e2544471820b2d3224cc1e388e311f202fc05e80850106255c1928307226d5a660408afcac2f0fec48b895101024c0c57e895711f216a449984d511c60c1cb0b506183fa15f282ac07f0106020482a82ef20c15a3e01685892a3a1c3c35e5617914e195c309807f0106585c99f8277038e090ab36c1272151375e14a8dd6ac830bfc75056378dde0562882d03b0a96411a6e3c20b22091e4e3c984611b8e118c8ea8c9aa8af13ac1c294571f7953a68a092890f4a176ca745609848e49ec12455e3abc64502acfc5852b3d36deb0496e31b6d583e1b49140a6f74dec2565407803e020c00a807f261e024a2a8c79d280e17942a855fb8b5a519a961c0e102391d8631092c32ae91556afd8ac687cb16b41f287610aa9573e2f282a485471184b2082a2a13f427c30c8a1ea13f185c30c95ce9b3f19cc33a869d02f90a8e15196371b3e11b42398135026603e484f8619155d367e09a81332c1e367c30c8615156d583e07c909f8c2a583c63d86cf1c1d0a8e151861512e50a8eb1b86190546263c21884692cda262a151c2a30c32259a151c4690862427cb1b82a313c2187494489dc8547427cb1b8401084a10c4151839b13f9583e1748fb8a13f58dc30b861913de10c4234966d13b1103e2d7960e80270d2c2078012854714a430f863d213e1f4c151879d0aa159fe0d7824f03dd59ee359805cacdf0fac1ca566d875a3f7ab34c6730cda141429255c58b4e57126f4c6211bd1599e30a86192986185cb0881cf29a736a4a698dd0acb711a4b2d56658c2e185430c965f9a8e534c69d565b88de3672b25c04710c9591630b861910c9322606181971911367e30a846701fa2fe24f8cd9f08e627c24fec46508da27f2b1bc4610c2e58d4b1b846908da59044b1896d0afe0e6c4b7564181f25902b21d6d7158d5906339867502fa48840a3563788c258d407c86170c2a291456a80fd12e6590456d85812c6e2a62b20c61508c258d452280fd12e603e41cd86730cea05f434e8146ac77170c2e75637876a051ab1ac6170c2a18645588ab70b0a15fc546839b156558c622f8479073d58a614a820b05f1587689490d30566453aab3c30322e20cbc1039566ac2f195c8cc51e38c320bfc8f1520581f237e42309204ac1f073ca334ff19fe2533a704c0191c115586ab08fc0ac1b071c8c2560b89d60e142234d559aaa00a2afac66b04825982aefc1b51db909f613e933cabbb18742d7960eab97186432c84df0cf1503e27a940eab7300d406480890b625162932c0e103064992a2dc4ed28b556d6bc5834f01453e062088f809edf11947b7559faafe11a4af1558b9fde139423b956180a2111aaa8c30f05320bca691c3e90092461a644c6750ce605da614cd2319120c3c61453fd80660d241ef93fd2a3b031c030551b84da08728fad171060647d29f2c36529054e769f2939caa0f1a2c24691d4a9ef006c03754ef95aa538c5224945928a21f40e788a6a9cb00c402f47238df21c8a9f6d3ed026e04ac86854d581d20562a64c2fd02f109f693f827ca98f00b402f54b38782131a17ac29905e9415e03d807920ad52be12682809d6b036c75a54a3808a47240f25493837a09a40fe54818086044aa3fc0dd0ad551b602b8059057951a61388202a8cf519c2eb960aa8cf583431e5465819e4fcc0304f4b8c263d2a340c61f0b6a1a02949c6592d1d1e2e30385fb08bd13f627e815925261e2aa2dc417088d059618e8164a38f14ac3a6875d238e153aa14c2fb05165b82a13c05306451f8e31287e2a3a718948e98784a83355746f18d8b8b5a362aa06c349007e1a7a104c05504114fae041807f048620929e1c19128c54f06041826901854ec6071818102b13a1e1d283df1d0d3cbe28881871e5d1b5601786d4a72f516435f84b0a71b137ca49534d819a12c401794a2a6871ae402f532d89b216b4af7531f82a248aa98dc4d72ac94beea1487f4a50b4a1416a51e7a3ce37e2959c29927814a9e26c86e89e2f13b478b5285860253aa915c29505e9473627691cca44709d41c851b5a36a520a80fc127024a407a90dc6050bee0b42905c7290cae0a542f486e9099e54b28f7c29906060ae28e3d147038e081c12051ad8d220a2c2e7517b8d220a2c39d51738c0a0b528b6d2e100bd45ae1bf93a4a2d3070c10e51678af25d5a8acc12528c9455604d946ca297) (q (ReplayFast.packedGroup 6 0x21d411b8e51005a12b436192e100c1057e30a828b02be062408282e8872b2a341a1c465152106260c4815f1d7a03b477488b90c2e52a47998023050a0a2c786812b064a0d0a0c4c8b91d7a06240958f0c8313057c75e80ed1dd2062430b94a91e6622e402a80df004a005c01186730be20a141a181991f6a132477480790ce6185c33a861902f208e404d8f75072a0f4c0d88fa71f565034257963686873af42f585f3059e3e8c0fe8f57035e0d0a491cfaf05161854174808d1f72248c0938ebc9247185c4b689630a960ee47d3415f924617cc2f8815e92470a1400e870c923f1854a6249158c2a0ba474448ff85463a2245cc28d11fe22e2484c2a31cfd2406243806e91ff005c2b548b985160a3400b88850246185ca5480df00460a14709888d055a381c2e58e3b1c7e383c0c181170dc6083c45c839b03fe50ec70b48b9802e023471d86172952384c0128619117122264448dfe91730e4c95c8e2a912738cc1518e02911b18541708e22910b01ac47948758c2e19d430c8247114656ea35fd2c1255e091a046c08d074217bc2f58615050a0a2c2e586bf05c23e9cb2291a50032418235fc88d03c602341d082850e1a22e4142888d03c61c342e58875011a0e842f785eb0cea0a34145821f110a38ac4799645234a014c028857d048e1afc0a34885850a22340f1870d111a0ea40bf82ad10ea02341d0828d050a0a2c10f889f110a224c08f488d811a0e8433a82851fbe591442e801900a60874123408d8c2a0a2c10f808d00b601541d283a71fe6232415688ff05d205044468e991e4a03842588edb236e39b411c823d1f0a3d1446a807b036250347f448ff811a23f61d38fb891b30fd43dc408d811a21d471d408d8c2a0a2c04682e110ea388a046c2ad03c60a1414588750b961c3446c808d11e718541748e2291b338fc30b8239047a386c709854b11aa38bc2cc8ad291ab0fa4aa948c98c2a0b847dc48b990ba1a7411e8239051a0a1410f8f7b1e7238ac7ef807b0b960ea47f08fd904b211544428fdb07ea1ee478a48a3804e006c98748858c2e17bc2f586150c323b2c76285cb234a0e34b22885d0afa0fec00c805300a212740fe88851ce5227e30a8123113e0ba475e489f8c2a048c09582e91e19224e8db86b910ea0e8410f83a9113e224c11e885d1e7200c402e80cd1e29227e36e92df018e1f1a449c6170bde17ac33a86150c320a3410f8e611cce46941c696450b9615f41fd8053093a1afc123408d824605fc43a888d023e023473683a71bfd223670383a71da5023601c88750742185c30c821f0dba4b7c444808d06c64aa2444c6dd25be087c1ed808d811a12b40648e0e8d7f524c156817f02462214241840907b62224b2280511c06390c35f8e72911339847158ec50d7f12b435f811e910b05fc43ec48308aa10241ed80f9055a048c0a282c510fa39446ff8e6f1c8e39347348e5d07ea097c33f88590f7121f601a887d272e5234703487d9e4e383c7908f1100aa031c1fa94f290eb0e84146886980de010c6cf48618ce619d40be485d809a59122dfc2590b7d216e4cf89a090a716c4374484d971a2c1c0e78c669093142426580c29077050c75a483983fe0b5241bc30b2e7520b651995c9150120765e18df91929201e31796c6900706846eb458381b2050c039422f808e01ba0f1c583045e236c40e81e3043e005400f894a845f200c40e821f03c6160c00a801f045e252c479422f900620741178807017e02f404280830102214c2d5820b10b60c94183913721c212a425787a8903b08bc0f185831006201c32a849f0c6e214c4268825106e50840e3885b1052187441883072e221b34393917704ea0bfc969868307f224342c6933e901716a48be4803a606078c2c18015003e077ca10884c8b0708bc42988070b0620e41fc883b078e16a4401880b0caa183490c874b2ada216a0f3c3ad2391078e40e882503c6200c4038849101620744208655002a020c00f8829039e079c41b8853105a371c418482d85ae360441641e3905208bc424808310a602dc05f881d06560a4400f801503c620942c28839100e021403f81cf16ce0f1c1fc883a9017127c03f808109a61344405810d02e5202e40588929083169c2d7887a903b005400f81e520a920662a19188900f2184420480380fe02040b989231006201c11786370c1a021400e801501062264b208ea10226195442e82fd110a228c97f820b0dc21d7440c889f125222341e382e922652066451822f0b0a22e444483f91119203e8ba91d722e1201e43e889926de13441fd889a9007200c403887d07f21004486480b87f6247a403c80300fe0204403880b127e23fa405c4d509a223f41fd8900900f200c11786370042007400a85851a52044c4918807121a104423b92232389201e1fd8929127213444954803903a01fc04081732c8203e4403880f1006202c14a91e10b5e24244948818901f08bc434880700fe02040b980f92c8211cc23a88c9101e235443a83f9052a24548f048c9900e0fec200890925e22322434c07f010205cc40e8869125208bc07c96411f9521a6117807f010205ccb2080f910d2236414a963d129121a62c288690b5e36ea434c22f10d20fe47e5c9091b7524a6275838507dd237e272848b1f95233646988cd078e237a487c6550cae234a486c929121e) (ReplayFast.packedGroup 6 0xa3414588f31c0e05140918483023e0124444840882af51fc44682c51c4504660af828b0232055c11c8149008651fa11cc6192902182a109c8ff1f5d055e075828b029a23ca08cc15b01d619cc30b86750c2a0a2c17482e1058a048c08c8e07028e389c6b995df1c26084c10f82391c36059c0d881571c15084e0758e3b011a384c0a380f91c6619d4142828b0d7e1c342f5866d0c2a18642f8966908be58d41cd96552cca51dc2788549060e1e4c64a411985161854170815b0bde19d41428e8104263a4c912808d1d323a3c0f181190d7e07e41da870d294659a473d854b2cc9084e74086150516056c17082c5043e0a8c76583051f8e015c07084b1047208f434e86dd1efe3cfc96b807b0362095c109803b0d320d1c2e583f907aa3fd42cc8fe285db185c176415b81d60a2c0ad8e170da23d947ab8e8112111b461048f568c171854174891505463eba104c61502860ba20adc15b01d619cc2f585f30cea1854145821f04120ba417082d50c16381c6ff8edb1c0635cc0a085f11c925602305c5eb0bde0a342e583b50afa0f3e037801b073d0c167338ecb1db63a4a104c0eb0bd617cc146828b043e0b444468e5b1d7a3b6c7448189808615aa0adc0eb0bd617cc145815b05a24884446415b8be608e403f80eb0bd61854142828b05d20b8409182d50e1a06549108e071c3622c470541179e7e0a8c73d40eb83120334075828b0c2a0b8408b82c5055a0ba409183cf0472056c04694e50d66028494c82091d2202bc36c811f1d61082675684b10f9a39fc0b38ede831303ac145861505c2045c16282ad05d2048c1e7823902b600c47838f030db24a643598762822f0a2c30a80eb05c20ab4174812302b600c4182814103123c4473b8ea3031e038408b91b70d721d8a0c4c60b01d6185414582e90da23b0412b8185019a056c0d8807b02460f3c018821f011a3b4ca7286b30d6a082498b86f10f5a075c2648e9f0a96065c7628ecf03120fc476346d1819a056c145861501d60b8417482ad0246060c04693dd29c9182e145861501d60b84174830502820ab409183cf0472056c0188eb11d063c1c25880cd0df90c16145861501d60b8415682e902460f3c11c815b0062016c0a381670c160f3c02d8615051603ac174815b05c2051c0b382ad0246087c0d886d1019a0c12368cf111d46055c76c4305879e016c30a828b01d60ba40ad82e1028e059c156812300620c1476087e91dd90c160ad81b1079e016c30a828b01d60ba40a3816705c20ab4091821f060a3b2c77b815782ae1b42182c15b03620f3c02d8615051603ac174814702ce048c018821f0f4e3a7c3d6871125c20c123d3c18502b60a2c30a80eb05c20ab4174812300624a6c37ed1b70d720c16046805e82af1b7496b87ac829f0c1437e40eb879e056c0af8619051603acb5189150546248a075c1231e1a03340ad83cf04723dd40d8803104ee087c02e86b30d6a4c5c08d86f103ae07543eb814f01f2059c77487ad030213fc19787530e5237e415380eb02ad053e02d814f113e1e9c7d3489f8c2e18641dc838c8faf1e9c1f68fa68f4f152c7dc4763811a018a305cee31d623c1c06687e8895b060c08f43cf811a056c018828b043e12b409183cf018e1f5ca8e44ad811a0a2c10f84ad0f4e0f3a256c08d02b60a14145821f10c200c433986750c2a05e43d38e4d019a017c35980a12a6a39740c28e5b05c205041568e672536391a1ccc61507310f3e30a82e91cb50e661748fa6846f1854a924189809a185c30c818882b70a14145815b019a031c77f93551c9906261a7966e82b70154142828b043e172c046818907323bfc78a8f2726aa08dc0198e4d11463c1c0ad8f1d076600cc30a8619079e0f6c1fd84ad093a1b0c091916c82b7172c79382591c9a3c9478a8df3011a185430c860b051609dc0ad83cf07f65954b3296350a8e10b4b0f43cf87aa3c641ef85991a65056e2e58f27043e0fe41ea84c91e3205fc1f983df02b50e660c4808d0b9617bc2f582850516087c3b185610afa13241e783f907320ecc44f8f391fb24d5409b87a71cc1227e0bf80550066227c11c823d1e5a3d1c79f825911aa04dc79d941f00bd227e02d8615113e06d476b804f07aa051c17489151f5e3eac72d8131117300cc743489f843e3cfc72881370f4d0f3e0bf821f079e4d540da88511dae0ab4015804f113e017c35986b501424b7c495811f11723b12495ce6d18163a6245cd3cd0d661ad405092df023e39cc6058e46879f05fc7a28f39079e524c1568ea70256047c93493cc879f3d1c30b86750c32091c796825911aa3cec1a485991a9e34f41b483ce8ec7015414288b9255e07fc9608027035a3cb41cf85cb1e8e096403d821f07f20f542648f3b02fe16641f987629173062404685cb050a0a2c45c9355046e228c1cf85cb011a062445c823705160a149aa88a300aa087c20083f907aa13240bf892b1fbe3ffc7368fe91ed600cc1ef83f3289524ae30a89391fc239bc7f693fd07be24ac2bf8aa8927324ac02a856507663d947298f4d1ec204dca638259283d24ae30c860b1566290456c8ac9154a29bc32991b29173185c30c8f451e8e3cac79c856515a22a5455983f906d22a920c4c6170c3206241d6838c90eb09748dd44c98c2e19d4146869724f601fc9844189811a087c1ed83f907da))) (q (ReplayFast.packedGroup 6 0x21d612e8874990f0d54034903d0182391472191a92362158447f904700660e9c03086b325324b5481f91bf083245a21e6c0a7115a41341f8904906aa0f341d083a7208e0f9c199976e879b029c456904d079a1acc1f8904906aa01940309281005600cc1d9904707ce4954bb748ad80d240f40bf81991159240643e904491b30acc82243cd8142029c034903d02fe0f34456d045206a506c81c43cd832a40e481a92610f350c5e0bf8195190e40d2158c253050106fe067933c80d340d4158905100d240041e687c3037e40e2034c8ad056203042b581ff00d218cc2ba9041208641441299039055a05fc7228e43058a0b0c8228609065a1eac38e8747062e19fc22d904c8fd324e482243cda06a05fc80087c3207203341e6904b25361f9e8db86b900ca0ea482742b1a2ce02e400c82b100d6240446c42b1a072400481a812b05610f3680080cd02561fa48289167036a40ec018805d0d6602841e6817f0fcd321e93092f88fd3400409580cd02fe21440df87e90002000c01890632076094c12c8c2da0824e1c81f47e9825606fc066817f0fd2017400492b08fd31f0c02a817f019a06fc3f4924b206e097c0ca904491b3048c81a88ad055a40e40bf8149058a41142b5916720a201a412f904101a20cb41408e6b0e4122b6060856b03f91f9e97c819524c10ac6800817f036a40ec01882b1208a065481c903524c203343f342b1a0720c0482782b1206921461fa845520991f0e81a87b9825640e20dfc2ad017203040fe9493040606d481f903b00f609643dc88d9037e40023dcc2ad018207f42b583cda09e0ac61589051079a0ab42bc9468879b4004066817f079a40ec01888ad00b90f361588c8720a10ac680080cd208a05fc0608c2d079a40dc0cb904d0cfe1ee482082b10f560ab4390923725c24cf481d47b9a00203341e69037032e30b482683f50f860ab4428903b0f723226a49807b207d1f0e822904d0cfe0fd4066817f256e1c143e18561255e21643dc903a8563033419682b1062d321e06085792465267e2e59040879b05440cd8e451c8611740748c2d018240041e683f32092267c1aa817f0182078c8008e451c8648dc15692b5208e014c8d283232d7615d4bb343cd81d201e40bf80c1079930b60609001014a096412f8253207e411482081bd032a40e481a903702564e1c4cfd03b00624f443f447cf80aa09742b287c10ede0014b3d41a983c6030c936824b04de099481f903d208206cc3e781ef019e1c2c38d8e250b3206a482448d9833240e446c904c837f06f40da81bf04de14f400c8e451c8601ac03784590762413c2ae91050292267c746894a981f0374820406984c607fca3f9043058a036403483b500e501a68278047208e20ec82583a3208a0114b0d910505ae01a46728d53060e325a1e7c3b5079d1f3e0f18565181e41420fac18f00ae0acc3e792cb0e4a4c1400681f48f9f002400587ce985307d493787c4984f41441fa83f3209a412422a904b08aa0e6caa991bf282e140c34d94770b7237246ac8ddb08c636ba60bc24d044209fa456d269276909f61268221115a09f2605c25d01b60ed40ea8c0b0aca413a0eac7030e0e4b5c37891b7023e4be4159800301d24984822808103e60654936903b018640fc13281d52081302e9eb81f320752d9e00681ee960f036406149ed830a09443b749df80f6095c96549b38b06410a4cfc1bd036a090c00c947e8ad7036c00c856a929740fc81d9041048608845124949ab4a01ba49fd23720751c5612c871492730b14821492b8692411c1d8822e924701eca1f4915a07e242618f90369203050c82148ff87ce58fa479c7ab207122c606881870431228e06d889f9c8222360f1904e9113034481c486990d240e210cc565110a01ec005903f1bf609ac10f8218910b093c02c87c1249a06b40d9821f0d6e40fa43ac56510ae21d20d4c56524da40fc0d992d51bf64a6411086b32076554c1f390471daa06a480048578002002c42b487da06a4a046fe4869830640d20eac1b1044207549b8885b9f4248aa3ebc2ff012205f23e6c9df2ea259ac23a846f13d91eb62d785ad16a11e9e20896308f2711b42398d9c8f1b0cb4877476395720c1c53346fd9a020c1c65946d1985233541818c768d7f31cc68f830319a1182e2a48c27061e321a2a4c30b060e3052264cc2906160c1c60b445988b2114c304445d88b611740e0430585da5c8c4e742ed90b626ca142d0f5203204bc85c4239985a1e32104d17518e506260978135026e4242075c50701d5057e06692f482b75aec7ca40eb89c65dca046c0d10fdd010607580411c1e0234020828b02b6082473b82a31e39056e0208f0c82af279408cc0fd17a50236020828d1cea3c32020c0eb051a0a2c04682ad111a06241458615011a0ab41708e89043e010472d8ebd18161b0c95e915880830a2c30a808d055a0b8474480eb111a0a3402082a3123e2404442408d811a172c08c815b01d6185c2f585f3051a0a14145821f0766132405e817f02ae057c11c888528fe59144468e3b1c7e384c7138e2b059e152c0a08d530cfe322471b42398bd60ecc2f98615043e00640fe82cf05d2050c0a084831c06102404d887c82bf07cc9aa82ed1c0e37fc0278edb1c05055e26483b301d60a34142828b02ae00640fe82c510d20ecc015817f01d6) (q (ReplayFast.packedGroup 6 0x7bc98287210f55029e053856103e3036c1e741d584a64b2a053d04f03c600140f8903d014e410406c8eaa814f07c481e856b014e413406d83b500e6048c0ea40a7a09e078c18b9039041a029c822420d87ea19fc3d585c10eb21c720f8d04f03c60c5c81c81f1209a061c10c9045043a4104444820d0f5508760f8904d0432411433f83f5209e078c18b800501b249ec81f92d50e161c6c2e0421987ea413c0f19039000a22c48208265160d07c6434904f03c60c5c81c81f12082222410687ab208a40d410c885120960ed4169420d80b2413c0f1800b0e421c749828ee503de4f5c82481ad20760d54022802883e3413c0f18317000a036493d8b07207e099482281f1056640d20f8d2d50e064a8c06c800b000a07c4133820d0439099e96a870325ae06cc81c8307042a16e42cc89232092067caa983f903a907c6005800503e2087681b9215093e130c82483f312560f42108c0051fd5057681a818f10f904761e6900081eb00149e0903f0d761a94359875900aa078c0618eab04e209bc8209051208a22241f98ee505620c342df40f3830e4a7206fc88d000a32b481c9001208203cc81e90392002037c7228e430af211740ff40f381be00143609451055a0ca482240df84e209cc81e94512089029e137893903f9002e81a825501be40f481a80f30566411410e811d0ac2029c07a82ad000a410c0058e7d2081002e10e8889014e04742b08923207e40d407982b3208a0ab4442800b00f20cac484400b91122214140800b286e1c8207ac26504d6410481f88891245037e05380f3055a40d402b80232696524c0fe9041207e09bc4449045031e03d495283030d4a52ba053c0df014e411206fc11d01e640d4159903d0af2309a053c0a72002047400e800501b6030c1398c26814f40d43dc815d014e02c408e8561206a087406f806525f246dc7eb903d0af24144827885110e90576058903501be1f9208ed03501be00941cf83b3076a4004940811d0162029c97c926904cd0476012839f076a40041d6904700660ecc94083a1206a037c08e904d03224be48db86b900c504760799035003a001408e90411c9203748228eab056640f208ec025073e0ed4800903511120954012839f074240d410e80df0f864be492f91b700024d0a079c017042203cca99900081e705748208025042210741cf903501be047422a904d032204848db87b91112158481a821d1c8a390c7eb903d0f9e15e40799051206e0fd47db411d82ba41044448025042210748d8904b08be4a043f3811c85a70754096903884230e8410891b70d720ed4800815d20820b4c94083af1202411a169c88900c9099e1d983ad2502413c9e69046842340d41088255830640e208ed03501be1154940811c842340d406f8120840b215c3de415da06a037c012815d04ce098c132826120a240f4822903f040a0ecc8278565279e083c1da86e320024a047614205873e15849e5926f279d057600e80050e1903d603d9035043a037c00e8023000a063c07a904102ba40f41318b07200240e4095820520c61b9412a9050840b098c01193d082bb40d415981b301ea41040c7807b00ae087406f82d30e221d249658215063216e4828851f200240e4095926a81eb057481b80f501e6008c7228e43040a40f43e788d9206a037c9e586e304220c4c81c4205a06a037c15986d90e0e46dc9e5415da06a063c06f86ef02ba127c3f480df206a063c377815d043a01ec24f8205207a0acc0d987250f8a0f243ea420580f6087481a818f00ae054438f82eb236e4a943828023040a41444a58561237e41242cc85bc929740d40c7821d01be008c39288d9855a0802102c2710af2081238fc0230e3e49dc456c29f29e91c7e82883f30fd11bbe81a818f00f6015c10e80250dda1bbc97092bd05d622b481e871f11b246948cf90472002240676a904e91b309c4613471fa06a037c002871f20721e6c8004205840a0ab43e248ad8dda4c140d988a3856607b243ac3a920951fa68df90488f9f15d42bd86088e3f007406d80c2843b0874125802303fa087438f905104be1fa238fc21d0496008c12ac57903fd087681e8255207e092c011821c8dcb0fcc38f90488a3f0014133888d160d12b613380c283e7033409b805e83ab075406d94f683ab0e7c0ea81f320790c5e002824b04a60c5a0f9d04f03c6001406d922503e64f04755961b220a252a18bcb072081075681c903503060e7c2b0800501b6075482888a3209e41140f182b30186047c13686e3207e083c9e741d5a07240d40c18c0a80d3096c0fa4005a0720014825851f0dca40d40968069207a12b418b88d8800b0754820800520020efc4d9451f90ea001480080b9244a01bc28f801b0f9d147e002900103aa410443a851f0e1e413c82391050746161a43ac005076a40020eac00520020ed40ea47cf8ac2467a0eac069207a093c002900102fe02e4039806f03e6048c00d903b035e467c81a856103aa07ba3e0d1b70f3500168278005079b033481c40058f8621d4824807d00d240f4456904d079a05fc3e7905112024f3499e805d208e40ec00291a50ac21f049ed825518592406034903d00b205fc359899f253921d6034903d079a05fc64383a107660eb4823803310ea4144480899f849e267a480d28100d240f402c817f249601e481b81951201) (ReplayFast.packedGroup 6 0x12743e686e51fb11f9613981990f821f0c3eb82fd02fa208c7a147d784e62df23eac183034d1f0ea6483248f83138c274949e8f7b06641398e4101020c94a64934f09c614223dcc605053e0a74b454759852a50f23a4c46f09ee5732390c37d0abd1b96372870315451c7e028953107251c6e0c18e048e23008c01396752b2a0e4a383cbc5177a0da45df4703a5521b941b18a928ddf014471846e5a92a4aa236ac2d7067d1b2e64a81a118f91b1e181830f19d517061d28f2f25d607ca2dfc0e30da915ae36f85dd0a99147e2cf930d05e5133634486ca897b16b42d48de4895b0becae544abaf16182222ec4651e150f4609f93b6879f011403843cd8d1e45fa1e5c68f23950f262d685a71ae10ebe3099198862f37046de8dbe86270da4a41430d870e514a182c5dd23090bbe10382f285db0bfc0bb42d3a29e44d417790e685631874562428587d2470213ec9fd13e1037e06f907520ca088483942699b8a09a48498135202109a609781292011099e34982fd067d0976145833c84ab40c4819867f205d08769f682848423104c30e8ff7089a11841ae95e2840b054417784cd0782496a0fac4112c15075623e8fc0837b082caa841a98f2e0c3c0a88f9129d5064e1ba947a831f500c148415f877a5cb20aec0d103a90476176830506160c3c4da40f585fa0d0206fc0df2262089c88640df8456088c88440b18cde301a053c19502e5002e1f4918700360f52002c1b5255e0784b4e93a480030574000904080071adc90a84e30fad00060008251208a093481f825320a2093c81e893922dd000600080a701ea002c8249039206a4004002903d00061acc0509299080a46a42b08b670f35002e81a80a707e60fc40054003a072001481e9035014e400409580f5018a01740af8003208e46942b087c11fad001605880f5017624fc81a80a7200204ac0ae9041016203d406280bb000a4cf435d86a501be40fc1e5827d2089037e35d86a502ba410407a80c5032609fa058c001055a02c481e903501ea029c80080dd20721b0482040b1855a02c481a80f5018a029c80080df207640e409593dd2679037e07a80bb209e06d4053900103fe15e4828885120964a040a383a9080a258a005c0df20a1000681a80a720021ee4434811d000240f4005903501ea0314053900100aa492c001803120c640ec15681f4801703d4005800500f601f403c903f209240dc0de86b7242a12f43eb4001a06a029c80087b901ea03140c7904103520cac25580f5018a029c800805d10d2000410241a9823a40d40d48255040b063c8209035014e510c80041a9a06a03d406280a7200201ec03c80a9207e40dca35926a831f047481a80f5018a029c8009039030649ac82182ad066e063c03d80791229063e81a80f52072060c06280a720020154a20415d81ba03d208ec0f5018a029c8008055206a41140c7815d25964c1495e811d207a0acc451800d2795047608e80a7200206a4018903b03eb06d407a80bb03f906a681a9045031e029c800805501ea03140ae87c32495057e0539001006603d406280a720021f0c02e415d823a40d4822815d207a0acc415415d9912047682280f5181e047400482ad206a029c8009039065a4dfa08ed035031e03d406280a7200201543b786f3206a063c07a80a72002037481c9041065a057a07ac205023a03d481e824f014e40044448055000a057482781e3018609b481f807b03524b2c49192e10ac23b548d2904683530574002904f03c6030c13981f482bb413c0ae904900fa4144102811d01ea40f412780a72002222402a80050aca06a482281f50d8e3b943de830b0e3a0ac20fad045031e40d20aed051023a03d481e824f014e40044448211208a07d48d483b302b907d62b080f5023a41441089045040a40f4127888903ea40d2108c205014e400400281a9209d081608e80f5207a093c053900111120014102815d25024114936903f0422087482891a5208e00cc02e86b3209e4a642b292d4843b309c108c211209a047407a903d049e22240539001040a057444f90448423047407a903d049e22240539001040a0574822800507ea0fc4828904904e648ba102c00510a2414422a904d07e241241d9922f0b8646a206fc0df209903d6102811d01ea09a481f826f208a084410e871d11e5087603d8889014e400402a89ed20710846138905104d240fc13790450422029c80083f307ea412482683ad209e411c76a86b31c9e40dc1fc93d28423166482483f92aa503d61028269207e09c4828811d1112029c800904f01ea40ec3f78c170b321c8482492e111fe3b5482340f5823a081482780a7200209a481f824b1112002c0da80f5284e411c1d38ed50d760844352827f0416298a108c0a7200223fc82383a7152d03d60da811d014e4004102824b017e002c82480f51daa411c029820d869a00a2102c005111a030a0c9c21f0d910476820904f03c6084408e81e3000a15942569050823b083482881e3014e4004002821d207a097493d80c3207e0474132807b25aa411498292990d66064c03290352502063c15988510409064e05390010752412c22a88510326413210ec1e3000a3aaa108c211207908660e081fe841b078c0028cac814f036c05390510a3e410482781e320720014061824b04e209b4139903d207e41140d981f10ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e16d82ad0246047c07d86d70af61bd4047457b8e063d84218857b210e19fc83e4703a10251f437246d78a1651f4204408f82461c0c04786c30dae4af496190bf1bea42f2381c3db09d2102208fc2db055a048c0008f07023e1b7496f8089011e03241ed870321413c1e783909d2132425433f8f6090c3000403b8861215e42dc84d90a507ea097c0649258a02b15e43379014a07f15e4337821f202b0a442e74edb8d3a04f40be487ba10a43f476d90d890c34374880908f1db642d22bdd08321ae43ec76d90b0876354cc00b8019076215ec33587cf05860a822bdc3b1028654cc00c80150af646fc7ee87b30f9e141c80a457b8d3a0ec4a998019252a005c09e80a30f9e0b0c0fe80c102fa138cb8b43b18d3a090e09e8860820f011402383b1069a041c038813d028641141cf410787620d341cf8155076240fc4a48047008a0d34821857b0af25914208847d208a041c82381c100520c8c041807f03c6090c06f949d10f5411e00395b4a08b410ca0b94210721410ea108392a07f011c1d8806f069a0ec431a80472c8a02dcb5d839f059e07e42ba903e808b01141da9532a083436c87f908d1db642ca81fd23106ad40f603b807d20b5355620b844c86af0d5c6aa44219d1a112a20fc6590c12108420f503b89d20bb220fc41f005103de30180f6a073012c0f24cc1a76233048005037acda40a281ac6712ad140ce8d5964ea063033c9f98ed4a03b4cec31d4e558c32395280cd17522f2548a59dc46908ca2cea80ac01700ce030c0fd82a0a0235b3c52350098832117a163d6bb058d40160b9817d09c65e52800c02f019a04c402e4fff94aa29742328a509e333c64591939e9bc717ec302857c96ef544c5bb85ab1bc53fee2d68a1c9feb071c3664ff18b0214a49f24fedac16180c7de4e4389ea390a7f4c62309ea47a27f1d1d508c23bd27ebc20705ed3f2e30795c49f6f1884a224fb58c1a50b27d5c41103aa11f4746834d088d3e5641b8c9c9f2318342c295c49f0b149ca804f3b860e3cea7bfc4f50d7d3dee2308fc10f993dd617081489d830c0c14c86210e6a1d4c15c82bb06620cbc8ac80d11d813d9e05091589d771884181829925ba0a9c39387290e664bb43a9965d05ea0cc4197824f1ff603a409680d11d764be27b2c5052b013d8655c8ae31e9b11a454d4f43825a4012192c27306493cee198935310413c6678c91c89e4f57ac5404f199e6207742af4f1196465a2a781c0bf2d763c0a783d097027a4052781c63524a2056a77bc0c726213bd69f0943086a311dc1a84ba7ab422e9a07bc0f70a753bb6a05935f162d3ba618182f49dcb0c1c8f84ee3a14a407c86042198c0a086276fcc9f08ca328a4eec9d90b4e277276ccef5162d3b5e33a866b0f9e0b52763ca6d0b4e29c249cc9391ea920ae1818299105652f2760c24f1d753ac68f3940a9d57071ca6b46bf860e53aa305c60b0d7d181e17a82f3184249bc96a45a18c0a17ec30086070386168274fc30f0f093a36083810f005137ce0c08df293e316b44f84d9f8342367a2e0c0330b81228e12d88a29d0f060c9da4bb78b562eda6bfc2fd1afd393e2748e4e8ef319443bc4b6789ca2d9a49fc693127d3a0e349920c895b1a44256494981b225220f4d28f03d139fe24196689cfb031ca634175851605d273bc02d2a39059616b81649ceb11e47e943bf877e0f42739c07720ad39be208958a9cd719648854e5d8b4e5bfa3efc6110fbd1fce07087f2857f1a2415f4e538c225562728c66b29c1128627484a09c9f19c41a84e4d8b565ad23bcc6130ef1391e2d794b09c8b16bca7c4e4389ae5a4a71fc4ed2a8938c6094901c9c5f0becb8e4e258a165b02705c4d325dd381614e95f29bff1614aa44dfd875a10226fdc04f23ed37ce06481a68f8f04f49db43eb84461f1a1a7c04d069e0fac1c84de7832a49b26e4c3b323822bf42044dc78222042429d4dc5869a4a2a6dec4d906d211947f84d9f97764d4c42b4d818f3a183426c93ad0b5a17743744d598816180c8d74d1fa8f213d48f64cd1870a34448e486030a7251ec79b9542995b07fc957974c991318dc13a4c87836e546a616c28b27365c72613c4ed2975305e17e86912b95303e17f919c8dab0bf436a4c0b85fe4682603c1a108ce50025b3c48d0891099e34982fd2482099a583c48f1e2d12d6206932f096a27f607c96ca93e3136cad949b389b65a324cfc60d29b5252e234964c927f13946f343cb8c320f2a49cd3531775097617d869104b924ae9df835d2ab61f4c90587d0924701dc02a80c728291fc62d385af166106160c381850fe124562758446921319649f1426f8d12562210cc2cf05a209bc10c490186424532479d0ed218a04ac81048d988f64802458c6111ecd227e2088fc1088e2236028834d0721222631088858c1a4d2243ec65705321f2243ac6130ca21ba43d495910ea614441984869a872143428793c68a9f16bc0e7879d0e52573c2a74851860e5a5c7aa94eb0fba143c428485788e63d52428c757177520ae8e987f50ff61ca439e87571bf22eec6f796768fd323fc90f47e7a6763d523f2c4d72af110d626b861308691f5e8e787c38d2203d23e0c2e12b120b7a3dec27303321f043e180811de609cc3e081990f861f5c17e817d0f7a1f941ff80812dca185c30a861901da0ca416b9721080a) (q (ReplayFast.packedGroup 6 0x1ac66cf8bc325ba04b46eb418d853245d449c818d25ee1f4c0928d9f0e522072356d1eb13b10d0e40c860705321b1c0e981eb0c421a3c250834308223fbc23b9435175203e435691a686870a64276834308c210447f7943501f2469c27891d30f3e3ac4096898a86871a3c1a192468c0f1b1c40c81d303d631f43038c9523d626dc365847329cd181e310860708c210447f79435172e03e48d382930d5b0a9c27886b10e4d181e34784ed29d60d0e2788f1a83d732746a98ceb03d635341a1835b88e658ca1a1c4ed22ea54ec3e981a10e7a278417a810d02a20bb45a09585179507ae64e82990d1e12844f081eb1fde2f2c07c92dd1d7604b40e7872a83d70a6431092f72a7604949bc8bca83a7206431086c706b62c3c0e981eb2caa338c92391df09e213d43e98ce10e7a138c9598f2283d72a341a182990c4245d4923901912724bdc0c687d307ea061c0928d9f022a1cf435684fd2ced074e58783210d8e20641ad86210c1a1a3c274882b03a6337c5d48837138207ac23085250a060fec278861b19ba16b43dd41eb8d1e491c278934083a713a4347850b053207ac5df860702460634230852509e2474c9f4879f1d625afc06881d324c9181e5df82e313a63e8c7d29487166e073cac287e3025a1caa0f5c4e90d1e0a6431081eb02460634230852509e250e48f491d30afe1fd43fb873d0e6e181c8f7418d853245d4923901912724bdc3e987dd07ea1cf43ab95512cee4d9c126818c83d70a643069049167a118423696f31cba27742bf89db03d6136c1fd89d0967b0a64310904922ea1f4c39e83fb2cee34cc0a88afd1a5a57ba415c4e90d1e34ec6728bc510563244230852509e23ac477696bf27d203e40a8822d20762cf2648c62122ea3b64ac193770fa61f740a880f90e7a1d5c81d8b81167920ae34790491922325c230852509e220aa64bc621209257bc26d83fb1a61324614c860d09a619949c786e923c21d5c3a28b811d812c3e363881906b6325c6498c91193632548ba84d70fa62c3c5cb9591263616b407c90a0961f41245874c91993213a43478c9108c21494278850307f634b43d44c918c424124af784db07f632421adc621209232746a98d4106b651dc6a6917509ae1f4caf7873d1ef216b417a8b411a6e054460fc2ff0a87026c277817886b71a3c5e5835b0b4e356a1adc621106e278427490490a860d6c6a245438c4210342698889271e150c883483788da3f9a40ccc3f1872303460f8819106e30dc6cf90b1a3d6268a41bcc3f181a20642768c1f170e10447f7847701f2111c8d384f11d61206660f90b309d22e1c858861d106e1a3c1ad8818906f30cc7ca8fe71345206614a8c330c3a18348248c35106e10344cf8819271d42cebad8c3710a242c62d38c3aa14b0c3c8bb92ed0f0a13c485282f4a15f13d49fd50a582a24e320c6c0d1031942869228c90a13b1a4c07a4fd38d260d127cacc3308da268a133d34f04ce3a0a6a8cfd328711cd62778d5083d7189437487bb0e6a1fd427882b90d0607ac2d99032906f30cc2698c348d8f20dc3638c1e8e3700c438d46c7906e1b1c63e48379f2a0c0c41b8c3ea05f4354817812b21f142660e1821aa12f183c98550938c324732495c5290c3e18344955091986e134461a508f8a563092846c20b1ddd421e2768449089e10541c8804d02f94216bca80f4a1070d747e75081a6b241f607c9244a0eb0d74839d52d1e953b6eaa0873e9833460c5214b07821a13b422682ff248a3064026839089830bfc9ab44a189da1284583810d091e3f3c292804d07da130476d506586d22742831c4f1201134b626984db1a5934ce2d685a71a654186197820704ee4e8282dd2c70bb257ba82bc3c11d7d2c3e7bc8b0ea0a3136c1b487030bae17649a89482a09f27c4a674d3f88da34fa826c2fd2d11326eb858c9a9aa30bfc04d915502f60f04b124c998b4e326254ac57f152918e6232934685e314ac1e3840d06d2136c96395c51016333431c82f09a7f27c4a7e4d359a7e34d46a8504b88fa3fda824c6570ca63262823c655231502be0638e91267a02bc958504586ea2452821c293208303e4a22503f8b5a36f281ac69305fa0d1280ac69123c53f9e07e93769fa713c47414fb78b524cda25ac4d709ea12d2787c12b024a380a783c4df1fcd2e061818b8122e13b6e0bb92a102e5394e2d488849b7b1954787487b85263eda430c5ab21551c0e2d68dbc8deb16b429491b48c9318ac32446d780a25a421f2c36507c915ee54c8ad50b022b6a2aac299052a2e32273ce53054e17842f394fa8927198ca6543b189263f4a150c61901e211046fd40b18a7206d42ad4067852a1ca4366958d0f91011606d8045008601ba022c06701b601bc00b80190aea15e40a480451292001c2e7866d05421162022c0db00de005434e8579008a07ec06183b10162173a1d8c1fb003215e42e683b1011e15a414843b1863a1b520a1cdcf0416331208fc5551479041e17f8240800f001cbc540678286019c4a485790d364c8c170406785ae15e4033808f85fe40d2033c2db05ae07ec15683b12a66006494a80670056005434e8143027a048c2bc8045020e586c02d8edb207e4054124870d1f9e116c0bf808f15622a3455b85852082218443d846f0dca139c557408f85b60ab40478a35147e29142c284692081) (ReplayFast.packedGroup 6 0x12aa164c00709e20b240878f270ae61874a7586bf177a2c3c4db882b0a9620da10ec007021e18cc6f18b390ae5001e2b986510592043c00385b31e4e1874b4d8307177a2c3c76387e514d5025e26984d71975001e164863703c60e7410e849d012e15d4229804501ee001cb8f87cf05860512003c0072f16495c27d41458216051207bc1e30cda173c7f580a7808239c204bcf27021e0b2410e84570c6e127464c81410c66378c16a964f03c65db40618097032a03da04bc0c30812025c05344578c66378c16a83011932593c22980bb04ca10242e7867108ae15ce54d858515ad115e31b849d028217bc2fe81e31eaa1f4c3bf96d1291e03dc0a891190c3a18342b98ed908ad15ce4f08b011c1628ea22bcec714d642bc5344255ab32290a10ec78b20660e7410e804504aa0b140a64255843a56042f890330bfe0e7402282c9021e18cc0a386ef01f2577c12a89db13ba4c6c4eb421da06607e4164810f1e4e18dc0f182e90ae6458c7d98faf22be0fd422b8f552efa1f743ab91ab21a20d5c0c8802b2406173410e83e900ee41e22e6c02b22b601f410ed0d100ae17341ff914300e6094c81580cf043a492a22bc9db13ba275441589d686674edc27d42c988ae120c31b82e90592043c2bc84830b660e741998557ad360c04165433393ba0ccc4ea44578592170c61a81e318610b261fd838d16d2120c31b82e90dca0e6428e838d0dca3ea464c8457059215d422c4457871a1b9422b8a4713aa275c5e08aaa84ab174c12a92bb0aad2da61fd810f0c6615cc0f58b6913c22774ae18c390a0a325c0fd8de3167130e61ce95812066102c022814701f23e325b4c68f16d2141464b81fb245a324a5b4c3fb073a1a3c81980450a4a051c26780f92a0636ecae98ab48ae70e3431b82e90dca454a210cd330b5234c2087c4610c6e078c61c83950822324457a85c30af20e7464d8573021e5ca414e96bb08423a340238146821f1864825810f16d1326e2bc82e916fa0b2a57ac1e3073a2bd464d81f9008a3a340a34c9b882218cc0f18c932c9e066429e8fab09be5aa257ac39d0822078c1748c990aea326c27584df15e9326e30c84492ac24edc27d971e9933378ca4b4c9198720e5420884610c66117a1cacc33072930e623083fb187231f6272889e98733c9c0f18c390a0a31f42e18ef298fb14142788c91192e07ec649830118fa482264bc1e31de5324e6f187ca992318dc7b04c7d86021a3c3fd8757240530e62308c358d1e4832619c58508d22ac2618c5051de53096236846913151b2e30e84d10d9519be33785ce9783136c6b64bbd8dfa161464949b7936e16144de4b3d9cde11dc59e433386662ea6737847707f62cf61c894348667275c6b683fb06663afcade4b3989e24a1259bcdfb08992c3e5cb858517412c065e1858517e927865df858517c127765e5858517fd276e6e985851a99275e6a085851b552756504858513c120de4fd88371989152e07e91df2a8e4de43e9854b0bce51324e8c6571ef125f6366924926cd125e16b849704cd20ae26b95aa903b04246aa481989ae35b23fbc4d909ae358a3f1cfb12aa91ea6328921c8f3f19443298de48e572ffc42b89948837106ca474707812a0e42358c12524c91ab608a8a988873134c20684391bf10d4627283508c0f0d741adc477286907ae281900883534d645d4418d87ea493208ac18d05fa1a4408a81a903d611841ad8607152211cc35886ad0e0e043478b90870bfe3952383c4ed2c5e14ac2d3830f08e61874306904913163094857897d095a2752358d1eb136d181e61b847321610d6e1ad8d4c83d70bf40f58f550fa245dc3838a63061e1ac45488da3214a0c3c7aa87d30e7a2f043f395851c3a071c3038b388e0f3d543e98691209230e461b87070cb212b472a8b01186213647bc4707986e187461a90910d9713d43ca41eb89da18348248c9d1aa630fc6a68d5b0c42169c29591df0fa621f42058bcb2b0a4a0c5a084d1095a35120d4c115072a04540f58a9b1eaa1f448bb8a63061e2a446d18a8f09c63d543e89177061e2a446d18a8f0fa61cf420c81a88d63491c278830f1eaa1f448bb87d30e7a351c6d18d4309c63c8c0a8922b17890d0e2d391c683d704540c69049187e30e46068c332eb630dc7aa84d70fa607ac1808f7928522c020f5cc3f2eb63d543e9873d186e53ac27884f5186a138c791815124562e1a08ac18d0d2204542508a4d068613f40f5846105ca099a27ec30f14c50d0e34884a1193a354c14c8d5b13c21a445e58fef08ee50d407c835d02aa0aa476691e3168107aea7584f103a711dc7414115831a4df45268a9b14c60c3c0e9811503d6118474184f107f62a3454585ad09b61ea208ac691022a11847418505080e1f5c8e78e410b9d04560e9830f0532142c30692471eaa5a6cba987d30c7e0fd40c883fb0e7a0d0c4e98d2b177e04542d6922b1b7a13f21a1cf550fa61a143b3873d061e18841a188370fce561470e81c712fa181e103817486871c1c5de94790b5a136c5e0905707c1074e3068d3b03a6118474184f10a060fec6a18d3124e6353a0e9c1d303d7491c27884831d05074e31089d9106e2f120c6c6c71032074c0f586070686063467191eb138211cc42b92470fa213d48528ce0831b06348f5846109da3f0407c86b113ae262c75885111bad))) (q (ReplayFast.packedGroup 6 0x78c22b841d0c6a078c3dc91ad16465d5c16a441d800e1bf441b89d5245214e213ec27d0ba508c637e84870c6a001c1fc81e30f7208c478c80252ef610740828d248463275400386fd090e18d430b81e724523b840f186030bfa08c46fd81468ba7174c55749d78c3a5a5caa38af693ab20dc43a8006936f07fcbab95f6927324e4557847312cd24e623296de8a73078c22b853890eb46942af483787361bf20fdc6330b8607ec2be482b96de1194ab547ef8b52290a192c19506491f0eb5d93ba8a731a440f185392392014cb5d87c305a914e630285388fcb1a4418083372cf11e4e30287928f9f078c2af855b07163cc2386c6050e191f0e0589757235a077a29cc53905aa5d5c95785ce8f2717dc167478b86ee472238fc1e30abe0ddcaca470dad3e156a167c2d10e1a0b3a38dc5391d191c3605897368dfb18dc13a80068ddf3d543ee87570fa61cf418387e71eba4d9a36ac68f094119c62d483c72ae513764ca8d9f1741068e7aa87dd0eae1f4c39e83070fce214449c93671c3a5a6c0d1858d0fdd12ae1b8972c88b71874328932c858f16b4953408f89ba19e2003c00702ca1004047415b8ce225b45638a6d1b3e2a02047c15b000e05941fc818f0956001c0b2808f031e187418083f902b60b1c5638aa309b218d48f584870daa116a163c57f2dae0b0c1638a4110ea2a0a36ac4f109ea402455e408f800e05941fc815b031e023c255c4ab0ce225b45638aa310ae13643ed876d0a32068454046718afe5b5c537896f1b3e2a0a255c4ab0afe5b5c239896e895725b42398ac6811f001c047818e83d3148422d408f8c3a001c0b283f902b6078c31a91eb090e14840f482ff011e13c422dc45b2dae066c3ca445b958e1e54123c465156107de22d819b8afe5b5c2328ab2811f121c3c583b50f964b040cd81451fd607dc047419b8182066c0a3923302ce091a0f4cb750a4212ac83181e88a430b0c282c7f7158d07a630e86510c1a1b7cb4b87bb23a207a423285048957357c30e86510c1a1b7cb4b91d103d2119425590af0a0b1bf42bf8ab289572af42bf8d94858f15fc2d68aa482b7056c003840102c9063e0c78ad682b7078c0ad8007058d056e0ad85cb0f85116e2bf96d7031e1b2c55f443f8b5e289a165caa30b6228920adc15b000e078c163c45702c90b0e2bf96d709b22a9213ec4d909ae2a720c7c57f15b9056e348800703c6056c16b818f0a4107a608f96d717ea1b34662418f82ca0fe48d6869105fa063cae58a0f2125063e0c784e3058e1f920c7cc011abe063c5ba9697159e2ae44ba8f3d058603f4b2c40eb883203aa0c7c27d0afe1e4c4b6415b800e4c8c14381e3059607fc00c802702b505966ff8a951bfe2a4a003c007031e0b5c0f181e90b96059417e96e483d3001c0f4831b063a1a440f1870d0b9d01160228a62872b05240a6810b00dd07a600386910daa063e0f4850b087e001c22d83fb0802101c1ca93b7071a20dc060831d213a13a4a9881e12f16063c3728f391c563c5438d8ec488b7001c0f4861909ca0fec1ca831d05fa4274725955301450e56203855683d310fc00386910c6e07a41fc83ff276e155c060831d08b60e5424e867b1056078438f84ef01ea063c7ec8e3325763cfa22dc00703d20ffc2ab831d0d22305c8859092858f54c4271977b02c25a920f4c1e905830e6cbb741e9800e300421f869103c61f3c2b9845b03d254c41ca867107aa106427184c709e2473c25541e9800e1f3c22d843f276e1a440f1861908220bf46e38111230e473c07a8345058207a492e82c6887f001c28283ff0aae0fe42b9807307f610fc31b849d072a1bbc283900b12d21b2c4b546ef8d22464cac045578d22078c8e7963b018514868e785ce8a0b10fc003869103c6155c20084070ae620dc29085050dde3bca290ce8303c210042038073071a142c348852105fa31ec0bb97810016005c75f979501ea028c2e58e4b136e1b947df867f1fc126de7678e371e821c6c790483783c646b42e180c310570c74a1447e9a35a16ccb4d83012851155e21f839b000e30042b9845b0aae19c630e83950585155e2ab86708fcb05840bb47cf8d22078c0a286efa39e58ea35fc40b2e2919c617e93d88ba7135c26d8aa08b9b57a451d445b88b60bec00c8c2d0aaf035c204443fa8aa001c21f83ed05fa51f22a5c2fb185910fe003844b0ae610fc7f784f10d22078cbb78509239e3fdc23084aba9d60c0407a443f9fde112c319976f0fd212ac7e0843f2d5112ae2258e09000e110c22d886f05fa05f222dc28b235a2664047444b875a10442254457863a0c6c0a2444b88f2112a229c0b503d11086ab08028859312f46c242c39abe2dd4af740078736001a10ec6cf1c71023e17f808e828b1014061410f884234cc6a740f789da180c6e38448811f090481c8244808b16145364007808a15e400380450b66043c2b9947509e218dc7c082e90aad01160038637073a2ea40228f8108fa2bd2022c007073a18dc0f182e919320114b5d8411011d011631b82e9000e0e7464c84110c32043c07b8044811f13b4088844d009a023c0be40f78c3215d422c978b09f65db403940459f661f3a003c00709e2043c02285b328ea15ca022c573059208741ce81e301ee5aec1618045028903de087800709e253ac180863308b608741ce857501ee) (q (ReplayFast.packedGroup 6 0xb220d1c04508022d64b21819b000e051c17f866f2ca6063c0f484f509e2068c0e3936903ca009c1ea976103ee0c5c2a341a3800e066cb2991df0fa61cf40c782ff0482081c3f495510345174e0fb8abc8593001c1908a89180218dc17080450ba65a6c1dc8c49229218841644547800e594c8ef87d122ee1b4439c8a430a8e40645d9857f17691ce63e8917728121b46003872b18ee503c630857f18bd151e5f98be717b6526c5ff42c9abde151c16444c9864244948a691630aca132436845d3800e2a244804573820a121c7ba4521ab8e358c26a8d9289532afc62942cf9966136c65242c39a26135c6804147808a100402282c3048e051c5ab9639067630045ac80070f9e5d72123c1e309da3df41bf85d30c060b3c7984147808a10040a38939048d115e4d5846d18a1091e1618045048e051c5ab800716b2594c13e84572d2e275c8ef81c72ad62bdc64c87d30abe56ac271868506ba51e44b4424785862d5c0038b592ca609f48ef969709521f444ee824722ee1ccc62a414796ae0b0c5ac800704fa2c9c0a38521038e21d2290c5210c1a09f4600882b0dbe4744aba8b008a43001c31b8ffe828f594c25496972ad62bdc59c9503038e03e42af9225028d12a6abe91df0fa61a14b4b956b16de35643ca86cb09e25c5462142c396b2063c02284010a422d640ad80450a420b0c230873916ea13b45ac800703c60bf45bd8c9b194e26bc07c893f1406001c2b98c3113ce2fd46fc84a9214a1c9a4f3c47309b227922b9cb750ca218342b986df17ea3e74662493f8afe24fc4c1847316d924fe328893f13ce37548478bf693cf11cc26c89e6927f194430686e92c021f4c5fb8857132d056e8f5815a85872d6402283f9127e2dd4b2187e9061e0a641618aa309b25a5a161c60d0afe0b0c51392fd15b124fe003965316ea194449f95ee997710349994c77800e32ea3f4ca6d0afe29ba290c04508022d640cd83f90a421fa24fbcdab08da2822395c00718e615fc63b45738c1a2dd432886e90fa611cc39589e5140a2604338857309be27da501cdcd08e6280a4d7c007135e11cc65dcc690afe319a62ec6532de211946ee4c558616548c2da85652cba290a5f1cdad08ca37622c2d59717c5155e634846518a9091e2c285568337066c123964293af17f48e492250bfa19ec1dc91c88953335c6db8df90e5a1c9c3ae92ed13ae06f410596292c8e57c477784a918b9329e7e792ab2e31326e17e84ed2c560434955817c927f001c49f84d914a9326630b9402992f5a1c5ef84db17a126d662684db18b526864da89a09923324462284db18a1324e63584d718ad324626c84d7188131be68d84d71a0d313e6618ace9893001c52f4c3998de119462d47e998022dd43f44b7b817602e419487d696b30e6c02247cf8f9e2b3a5abc3f900892c9e243804496032c0451c4b0f966e5a5a4e6cb0f164d26d64e6897b037a26d259bcb371612169c5854b378b5616bc6384b0f990206f46814aa18fe2569c68e4a89800e2a845448a750606297a583c5ab1bc92a860039390927f001c527489f8ca2194c63c486196b22d5c2d58da68fd3001cb4b95ef0c42297a3e7c465157116162d885a916f5155e6c38557189115ce149860d10c2102c9414557969633d457a8ca6808b01146448164882f5c0420440459912011400381158c6e0452150d4712855011655080070c6e078c022857309ca155c5918d110ba6105c3e782e5259a0a822abcaa1008a15cc2c28557000e0c8473582ff0795155e3478aa109ca18640f184ad051646b48dc84072b52155c0518e41251e0654292893f27aa1e3c23087e91b8115ce644889f0ac216145878f27158e15cc2378b36913f001c02292cd0c6e2a84208839d160e0b92150d3a51a2250840f185350c623fbc15083212b69068e5178a551492068c525404599122a84022846109da30e41fd889e987311bc23a858523d627ea619c63705ca11dc1334c31998a13646524045808a15ca616d1df0fa61a143948535239250841ae81c729492f065b4905a977b297cac18a469753313c26a8c4096d3177c2194b53a7221a0a550cc8915412ce6ac18af69603290c5098a4714624e1451e4af58416203a552c621052603f42369378954315cc55280070c6e2a82552caa505fe158457a8b011e4e2c3c59bcf550fa245dca5e901907ea0c2c3ee87570e661f4c3948a3f108e55d47e4965d2a720cbc0c19472961f001c52b4b01a59a0a2c34887e506812bd631b80070b0a045256ed42b18e52b2623a846913dd2afe2698c5e954b15cc31b8007008a2a866198114808b001c31b81150b0a01145508a3f15a62894187820b2a2a3d52550c007149a161452b4a9582820cfa520c6570ca62c724f0ce2516a6134c5af46fda5821bf23c6d1390f1a44ba4eed4d1143a16a459849db89da2412138c27105a9275e50e84d909aa2d7a4ead5531d7d25e6ab684f1296520de19f8e490a4908c60138025003608c237ec1ff04c6090219ccac909ae2aca19ac3350671001e00384010df91f3e7468e2c8ba7005c1c587cf1a22185c0f191c90c0617f42fb8b368a73104423b8f64883b114c05142cf821251ea118c1e3273e3cc48e440078c6e001c37e88370462078c3dc8635083a0ba4167445793ae5a5c57b956b0fce03f46698978883b001c37e88370c6a) (ReplayFast.packedGroup 6 0xc3c09492f28aab0b2423984750c6e13b42aa891d0a41155616484750c6e1ab420085548c0f0a4c5ca4555859213b4239862108c201145d88c850aaa41047e04521920a338a1ccc60725110b261648a5b05920e644b8448b881a3dbc7c28f4a87330e6424580450c4218ec3ee87570fa61cf439482c914861466aba8a29170229c21ccc2c90732290a22dc3211f490e6624580450c4218ec3ed876d0fa61ca41648637210255d4a9481c707320b9c82a852108fe3684ba48d6687330114310863b0fa61ca4a9482c90c6e0b9c55a80450c4218ec3e9872921020bfc1cc8ae115962b4c22d8aa689170b2454242cf88ba177c54442c9859e257416482cf149628545178a490dde297a164c48b008a1a9c32087db0eda0bfc167863705ce1484750847f10320b240d0851890333244389c3f904e9122e167863705ce011432087d30f5e1e74329860d14ae169c29596dd2282071c1ae86e91202293c5f784d913e2293452a8a510916247a353c2cf149515169ea93b702f9148630b8fbb290d137608881091e610ee631b81f783ee09d2167c637059e011417383b905ce09d4190839b294e58721dcc3b904e911fe276827503ee3c641bf8b2303ba20721dcd1610772157a1ccc4e5079631544fd8fb2859f151453c80450c4218ec3e9873d09ba0b3c49f89950c6e0b9c2908bf5123e11fc1fd8bc517c22f4c1c683631f520e64a434521834254ec5d042cf89ba151453c80450c4218ec3ee87570fa61cf43949575059e1a9c1fd86210ca62d24aaa89d50a411a9e08f887510321a9c65942cfaaea071c32982ff2102559c16796210b52574ca9489e48d3f1fdc6ce44dd8a8a29e402286210c761f4c39e863705ce1a7c49f82ff18922ffc26e8bf48d3f108c2a28a79008a188431d87dd0eae1f4439987d30e52194caba935901f200ec7f7869f21021c4cb1085a92abe27946c2830b23e127ee70c84fa8e2757647e485132a721ac40cf89fa8a8b0114310863b0fa61e74a1185a714f21cf43298545094a2bcc9a38713209e135c25383fb023d2bce0228a790a8a129402286210c761f4c3d78bf70fba1d5c3ce9423038e1cf417f95671736413c5cc4545808a188431d87d30f3a45041ae85a714f21ebc39486530a8a309c34f8bf7146e2fbc51a44a58c4218ec3e9879d284645043d785a70fa21ccc39e87290ca65554abb8af3094929e60228a810c4218ec3e9879d18be1ebc2d3852b284645040e3835d120229e248fc91f1f66521a53cd14106ba188463b8c2714f6413c53c4c7794f22fbc53b4c5f950220b4a114c55879617fc27d844d26c24eda628c20b0b6a451a3d9c5030f65213626b884c98930f2c23b8fb29887333c8278ca8974f16ac2d48b24972b0a645ca4af38b4e45d43e886530c420a4c2f4955483371cf40cd47138ca6011444486210c761f4439987d30f5e1cf4394879d2282508c3898aed28922e6a389d57709491a7e02286210c761f743ab87d30e7a1ca434f8713127f2bcca248ba08e274d6407c8fef0e2621d64c0944913791c4e3538cc50c1647c2353caf5060647c45b5469f89da0114310863b0fa61cf43ce86530b4e450443a888906ba25dc1ad869f15e251245cf469f808a4f242898ba6894f24fc57544a5807e3bf429586530c420a4c9ac81cd1e9651b41a580e70d461a7c38986a7094a129c8a58eef1dd209649b84bf78b4e2fda618c5b109b60d8c5e04b059712314c2078b0497ef4cd429595e3177b071c5acc35d12012d5e26c888896a714b44ee45459112133c2a24b3b99a62c722a2d58306ba151483948b9818e22e259cc46520a115ee17d970682cb05942bd45a18be616821f5c0c707d50c162ea83048b7f007c2df4b27804a5dea585c6691ca11e2e29b878a960301e481e4193882a064a56cc66b0ad12afe309920a9513135ca974a0389ae3ca22b5c60f0ad527b602a924a88bb135c22e4003832a000a0afc04702bd1f7e1b187de93cf0becbc2471184c632b2182c65b060916fe00c8710826b04d42df49e381a227b24eec6132b35275e32b938e8fd31fa4b0849cd9fba5c324c4c92919a125de4bb9449131126be0228c71081e2c2a49fd4491731240626096fb22a921d632087d30e521e74329852b20ea45023f4d763167611bc5aa47cfabfe36d23cac0452c46357c9a3473986ce0d944f14735808a2212368c36706ca327a2f4c60d0a564a2421385e88cdf36ac26b8dd28ba7314c26b8c668ae732bc2688cb08a8f0d7439a44c9821a115e27682ec862f122ca1a42c982b626ac5c695ab18a1091e6d88cb91a0e51245ae4201847a494a0cdc9cd1a0d063e51e84651471056e22b846508e6269a0a3cb8d08ca2e22022cb590336051c02283f902b612b48d6869121264704baa415b96b201140cd82470802056c0c741f786fe157a0cdcb57028e01140cd81f703d346b4a1481e9242107de0228401028e078c0cd8f1903d207dc100814705fe172c2d98007028e594c1128241038e477c3e8917716a62ef2100c0070c6e0b220fbc14703362c8c003804503c63c64200863703d208040fb82c98ae624e20fbc0070c6e0b8402283b3099107a629a81e6833701140a3819b034746b4a14839b2421066e0228401028e078c5ac819b0d2e590c0039653031e07a427a80eb0ba5066e022840116b209f40cd81a30b66)))) (q (q (ReplayFast.packedGroup 6 0x366cae98dbd1ad5053e0a7815b8c6e09d42008012829f004c40e8045023a558c32984e909061a3c29285030c362222009c15b0026188408e804523d6053c31e87d30e7a0d2c3fb86a70d3e2d1a3fbcb55289232c21a5c6210c7a1f4c39e846506962d0c34fd4491dbd056e08e91eb0026194c3108123008a18f43e987d10e52056c34f87f708d21a9c6978bd107364d646bc842516a51fde31080450c7a18fc31b860d1ac216a46de88751b211a7e022811d002647ac0a786210c7a1f743ab87d30e7a0bfc232834b179a1d840e395671dbd0d2e32985a916ad056e310863d0fa61ca4329815b2abe222464b834b26b2129e2178d9c82b7194c23295d31112325c1a587f6829f004c08e91eb0c420114329863d02b61f4c2329741123d004e08e91eb100a004c8ba87d30e7a1ca43298123008a18dc34f8541029e129c149876126b2071c4bf88890f2a133c0ebd74d03ae09d24bfd1750fa61cf42d5956b16220c0c774953b0b224bdc49fc40d1bdd053e32985a90d4e222464b84d9029e32c234fc04516ea24fc34f4805823a011440289778c6e24164828274900b04748f582ff002645d43ee87570fa61cf4022869f0d4e24fc2d38bd30ec2071cab38804927f1a9c32986211112117464b84a51aed1a9e32986a68d3f194cae98889192e129434f4013823a47ac0098ba70c420114329863b02b61f4c48fc60d0dd2117426d8cf0921b04740228637120b121cb9748df89c64ba45938f1882b7194c67f8ced0b52136444240138c42011408e91eb0026194c31b88752bda3c2c2d48ced175633bc206815a856b415434b82b5018521d659384e325d2073678c82748027011440e86530c42004c1618e5319e5004e310863b0fa61e74a11852b0b4e153401f87af1dfa1f4439986531e1657b464b849f052650ac0e68f4b28da17a40738012903b47ac08e447f8ca6169c23f9288900b169c2d48ca48b231884306880f0b2221f23d9c5a916211b1e98c890c8d4f16a426d88888aab136c5a341d7964e075a290c4d9193d075e2ad855f0c0635949cf414f8ec2188431e87d30e524d6401d82930fa21ccc39e8af506063ba440782bb01d206c40eb814f020111fe216888485331884022863d0fa61ebc3e88653192e2fdc1cc829915ea17a457643999736135c5cf42c98ca61834aa7412985fe04a20adc621052630b4a7f8cf48253026c544411d8592047409489b108ea11b42398c3b18ae31ac71e84e506b60e6c625890506ba31d4aab8c7082530474164815b025227ccb798465080227fa0d4d5e11485056e164847308da11d408e81291a7a10046d04129859204743108461008a104427684492086290a08ec2c9023a04a40d489a708d2268c200815a8353047409486530592118402281a903ea26942d4846103ea269420884ed1f822414223898701f2268c1bc8fb508de13544d587b3135106a608e81290592118402289ad082213b47e084470352261a094c2c908ea0474094815b08023e52094c0450592118408e847509da04a44828fc1170e30fc07c9511181904a6164846109da011408e847508e604a47e080f906b60d741718b8f18e6544460a42e3a51253a430e8b92835303e41ae94e88253319c61b85a7073652ecb768c68823b04a40d4811d0c420b2402282e30c7a1f4c3e8873d22ee0e64a24895e873325fc4c295230b6a0e6c4c142e38252273c08e804510421f4c39e89a0825306a417182c9008a1b1c310863d0fa21ccc3e9872908da04a2171c2c908da29ec0d4c2e30352047431082c908c2011431b860d09da155431e87d30c7e1ca413a88df06fe0fdc07c911526b2264457b8dbd13190b8e0d4811d05920b8c31080450c7a1f4c394846109da3f0407c839926b226521ccc621008a18f43e9873d069625da171c9610353047416480450c6e11d423982e303521b1c48e80450ca611840fa8b6f192a2414267888883530b8c164847308ea04743108045073213947f7890501f218f43e9872903510e663298045165614842d584cf11090d2e310863d0fa61ca49ac87610fa21ccc149946d0695047631082c9008a047431e87d122ee1a9c1cc847f131e30944ce95230b6a0e6c4cb447f808a0b2408e86a70732188431e87dd0eae1f4c39e872905fe55d49ac9081038e559c4dd89b9137e10bc2d4899e869700ec31e87d30f5e194c306852b1dfa4a240e687c901ce0d2c6418df487331884022863d0fa61ca4230863709da155440e8805073211fc4ca4399808a0e6240ec61926b203e4a4c85ff290d1556310863d0fa61e742308555132611bc208898b088e0dfc1ae914113291556310863d0fa61ca423085548d4f1884022811d0c7a1f4439987d30e520b2423686a70d8e04a60948b9a8d8f188431e87d10e660a6418182bb025a37a2094c46d26b204a40998fc9259e32e2353c2c908ea1884022811d0c7a1f4439987d30e520b8c4ed86c71bd204cc096935905760a645cb4555ac0a4d62171c4ed059211d4022863705c6100435642e388e6188431e87d30e521e7423084111f82111c07c835d26b245045fa411d8c6e0b8c16480450aaa1a9c4e2846513920c8408e8fa31f4a521a353c63705c618843538619290e0c8408e8fa48d4f13b44e4846f1382241461395e51395155631082c9008a11b43038555175a320468394450c7a) (q (ReplayFast.packedGroup 6 0x36142d88b788d4f16b42d78b248d3f136cae0448b891604dc09690128917406c09790ba88ff122c23f900c8d2f4ee488b468793a641944ec465bae6a336a324c6e11e3e4b1c3a693a88c0f597cb2d94d28b2316446d4836306ce360a2c8c36506ce35a2047c659011d16363288c5c8ad704dc87b455da05a43dc09590d28a8f40dc86745259b3a0d8c6bb451986ca0d9c5a1451386ca0d9c6b044b188ee31f2254c1830b15129622a9553243d122e77181310256426a20dc687083600a2238c47112e611bc4b5447188ea11c4566447fa03e405a1c2c68d0c910d2ea8d91ac865b01441c9405d850249fc02e41ab819a06aa0f5c635090607aa189c65909c6504a171cf310f850b3e19684b12185091e1ad88ff1d7d051e30f861d17c50476331956d2b6e0f04b31401380260fec1234013848e051c009811d18960b3c26a84db18c6308c62b42cf828e004c1238637059e247463842cf828e004c62585ad028e004cb09889f0e69091e009814718d6047431b91eb19260b3c625824704ea004c0a3811d23d6315c52189af20fa5592167c013028e31ac08e91eb18ae011431b8b3918e209d4123c11d23d6004c0a38c6b18ae11944864147828e24cc12381470026047402282cf171e31cc41087d30e7a47ac2548afd182a182c98f42cf828e0fec022811d0026051c12382cf09060b8cb7a8ba885c7133c281868f0a490b3e7f7835b01f20d741714247808a004c0a382cf07f6091c329860d133e221437085d70e9a316c626831318e50b3e0098045028e0fec12386530c1a5a043e9882117260a66a388fb4828f0a64009811d0c6e051c8f583f9117d051e16780130532051c1a5863710310d2e02280130c821f4c394811d070a0434a2b8f07038e0d2c2688b8d0d9a304a1a5cb8b0d9a30420a3c2cf0cc6004c08e8045069611fc8f585d3028e2c14426946688ff0d2c16786630026047402291eb0ba62c14295884d2db90d2e1678299002604740228637069647ac7ff434ba3d619043e987af0f3a198c2e9852b2dba0bbe5de9140859f0b3c0a78298859f207400986371ffe207414c80130ca6011430686410fa61ba42d38b37171e314c83e95028533004c08e834b0026207416782ef0b52004c0228298859f011408e897700260474167834ba3d63242177cc4108ca3112167c013048e194c022881d268e0a664cf8c38848f169c2d48c468353091c43e4013802606a45218621008a18f43e987290fba1d5c39e85191509075e31e87d30c7e1e742b541a980261884022863d0fa61ca40d49081148506a600982cf0c42011431e87d30e5206a439e81d7207605447748ca9059e1884022863d0fa61cf40eb80130e5206a481d81511dd218dc14c891d0b5a333a14cc2cf0c42011431e87d30e7a04740eb80130e5206a481d81511dd247ac65a84db180222220ebc11d0026011431b91eb08fe075c6bd8d6708ca135c521876105de071c32d829910ea35c20ebc013059e1884022863d0fa61f743ab873d05fe290c0eb8761038e559c66441d78696196c23f811d00260b3c31080450c7a1f4c3ee87570e7a0bfc31b8a430ec2071cab3848b053232fc27181d6891747ac65a434b802604748f5834b1b42136c23f8045091622246a488df2ce50d2e08e91eb0026188426c834b08ca122e31080450c7a1f4c3428013023a18dc521962117820d8c824848705c21f8a1a5c045069511fe00982cf08fe290c31080450c7a1f743ab87d30e7a0bfc3b081c72ace32a223fc11d23d6004c31080450c7a1f4c3ce863f08fe373c6d085ad06d2136c2b5447f859e004c23f8a430b5a1884022863d0fba1d5c3e9873d05fe1d840e39567199d11fe26c811d23d6004c310804508fe11941a5c34b110911fe26c811d00261884022847f0e061e7caaa8a4288ff47ac52196210697195c65a42efac42195c65442cf8026188408e80450c6e47ac68182cf07f624742008cf71a3a339c234904e859f004c08e91eb1a0623dc17f8621008a345c232863b0fa61cf41678cf70136280c69385e7081a3434075869719164e8418782ee859f18840098637008a04748f58d031a2e119482789051a390a66232848a848f149c2ae4129a86251e407c85468027004c0a7812883371a748104129823a004c1fd91eb0252066c31080450c7a1f4439987d30e7a1ca412385a70b5609544308b6b16320a4c9ac846506063ba4a9d8591127e0aea123c11d002604a40cd83fb23d61884022863d0fa61cf43298889048e117414c8cc528922daa14cc621008a11fc2528298848f047400983fb23d604a40cd8621008a18f43e9873d0fee144c123419b802604a4022811d05fe188431e87d30e52026c8f583fb2102066c310863d0fa245dc5f08bf517422ffc23282cf101e1634a91419b8b4e18f43e987af0f3a056e2959289177a508a094c0130252053e31b8712825304a455080130ca6188408e804523d60fec31e8607110a1f4c3e882c30bd2066a094c63702521c4c009412980260474022862123d60fec0a7863d0fa6056c6898d0b1a021034094415b8f5e18dc5fb83f92ca9053e17f93630c4203ac34b8c0b038e18f43e9879d0e52508caba8bb28027056c0a780450026047440e868f0c4218f43e891770fa61e7431f848309d2100429284f10a0652f41a586a71b0a55fc69b434b8c1a) (ReplayFast.packedGroup 6 0x1cf4215463b99fa134467f44b58282491208ad5af2d6e2f7a049c0450126045431b8e3d23d60bf425a92c90d222dec72a81f780da07da292d2710b6d12d608896d087cb13246fd4093822a024c04d84ef29920a2ca148ee727410ca6348919081270bf408a8525012603ac27783f907ca12d2049c69101261f5c9218df7065112d62a0863b29b21dfc342873d1802150431d890511ee134c25a8f791445042e08596d08a4b0fec08a44c9804e53c2215cdf913fa48aa1f2c6370a4a51da11fc23f1421045634886370a8204540a3868729520a2c25680f52f2a4b3426482e4822b051c0e38115105620843e9879d284610aa08ac73905161a4407a8301028e071c2a082fd09d24da42a58401010e0454368873b0fa6548462689b507c91cee3ce8729284631e4aba8a428da318744108d510fa611843ce87290da21b3452188052b3e2f3239cc5410d0d1cce2078b128da318742a088190da24a22343c1e1028d19c630785af039e460231cc367117d17de2d6836903af18340eb85d70baa4c2a2c6c9e513de0d8c4ec44bd8e721a1a250c5af0b5a2baa24bc5410e65105620a9044802b19648df80a3293e199c33484550cd609945be8337106e078c00a947f0ab10bc632a82f08773194c33843438c663b5a108c4df0421057e1b8815e859705f4076979485330a4c14a8a48828f01141a180df0e76051c14c82cb155612f46008acf15c213647da93471f9603e41a8c46121050b2e2768d850f3e576425e83b88533051c39d882b0e76051c19d80df1b0a1e7c6e98dab097a18e20a3c73b05961a4c0a384a115c22aac17d8e2f079612b436787e91589051e0a3873b15562ae4570960f0f461da42008f4d0b19051e349873b0686037c6c2879f097a051c14c84d506a237020a3c3430e76037c6c284bd0f3e36ac26d85f71112051c63984971aa520ae5558ab916722b3a3ecc4db0fb11cee165869105161ceca1447d98b5a57421a1c343148d10ae5658aa716722ad21a1c045059610ac41087d905f61a441458343148520165f7960f177d1cee180873b0f410d0e39d83428fd34704289c3c70c9d10ae06f8a3e8597144c165842b0fd2001c2078a2c8fd310ac523458d89b60da4ba7904e88570b2c28980070856577450e80df0fd2001caee858d14451fa600395dd143a001caee88210fa61e742008a1b17de28a2215c513059620143f485af000e20843e986510c1a10aa37ec00710421bf43e947e98596144c51b800710421f4c3ce84010fd228d2402c007104218fc328860d15d616b4402932715e12016575800710421f4c3ce840115d21fa65f78a428dfb19447bc42cb81be0b2c56b45f79b5628244fb88048597144c00380df16ea17dc06f82cb000e208431f869301be18345518dbd06a22af2165c0070595144e022851301be18343f48b750c76194441087d30dfa19445118a1d16ae28523f4c5f70c75144e06f851318661b54289c7e9157228b456b8aab14be291c1b4851326b650123f4cb750ca220843e9879d05961fa4aee8a39146e583c52147e9943a284c50f84db2ba10b2e55182cb15611e561b483651a810b2e26d82ca8dfb5774215c42b147918ee5168ad7081e291a2fbcac71546163626c82ca8a4b18dca6195dd0fd1144e5168ad72aee291a20fc5130a490c4e0e78a2684330bf448441a985fe0c4a0a3c4db08d20d8c2c640dfa84232240a390551e325d342ad80df0352185c31b85f70c0a180c17f86fd04325ddc16a93750c7508662fb8218828f32244ed855f126632241c1835d008a156cba686050bee107c6af81470f29107e30b8b2709c6132c20f47958c8230743ca4793a9824d1a31dc6db0481086617482188b1b18342c687d30c761754b38458d8d0a24320a3c1471056163444240dfa842037a26ec2fd05ae0d121c5c60309ba51ea06fc1a90716037c19b879281bf06a406f838b835218d4348855b2e9a26dc8b942198c0617f410c40df99120c6c18e80df02890b8e1c5837905c524fe276811102f9201607e893e8f67104423e86352d511e4e3c9855a8aaf0b5c7e9442ba54e28da0fbc2e509f506a631b81f703510ee67da9607268d06a600983b90352185c009869105fa2424b24942112ee32440228b030aad06a600981a9077350844bf817483530ee4a108985130e25dc6af96230c420114306863d0aae50cc3e9956b0f6620ac342880506ba10ac0d4498592ee18840228af71309261e27180130cb232624c2d4c1192e22124bbc97705fa004a4c1cdbd168d25fe11291ac92ef185c9b28f98927f4ebca66863a923f0364124491da6f63bda486cb690dd124165298ac1158a28840de8a6891ef294455c8a1f14ce06f455a468f8d1e023a402c8052ad651e45a285a916c9239e3b18a7a91bf1a4c04748bf88d251e244fcded0dc50b2e30e8651104222143e982cb1ef23fea3d9cb3b19a61eca43eca2309ae287a06fc08301bd107e798841e81bf078c03f80df27d521d600f80210a7d21864fc83c713d521360dd8eae903b136426b8b428403012c100480f901e5b4a2abd3470aae221240cc045188632d237ac3690de9203e26884d9153d2016ab585b10b5651e46b847f78b2234d23d6c60f11cd0d4e70483530a7d1c0e3d687028aaf187c31085568fc7135c66247c389b632c239ac5ad0cc91cceaae8d8a8e07))) (q (ReplayFast.packedGroup 6 0x14b4948851f0fea1cf43e48b170816081231dc9ab05fe133c161866f196620ec5f0457394a2135c52a45218a421f0c651452189ae148208acc0b190e4e8204bc615099e1a244bc89b9181e196408a80970ae504562678c0f0cb204542678c0f0cb256b431d83071082357a4dcc90913c125e617f887c89c3058c2704681899e198c4bc8680936b18bc30a8659274a14d41bb968293632eb426b8bb0935f049c48e44538146114c9c084fa895312a42c949ab8c2e026c4d591950bfa2c2c8e449ab8cce26a627782ff233a1c4a136d509242d07160e2828b274107160e2826d2359261e30983af0cca09dc398924529ba302a083c6130cae19943a289d7038e0ebc70e8277040e041a420d24501f237e4393872925da1d4c8308e1c90770c1c04d883b0ea61ca439e8df92a3e48aa41dd36704ee150c60581511d5520ae2ec90ae89cf184427345138d3a144a1c5c38b04e92096312830f215d203e30986de8fdb13a417e8e2f26d2152a249c613260108fea549369047e261c0f2439781fa124c1cb423f847e0782305c2390e72182a3ebce4100fe1ef23b0c1e129de3d1239dd36903bd1c565838b788d57006c0128021004e196403a95330e2a165c02c86ab0146193c05a832124761b6cbca807d0b6e0cac81195f52452087c9718e410cfa4ab497383f1249d1c5693380a30d570f0435046038cca56c444245c9aa3237e22d0c29306165aca2b5c1c7028d09662d5820b17ae37e20c6c3070afe3ceca8b840f0f4250e435580d1030e09640c6453b800e577228bc0450ec11106022899e887b1a4410c41db83ba076c01443d581c2517a1a8c2df0c5e0ba2191c97312be40744ad41f9aa160f52099ca8714e60c1c571406ba39214dc1ea404381b607e4091806b008642a40998eb5229907e641d91fb03f108460be817901da52020fcc12303f23a0416f868d01e907e60fc8125025a42b20fcd095026643520afc04501ef1ce431991eb00e10256029804d0ad101c607b854103f20bfc1918071028e1a4414580532736478c367855880e307e40af863705d2084417f8619290e17fc27d80951a1e01c2108c0f706460d740af821106a213b42528fc086a319043e9879d22821f6c3b6880f03ae16b41e48cf71af627a46c681a10a2d0c8e0af9454842313b4b6c41f98a8203dc5ba815f03f20c8c44d865306a213542e6821120210d460eb8351268d0c8e51b840f143907e631b80f70a8207840a382e92221057e08681f905fe0bf40af83228667519c60c43238c6e0ba42a081e1222243dc3eb881903420d6c08f415f821a18dc0fc82fd05d2150417f81e10cd61ce430c8441088a38140af911122c240b42b5881883f30434084811101ee1ce430c85410c6e07e4220853b05d210f41998e0503ca0c8c39c8561222217242d0873a8b9345948ae83f3226a52740d88a43081e1c5221ec10d0c6e150439c80f703f2110429d82e90c320444222835d01f213b42e18fbb1c0a17248b481e502be444489a914522c240b4110824d0362033c01894650fda11d4a74895a82bf0434088806b00e202dc0af41f99eee043407b87390a8218dc29d82e9087a00840fc443d821a150421e87390c6e03dc29d82e90222043419981090c3238141ce802886670e6c199453b8222051c0f084c903ca06dc1cd95d5167a10220fcc4ed1ae6042408896bb005207e4ac740f78c3203dc32c8413182e4c6479b80130a760e74b8f453b81ee4c6460b801308263cdc29d8dc702c622b207bc82b0c06149c41280f71b8e514c1ae924508c221042d7941090831184a2791411451209627683fb07de3a741ae82ff1082588c4129096905713b42a0841107f626a41ce89ab01060fbc1ae9307098220aa4d5cf370c325c7c39c49a987f23cdc1ff806f0ab120ae42081d7104b20ac2078824934f011430e8884934b316426b8c6c9347169c3078fcb2a9a1b841ae81c70eba24021bec37d04e90ee626a83b893431844ad1499d8642028a4cbc1c713ad265630994469327011431e4189a01606244c98e310266403a4c9c1891e86401a245c48b205d01ce367891f00e5264659696ab16d5263e00387a0931b3d3c9b9824487072adc5438ae314e62b6c5158dcb15bd0dce1c18373131a4e7a001c00302e50e2e1bf838b2391138627083e725c9263638d8f0303fd262e27a91ed2861222632c84e12a791c6e31a88888d7f0f0427886be87633df41d88d110e350d5e8e4855b00a60d5a4c3d78d2d4d14963098a3e871314942ca437786ee0e24b5d42c78c1e0b1a4c2cdaf09ae376a4bfcacd09ae2ada4bbc93f155e134c55d493f89a23e22499c2ff2525243653d84d714fd177630785dc91ef150408f84d711ee21f2482c30714c522fe30788be91ef073c51c48bf86ce177244dca43039e28a244cc96506d2259a40cc81912b1222614f82d0895711e41c084aa8daf13b408886d728f50e06088838128f520de6ef84d71b651bd617e831d067d113e30784db0de90e1e20a972d070e0444227481d97f2135c5f246499a0a135c68c410b85fa042a2eec6490bba177c9a885528aab20742aa8b549057226c26888989033073c4ad45858c6e530c1cd85848c7727d431d480597f6135c5f347e99a06135c68b47d78a8220b204ac095127d1cee36d938b059912ae255945a8e73024c00946d18e52) (q (ReplayFast.packedGroup 6 0x17a037d3cd2251017e11780f1224201bc02d849d027e43b481090c5019a00cc05d80c500be1acc0508e87055a1ab2062c22f00de127409f902101e2031205dc22f00de1274862813f204243b407891210a8202ec01980cd00b600dc02f86b30d6a028437d879b001e0db41ed8408845f01bc32591250f9a00dc1ca40f1850608bc037805110ca03c429a91a281e30144432834d071e3d5c7ac80f10c5a0df2117c06f00a221941a680291e620a248928037225208bc81083a9151a2a44232864b15310a260378f571eb216fc0dc845881db01440768395022501be01b806f08120a241579123074244841a4842300b652ec0b8906700720f7c1b587090d7a39f419cc3b520410abe037803708120abc23c9124855f01bc1448461222a0f4c013801b1c7d0a2603780371bf901be01b8289224a50bc1bd8051234a1a6c03782ae85b308ac48e42af855e4082161cc2121bd0a261ed828921d90abe89483a9008a2a62144c423077e1114810912101760334019805b00be1acc35a80a10df60dac007879b2189016e02d90ec8507078c894427da60e0f9202dc123006e016c81090c5024a4a5c853405b80b623ca103c3bd07a104deaa99122806f035c06d9067204204dc01b8ef6818b448405dc3a7225102261d49128806f1ad496f80bb2256036c81080d720ce00b406e911f018a022401b83eb2206087c780911a817702ec892820704bb1154893420781ba447c12980db2042035c833802d00ee43b406283f5030e27b409bc0db11e502ee06280dd01b6035c83390ed026e4484810802d074a07cc10386b525be447c05d83eb0112446c10bc21f042d081e35a92df223e00dc881413781ba447c12980db2042035c833802d00ee43b4062813708aa449c47983f5030e27b209bc0dd223e094c06d902101ae419c016807721da449409b90c5040e0fcc47f9122840f060c06289ec838b02c493b40eb9d363a6433c409781d607141418097040e512413e820b23ea09743a287fb04ee1a242e785b32a462012141c27d0505097607582ad04ba004c4bf427d85120714075825d012e0abc637827d058606f48f29576855f081c14481c501d6025ca24873f23a20cec366428984ba243404b81c512ee081c62782052e4e55c419c40eb81d615ca13ec25d0fd103ae1038977012e087c16c862f0d12201c62780eb25260abc8ea8eb50c8e09740e2820b204e2434183913b2ebe0b1489890f121921b0488e40eb899e132c16c827d01d626d414481c70e3e13842af40eb812e087c16c833b099e132c949825d01d639c4baf85cb1fd6106419e82898672081c2da8288867b378c1a140eb867609f434485cf07fe16cc07582890186170c19c42af855e1a5a16cc2d9000e25fa16cc27d0e260cf416c80970732197440e82951c9a26121ccc27d012e1874410840f0fa20e6414191771e76502c2878bdf14860fe4acf8bc285b3097404b82c3085a1f2416c83072a2221a425386ee867b025c41b866f081e2012144c0970cc60714103820b0a5a167c3d891d10d9a28e426b8a3c850726c412ec28304ba25dc32c8097099e32642828093000e103c64b428384ba25dc17e8097043e0a0c00382890d2224240f08f450677025c10f88f7023e135c55842838d2209740498977012e18dc32c82fd067610b42e9866f008a0a0c0de92ed07f21f4430393aa8677185c8c7428992ee19642678c9884bb097440e825d0512325a12ec4cf12ee196464c825d0f921414144c9770cb24132141cdcf09ae369a12ec097039e133c17e89770cb247cc3488909012e087c32e898504160a0c2e793b904b90a0e04b821f0cba261410582af04bb078479642079596135c55a41c594d6135c5334161976e4d1438c409792ee071404b820710fa133c265825d0cda0a0c16b8161022b04548d6416181360bf4144854314220584b04428381360bf437a8283251a0cf212ec43d012d071604b820710fa071412e833b0cde024c41b433b90fa097404b833b01262694312865d061e10bc0a887970e8a1fec8bd8682885f081c43e809705fa150a19dc097040e21f40e2825d0f92174c022833a885b1f8c659433b84ba025c103887d038a1f2492280f910f60b665fa84d717c1097612e80970d1a185417e89b884bb081c04b84cf2a7a026c19d80a304ba0fe416c86ab1fb90cee145928e840f025c2aa84cf1abe19646078bc70676001c10387d30e52148464b856b0d990cee0498c910a0a037c0e38517192d025e04b827c840f2f1c410833a82f705ec1038f04812f025c216887d0cc21922216c42d012e21f431d87c305fe133c2c2842f038e302c02089770cb2392a2c2c93f05fe133c32c8585038e302c0208e4a8b0b198ca3393250b0910b604b8acd012e21f431d87c30cc610b4637861d10421f4c3ce87af02b6345a216ca6b012e10b443e442f8cc60cca216c7c3107618ec6d289bf0fa61ca4216897917f510b6331842f085a37e49df8584937f1904aad89bba8ee0e6c5f1483b85fe208418387d30fba1cf43ab854313760cba31dc9ab058618ec662883b17e926ee13b81511fae4e8241dc9ab05fe133c41d866e92f341f499c463b89ae18ea3e4cda909ae37423e1c0450c922f1c330c2ff099e207432e883b106d197665b84d71995147ea828274840b0a5418384cf0cba198c33086230b6a) (ReplayFast.packedGroup 6 0x2a4411784ed2bf211ec208844901f25acc1a6839f14ee0e140c1949e80572934117802b08f6010c546425d8ee259f2021c231152228d414980fd2d6629dc117868d05fa185498e8909151d00ae0918231045e122c6ba93b700863f3c01590f884635094117ca3504ba071c1178a8b152e16a454c804520920a0c118425d845e2a2c54b85a91532011412e801301be2a4c54d852b0c3a084494487d30fa20d743728a35157e298a141d5fb152613640868a9084bb28d454c822f028e071c53180452e1e2a6a118c60d0c0508be54c8045153608bc13a8a92845f2a6451a88210fa61ebc3ce861d081e286c54b815b8b4e056a108c0071041081e04d87ec83e716d428a41e79356079a01cc039235a4844a1441e78696066a01cd2cd274a14d40f982e503ce57f401c41f3a35a170c98192cd05ba07cc8d693a516460a2c17d8999048a0fb416041f3828a09d20edc52d1f6d017e342877f00bd062eb62809681971044255403d839e14ac2d5829504161b34a7693f50e5a1c9c01e83d90eba4bb47238bb70b3e168c70e80cb07be097c1f9818b25a106e60a8885a83370bec14584168307186426f8659066905ee26c96da82e33ef406f4159858e1f4a0aac6cd12b50526b6a8274827f1664521413790c2283209ad6570ab504a62d58440823724b4450891111b613544eb410d8802509413a40f18b621b7a076cb4d0b6a2d2a071c6172a95031e5178a15039e295a062d01115ad02eea778f32814b20644b6409da9de4442039c415084101be9ea821080d7290c022928880bf1034094405b8fce3d540e387d30e7a014e27782ff013605ec260404b879e01ca024d3a52842014c7064039a842014c1a689ab071d00b6183898e80572a442338a8c802328ac56f8a7329de5e4c5224001807200dc1da969507420ab438d802f00b600b400880070462017c522804b20d6400c36c8049253200a4359802b009e018c73a800101fa2ada02fc0390e3600dc02d80110462076cbc8404b80720ed40088007005e0ab42a083a10096409436c870b0e1e1622025c011000e15041d0968e809318d40dc82d0802300b401c802f055a0ed41d0902d0022012483d402d807200dc02d871b0c6a012c7988f1124525aec1684011876a40b401c839b006e016c01782ad0a820e840db939506e641ec8ab802d1cee4e1c9fe86b30d6a45148ae92990df6093c0f6801106da0f6c035405b807200bc15683b50742020c03f81e320f640b4024d13518ca39da01cc39b006e529c91980bf036a0dcc8e48037294e48d466c40378abe50848d2402fa1da01241d9809d224200bc01b91230072429c02d906707be031ca2c405b80b600dc891802f07e2061c03e805f218a46dc02b82eb019a066a024c09d224200e48539125086201247e780ed005e449428884f1186a34e2024c037224601f404e9121005e0fc40c3805b00920ce202dd0c5006e448c01c90a722b2016c81080c52442419a02dd1b70d72029404e912100b601ba04ec039214e43148ac91b70d724894800902081133d9c359402f8072429c12e912501120274810802f03e61acc05080ba813b097401c83b501c6448401c90a7224a10c401b912300b643140a480e127aa02748334089a24a00e4044902101c64484076c3a32251038e0a48154813b0f7c710404980aa0e9406686a90091022e3d589e30e3900de045825d21da061c07190670072429c064808b00b600dc1d9805f218a1b7470092df0a16027420440e387d2022c01b8f57076637248e0840902d61a3a045c08b11aa419a045d1250072429c01a90ed0192038c893808b21be130c8cd912108624314358850b2911022e876808b2249038e1e080e30072429c01a912500b600dc7ab80c9030e144471a83db076a47042048e4f0d1d038e89191252042554c01c90a7005e016c1ed83e907ce419c89083a50235031e36192bd00bf00e4853805b00bd03160c18039214e032402d803722b2380436e850b25be51641ed83df22420eec20440bba2b2431204ec039214e0f6c1f4945920cd022e0c08039214e038c862808b204203343f981350dda44840ac849f2335022e01c84610292431485380e300b605548908df51c221b4a02fd3c32189012601981f280733d647ab805f0072419c01b8049011600e4833805f02de3d5c7ac83cc8117521c04e4039818a437c0b490ed0176408401c912100a2017c7ab8f590116148c892408b81160eb443682751b89022e01680c71eae3d641ed808b0a361b1489386f91e5d031687680bb2042017c285805b1be61bdc97092bd1cfa03140449124818b017c02d851d224e431407494608177017c01c9121027e00dc103850b00b60eec0aa90c5021a43b43ea86f7257a03b41614039827e431401c80bb0d8a022c1ed83df026d02ee02f850b00b61be43ea90ec80bf016c02f83a10176448406280f107b60fa4833803902360ce209fc0c921d9046e73e80c71d0903c687680c501e202ec890805f20ce0e8402d83b3076a47048929021093e39f42e086b3224e046c9e990df0302535486240f1818a02ec890805f1eae3d640b88d2302de087c33c8e4b2252171c88f912b04a640c419c40c581e2031489240f18766017a062c05f076a4314891902101764484019805f0742016c45c906702ce43b486f8e1503e502ee1d6805fa7fe))))) (q (q (q (ReplayFast.packedGroup 6 0x32e30c820d0c6a00fc0278411008e04dc9dd88750196070c0ba420d807e11e471e82ff082219643349313088e58540518d7f009b0c7418d80c2808f0e6c01fc411007e51ec023820d026e00fc208839d009a0c341f6854a809b0e440268e2e841b00fc208947b09da0bfc023804f026e02642088619041a09249ea804d048e199c92e8c0b0721091eba58678841b0bfc09b8619041a4f541a782470cf213ec05a82c50145091e0238137009a013c20886190cce497404d8390841b104402386350c3238e413091691c7217f49c58dea83631c1ca3d4047807e04dc0278635082218640d88193008e4eec106853e808f00fc09b8099008d06c601f841128f600fc09b8099009e06c4023c165008d06c631a861906a64eea023c2ff082219a42ac844d008e0a2201fc11105fe4c4c31a84110c3200fc0d882470382550a123c1b1009e00fc9dd81370132104430c921b048e14fc2bb91ad05d1091e027803f277606c429e839e8363013c01f86350c320d6201fc2ff0512091c1ad82ad0b2a19142c5803f00ae09ac01383470ad2059c95f85670f8a03a436e8699035e06c42cb938b0b3509ae32c826b04fa484ca4f80a284fb18d43d3426b8b1613ec32c82ad0ac246fc05182c51046165c05a8567035e16dc1278c28848f0bfc9898137009e10442229581069a0e7c1c882470cb20054bc5824104d6527c0cc83fc848f371c9dd420d8386130209bc9db04ea026623d8635012a199c8ea409585fe13b48ce404f809e0254ac3404f812a0264613804e81330254b13404f809e0bfc8f58ea1053a0a7c208809528f6044401486190c0218d413e84ed0a8a3dccaa984a5073a059404c813713ce0ba209bc55d026e457204cc14705d215740b8404f812a0a7c14e84eb07de013c014835522a9025604a829d053e026403f820c8133104404c84771eca091c9e24099853a0a7c16983bb0c020ef49f882e3017a4c6498187b301310ef614e82ff0ad202540f243bb85fe1044275807312524c1c2b442d385fe110c222817c81330a7c30082ff05c602f4174898d05a5025614e82ff0129013e17f841101320c34027856885134f5448f806c82370a2448781e301be071c442861f02350b4e0f180850106020416988cd22b90e668f0829514e50e5e7448e8b0cf106d60da9038872b4d6ca0e439387260134124438fa95249f21c3c60f0a490e16355978a86f70d9c1cb43738cca1eb439895ce86db03f4273436b8d9a29aa1a5c4910d1217d48f1434994860114a11415d830e0fd40ae4343a3aa0d44326433d800e18f219dc6210c7e264a19cc613075e275c3328277038e1d143f08240866b4554204432389a213d4b4241e7964604340f342f18b4e269a168cfed01bd05c64ba81df2daa05564b8895b02e2259c26d896502aa077c30a80970d16257c14a84d312d219648ca80a5054a1c9c97689592e4e06f44b093f912b9077e4b981710cc6256c0aa896d12e201142959467038e02944ba861d10424a243e987d106ba1ebc0ef89011131077e0b8866312b62afc4af40718c6601c20b8c15512da05c44b285ad03be25cc220897483bf05c40aa896d05a222644b389650b5a256c273815512da05c44b285ad03be11844ba86510c1e4864168896712b61094344869b23aa25bc317852913ba2572168c15512da05c44b285ad2daa25cc0af896f0afe267c4ba41df83be1a24a1296952d8a25ac015896712ea19440b8896502aa25b42d6860f1c861f7c4d991ff0d7e25a20efc97302e205544b689650b5a5a5c4ba41a9860e21020b8c15512da05c42d3897082e325d40b8896102aa257c328895b060e275c4c380a482e3256c0aa896d12e2169c0b880a513ae257a0b8c155013605c43f6896a82e305544b689710a56194c4d1815512da25c42d3860f008a25cc9fc888912ba25d44b4882512bd055608681710d1205549d283d715fd05560b8868907ae0d740aa85370a6a0e7a0aac17105e218b4344846105a2025c4b386170ab604d40aa843328f2102c4b48659037606a40ef41558ab6071c3bd873102aa257a178d3f102e10b46b6a817185e205c423889db005505c6178897312b60cd43e9872902e201144ad897312be0c8c9bb81c701f2515c06f41718c3e25bc29a82d102e10cd68ef86410c42001c4ae42f192e61c4c49c809712ce25ac4ba897312ca1ffc178895904ea3c644b88b271df225a2178c8bd12e50bae1fc849c85a33fd44af42c389aa32ea160c127269909b632c826c856b13b41c341b989aa06e2157c4d31d290a263638096850717b433586690cce5e3439d823d26da065432c936b03ca26ac50742678ca617a2033c65700cd09762348c308463183c178422f85fe0ad20dcc5a92d59060e05b8b7a80870b7424c82668057010c53b802b120a2a6a021c04327f208ba021ca4d153613f4015c22f005609bc4b1402b84622a441178a350056010c54684ed08f6104422488d901f229dcb59829514c5010e0158a3504622a4411780fd09ae119c0c18a8f09c6010c2788a9b27f229dc0d093af2479060e51a822f2cfa1dec9fc875723e229da021c183146900ae51a8231152229340158a9b00862a3407e825d151e138c0c1cf230372298a021c22f0c5a11ec208845e805728d4526802b151a03f42788a3515364bec3c2402b805628d452682930462) (q (ReplayFast.packedGroup 6 0x2c0403b807d00f641bc004907f2eda379a004c07d026e01dc04380692116059c4999053023a42247318009015a02a405580790cfe00a447d88e5126a24644928303081a0484405889e80d3021c09b8b0100fa01dc192907f00fa01dc829807b20de089404f80ad00fa01dc2b0857900d241a20b3c07d026e01dc0438e6502dd04de09b816682df0bfcb44416780ee021c03d8e5712660bfcb4491c0826f24cca8781671e9e034c08e8933010e01e403e807720ba417c82c867f005204da0b3c9332a1104764998087023a065c5808c1f238104764998508810f0bfc9498087257e1a248f1807900fa047409bc8e5126a249477587870e8a52e4454411d85fe4a4ca5a8087257e1a248f18097013604dc08e879102ce242c48d8611243216a4497416780f201f425b87870e8a059c0b4c8c52972221a0b3c07900fa12dc3b587f90f0e1d1427a807b1fca52f446588cf115e390c603862f118e126c404413780f201f403d88ef124e29ac55791db1fc904b60cc8848823b01e403d92ed023a23ac49a8fe511a10476976877d00f201f403d84b709723d8c472408782da021a065c4e90196021e0438c0e81a75424a9b9214810f01f403b807b0cb24afc0698e57010e3992069d2bf2f1a196404d8e790db6283a065c07d00ee01ec06592bf26520f1472b40cb8102209c240957b019644b42788e9700f201ec069886710c621fc088c85f01d31894ba140d380f201ec088882e819703a408e80fd0196218c08680d2823b01e403d811d10d60444467411d9c9e13a4b64835b02de05a48cd8b00822353b40e7810d108d03a603b807b10022024a5c874107b2391c086881681a701dc03d80fd1c8a032c46b4087aa6e09b2040c081010e025624091dc810f253c452808712863bf406987b6810f0434040c081010e02544aa8081010e0254452893100f201f425b878701a71d14a5c88e0812b4b1406980e9012a01f403c8111096e477423d8924822347743c38745297211ec46740e9a3ba118403c807d00f63bac8ec878306ba1d740748a431dfa22a444e85a5274a212a074c07d00f23bac3c387450f021dd4b3e94b91011034e96291dd112e204423d891b01fa2344065cfa12971021e040893d124e4774230847b258a28f4557881301fa3da2040c087010102568ee847b1121021e17e868d0c2a2422040c65909c622944a788e129721d043ae8efd1932250a03ac47b23b9013e1c58096804b013c04080750b5e087c39c8007081e28f4043835d004a13445f9911508c2404419940878e72001c20788ab0c3216bcb0181d7180613445f986590826381415a84610c821f4c3ce91411485020603a804f0a82020404380951b12136406587d313a23352065d1eb1416465c239872b0c8102560af804e810f0204027807502be3762040d59d00ea013c5ed960306ca0d746138bca80eb01d404980070c3a19442d78885010201d4049853b009e28f410887d30f5e13445ce8a4309a231440af8bec810301d460b804e80eb013c03a87390a7608443e987d10f5e45dc0408a3d09a22ebc2098a430d02057c5da40818dfa1ce203ac075000e1ce203ac61d0c7a1f448bb87d30f5e16bc32888852bba013c51e84d102be01b45ce8ba308260474521406d90a21434a05404f8e72001c04b85af081e28f44cf8be708ca1e4a012c99f004a2fcc32a934708c250ba012d11508c21e4a00ac015004a115a00ac41101020bfc02784ed23d6009436b806d002a03e4014803f202a0f2c173801300ea0c8411c914d20520ea48a74081802a00fc04090150641020600a9015088a0bfc02784ed23d6009420886d700da00a401f82e704ea1ab4305914920520e9c8a7407582e233a46ae8d4b187a16845e4406d80da034c0bc4015805200948f584ed009e00fc208801508ee111403a82e7002608e422d40758af619648df8334802b4b6c32c85f5237e028c91d8efb08be005472093150b6d00a604a86672d890096012810923d6013c01f82ff019600a41468efb05be133427d83cb002603e40ef8a8715c62b3452285a114b900a6012816705fe09240888109010202640148245019600fc18f80750d12013c13a84c880eb478c13680a2804b01d40438025019712b4348828b210901d601f804f05fe01d4043c0cb248a021a065c4ed2d92013c13a408789da104402782ff036205f203ac4ed2d92004c45b91eb05ce3fbc208947b06ba5b9c0c98379283205f404393d5185627ac5038a0109b2183c9d1404f80ea013c80a4099a732092203ac34b08f201d48f5803f05ce0c8411c90f3219e4534096817080eb00fc009404f807e38f432c8669297658540518321073648448d6403f807e011e613839b234900fe8f58619082218d40278137007e011c04c8075016b05941e7855880eb1324426404789da011c30c8635007e10440dd81372bae0792023c0750cd219648f5803f055a10441ce91bf2f16011c1ad844d293e208c95f83cf255a162c35084fb0cfa159c16283f101d210742cb80b50476408c2db92e70e49011e208803f0cd2575c09b83912f1619648df91eb079e13ec16283ed083900fe8f58137009e18d42088619008e00fc00f807f10ea2b64304403f808e00fc613837108220e0422581090196026431a8619005205d496081c105d2087427d41758196026402786352df1) (ReplayFast.packedGroup 6 0x1404f85cb00d10226044900080d3061c06490010d6a4b7ca2c83db0d66028401a84ff25c201a405683f122b202aa056c0a100aa248c4ef830907aa431a034d0010d6a4b7ca2c83db01921acc02a806904b6517407980abaaa6432a034c18720021acc050948d043e00d427f915900d20ab48b790c280d31b2416740058152061c06490010d661d1c98b803509fe0caca46821f015a3b2400280690b9602cc36480aa8167517475c40698b96194c32b86511ee2095c18c8215055a06b40d99277015500163298657262e087c7cf80691f0e089c12b8f49042a00140d98f6c815b02a480086b30142523410f80ad0456088c8ac8ea91d663c040db86b71fa102b60c380c92002523401a84ff065e1d5439b87530e2e02a435a92df2b721acc3c4929901420cac0568f670bc2175432a865105761b641198e9101661402056c5e10baa0ae41ea80ab1d72087ca3740ab9ea6172c7b640a98012061c06490010d721be40d386b525be516426c95b924c61acc3c4803509fe4b8402a83f502ba248c12f809f0ca21954280409f865e1d5c1d780710205021e086941880fb025c4eb407b821a078201ec009007901e607c805280ef03e44ca40718c2238a202fc05f23f90026055809f015a244c00487d30ece01c403b8920801302b40048087065602a400940718156027c05689130b5a0024022807900f61e7439e807106ba15342f282f911b901c63bf807d0f3a032c055809f015a244c0048045010e0cac00991c526c2123c4818ff100e2212a03ec09f015a244c03c807d0816104c49784d50971032e055809f015a244c00480870656004c0228025127621e459c80ca815b02ac00480451dfa1ec431f87730c824504230835d015a3ddc06940ad801201140558efd0f621dcc8a0835d010e0cac009863f04221ed43b5809f00f201f41ad89d50159027e0558009010e0cac009804500f201f404f8efd0f621ed431f87730ed6084419e8641228211841ae942f01a62494775846d056207ac40f40d380fa01ec04b8ccc813f0024043832b0026027c3e980a8813f1cf404f40cb807e2482055c009010e0cac00980ab00f201ec4a982110fa61cf47f288dc81570024043832b0026011405587b10c7e084419e8641128e187c42580e908c20024a8281f5120e11a449240ab8012021c19580130156212c03c807b019603a44a3821101a61f4a074c009010e0cac0098535284207ec004804500fa01ec94381f9227d032e00480870656004c055884b0196251c07487d3042103a6043807900f6034e39e8fe511ad032e00486370a3d02ae03e807b0a5a16942d189470b5616a443f89ab123102a61088952810f02ac00480870196024c45d86210152264a065c0090152084442c40ab815200240658045284202aa065c1c700f201ec41394ed105d02b649a8eeb124902ae31e861f109502a604380a9015501de03e80770b5a0f8a055c7d30f5e1cf40558efd013d02ae44e94b911ad02a630b87d30efe01e403e80a90c2e04343e9873d297228f4348877f00f201f445484b70432225a054c8e50d22043453584b70432234204fca4329722372043c0090026021c08688f1001223d477e87b10c7e084447d408791de021c3e9873d02d1021e0048045010e1904406846523d623a2043c00908e6465c32080071165020630787348013002442a4029964e0732004c081019620d4004802900f201ec417808705b621647f283070e7a1d4c42191f10ff9021e03c807d00ee3eb483b809f21c90026014800900f201f403b899d0642021c0548a6b11ca22bc18590e920fe3f0c0b5816d00fa01ec34494132d12235c5ba88cb11ba14ac26c8fc4815300a40438321133a01e403e80770152230418182f521d241fc3a0816b02da1d743449413128e3bf44a940a98052021c190899d00f201f403b830721d241fc04fc16b02da4672043c07900fa231447d88ef11660c3c3cb87430e8a1dac3fd84b70f0a323c475402980f2021c27888590052027c46288b30f2e4d7c74f409f8052216404384f100f201ec04f888301d2220204fc009010e13c442c8029013e20bc03c807b2e8653b43118625038e073c42594211175027e03c807b0222218a014c835108621640048029010e522495f809f0ea613c403c807b0d1220bcba18bbb0c46068442595fd100e055204fc62f0c2a01e403e807b0e7a1dfc7f284b711a212fc84c4029810e5224014408780f6027c054808700ee41c40b68f83015902a6004807900f602a406980ab10e6219c4318fe50e7a1d4c34495891dca2002055c0090156212c05480d30ca204744628a6b0d1257f446e9589012e233c2d581710c221faa08ec0a90156212c03c807700f60bdc3a083d90eba047449d85ab1dfa08d4ab88936823b002405480d300f201ec17b873d0ea61d043ae87450ca21a2408e818b0241047647a8ee50239048603e807b0b56168c2e88664823b562440d40d380f201f403d894111f621fc472865705ee1d043a2873d0eba1d4c4a985ab0b460cc42e8850f0cc902a605488588157021c055816d013e39e4056c16b233902ae043809f10b218b42b0807700f602a483681952916117c24291a8815320d4183882e813f021c00486152652034c262862d2131021e00480290436009c94f406984c23ff2014c009001639ca004c087026e))) (q (ReplayFast.packedGroup 6 0x98c30b8619040607fc00c8023004e0e7c243811301b2384c0528e071e1e383a06cc4870082049c00380d8824f010430b861529de05c473d8131024e3a8a06cc6171e8a11fc052401f84c6521406c8019003e470c1018291009a483a0a2d2af04c6010430b8619040607fc15680190046009c1cf83a1028a044c0c48893014a3bfc75382c11cf50516131814505ae3ff20a2c61904260534089413f92fa1d4428a405f89ea017a09ac30709ea199482390af06461d142ed813f05e5043e17e909309da15142ca40f389b60db2078c29504cd03be27a920681c7187407840c1860e10aa05fca3d1c3a29aa05ec46901e502de58e889b0d9902ce52080250f3d02c6298852f0dfe02ca04ec1e1013902ae60a8ba1197a32cc4de86212a4d02a611e814680930bf416594c8805f047c09b4029ab760e4a010cac91fde54fa00dd695005e00a4344801b066e22d200dc02f0092008400d978b20990126010802f003647741cf847b009101fe04b8994805f00a40108689021e18bc8ea8485003639648de870d005e5d7c16a402f8c2e1c4405882c50aea5e2c1ab40298d1209bc01491dd068500a634483d7004209bc38686891d6a173c9ff8643005e00a403f921104e2171203fc0210e1a185c9d294210a6a21bc1f3845308b100a60108029274a508423d9226805f11ec0178049005100be13786890b9e0714010870d1d6a185c01793a50a6a21bc1f3841d08b100be344826f27fe0b7c2e780210036413417e89cd2ea900a634485cf021a5e5c2e2401b803648a4688878b1a11008601096d513564724344813507ae3832010c5350a6e5a6200ecb23023a185c05b801d017a03040cc85072a1a028c0108029002608e417081fd005e453c03f8535026a106a03fd70915b615948a840298c2e0d5c3e5853503fd0086344862d27e222d422887c101c620e200ec0b7021a007428486590151007601b82ff016e2c8c08e81c703ba02fc014801d004201fc0a280ab131a1f2c0094029821a047405b8b23017e00a428440bf8d1218b432389b70f820b549b992110b9d02de17f810d01de02dc05e80bf0a12138c42440ef823a055413780ef05c21ee413a40ef82aa09bc13a84871e320ed4077814a82ab04740aa82e904ea3c6400083b501de004c19082390a8e05c20aac605026a47242fd8601023a0434344919d07ae191c16f96bb06ee0e745f88764828b2b6c471895712a2229c09088f8826f0dac51e41218c4607ca08ec1e903cd00a632c89a90051044632a8e5e821f1a24ac4868905be22d2025c2ff009504068f085e7116103fe7fe85ce81ab080406a92ab0abd03de03487d3000e1834374899f0caa2b12079c46f155d01a603483fb01fe0404003882101e601a4086864113aa2b1407b95bd022234dc0878d5b1a8208c464e411188d235ac6d887951f2103de00380f6820301a408680070c82208454984691b563fbc1ad83fb111903fe200806881e70cf430f8007104201a40868de108020cf430f80070c8220846ab970308d2103c6d6803f16fd01a631b80ff00d203fc079833d0c3e001c3208821022237642398100822303fc31b8103873609d2080ca0b1aae25341d840ff81e600fc0038641067a187c41080ff08de04041cd8b7f004a3782080ca93004a2d0207fcdd3004a2dca079c0070c820cf430f88210c6e26ea045c73317350026004808a81e300240c640e9801237c2073c00924bd0396004869881a700249c940cb80121dba064c00909f102ce00486a2815b002492740ab902a07fa054c41901c5027e8ee82be811311ac1bd4085839e1772041c293055101a61d08274806b0114a77400f874e00aa002c131000a01a40548187291a00d427f832b043e248c1258279011202aa002c00520021ad496f95b9030e032435c86f9034e516426c948d006a13fc00780690152142c1ed92630d66028402a83f122b21f7c08180850742428c866400f8012001405481870192400435c86f9034e1ad496f945909b23cbcadc86bb0e021bc493186b32532523401a84ff25c2020c07f8103001e003407080e701ca184403889a1258e1a7c357875b0eba0f7c0ec80ad013e088c13c94ad13da13dc05982bb056e189c0f740b3a53207b405940ad830e13fc94c8747262e0154764918113be13dc056830304161b64059c0b3019657bc2c485708197175c30f85890add02ce2c38533268e18a48c440ad84ae085418c90ab0b3a07bc2eb82bc8107061c06490010d721be40d38069000a02a435a92df28b21364adc92630df61acc3a3948d006a13fc19592e100aa184c07886e123a21d3c042809f011202b4041822704ae277c4eb957509ee0c62041c6130ce246040e48082815b136410f93bd01e6092c055cffd2199020e041800f01f60dba041c00901060402042c0090c261b843a780f123a2032401a822b04f202ac15280f301f60a5c1f0808386c21a52034c009000a061c06490010d721be40d386b525be516426c83db1e5e56e493186b3291a00d427f805500d209dc1158223294209e44f680f309e6330405587df043e02b4015808322263c043c6408384e6020c89e90e3010a02ca041c2730106554c8754083810602ce0ca8144815b0ecc01540ab8202040c07286131d4a03c2034c035030e13fc80086b524c64b7ca2c95b901921ae437c81a709b2) (q (ReplayFast.packedGroup 6 0x35bc3e785a90925015641087d30e7a54444fe962880a30a2c08a40418e4e45dc59f94bc806b22fc015403386ce00aa018c7dd0eae1f4c39e8bbb26ce0234b924029808a0b449029456804f043465e402396ca14ec6df401f8cc6194417895e6803301144cf85a9194100366e6802516d9001600c80050d3a00140068243000a19cc33a861900dd00661da8004801b00141da8fb9001a00ac00286730cea19b400c8fa707463ebc1df80db072e3c3475e840922b20f6c36e92df28b21a7472d4019800a185c30c964a801b185c30a861908020fec0158fb9071a3e9c0228590800b00640068005003e19cc2f585f30cda185430c85cf080210141d980311c66381c71380291c2e0b541598ffe801b001400f83a1003219cc336840508020ecc1d685cf004600c40068fbf1f263b14067812f00ca1aec35287ab1e29003600f83b3075a008c00c80271d6e04bc3398005080a100433685cf00623e3c01983a100c61acc050929900523d44761800d1145009e0198673000a007c2028401003219b42e780310742033c0138060806309cc09640278d76007c1d983ad0046009c014c0190cda0c52013c0330bd617cc30a82d5004e3dac7568f5b025e094402e832b0051009e2f985eb05aa1a94067824f05020cac0138123025e30bc75e4027819e009c769945d1f99009e35280cf049e0a0419585f30bd60b5430a80270053011411c40278c2a0b847d14023803219b42e7801f080a00147ec8f971fe63b540f186bb1c821a947e387ab1e39007e00f802b00460ea401840238056007c23080231c56010471d4023803e185c30c82a30046380a00fc01f004e38ca00fc0190c2e186400f80271f2e3f641c6885d069a0f6c733832d2b763b2c74980bb1e7d009e22a8004803f00ac1d3800508aa3fca002c05101b2029c00283fb0056185c30c838d003d001605380d900560144002801f804e007a002c051015e036405380190c2e19d430c838d07da0d3419695bb0052045c01a8e671d26001478e405181b2033433986170cea185430c8051071a0fb41fd8c0480a3033406c80af014e014402a86190c2e0fec372405581b200ac05380cd015e01441d38f25019a036430a8619093a050401580a7015e01441d386730cea19b407580af030e036430a8619093a048c066802b014e01441d390010d660284a318ed280a3006430b86150c323e4c78a805107b60fec24e812302823b1474791590dba46dc96f86b928b206fc1db8e611e7206d47af40519e2a185430c8051093a10240a080d71d1e0014730405180a20fc4aa98fd480a33c54762812b080e00647c9805500a23f847ef81e300123efc13980c3032a3bc46e48fd5095e3304747814102e10146762812b0a16061c00c8f93019e015430a825301961bcc028832b16b502be06c80a71d9e3fe400c8f9b0056185c30c83a71fb621741a6838d1e4239a4add83db025602ba06cc3b30bd617c422f405d819e0172066c5eb0be2117c1d9802b014e23f42f585f108be0ecc05380190ce6185c33a866d0c323af47c58fa710ba0d341c695bb1cb60cb41ed8f33072e02ee11589ae815f0b647a040a78bd617c422f84611c6e185c30a8619076600ac05383fb09060e347158e230fee0b9400380690ebe0eaa053c3b31c0e185430c849d1c46048c1d981910032387c0a08e0f1c060344a3186e30d4a083c00c8e1f0cda173c05385610b8615e470b824f2cfe4b5413f8e13042e386a053ce3b0c2e18540b240a5880200aa028c187035501061d183a71c6500d60158619017a599a018c6730cea19b401580270062014415180ea8063185c30c83ad10c9009e1d483a51fbd007e7ec83a71fe5006600c8027003e0b5c0188f251da605c433986750cda04ac0928e3b1d0203aa018c019003e009c16b86170c2a001c0b8804103c253bc77f8ea7025604947098e811cf5007e00c8fb9000e010430b861503c202ea00cc6170082078430a80191f7200d479940198082009c1479407050e0064061817f0c2e078433986750cda185430c833705ca048c73f839b012e00ac00f8045017a3d147698ff31e4a3f3406380c5023e2a542c183110e9203ac71d80e1019a039a00fc02b0c2e01040f085ef0bd6185430c94ef003e172c2be934b129216fc70983a71e71009e0138041014e1854170861703c23ccc41680c7064e03141858fa2804f17cc013826504c61f2a013c0411ff9007e30b86150ec100660f88019003e009c30a80410c2e078411b82e929de03742f585f324ea0b3400940278c2a007c30b804103c200642f585f3004e00c4a778f33066e0b52018c041003e009c30b81e1000e3d14020801f004e1864018909f147100c600f80070082185c052846d0d0e185430c8ff307f60baa013c6150c2e078430c82e51e6653bc06380a501262ac45528a3e803f010430b86150c32048c00f802706560784057802b02ca38ec7a2803129de03140498ab108d23c940c284fe815f009c00c86170082078430a85cb07f21a1c56d94ef1e563d142b28f46804f007c02086150c32009c200809700260e0a013c01f0c2e18540b288c880470144432401f808217cc00c87cb04ca525c16b93890c2e0784156866d0be203fc00f87bd2b01007e09186170c2a121c0a081651ed638ec74c8f451cda3b4c07080ae8033010400f8145255e) (ReplayFast.packedGroup 6 0x13ec32c811d009a028c142807505fa19a404c8edd02f901d633482fd00c708f41418178809b19a432c821f0656012419b93810952024404d823b0b6e0f0c91f931525ce1f5c33e91c1015a0fc43274043823a018c14580750086427481a934f080601341724075892a4772031c09509d2010c17e85450fda018c048934f05ca0a2c026909c80c713a427d806280871a4c27482fd00861b54200811d040e029c3fb802105ae155c37a80a900e9029e08e84010daa081c1c680890fda1a7432240a585fa014634880508143184c90c40798d9a37e40e38078800b001411f409f800a1a3a047c00511bd0236002808e81130014a43407f800a465203ac00526d901be0028e0480cb0014a484063800a46e2030c0051c9501460028678809f0014304402f822200ba020cc890041008e00295d718fd0086009802b0082008c0278021012601446398a09154a36aa028c093159201443e9868505fa01844f7898104ba27942778045140a01544de40618c3a024c564805d0032549c629942b01f201843658aae80c3024c62982fd00a21f4c39e84e902ee05443cb80aa80bb001421e4021809e0104049802b00ba11d401089ad01f2011443d405d80ba024c020806128e22b72030c05d0046010415084e501262c2417e804518e2015460a405d8126305c02780232a7e017463995f1161d017604980410046013c60b80192a7e01443e9863f0c1a017408886cb0e29017639495750e7a374c5b58a6b2aa21e5c92382290946124a028cf550411013e8f58005009e13bc08582fd00460104049802b03c21a4433c89090f3e0114a998595003213ec55880c7018a1034269846910423d2c6dc867b0fa63c4c3bf81510972163c25d404f8d0e008e0498ad7009e024c31b805100ba0b94a9f80150c6e00ac1c6849d22a6008c20f405d8056013c8f580bd000a00ac0278f550fa61a1402880930d22008c10c8d77155e252c00c405181360144085854a80a318dc17292cc809f0114027820705f6014407c8ed1015240d484e83011aa211843f24051808a013c41087d30e52081c02080932a2230542b5952a809f024c0028de509d20bec34794872852006402483fb2382144c6c24041812628fa011c00505fa1a4436589090031007e134814b03bd006600f8a7d0046013c1ed80190082060c2044019812a0062027c04f00324b1454f80050046006400d868d05fa0104277904d0a8a13ec1c2884f00a208fc1c4404f80ea0062020c01927f229f400fca3b003e006424493f10031007e00f8171008206840278ac5039e34845344041803e2aec0b8804f039e010455680890149010600c868b09d2013c0e785af158a1234020805d0c5e541a02ec019091a1a6c04f8c610bf214a45b38f7301f20d74b5782aa80830104abb4053884603f403f404f809e2aec510801502e206845628aad01fa375c534404fa84a0062013c3070671008eb4a8018803f006400d8abc80332b1402e8ac300262b0c00c801f0a762e745618019003e009456080690fa61e7400391410f5e04a484683dd07f62a7a00fcac1003216ac5618129003e043413a8097071645ac4c4811a803f0064560801f04162b0c003805d1a16545c5f5401f958200642d58ac301ee009c469804f197900665608ac3003e008c0298027197a29ac4d58cc70031014e011801f05fe2b0c03487d30e7a1ca402e80610d9a37e40e380f9248a037c685805309d20302030c023003e2b0456180690fa245dc003805d17d62ebc4d5810d1e76502c5e78a3d0a2216a44284023803e0bfc5608ac300d21f4c3d7879d000e187402e815b22820d74011812300c601845e78baf17de583c6cf802b17ba0c5c51e406195822b0c03487d30f3a001c8a0835d0b4e14ac39e87290fa218742498abf099e0304030406395822b0c03487d30f3a001c8a0835d0b4e18743d7801f02b619440318ca117de00ac07b831719ad008e5608ac30c3a01a43e987af0f3a001c00f815b0ca2008c00a806280472b042d381711586187403487d30f5e1e74003801f02b6017407b80230c361b54af64023958603dc267801f05fe2b0403487dd0eae1f448bb87d30e7a1ca40038f3b26ce00b4a05806d0182061c12980d10b722254074401f962a01745948ac1158601a43e89177000e3cec016940b0b6a2d8c011851110a2040c00f402395862d7c086802316c1018e5ce8ca10fb232ba030c05d1586271c53d8d3f19dd01760028ac300ba018c2b0809300c21504145869109ba01948ca8c0b07f202d2032c05d00c614a45618093000e2b1430e814707925832031c0651586017404980690fa61e740038ac50ca2018c0a381c72846370c6b8815f0fb2365a031c0631586017404980690fa61ebc3ce8007158a18740ad8ac080cb018c561805d012601a43e987af0f3a001c562861d17da057c145869117ba13744ad8d3f179e056c521406395860174030c093158a008e03487d30f3a001c2a085cd2846008c1a4405d957a2b0c562804500ba0184b8781c7028e1c8413a406195862b1402288210fa60474328860d021a09d434888c300c22d946db88531ae1018608e8ac304ea1a44461810d158a2bbc5f4812880bb2b0c5628045157a047430e8651021a234c65f8a6b162a0e2c2d5845d195d014e56180451b7e2084a88970f0fa603e40e3873d00a6)))) (q (q (ReplayFast.packedGroup 6 0x3c6200fc105003d00e606f81c7005e3004009850b012e00a402286410fa61ca43668a6514ea187444285a914e100be4ed802f01be071c0148637008201a43e987290d9a20c41c5402f8c6e24a41c540298c6e00a40178829071500be0068a3e8053003451f8029148e004c285818f1eaa18fc60080970c1a1b7c3f78a368053291c009850b012e26ac50981291485004e009800d005200bc51f80391502003403487d30e7a2b4c02a82ff14da289414a820b2e4a2b5a02ac00d15a6194c034863f0c1a0fec55185a90dbe36f426d8019156219641e54039801a00bc51f802909d2004c00382fd00862b5c5128ad300aa29b2017c10d0053004c03487d30e52003451e8ac7005e29fc02e8a23007229ac09b8295038e00a404b8acf025200c201cc00d158e004c03487d30e5200e202ec00d158e004c03487d30e5226ac01cc0df038e04da017c00d158e04745658acf001a2b1c0098a3d00d21f4c3948a2314d61b3409481c7012e00a406f4013802600e40178a3d144629545358acf05320c3c19d873f2ca22b2a017c10d005d00e6009800d00ba00e4563405d821a02a2017c02107ee1a1a006c02f002a0032017c73900ba01a43e98685005e018c015806b003218e453d806d017a2abc03a8d6b1efe327a03ac0691b021f4a036c05d00d21f4c3428063005601ac00c863914f6003401782ff0e7a1ca431f860d09d240fc5e68d6b0182327a035c063005e1504372802f00d6018c03487d30f3a001c8a0800d05fe027c557802b00d21f4c6c08d6680d7003401782ff013e018c01580bd00d21f4c3ce8007276627c455340638802025c003802f00c6267c55c85f71555018e2d385ad005e2a9a02ec02f028e1a4400682fb00d21f4c3ce8007005e071ca11805d00d616b4036808d00c501b603487d3038e001c3ce942300ba01ac18282c7155d01ae0178d6680bb071c017800700d21f4c02e83690f3a508c39483490d9a32a202ec79d28461544521402f80d61ce403487d30f5e0174331852b001a00bc0039467038e1e745ac914080d700bc39c80690fa61cf4394806b00190176017873900d21f4c39e8729001a0174035c07914e1017639c806905921f4a017c73900d21f4c3d7879d000e003452183490b4e14ac177400d805e003404980690fa6001c02e854f14850176017800d012601a43e98729016e290a017c05d0032003404980690fa6169c394863f0a821834017800d0126001c03487d30f3a508c0e383fb028d017602e800c805b0f04012c4c7003100362a080ad0e521ce400380690fa20034012802d00d6169c12a8b83163a0a5401886cc80d700940068c01015a1834374809700d62b9458987d907f62c42035c00d015a183460086e9012e02b439c800700d21f440068025005a30043ce840107f600ac0358519228201d2016cc010c1a1fc459a8b0d15ce2cc453d86e90c3a03c2012c025015a1ce4003854f07f601aa006c02d001a0fec012400d805a0fec0af873900d21f448bb863f000e02b42a0800d15ca2b9c57d8255015601b451e400d8a821834048808b00320444535892b001902462a085a7087e2a845c1887701c62c72045c41318021ebc3ce860d016a1ba41ae91151e0e118407c933916422c743408b1a805b057c600873900d21f448bb8007015a1ca43ce854116ea025405a802d06ba006478380f90122022c0598df9015d0246056879d0e72001c0af854116ea025405a802d0032183460086e900d218fc04880a700d62d445888b4d040a2d2a04ac739000e02b4012854f00d500b62a08b750e7201a431f860d012a40fc0488b51162203b401640b5a2825862059c541004a02cc53582c7162102be012860d15f6128451e806d0dd101d639485410c1a0a5436680310e0601d4495815f16fd01d638180750dd102460568091164902b63e980690e71024603586a70a820244054c40100410246003840f14822c343ec8a7b02be24ac597408b8e720094595806914820564592406b8152183404591eb02be256c056806b15ce2eac0488bb4815b18345ed8afb18060246aad96030c7e029a035c09108021874015836500d50246575888b17322f54183955b0afe4c94b018f3b28721e840e881cb033a067c20083f50b6a16ec015803101a60d7c14d80e4811702a451b80ad0c3a022c53d836900d5022e328808b0eaa1d5c31f807100d202445c440ad97ce0da426d804503ad022e39c80070116267c26d8aec8117001c034899f0fa61f4426d879d22ee022c447940b26ce00b479d83f504f609e40c38401019200ac3828ff117de16f2055c60d0dd2267ca5f40a98b5a16bc1fd8aea814f0d741b28dbd005652ac00c40958222260a048c2ad0656004a03acb5109b62d72031c01900d218fc3068dbd01ee134c54e405986c600aa024c04305fa199c32c8669003201241458c0b0482016426e8341068a3b9ca4f91c102ee04f43c7405980920bf414582490d9e012417e828b04824e2c19585b70b2a165c0d792e7262a1efc2b1404d8cd215a4bc68178809319a417e80630cce013409186690cb2010c17e832b09ba0d0491c8049293e026c11d91c100ea164c25485b70b2e19f432792e7247e016494e81a480eb0134334865905fa199c1a08043293e4da42fa85ff10e254ca026c04d02a619a432c866705fa0d043678048809b) (q (ReplayFast.packedGroup 6 0x2420880151e6e010c173832101a63e94011802c80874cac0c181f6805f5b54023800f002a00bc00380e7024900be021800680230054b6a800f000e011c0048041005e008404f805700aa03c4073801100b5015eb6a8009001e0084003802f002a01042089417122a03e41ae8083007100fe00a800f03c247acb6a800905ca00fc00796d50006027201fc0092daa0b9c00780d30642044c887402d81ce443a007c04702910026004801b0012003c1bf8274801f0024613810a801313b4004847b23f5002601680f9007e0084004835b06ba01e2004c007005a03e403780210a5600fc06d8e3d00ca47ac0b884110072025404581cf2ade564cb61872f001e047c39f87b10dce04e409d8057001229ac0d080c08013073c29582590416058470e908d07e6002204ad35d01170254049806d10060242037c02d007e03e40378c2706ba008403cc00701ce01ceac9803880df01948f5803f0822039c0f082e91e6a12c40038039008201540bd80a480cb0194613802d05fa00fc03987c700dd01ce0328c2705fa47ac03982fd0a8901ce27d805080df039c0f0859500a1019601684450822560401f82fd01b60d74032802d088a0424037807902220142037c2fd007e104405c831d032e4e9cada8e3d06ea01cc037839e80f300b4084811b05fa00fc1ad853903a60064437811702f1019600381e300c6033c3ac80c6805b01e4b648411089a0d747f7802d000e28f4535804f839e022a016d6c9019a001c03c85af082211341ae95db1fde07547bd81710c6a00fc0168f37032602d40328d29039e5b6cb5d96c309a21d54088804f0a4e154c3d287310d9a03040d080e5066101961ae8bfd000e18d4063805d01565aec05681a101fe2eec0888753009e1e74293854d02ca019407688ac816b1a4407381e1021d00b606680070b5e2ff405e805d016a1364a5b91ff0e9e13c427a802d07c102f60668007039e5b6c26c807501170a549fa802080f35b2401f804500da0a54208844d06ba001c01080e327e901a6034812b09de01a4059808d01ee022c2778075060e045427680bb081a13a4057865f04ea019c1cd80e880d3037408a8655099e13b4a6f92190efa02f403482c3004101a606e84ed29be02f408a806914f601e418380be81bb133c08a865509da537c332875724324bb427780b500ea02cc04684cf13ae0a5433b972526ce009c11080b6817f133c3dd85d901b902f627481150caa13b404f84f5155e184426784ef015e29ac095921925da02f41838677147a02fc1d7833913ae088404a412b8b52008206ed18d0041022e277800701ba13bc08a805501160f1c010408b89d20334003860f099e48643be84ed011604ac053805d096628f2045c08b14d612cc034412b899e275c07380e5020e00c2081ca3d1336029a02fc4d1023a017a030c059055e3c240dc404381e20152012c033000d005e081858c80233b6c0de400b81f213a417e817702a2010c086800b0a3a4774008400b89d203e417e8177008631ecbc0800b002e009403092790145009627480f918f6010cbc0801700160bf40bb909d032a045c01241298e9e06e2093c60f06e5049601c802127ea0a5402d412394b2007c52b4113802a039a012c113004900ae235802a823f0e8c015411d88c600aa08dc49f0a11045e24f92148033140c00c411589c60062089c4190031044632c8018809b0bfc026410b803609d2047c423011d0416269898a80e713ac03941038a8212f207fc3070ca203dc268882b026903de01085ab0b52169c02280b51356001a07ac5ab0041023e04b84d305fa023c00c40f186ca00aa04cca3d14d6047c4eb406b852a0a4c03540038086068c17d828b023a1a44024807f01ea066c20480d71afe0264a548edd000503b60b1801880cf188c7f480670fe9001e0038ad4813b001c04e4087800e021a075c00707310046003801081d3001c56d40e7800e53ba072c0070265038e00394e281c3001ca0c40df800e1fda06ec007092d036e0038b7681b3001c32d40d3800e08e2067c0071289033600388b68197001cb1640c9800e245a063c007114d03060038c8c817b001c68c40bb800e35a205bc007169d02d60038bd88167001c67c40af800e35f2056c007177102ae0038ba48153001c5c840a7800e2f92052c0071599027e0038ae2812b001c5b84093800e2cca048c007170902360038d8e8117001c66d4079800e36ca03ac007195501b60038b1e80d7001c60d4069800e32da031c00711c501760038c0880b7001c5394055800e2aa2022c00715f101060038a2a8073001c5224031800e2a1a017c00714b900a60038ab68043001c56f401f8b0200aa009d1190031003666785ab1631001e009850b001a00a40038a6d003e025c5588ad708ca540c7aa80f90fb61db401084ef00b603bc51280190dde19640528a808043001c006801f15ae00a45368013156211943f381c70a16025cb4b8f55052a2a8c0a385a900622a0200fc00d000e2b5c006800714da004c31b801f23d600fc0ef8a251b3e2a0401084d1182e0062010c00d000e04a4569401f805200340038a6d003e1f4c3948df901f213b4aed8020803f004c006885723d625b2003c14f0c6e09d406f81c70026142c0178097005218dc01c8461127211945338ab913ae5c3cab58007023a0ed4170801f107e) (ReplayFast.packedGroup 6 0x25c26d83fb1545007e005806d02e203f400f86830fea1ca46fc8a6c803f002c02d830714d9004e00480130007002400f8003001e011c3098a9d00425bac00083b9156900860048055003a188c28a8a66803f0024007801d0c46000c02a804714ce06a4b75851480070024023802d02e2000c01080fd004a01c4331809700f6007c019941d0f461da402985e7086d01c6023802d02e2003c003801d0c4614a400f803300564fdc3bb875b0ad900b6007865100e215042b0806d000e048c019844f149e00b47e58a5a805b00240164099803a1de4b7440938ca2203a029c033086e024c21d4047805e0024023800b147e28f403b81710342026450985af00a502660048a39000e28f408e8097001e002c51f80331a3e00060888000812b152402d40398072073c093408d8202177c2f093208037006c01040818012299a013c009156900762da86230b66025400e8a711486002c5698063004e226c09f40278602002c56980630ca20bfc42085cf154e09dc2d6832f004e1d4c26786d0803b16d404a8a4300162b4c328808d04ee29c4183897d26ce226c3ab82ff108239ac00e8aa7099e020204ac5b50085024e3318429084e0e541534091801200bc04b408f8012001c019805480e30ab40318070811b16cc00cc0630b9d000e001801880eb12d400c407180ea0062036c06d0031014e0078651070e025c04c86e90ea6014c1988763177610d45184031806201ba029c04700aa01c4029408b81ae05ca00dc01b00dd005e00b803300b20462000c115000102162d78084810f00241c6400380060d42041c003132101f600188e68003303c000407b9b32000203ccfe3000101de137800080eb000c3e04073ab120002038c003105901be34d800080db0b6c000406b89320002034d1d50001019e317800080cb18ac00040638d120002030c0031a29017600188ec80b7000c5404057800620ca02ac00314f501460018cf0809f000c67b40498006270a023c003146501160018d168087000c542404180062a0a01fc003143100e6001897a806f000c59540358006349a014c00314c1009623091f90001008600182df0031006e244800080334ffc000400f8042000400c800f159e135c00d969515ae0474019802919f617740888c0f018900768ce8000803300040078acf09de04545558655081a001c08e869f00362b5a007c40100162b5c1fd8a47001e2ae48f5802502e1003e00083fb15562b8400e8171225a13c40078018803b002c56b83fb003a2aaa018c4810001007600e8a46805f509400040298b4e2b82012caab003a00860048ab8803b03c42d680f28027000400d8ab08017006c0004003800600049fc81828007000c00093ef23ba12048268408800f5a54000400380024fbc00085fd27f219a42fa92d90006472435582dd0cd601242a281e10d420f04bc5884f2cc1000e00082dd022219ac33491dd1aea115435083c10f1e028cbc6884f00921cecb304001801200a4010800b01fa05c401080070002004c16b806b019a025ca6f8003003a1b7c8e8803f0549008600380cd0026025c00094df003a017451e86eb0eda008405482d7020603bc00982fd0049008600380ab147a029c0098003008a008402e400b800e000400980030016017402280a7147a02ac01782d7015200869c28020805f537c00e8007012e033400586eb0ed228f4053801305fa05c4998802582220454028400b819a001c04b801d01d5001e1fd802108020434009800301ce001c00580df00e500060128001006a071c00986910006007417e81e11dc200bc066833f068a035403b9004804b00d4009800300f6025a000c013014e023c01a8013000601ec01a8001038e00c401240018156004c0018045006a537c01081e100ba00049c180a8806b00dc009800300b600e400e80e700fa004c00180e70072000c020903504ee016c0b080208063029c00e94c30069004e01c801300b600c404b801d13ae00fe0e3803701cd00c602d801d0062004c04b80cd05fe039419c4013805200e400994df003a00fc398805b021a001c32b80710cca134c0888089009e011a01fc09f0062016ca6f801d021a001c32b850b1bf21b3407e81cf008619942698111011200fa021c2950eae1d145dd9367162e5c940688181049a09fc39181a6807f01c40234013802600c2016c3fb012d004e01480130071009613a80068027033400e802d05fe00fc04b80a10e960094021835d06d2001c9d2855f01d2265c01080d900c6076c009402593560fe40124043819a02340138074807f04340038401006500b600e802d007e001c01984010085011e1fd80b68087007404b8098807f0434052402d89ae0d7401689d700b500b60e3855f01cd007601680cb005a00fc01080e10b520324009c01d0026073201fc003005a00fc0958074807f00b401f812b011900fe01f802d025602ea01fc02d007e04ac04380ae807f03dc070803f060e04ac059403f881a197c03380e928424e940e3835d00d21e6421c815101f20bb2016c02d000e169c010402d805a00be1be8329239100b607b803f005e00b44d580f5012100fe4d580f5012500be4d580f500d900b61be851f0042157c07481c70241008e0048096802b04a43bb401180b20474a3c400f878e0182004c02f09d65b54008847d001e011c01f81650c62))) (q (ReplayFast.packedGroup 4 0x6a426a8024802f00e4b93801c802b169c00a809323a2020401a8df9007a041c00e40038006008403b8171002e00cc0238003005603f401d8001007e0a546fc843b0e5a1cbc331874d0ed210dc2f183130aa500fe0018a6e8077011c07e802b00063bd4537401780062b42004c009002d00e600496ea806f00241c7400580c600240024035801201f2016c06300f100a6031807e804b002454e402180122aca00fc009156100760048a1e802b002441e401180c6004402d8047002a019403484610086015c0148295003a03e401e9245007d00760048055011e00bc04b843a802b000c0204011800e00bc004805b00aa00cc001801100c201440378461008a0074000801528f10076004804500ba025c02a8047006e073ca65803d14d50046004805b00aa00cc008800900c6025c02a8047009e169c039836d0091004602d801d0012015401980010012015408e809700221ddc3a781b91a3e00d200ec00900b616b402a80970066300403b800900aa011c1b680388027017c0004003803e000c0238013001e002c00e8a5700ce01b40b8802501fa002c0008ef514d90076005884500b6007410f95232d7a1fd43949359007603ec00080b1081a026200fc00f0012000c02386130c460074009800b00b6289400f8a57012a4f9cb5e822d0f52) (q (ReplayFast.packedGroup 3 0x1601880028003003c001806f002a01940238001000a021c009806b0112012c3228059001200b4652400585fe13bc014809b00ea0014026401380ee000c00b85c300265dbc1174017a1460062009d76f0006170c01b81c7002a000426982ff26c6003c0378461008e030c045815100260164b5091d9078e2812009cd851aee055c082400f808e0054019800300de118400b800128f21dd420684d3180200bc00780930d3e169c0078acb00262a9a00bc0150066000c0378461008e005c0488084802f0244001806f08c200540198047003601b450b8295087603f40b84015801e007c0088047004e005404080170002) (ReplayFast.packedGroup 1 0xe002c0238011000600540378461001e00040028077004605c407e808d0e2a003414a83071bae1724b5981430105)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40932 : (runProg 6 (evenMask 217) (s40932,get4 s40932 0) p40932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h75 h78 h80 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3983,Z6713,(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z4887,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5410 u90 90),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2960 121),Z5956,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4255 u90 90),Z7012,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5121 u20 20) u84 84),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u107 Z2274 107),(R Z5511 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3232 u64 64),Z6120,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4488,(R (R Z7486 u80 80) u116 116),(R Z462 u14 14)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨(R Z2427 u43 43),Z5611,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,(R Z6296 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z4778,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,(R Z5308 u117 117),Z1753,Z1753⟩,⟨Z2669,(R Z5739 u117 117),Z2669,Z2669⟩,⟨Z3737,Z6480,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4121 u20 20) u84 84),(R Z6808 u28 28),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5065 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z5432,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z5988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4296 u90 90),(R Z7074 u80 80),(R u7 Z303 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5141 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2297,(R Z5534 u93 93),Z2297,Z2297⟩,⟨Z3324,(R Z6172 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z519 u43 43),(R Z4575 u117 117),(R Z7589 u28 28),(R Z519 u43 43)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5234 u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u104 Z2491 104),Z5645,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3547,(R Z6338 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z777,Z4800,Z777,Z777⟩,⟨Z1818,(R (R Z5334 u90 90) u93 93),Z1818,Z1818⟩,⟨Z2743,(R Z5770 u117 117),Z2743,Z2743⟩,⟨Z3780,Z6532,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4160 u20 20) u84 84),Z6890,(R u65 Z62 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2171,Z5454,Z2171,Z2171⟩,⟨(R (R Z3097 u28 28) u64 64),Z6028,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4367 u127 127),(R (R (R Z7200 u75 75) u80 80) u116 116),(R u71 Z330 71)⟩,⟨Z1368,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1368,Z1368⟩,⟨Z2334,(R Z5564 u93 93),Z2334,Z2334⟩,⟨Z3373,(R Z6198 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z588,(R Z4671 u127 127),(R Z7683 u116 116),Z588⟩,⟨(R Z1656 u80 80),(R Z5257 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2560,(R Z5671 u127 127),Z2560,Z2560⟩,⟨Z3594,Z6390,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z853 65),Z4826,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5355 u90 90),Z1871,Z1871⟩,⟨(R Z2850 u56 56),(R Z5827 u127 127),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3824,Z6572,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4196,(R Z6934 u80 80),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z5483,Z2242,Z2242⟩,⟨(R u62 Z3189 62),Z6070,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4415 u93 93),Z7334,(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z5590,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6244,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4755 u20 20) u84 84),(R (R Z7764 u28 28) u116 116),(R u78 Z629 78)⟩,⟨Z1717,Z5286,Z1717,Z1717⟩,⟨Z2613,Z5710,Z2613,Z2613⟩,⟨Z3663,Z6426,Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4848 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),(R Z5376 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2944 57),(R Z5856 u127 127),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3868,Z6626,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3995 u93 93),(R Z6738 u28 28),(R u1 Z12 1)⟩,⟨Z1027,(R Z4893 u127 127),Z1027,Z1027⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z5417 u90 90) u127 127),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2964 121),(R Z5964 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4268 u90 90),Z7024,(R Z268 u14 14)⟩,⟨Z1222,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1222,Z1222⟩,⟨(R u107 Z2278 107),(R Z5516 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6130 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4516,(R Z7510 u116 116),(R u78 Z473 78)⟩,⟨Z1558,Z5216,Z1558,Z1558⟩,⟨(R (R Z2451 u103 103) u127 127),Z5625,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3505,(R Z6304 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4785 u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5317 u90 90),Z1757,Z1757⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5746 u127 127),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3750,Z6492,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z6839 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1083,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1083,Z1083⟩,⟨Z2143,Z5438,Z2143,Z2143⟩,⟨(R Z3043 u43 43),Z5996,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4311 u90 90) u127 127),(R Z7128 u28 28),(R u7 Z308 7)⟩,⟨(R Z1312 u28 28),(R (R Z5146 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2304,(R (R Z5538 u93 93) u117 117),Z2304,Z2304⟩,⟨Z3331,(R Z6179 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z550,Z4624,(R (R Z7595 u28 28) u116 116),Z550⟩,⟨(R (R Z1605 u93 93) u127 127),Z5239,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5652 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6348 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z782 u14 14),Z4805,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1838,(R Z5340 u90 90),Z1838,Z1838⟩,⟨(R u62 Z2780 62),Z5777,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3799,(R Z6540 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4168 u20 20) u84 84),Z6895,(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2185,Z5459,Z2185,Z2185⟩,⟨Z3120,(R Z6036 u75 75),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z336 7),(R Z4376 u93 93),(R (R Z7236 u75 75) u116 116),(R u7 Z336 7)⟩,⟨Z1378,(R (R Z5173 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2344,(R (R Z5568 u93 93) u117 117),Z2344,Z2344⟩,⟨Z3382,(R Z6212 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4692 u127 127),(R Z7733 u28 28),(R (R Z595 u75 75) u80 80)⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,(R Z5689 u117 117),Z2573,Z2573⟩,⟨Z3609,Z6399,Z3609,Z3609⟩⟩,⟨⟨Z869,Z4831,Z869,Z869⟩,⟨Z1885,(R Z5361 u90 90),Z1885,Z1885⟩,⟨(R u120 Z2913 120),(R (R Z5834 u117 117) u127 127),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3835,Z6588,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z182,Z4208,Z6965,Z182⟩,⟨(R u71 Z1167 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z5489,Z2256,Z2256⟩,⟨(R u126 Z3198 126),Z6090,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4431,Z7364,(R u1 Z398 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5196 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5596,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3441,(R Z6254 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4760 u20 20) u84 84),(R Z7785 u116 116),(R u78 Z684 78)⟩,⟨Z1729,(R Z5291 u127 127),Z1729,Z1729⟩,⟨Z2626,Z5715,Z2626,Z2626⟩,⟨Z3675,Z6440,Z3675,Z3675⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4855 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),(R Z5390 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2948 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3876,(R Z6666 u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4019,(R (R Z6754 u28 28) u75 75),(R u1 Z17 1)⟩,⟨Z1044,(R Z4903 u127 127),Z1044,Z1044⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5423 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5972 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4275 u90 90),(R (R Z7038 u75 75) u80 80),(R u78 Z287 78)⟩,⟨(R Z1229 u84 84),(R (R Z5131 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2282,(R Z5521 u93 93),Z2282,Z2282⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6148,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4536,(R (R Z7529 u28 28) u116 116),(R u78 Z484 78)⟩,⟨Z1571,(R Z5224 u93 93),Z1571,Z1571⟩,⟨Z2461,(R Z5631 u127 127),Z2461,Z2461⟩,⟨Z3521,(R Z6314 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4791 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R Z5325 u90 90),Z1761,Z1761⟩,⟨Z2726,Z5761,Z2726,Z2726⟩,⟨Z3758,Z6500,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4136 u20 20) u84 84) u93 93),Z6878,(R u1 Z38 1)⟩,⟨Z1095,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1095,Z1095⟩,⟨Z2151,Z5443,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6008,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4316 u93 93),Z7149,(R u7 Z315 7)⟩,⟨Z1353,(R (R Z5151 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2313,(R Z5544 u93 93),Z2313,Z2313⟩,⟨Z3341,(R Z6186 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z557,Z4643,(R Z7641 u116 116),Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5243 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z5657,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z6360,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R Z4809 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1848 99),(R Z5345 u90 90),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2792 62),(R (R Z5785 u117 117) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3805,(R Z6555 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4175 u20 20) u84 84) u117 117),Z6900,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z5466,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6046,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4391 u93 93),(R (R Z7253 u28 28) u75 75),(R u7 Z342 7)⟩,⟨(R Z1391 u75 75),(R (R Z5178 u20 20) u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 Z2351 62),(R (R Z5576 u93 93) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R Z6224 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4716 u117 117),(R Z7740 u28 28),Z599⟩,⟨(R u65 Z1694 65),(R Z5267 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2584,Z5696,Z2584,Z2584⟩,⟨Z3614,Z6406,Z3614,Z3614⟩⟩,⟨⟨Z883,Z4838,Z883,Z883⟩,⟨Z1897,(R Z5366 u90 90),Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z5841,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3858,Z6599,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4224,Z6979,(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,(R Z5495 u117 117),Z2260,Z2260⟩,⟨(R u126 Z3203 126),Z6100,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4447,(R (R Z7432 u80 80) u116 116),(R u65 Z422 65)⟩,⟨Z1464,(R Z5201 u90 90),Z1464,Z1464⟩,⟨Z2401,Z5601,Z2401,Z2401⟩,⟨Z3447,Z6262,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1740,Z5296,Z1740,Z1740⟩,⟨(R Z2638 u35 35),(R Z5728 u117 117),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3707,Z6451,Z3707,Z3707⟩⟩,⟨⟨(R Z941 u20 20),Z4863,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5395 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z5894 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3880,Z6692,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R (R Z6783 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5060 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5427 u93 93) u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5980,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,(R Z4284 u90 90),(R Z7050 u75 75),Z292⟩,⟨(R u57 Z1248 57),(R (R Z5136 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,(R (R Z5528 u93 93) u117 117),Z2287,Z2287⟩,⟨Z3319,(R Z6162 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),(R Z4551 u127 127),Z7563,(R Z515 u43 43)⟩,⟨Z1579,(R Z5229 u93 93),Z1579,Z1579⟩,⟨(R (R Z2480 u40 40) u64 64),Z5636,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3530,(R Z6326 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4795 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1794 99),(R (R Z5329 u90 90) u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2735,Z5766,Z2735,Z2735⟩,⟨Z3763,Z6520,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4144 u20 20) u84 84),(R Z6886 u80 80),(R u1 Z42 1)⟩,⟨Z1105,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1105,Z1105⟩,⟨Z2161,Z5448,Z2161,Z2161⟩,⟨Z3079,Z6020,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z320 71),Z4344,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R (R Z5550 u93 93) u127 127),Z2320,Z2320⟩,⟨Z3355,(R Z6191 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R Z570 u28 28),Z4652,Z7656,(R Z570 u28 28)⟩,⟨Z1639,Z5250,Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z5665,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z6370,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R Z4815 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1855 104),(R Z5350 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2839,Z5821,Z2839,Z2839⟩,⟨Z3818,(R (R Z6562 u28 28) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4187 u20 20) u84 84) u127 127),Z6923,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5471,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6060,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4400 u93 93),(R (R Z7270 u75 75) u116 116),(R u71 Z366 71)⟩,⟨Z1427,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1427,Z1427⟩,⟨(R u62 Z2362 62),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3417,(R Z6234 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4751 u20 20) u84 84),(R Z7747 u28 28),(R Z621 u14 14)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5273 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5703 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3620,(R Z6412 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z888 u20 20),Z4843,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5371 u90 90),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z2940 57),(R Z5846 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3862,Z6614,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u117 117),(R Z6997 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,(R (R Z5116 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u107 Z2270 107),(R (R Z5505 u117 117) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6112 u80 80),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z440,Z4464,(R Z7457 u80 80),Z440⟩,⟨(R Z1472 u30 30),(R Z5206 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,Z5606,Z2415,Z2415⟩,⟨Z3472,Z6280,Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4770 u93 93),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1746,(R Z5302 u127 127),Z1746,Z1746⟩,⟨(R u99 Z2658 99),Z5733,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3713,Z6460,Z3713,Z3713⟩⟩,⟨⟨Z958,Z4881,Z958,Z958⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5401 u90 90),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2956 121),Z5918,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3885,(R Z6702 u116 116),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R Z6721 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z4889,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z2074 104),(R (R Z5411 u90 90) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2961 121),Z5958,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4259 u90 90) u93 93),Z7013,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z5122 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u107 Z2275 107),(R Z5513 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3233 u64 64),Z6122,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4499 u117 117),(R Z7491 u28 28),(R Z466 u14 14)⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨(R u107 Z2428 107),(R Z5613 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z6298 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),Z4779,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R (R Z5309 u117 117) u127 127),Z1754,Z1754⟩,⟨Z2674,Z5741,Z2674,Z2674⟩,⟨Z3738,Z6484,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4123 u20 20) u84 84),Z6818,(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5066 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2136,Z5433,Z2136,Z2136⟩,⟨(R u57 Z3029 57),(R Z5990 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4300 u90 90) u117 117),(R Z7078 u80 80),(R u7 Z304 7)⟩,⟨Z1296,(R (R Z5142 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2299,(R Z5535 u93 93),Z2299,Z2299⟩,⟨Z3325,(R (R Z6174 u75 75) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z546,Z4584,(R Z7591 u28 28),Z546⟩,⟨(R (R Z1602 u93 93) u127 127),Z5235,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u104 Z2497 104),(R Z5646 u127 127),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3548,(R Z6340 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z778,Z4801,Z778,Z778⟩,⟨Z1832,(R (R Z5335 u90 90) u93 93),Z1832,Z1832⟩,⟨Z2744,Z5772,Z2744,Z2744⟩,⟨Z3782,(R Z6534 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4163 u20 20) u84 84),(R Z6891 u28 28),(R u65 Z63 65)⟩,⟨(R Z1125 u118 118),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2173,Z5456,Z2173,Z2173⟩,⟨Z3107,Z6030,Z3107,Z3107⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z4369 u93 93),(R Z7216 u75 75),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨Z1369,(R (R Z5170 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2336,(R (R Z5565 u93 93) u127 127),Z2336,Z2336⟩,⟨Z3375,(R Z6200 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z592,Z4687,(R Z7693 u28 28),Z592⟩,⟨(R Z1657 u80 80),Z5258,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2564,Z5681,Z2564,Z2564⟩,⟨Z3595,Z6392,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),Z4827,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5356 u90 90),Z1873,Z1873⟩,⟨(R u120 Z2858 120),(R Z5828 u117 117),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3825,Z6577,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4199 u93 93),Z6953,(R Z165 u20 20)⟩,⟨(R u71 Z1161 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,(R Z5484 u117 117),Z2253,Z2253⟩,⟨(R u62 Z3191 62),Z6077,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4416 u93 93),Z7339,(R u1 Z392 1)⟩,⟨(R Z1443 u90 90),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5591,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3428,Z6246,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4756 u20 20) u84 84),(R Z7765 u28 28),(R u78 Z632 78)⟩,⟨Z1723,Z5287,Z1723,Z1723⟩,⟨Z2617,Z5711,Z2617,Z2617⟩,⟨Z3666,Z6428,Z3666,Z3666⟩⟩,⟨⟨(R Z913 u84 84),Z4849,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,(R Z5377 u90 90),Z1949,Z1949⟩,⟨(R u57 Z2945 57),(R Z5858 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3873,Z6658,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u93 93),Z6744,(R u1 Z13 1)⟩,⟨Z1032,(R Z4897 u127 127),Z1032,Z1032⟩,⟨Z2083,(R Z5418 u93 93),Z2083,Z2083⟩,⟨Z2965,Z5966,Z2965,Z2965⟩⟩,⟨⟨(R Z269 u14 14),(R Z4269 u90 90),Z7026,(R Z269 u14 14)⟩,⟨(R u120 Z1223 120),(R (R Z5127 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2279,(R (R Z5517 u93 93) u117 117),Z2279,Z2279⟩,⟨(R u126 Z3302 126),(R Z6132 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4523,Z7516,(R u78 Z477 78)⟩,⟨Z1560,(R Z5218 u117 117),Z1560,Z1560⟩,⟨Z2454,Z5626,Z2454,Z2454⟩,⟨Z3506,(R Z6308 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4787 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5319 u90 90),Z1758,Z1758⟩,⟨Z2722,(R Z5748 u117 117),Z2722,Z2722⟩,⟨Z3752,(R Z6494 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4131 u20 20) u84 84),(R Z6844 u28 28),Z35⟩,⟨Z1088,(R (R Z5071 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2145,(R Z5439 u117 117),Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z5998,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4312 u90 90) u127 127),(R Z7133 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5147 u20 20) u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2306,(R Z5540 u93 93),Z2306,Z2306⟩,⟨Z3333,(R Z6180 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z551,Z4628,(R Z7596 u28 28),Z551⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5653,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z6350,Z3566,Z3566⟩⟩,⟨⟨Z783,Z4806,Z783,Z783⟩,⟨(R (R Z1843 u35 35) u40 40),(R Z5341 u90 90),(R (R Z1843 u35 35) u40 40),(R (R Z1843 u35 35) u40 40)⟩,⟨(R u62 Z2781 62),(R Z5778 u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3800,(R Z6546 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4171 u20 20) u84 84),Z6897,(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5089 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2186,(R Z5460 u117 117),Z2186,Z2186⟩,⟨(R Z3121 u116 116),Z6040,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4379 u93 93),(R Z7242 u75 75),(R u7 Z337 7)⟩,⟨(R Z1388 u75 75),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2345,(R Z5570 u93 93),Z2345,Z2345⟩,⟨Z3384,(R Z6218 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R Z596 u75 75),Z4704,(R Z7735 u28 28),(R Z596 u75 75)⟩,⟨(R u1 Z1668 1),Z5263,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,Z5691,Z2576,Z2576⟩,⟨Z3610,Z6400,Z3610,Z3610⟩⟩,⟨⟨Z871,Z4832,Z871,Z871⟩,⟨Z1888,(R (R Z5362 u90 90) u127 127),Z1888,Z1888⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z5837 u127 127),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3837,Z6592,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4215,(R Z6972 u28 28),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1169 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,(R Z5490 u117 117),Z2257,Z2257⟩,⟨(R u126 Z3199 126),Z6092,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4439,Z7384,(R u1 Z404 1)⟩,⟨Z1458,(R Z5197 u90 90),Z1458,Z1458⟩,⟨(R u126 Z2391 126),(R Z5597 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z6256 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4761 u20 20) u84 84),Z7812,(R u78 Z686 78)⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨Z2631,(R Z5716 u127 127),Z2631,Z2631⟩,⟨Z3677,(R Z6442 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z917,Z4857,Z917,Z917⟩,⟨Z1957,(R Z5391 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2949 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3877,(R Z6668 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4023,(R Z6755 u75 75),(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z5424 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5974,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4276 u90 90),(R (R Z7043 u28 28) u75 75),(R u78 Z288 78)⟩,⟨(R u57 Z1239 57),(R (R Z5132 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2283,(R Z5522 u93 93),Z2283,Z2283⟩,⟨(R u126 Z3306 126),Z6154,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4539 u117 117),Z7535,(R Z490 u90 90)⟩,⟨Z1574,(R Z5225 u93 93),Z1574,Z1574⟩,⟨Z2467,Z5632,Z2467,Z2467⟩,⟨Z3524,(R Z6316 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R Z4792 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z5326 u90 90) u127 127),Z1762,Z1762⟩,⟨Z2729,Z5762,Z2729,Z2729⟩,⟨Z3759,Z6502,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4137 u20 20) u84 84),Z6880,(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,Z5444,Z2157,Z2157⟩,⟨(R u121 Z3059 121),Z6014,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4319,(R Z7168 u116 116),(R u7 Z316 7)⟩,⟨Z1358,(R (R Z5152 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2316,(R Z5545 u93 93),Z2316,Z2316⟩,⟨Z3351,(R Z6187 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z559,Z4644,(R Z7646 u28 28),Z559⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2530,(R Z5659 u117 117),Z2530,Z2530⟩,⟨Z3572,(R Z6362 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),(R Z4812 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u99 Z1849 99) 104),(R Z5346 u90 90),(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨Z2825,(R Z5788 u127 127),Z2825,Z2825⟩,⟨Z3806,(R Z6556 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z6911 u75 75),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5467,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6050,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u93 93),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u71 Z361 71)⟩,⟨(R Z1392 u75 75),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 Z2354 62),(R Z5579 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,(R (R Z6226 u75 75) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z615,(R (R Z4719 u117 117) u127 127),(R Z7744 u28 28),Z615⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,(R Z5697 u127 127),Z2585,Z2585⟩,⟨Z3615,Z6407,Z3615,Z3615⟩⟩,⟨⟨Z884,Z4839,Z884,Z884⟩,⟨(R Z1919 u103 103),(R Z5367 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2936 57),(R Z5842 u127 127),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3859,Z6600,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4227,(R Z6980 u116 116),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,(R Z5498 u127 127),Z2261,Z2261⟩,⟨(R u126 Z3205 126),(R Z6102 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4452,(R (R Z7444 u28 28) u80 80),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5202 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z5602,Z2403,Z2403⟩,⟨Z3469,Z6264,Z3469,Z3469⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4766 u20 20) u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1741,(R Z5297 u127 127),Z1741,Z1741⟩,⟨(R u99 Z2651 99),Z5730,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3708,Z6452,Z3708,Z3708⟩⟩,⟨⟨(R Z942 u20 20),(R Z4864 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z5895 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3881,(R Z6694 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4035 u117 117),(R Z6784 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5061 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5429 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3018,Z5982,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z293 78),(R Z4288 u90 90),(R (R Z7051 u75 75) u116 116),(R u78 Z293 78)⟩,⟨(R u57 Z1254 57),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2288,(R Z5530 u93 93),Z2288,Z2288⟩,⟨Z3320,(R Z6164 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z516 u43 43),Z4559,(R Z7568 u28 28),(R Z516 u43 43)⟩,⟨Z1584,(R Z5230 u93 93),Z1584,Z1584⟩,⟨(R u104 Z2482 104),(R Z5637 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3531,(R Z6328 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4797 u90 90),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5330 u90 90) u93 93),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2738,(R Z5767 u127 127),Z2738,Z2738⟩,⟨Z3765,Z6522,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4148 u20 20) u84 84),Z6887,(R u1 Z43 1)⟩,⟨Z1108,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1108,Z1108⟩,⟨Z2162,(R Z5450 u117 117),Z2162,Z2162⟩,⟨(R Z3092 u64 64),(R Z6022 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4347,(R (R Z7193 u75 75) u80 80),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5165 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2321,(R Z5559 u93 93),Z2321,Z2321⟩,⟨Z3357,(R Z6192 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R Z572 u28 28),(R Z4659 u117 117),(R Z7658 u116 116),(R Z572 u28 28)⟩,⟨(R Z1653 u80 80),Z5251,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2547 121),Z5666,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6378,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z847 65),(R Z4816 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),(R (R Z5351 u90 90) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2843,(R Z5822 u127 127),Z2843,Z2843⟩,⟨Z3820,(R (R Z6564 u28 28) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4188 u20 20) u84 84) u127 127),Z6926,Z141⟩,⟨(R u7 Z1146 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5472 u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u62 Z3181 62),(R Z6062 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4404 u93 93),(R (R Z7288 u75 75) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1430,(R (R Z5185 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u62 Z2365 62),(R (R Z5586 u93 93) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,(R Z6236 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7755 u28 28),(R Z623 u14 14)⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z5704 u117 117) u127 127),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3633,Z6414,Z3633,Z3633⟩⟩,⟨⟨Z897,Z4844,Z897,Z897⟩,⟨Z1924,(R (R Z5372 u90 90) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z5848 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3863,Z6618,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1196,(R (R Z5117 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u107 Z2271 107),(R Z5508 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3229,Z6114,Z3229,Z3229⟩⟩,⟨⟨Z450,(R Z4467 u127 127),(R Z7465 u80 80),Z450⟩,⟨(R u126 Z1541 126),(R (R Z5207 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,(R Z5607 u127 127),Z2417,Z2417⟩,⟨Z3489,Z6284,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z703 78),Z4771,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1749,(R Z5303 u117 117),Z1749,Z1749⟩,⟨(R u99 Z2659 99),(R Z5734 u117 117),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3715,Z6462,Z3715,Z3715⟩⟩,⟨⟨Z961,Z4883,Z961,Z961⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5402 u90 90) u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2957 121),Z5930,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3886,(R Z6704 u116 116),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3988 u90 90),(R Z6731 u75 75),(R u1 Z6 1)⟩,⟨(R Z969 u67 67),(R Z4890 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5413 u90 90) u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2962 121),Z5960,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4260 u90 90) u93 93),(R Z7014 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2276 107),(R Z5514 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3234 u64 64),Z6124,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4508,(R Z7502 u28 28),(R u78 Z467 78)⟩,⟨Z1555,Z5212,Z1555,Z1555⟩,⟨(R u107 Z2434 107),Z5615,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,(R Z6300 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R Z4783 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5312 u127 127),Z1755,Z1755⟩,⟨Z2680,(R Z5742 u127 127),Z2680,Z2680⟩,⟨Z3739,(R Z6486 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4124 u20 20) u84 84),(R Z6819 u28 28),(R u65 Z32 65)⟩,⟨Z1080,(R (R Z5067 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2140,Z5435,Z2140,Z2140⟩,⟨(R u57 Z3031 57),(R Z5992 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4307 u90 90),(R (R Z7080 u80 80) u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5143 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2300,(R Z5536 u93 93),Z2300,Z2300⟩,⟨Z3326,(R (R Z6176 u75 75) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4587 u127 127),(R Z7593 u28 28),Z547⟩,⟨(R (R Z1603 u93 93) u127 127),Z5236,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2503 u80 80),(R Z5648 u117 117),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3550,(R (R Z6342 u80 80) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z779 u14 14),Z4802,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1833,(R (R Z5338 u90 90) u93 93),Z1833,Z1833⟩,⟨Z2745,(R Z5773 u127 127),Z2745,Z2745⟩,⟨Z3783,(R Z6536 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4165 u20 20) u84 84),Z6892,(R u65 Z64 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2177,Z5457,Z2177,Z2177⟩,⟨(R Z3118 u116 116),Z6032,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z334,(R Z4371 u93 93),(R (R Z7217 u28 28) u75 75),Z334⟩,⟨Z1372,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1372,Z1372⟩,⟨Z2339,(R Z5566 u93 93),Z2339,Z2339⟩,⟨Z3376,(R Z6202 u75 75),Z3376,Z3376⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4688,(R (R Z7695 u28 28) u116 116),(R (R Z593 u75 75) u80 80)⟩,⟨(R Z1658 u80 80),Z5260,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2570,(R Z5686 u127 127),Z2570,Z2570⟩,⟨Z3596,(R Z6394 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z856 65),Z4828,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5357 u90 90),Z1876,Z1876⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z5831 u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3830,Z6580,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4200 u93 93),(R Z6957 u116 116),(R Z166 u20 20)⟩,⟨(R u71 Z1163 71),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R Z5487 u127 127),Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6080,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4419 u93 93) u127 127),(R Z7356 u28 28),(R u1 Z395 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z5592,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6248,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4757 u20 20) u84 84),(R (R Z7768 u28 28) u116 116),(R Z651 u93 93)⟩,⟨Z1724,(R Z5288 u117 117),Z1724,Z1724⟩,⟨Z2620,Z5712,Z2620,Z2620⟩,⟨Z3668,Z6434,Z3668,Z3668⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4853,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),(R Z5380 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2946 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3874,Z6660,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R Z6746 u116 116),(R u1 Z15 1)⟩,⟨Z1038,(R Z4899 u117 117),Z1038,Z1038⟩,⟨(R u57 Z2089 57),(R Z5419 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5968,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z270,(R Z4272 u90 90),(R Z7032 u116 116),Z270⟩,⟨(R u120 Z1224 120),(R (R Z5128 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2280,(R Z5519 u93 93),Z2280,Z2280⟩,⟨(R u126 Z3303 126),Z6136,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4524,(R Z7520 u116 116),(R u78 Z479 78)⟩,⟨Z1563,(R Z5222 u93 93),Z1563,Z1563⟩,⟨Z2455,(R Z5628 u117 117),Z2455,Z2455⟩,⟨Z3517,(R (R Z6310 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4788 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5320 u90 90),Z1759,Z1759⟩,⟨Z2723,(R (R Z5749 u117 117) u127 127),Z2723,Z2723⟩,⟨Z3754,(R Z6496 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4132 u20 20) u84 84),(R (R Z6846 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z1089,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1089,Z1089⟩,⟨Z2147,Z5441,Z2147,Z2147⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6000,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4313 u93 93),Z7141,(R u7 Z310 7)⟩,⟨Z1341,(R (R Z5149 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2308,(R (R Z5541 u93 93) u127 127),Z2308,Z2308⟩,⟨Z3337,(R Z6182 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z553,Z4632,(R Z7633 u28 28),Z553⟩,⟨Z1614,Z5241,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z5655,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z6354,Z3568,Z3568⟩⟩,⟨⟨Z811,Z4807,Z811,Z811⟩,⟨(R u104 (R u99 Z1845 99) 104),(R Z5342 u90 90),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u62 Z2789 62),(R Z5782 u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,(R Z6548 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4172 u20 20) u84 84),Z6898,(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5090 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z5463 u127 127),Z2187,Z2187⟩,⟨(R Z3123 u116 116),(R Z6042 u80 80),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4380 u93 93),(R Z7247 u75 75),(R u7 Z339 7)⟩,⟨Z1389,(R (R Z5176 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2346,(R (R Z5571 u93 93) u127 127),Z2346,Z2346⟩,⟨Z3385,(R Z6220 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R Z4708 u127 127),(R Z7737 u28 28),(R (R Z597 u75 75) u80 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5264 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2581,(R Z5692 u127 127),Z2581,Z2581⟩,⟨Z3611,Z6402,Z3611,Z3611⟩⟩,⟨⟨Z873,(R Z4834 u117 117),Z873,Z873⟩,⟨Z1893,(R Z5363 u90 90),Z1893,Z1893⟩,⟨(R u120 (R u104 Z2924 104) 120),Z5838,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3850,(R Z6594 u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4216,Z6973,(R Z189 u67 67)⟩,⟨(R u71 Z1171 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z5492,Z2258,Z2258⟩,⟨(R u126 Z3200 126),(R Z6094 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4441,(R (R Z7413 u28 28) u80 80),(R u65 Z418 65)⟩,⟨Z1459,(R Z5198 u90 90),Z1459,Z1459⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5598,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3445,Z6258,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4762 u20 20) u84 84),Z7814,(R u78 Z687 78)⟩,⟨Z1735,Z5293,Z1735,Z1735⟩,⟨(R Z2634 u35 35),Z5725,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3703,Z6447,Z3703,Z3703⟩⟩,⟨⟨(R Z938 u20 20),Z4861,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1963 104),(R Z5392 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2950 121),Z5874,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3878,Z6670,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R Z6760 u75 75),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5058 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R Z5425 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4281 u90 90),(R Z7044 u75 75),(R u78 Z290 78)⟩,⟨(R u57 Z1242 57),(R (R Z5133 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R Z5525 u93 93),Z2285,Z2285⟩,⟨Z3317,Z6156,Z3317,Z3317⟩⟩,⟨⟨Z496,(R Z4540 u117 117),Z7561,Z496⟩,⟨Z1577,(R Z5227 u93 93),Z1577,Z1577⟩,⟨(R (R Z2475 u40 40) u64 64),Z5633,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3525,(R Z6318 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R Z4793 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R (R Z5327 u90 90) u93 93),Z1763,Z1763⟩,⟨Z2731,Z5763,Z2731,Z2731⟩,⟨Z3760,Z6512,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4139 u20 20) u84 84),(R Z6884 u75 75),(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2159,Z5446,Z2159,Z2159⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6016,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4332,(R Z7170 u116 116),(R u7 Z317 7)⟩,⟨Z1360,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1360,Z1360⟩,⟨Z2318,(R (R Z5547 u93 93) u117 117),Z2318,Z2318⟩,⟨Z3352,(R Z6188 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4647 u127 127),(R (R Z7650 u28 28) u116 116),Z561⟩,⟨Z1633,(R Z5246 u127 127),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z5661,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z6363 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z4813 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z5347 u90 90),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2836,Z5817,Z2836,Z2836⟩,⟨Z3808,(R Z6558 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4183 u20 20) u84 84),(R Z6917 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5468,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6052,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u93 93),(R Z7261 u75 75),(R u71 Z363 71)⟩,⟨(R Z1393 u75 75),(R (R Z5181 u20 20) u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 Z2356 62),(R (R Z5580 u93 93) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,(R (R Z6228 u75 75) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z618,(R Z4731 u127 127),(R Z7745 u28 28),Z618⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5270,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2586,Z5700,Z2586,Z2586⟩,⟨Z3616,Z6408,Z3616,Z3616⟩⟩,⟨⟨(R Z885 u20 20),Z4841,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5368 u90 90),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z2938 57),(R Z5843 u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3860,Z6606,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,Z4228,(R Z6990 u116 116),Z194⟩,⟨Z1177,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1177,Z1177⟩,⟨Z2262,(R Z5499 u117 117),Z2262,Z2262⟩,⟨(R u126 Z3206 126),(R Z6104 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4455 u117 117),(R (R Z7449 u28 28) u80 80),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R Z5203 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z5603,Z2404,Z2404⟩,⟨Z3470,Z6272,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z4767 u20 20) u84 84) u127 127),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1743,(R Z5299 u117 117),Z1743,Z1743⟩,⟨(R u99 Z2655 99),(R Z5731 u127 127),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3710,(R Z6454 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z943,Z4866,Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z5397 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z5902,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3882,Z6698,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R Z6789 u80 80),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5062 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5430 u93 93) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3019 57),Z5984,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R Z4291 u90 90),(R Z7052 u75 75),Z296⟩,⟨(R u121 Z1276 121),(R (R Z5138 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2294,(R (R Z5531 u93 93) u127 127),Z2294,Z2294⟩,⟨Z3322,Z6168,Z3322,Z3322⟩⟩,⟨⟨(R Z517 u43 43),Z4560,(R Z7576 u116 116),(R Z517 u43 43)⟩,⟨Z1585,(R (R Z5231 u93 93) u117 117),Z1585,Z1585⟩,⟨(R u104 Z2485 104),(R Z5639 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3545,(R Z6334 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z764,(R (R Z4798 u90 90) u127 127),Z764,Z764⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5332 u90 90) u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2740,Z5768,Z2740,Z2740⟩,⟨Z3776,Z6524,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4149 u20 20) u84 84),Z6888,(R u1 Z44 1)⟩,⟨Z1114,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1114,Z1114⟩,⟨Z2166,Z5452,Z2166,Z2166⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6024 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4356 u117 117),(R (R Z7194 u75 75) u80 80),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5166 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,(R Z5560 u93 93),Z2330,Z2330⟩,⟨Z3359,(R (R Z6194 u28 28) u75 75),Z3359,Z3359⟩⟩,⟨⟨Z586,Z4667,Z7674,Z586⟩,⟨Z1654,Z5252,Z1654,Z1654⟩,⟨(R u121 Z2548 121),(R Z5668 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6380,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R Z4820 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,(R Z5352 u90 90),Z1859,Z1859⟩,⟨(R Z2848 u56 56),Z5823,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3821,(R Z6568 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4192 u90 90),Z6929,(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5481,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u62 Z3182 62),Z6066,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4407 u93 93) u117 117),(R (R Z7290 u75 75) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1439,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1439,Z1439⟩,⟨(R u126 Z2377 126),Z5587,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6240,Z3424,Z3424⟩⟩,⟨⟨Z625,(R (R Z4753 u20 20) u84 84),(R (R Z7757 u28 28) u116 116),Z625⟩,⟨Z1712,(R Z5276 u127 127),Z1712,Z1712⟩,⟨(R Z2611 u118 118),(R Z5707 u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3641,Z6416,Z3641,Z3641⟩⟩,⟨⟨Z909,(R Z4845 u117 117),Z909,Z909⟩,⟨Z1929,(R Z5374 u90 90),Z1929,Z1929⟩,⟨(R u57 Z2942 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3864,Z6620,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,Z7001,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5119 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2272 107),(R Z5509 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3230,Z6116,Z3230,Z3230⟩⟩,⟨⟨Z456,Z4472,(R (R Z7466 u80 80) u116 116),Z456⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5208 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2423 u43 43),Z5609,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3493,Z6292,Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4772,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R Z2661 u116 116),Z5736,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,Z6472,Z3733,Z3733⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4884,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u104 Z2071 104),(R Z5406 u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2958 121),Z5942,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3979 u20 20) u84 84),Z6708,(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3992,(R Z6733 u80 80),(R u1 Z11 1)⟩,⟨Z1023,Z4892,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2963 121),(R Z5962 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R Z4263 u90 90),Z7015,Z247⟩,⟨(R u120 Z1217 120),(R (R Z5125 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2277 107),(R Z5515 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3235 u64 64),Z6128,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z470,(R Z4511 u127 127),Z7506,Z470⟩,⟨Z1557,Z5215,Z1557,Z1557⟩,⟨(R u107 Z2440 107),(R Z5616 u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3503,(R Z6302 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R Z4784 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5315 u90 90),Z1756,Z1756⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5743 u117 117),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3741,Z6491,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z6827 u116 116),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5068 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2141,Z5437,Z2141,Z2141⟩,⟨(R u57 Z3033 57),Z5994,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4308 u90 90),(R Z7097 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2302,(R Z5537 u93 93),Z2302,Z2302⟩,⟨Z3327,(R Z6178 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z548,Z4623,(R Z7594 u28 28),Z548⟩,⟨(R Z1604 u127 127),Z5237,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,(R (R Z5649 u117 117) u127 127),Z2507,Z2507⟩,⟨Z3563,(R Z6346 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z780 u14 14),Z4803,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1834,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1834,Z1834⟩,⟨(R u62 Z2777 62),(R Z5775 u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,(R Z6538 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4167 u20 20) u84 84),Z6893,(R u65 Z65 65)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2183,Z5458,Z2183,Z2183⟩,⟨(R Z3119 u116 116),(R Z6034 u75 75),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4375 u93 93),(R Z7227 u75 75),(R u7 Z335 7)⟩,⟨Z1374,(R (R Z5172 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2342,(R Z5567 u93 93),Z2342,Z2342⟩,⟨Z3378,(R Z6210 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z4691 u127 127),(R Z7728 u116 116),(R (R Z594 u75 75) u80 80)⟩,⟨Z1659,Z5261,Z1659,Z1659⟩,⟨Z2572,Z5687,Z2572,Z2572⟩,⟨Z3606,Z6398,Z3606,Z3606⟩⟩,⟨⟨Z864,Z4830,Z864,Z864⟩,⟨Z1879,(R (R Z5359 u90 90) u117 117),Z1879,Z1879⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z5833 u117 117),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3833,Z6586,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z178,Z4203,(R Z6961 u28 28),Z178⟩,⟨(R u71 Z1165 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z5488,Z2255,Z2255⟩,⟨(R u126 Z3195 126),Z6086,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4420 u93 93) u127 127),(R (R Z7360 u28 28) u116 116),(R u1 Z396 1)⟩,⟨(R Z1445 u84 84),(R Z5195 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2388 126),(R Z5594 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,Z6252,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4758 u20 20) u84 84),Z7772,(R u78 Z683 78)⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨Z2622,(R Z5713 u117 117),Z2622,Z2622⟩,⟨Z3672,Z6436,Z3672,Z3672⟩⟩,⟨⟨(R Z915 u90 90),Z4854,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1951 104),(R (R Z5381 u90 90) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2947 57),(R Z5864 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3875,Z6664,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R (R Z6749 u75 75) u80 80),(R u1 Z16 1)⟩,⟨Z1041,(R (R Z4900 u117 117) u127 127),Z1041,Z1041⟩,⟨(R Z2105 u43 43),(R Z5420 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5970 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4273 u90 90),(R Z7034 u116 116),(R Z272 u14 14)⟩,⟨(R u120 Z1228 120),(R (R Z5130 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2281,(R (R Z5520 u93 93) u127 127),Z2281,Z2281⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6138,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z481,Z4528,(R Z7522 u28 28),Z481⟩,⟨Z1566,(R Z5223 u93 93),Z1566,Z1566⟩,⟨Z2458,Z5630,Z2458,Z2458⟩,⟨Z3519,(R (R Z6312 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z4789 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5321 u90 90),Z1760,Z1760⟩,⟨Z2725,(R Z5752 u127 127),Z2725,Z2725⟩,⟨Z3756,Z6498,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4135 u20 20) u84 84) u93 93),Z6852,(R u1 Z37 1)⟩,⟨Z1092,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1092,Z1092⟩,⟨Z2149,(R Z5442 u127 127),Z2149,Z2149⟩,⟨(R u121 Z3048 121),Z6006,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4315 u93 93),(R Z7143 u116 116),(R u7 Z314 7)⟩,⟨Z1352,(R (R Z5150 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2310,(R Z5543 u93 93),Z2310,Z2310⟩,⟨Z3339,(R Z6184 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z555,(R Z4635 u117 117),Z7639,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5242,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z5656,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,Z6356,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),Z4808,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1846 99),(R Z5344 u90 90),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u62 Z2790 62),(R Z5784 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,(R Z6554 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4173 u20 20) u84 84) u117 117),(R Z6899 u116 116),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z5465,Z2188,Z2188⟩,⟨Z3124,(R Z6044 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z340 7),(R Z4383 u93 93),(R (R Z7248 u28 28) u75 75),(R u7 Z340 7)⟩,⟨(R Z1390 u75 75),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2348,(R (R Z5573 u93 93) u117 117),Z2348,Z2348⟩,⟨Z3386,(R Z6222 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R Z598 u80 80),(R Z4715 u117 117),(R (R Z7739 u28 28) u116 116),(R Z598 u80 80)⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z5694 u117 117),Z2582,Z2582⟩,⟨Z3613,Z6404,Z3613,Z3613⟩⟩,⟨⟨Z882,(R Z4837 u127 127),Z882,Z882⟩,⟨Z1894,(R Z5365 u90 90),Z1894,Z1894⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z5839 u117 117),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3854,(R Z6596 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4221,Z6976,(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R Z5493 u127 127),Z2259,Z2259⟩,⟨(R u126 Z3202 126),Z6098,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R Z7430 u80 80),(R u65 Z421 65)⟩,⟨Z1461,(R Z5200 u90 90),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5600,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3446,Z6260,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4763 u20 20) u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1736,(R Z5294 u117 117),Z1736,Z1736⟩,⟨(R Z2636 u35 35),Z5726,(R Z2636 u35 35),(R Z2636 u35 35)⟩,⟨Z3706,Z6448,Z3706,Z3706⟩⟩,⟨⟨(R Z940 u20 20),Z4862,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1975 u118 118),(R (R Z5393 u90 90) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z5890,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3879,Z6672,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R (R Z6762 u75 75) u116 116),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5426 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5978,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4283 u90 90),(R Z7049 u75 75),(R u78 Z291 78)⟩,⟨(R u57 Z1244 57),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2286,(R Z5526 u93 93),Z2286,Z2286⟩,⟨Z3318,Z6160,Z3318,Z3318⟩⟩,⟨⟨Z514,Z4548,(R Z7562 u116 116),Z514⟩,⟨Z1578,(R Z5228 u93 93),Z1578,Z1578⟩,⟨(R Z2477 u64 64),(R Z5634 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,(R Z6320 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z4794 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R (R Z5328 u90 90) u93 93),Z1764,Z1764⟩,⟨Z2732,(R Z5764 u117 117),Z2732,Z2732⟩,⟨Z3762,Z6518,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4140 u20 20) u84 84),Z6885,(R u1 Z41 1)⟩,⟨Z1103,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1103,Z1103⟩,⟨Z2160,Z5447,Z2160,Z2160⟩,⟨Z3071,Z6018,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),Z4340,(R Z7172 u116 116),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),(R (R Z5155 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2319,(R Z5549 u93 93),Z2319,Z2319⟩,⟨Z3353,(R Z6190 u75 75),Z3353,Z3353⟩⟩,⟨⟨Z564,Z4651,Z7654,Z564⟩,⟨Z1637,Z5248,Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z5662 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z6368,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4814 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1853 99),(R (R Z5348 u90 90) u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2837,(R Z5819 u117 117),Z2837,Z2837⟩,⟨Z3809,(R Z6560 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4184 u20 20) u84 84),Z6920,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),(R Z5469 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6056,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4399 u93 93),(R Z7269 u75 75),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1426,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1426,Z1426⟩,⟨(R u62 Z2360 62),(R (R Z5582 u93 93) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,(R Z6232 u75 75),Z3415,Z3415⟩⟩,⟨⟨(R Z620 u14 14),(R Z4732 u127 127),(R (R Z7746 u28 28) u116 116),(R Z620 u14 14)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5271,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2596,(R Z5701 u127 127),Z2596,Z2596⟩,⟨Z3619,(R Z6410 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z887 u20 20),Z4842,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5369 u90 90) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z5845,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3861,Z6608,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4237 u117 117),(R Z6995 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5115 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u107 Z2269 107),(R Z5502 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3209 126),(R Z6110 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4456 u117 117),(R (R (R Z7451 u28 28) u80 80) u116 116),(R Z436 u75 75)⟩,⟨(R Z1471 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2409,(R Z5604 u117 117),Z2409,Z2409⟩,⟨Z3471,Z6278,Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4768 u90 90),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1744,Z5301,Z1744,Z1744⟩,⟨(R u99 Z2656 99),Z5732,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3712,(R Z6456 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z954,Z4877,Z954,Z954⟩,⟨(R u104 Z2067 104),(R Z5398 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2955 121),Z5910,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3883,Z6700,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4047 u127 127),(R (R Z6791 u80 80) u116 116),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5063 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z5431,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z5986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4292 u90 90),(R (R Z7072 u28 28) u80 80),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R (R Z5140 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z5532 u93 93),Z2295,Z2295⟩,⟨Z3323,(R Z6170 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z518 u43 43),Z4564,(R Z7578 u28 28),(R Z518 u43 43)⟩,⟨(R Z1600 u93 93),(R Z5233 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2488 104),(R Z5642 u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3546,(R Z6336 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z775,(R Z4799 u93 93),Z775,Z775⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R Z5333 u90 90) u93 93),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2741,Z5769,Z2741,Z2741⟩,⟨Z3778,Z6531,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4152 u20 20) u84 84),Z6889,(R u1 Z45 1)⟩,⟨Z1119,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1119,Z1119⟩,⟨Z2167,(R Z5453 u127 127),Z2167,Z2167⟩,⟨(R (R Z3094 u28 28) u64 64),Z6026,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4364,(R (R Z7198 u75 75) u80 80),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R Z5167 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2332,(R (R Z5562 u93 93) u117 117),Z2332,Z2332⟩,⟨Z3372,(R (R Z6196 u28 28) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z587,Z4668,(R Z7676 u116 116),Z587⟩,⟨(R Z1655 u80 80),Z5256,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2556 u117 117),Z5670,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,Z6386,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4825 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1862 104),(R Z5353 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2849 u56 56),(R Z5824 u117 117),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3823,Z6570,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,Z4195,Z6931,Z163⟩,⟨(R u7 Z1149 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5482,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u62 Z3188 62),Z6068,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z387,(R (R Z4408 u93 93) u117 117),(R Z7322 u28 28),Z387⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z5588,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6242,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z7763 u28 28),(R u78 Z626 78)⟩,⟨Z1715,Z5285,Z1715,Z1715⟩,⟨(R (R Z2612 u116 116) u118 118),Z5709,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3658,Z6418,Z3658,Z3658⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4847,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R Z5375 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R Z5852 u127 127),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3866,(R Z6622 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4251 u127 127),Z7003,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5120 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u107 Z2273 107),(R Z5510 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3231,Z6118,Z3231,Z3231⟩⟩,⟨⟨(R Z461 u14 14),Z4484,(R (R Z7484 u80 80) u116 116),(R Z461 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5209,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2425,Z5610,Z2425,Z2425⟩,⟨Z3495,(R Z6294 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨Z1752,(R Z5306 u127 127),Z1752,Z1752⟩,⟨Z2668,(R Z5737 u127 127),Z2668,Z2668⟩,⟨Z3735,Z6478,Z3735,Z3735⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4885 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5407 u90 90) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2959 121),Z5954,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z6710 u116 116),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40932 ok40932)
