import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 7969759139746015428640) (lf 57349)) (node (lf 106113677910173) (lf 8043600157037493141532) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 123153356161076) (lf 14161633475) (lf 14161633475)) (node (lf 16108011748) (lf 1103486372377247766) (lf 16108011748) (lf 16108011748))) (node (node (lf 1400971) (lf 116557292929076) (lf 14899675230) (lf 1400971)) (node (lf 819750800901554310) (lf 819749693805658152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1035944469373550650) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130534359494672422) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 774704900767711256) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8456699944) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415255) (lf 8486484170782192386124) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 720657306387382280) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 981902372551442456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12886417590) (lf 1026920777309929524) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451359) (lf 134700240912392) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293511) (lf 7969759128750899150860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335429) (lf 94567060045848) (lf 828759099465662500) (lf 1335429)) (node (lf 3422855203) (lf 85769960505372) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182403) (lf 864791188308705334) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 1130496975293464602) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 8456142859) (lf 14496235590) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 123151745187880) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 119854821228602) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 16443113520) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 94561490010136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783085) (lf 819749697295401004) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 981901274113589332) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 101165404733448) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397517) (lf 8456585240) (lf 88521223397517) (lf 88521223397517)) (node (lf 532509) (lf 8456192052) (lf 532509) (lf 532509)) (node (lf 1008928926440472734) (lf 2056200) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 7969714097152671875092) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 85765799510027) (lf 792724798580326438) (lf 4630585349)) (node (lf 29139809902627) (lf 918820093944234012) (lf 29139809902627) (lf 29139809902627)) (node (lf 56630687883331) (lf 8265096208204882935862) (lf 56630687883331) (lf 56630687883331)) (node (lf 110620845065368920025317422) (lf 1130507970812559392) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 131950724382778) (lf 1302667) (lf 1302667)) (node (lf 3288703013) (lf 123151745237032) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 8053932090) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 138001460543550) (lf 2007277) (lf 2007277))) (node (node (lf 118209782210711) (lf 125351036878872) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 15034163412) (lf 981902374967394390) (lf 15034163412) (lf 15034163412)) (node (lf 3260711) (lf 101166478606344) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 774704901304713244) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 1035940071326974004) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709823844512) (lf 1130514566540247052) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391845) (lf 909808493555925012) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 126452897726504) (lf 8191327239711350259754) (lf 581639)) (node (lf 125355869642884) (lf 981870489130188828) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 981890277923356730) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 137999715713060) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288604689) (lf 981902375571374166) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 116556688949288) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 981890279936835648) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 138004682096710) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454856) (lf 8053538840) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107957911) (lf 981879285223211052) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 8855473103149164445786) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 972888576092618760) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 864776894657495068) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 1035945568885194804) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789605) (lf 1103489670777962516) (lf 15369789605) (lf 15369789605)) (node (lf 3375473) (lf 118757322850326) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 972878685319921696) (lf 286727)) (node (lf 123705863938193) (lf 8855256896282189807644) (lf 123705863938193) (lf 123705863938193)) (node (lf 5167947843) (lf 125352379449396) (lf 5167947843) (lf 5167947843)) (node (lf 1966308) (lf 134700241305622) (lf 1966308) (lf 1966308))) (node (node (lf 80999653353768227677749252) (lf 126450682724363) (lf 107764890763326) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 1008900880973791272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 116556688949306) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056371) (lf 1130511270018580522) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 918820090991050776) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 918828887084269612) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568621101206) (lf 981896877409255500) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293455) (lf 9932275720) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1080981565829988376) (lf 1286173) (lf 1286173)) (node (lf 1573049) (lf 100064014286900) (lf 1573049) (lf 1573049)) (node (lf 105785658223678075989245982) (lf 137999446966280) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490121) (lf 107761535320076) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597575) (lf 116557292929048) (lf 882806693040783396) (lf 1597575)) (node (lf 3422904355) (lf 7896071240443822080028) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 1008906378532044854) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929871) (lf 1130511268944838682) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046286980775231620) (lf 100064618807350) (lf 1071975465952673862) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 8053489704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 123152416636986) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 134702926594110) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747780) (lf 1008900880973791256) (lf 116558702747780) (lf 116558702747780)) (node (lf 132504104607917) (lf 963864884029112364) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 8412724220483030745172) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 792721498568917000) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 819740897712603164) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658630516849915559964) (lf 981890277923356724) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 193520556818520) (lf 1130484879725854732) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391835) (lf 7969759133148945661972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 1008892087498440732) (lf 972878685722574886) (lf 4630814725)) (node (lf 55528894308389) (lf 954848890023739420) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973270537) (lf 981884781439172662) (lf 5973270537) (lf 5973270537)) (node (lf 1080995317645164718) (lf 16442982432) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 9329164346) (lf 1433735) (lf 1433735)) (node (lf 11068262641749675245580) (lf 131948912001064) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522515988) (lf 8456699962) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 1130525565012131902) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386419851398) (lf 8053489688) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557072917) (lf 918828890037256236) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 1008923972731666518) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522857) (lf 96761721257992) (lf 3522857) (lf 3522857))) (node (node (lf 6375596059) (lf 7527046286976412385308) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 112158642372660) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 122055723565076) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2751537157) (lf 94561490010123) (lf 7969876242132420296752) (lf 2751537157)) (node (lf 30239724216359) (lf 1008892086894460956) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 105560230330426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 1130525563267301412) (lf 974899) (lf 974899))) (node (node (lf 96767761850508) (lf 117656804851798) (lf 96767761850508) (lf 96767761850508)) (node (lf 7449485359) (lf 119855223881768) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 1035933474525855808) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1130534361910591562) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 1008911876090232856) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 1026915281094344748) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 119855224012890) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 999917870841004040) (lf 3359031) (lf 3359031))) (node (node (lf 53328528793629) (lf 981870486713958428) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272032) (lf 117656200593460) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369543845) (lf 16845537300) (lf 15369543845) (lf 15369543845)) (node (lf 3359091) (lf 12349292570) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 9059893259) (lf 10737991712) (lf 548875)) (node (lf 1008894837821505680) (lf 954848888547131420) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5167947781) (lf 126451891093556) (lf 5167947781) (lf 5167947781)) (node (lf 1630363545428901930) (lf 16845553686) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95117487743109) (lf 9329000500) (lf 8781623061066245931070) (lf 95117487743109)) (node (lf 26940786647049) (lf 94566053412904) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 1080981565829988410) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 16845717546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46731190542357) (lf 85769960259608) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 1026915279751774252) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401685) (lf 1035940072937799756) (lf 5973401685) (lf 5973401685)) (node (lf 3162391) (lf 747680004065902600) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 119854821228568) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115755) (lf 117653516009524) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025162959) (lf 138000520839176) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391821) (lf 5903633724897170210836) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 126452897726488) (lf 107763145932836) (lf 1335443)) (node (lf 15235063971) (lf 864776898415689756) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1080963973643714614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574799) (lf 1130525562596212762) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 253959) (lf 119852807700491) (lf 130856380121176) (lf 253959)) (node (lf 95668988559498) (lf 981884780365135912) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 125351439925306) (lf 14430150867) (lf 14430150867)) (node (lf 135805122822326) (lf 2056376) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836387863) (lf 100059182432280) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080969475564880044) (lf 1035922479140782124) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510288921) (lf 1008922873220038740) (lf 6510288921) (lf 6510288921)) (node (lf 3277089) (lf 972865486348091400) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 954848888546983964) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 1080969471201902644) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025212121) (lf 1130493675819008012) (lf 123710025212121) (lf 123710025212121)) (node (lf 3318163) (lf 101165002440724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 85770362912779) (lf 118758396592166) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 8043744272225569259548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 180325813092360) (lf 1008906380142968886) (lf 180325813092360) (lf 180325813092360)) (node (lf 1974385) (lf 1130534359092019232) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 1008918475777507404) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 1026926274868150312) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530389) (lf 918839885556187200) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 1103500669115629636) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 105557411708952) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 8043744281021662281772) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 1080981566769725526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 118759604551688) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 8412490002516081475612) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 1026937269984591924) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 1103469879568367636) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 90170020102166) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2751668233) (lf 981879282806915079) (lf 12752191550) (lf 2751668233)) (node (lf 56628540137507) (lf 1035913684658733084) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 954875276826345530) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 138001058676774) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422724115) (lf 119855828156506) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 125352379449384) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 105561572851776) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 16846143582) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 112158642372632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 94566456573996) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 123153356243040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277119) (lf 8781343810401557757964) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777233) (lf 85769020932124) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 119853881704500) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 1103469879702585366) (lf 56631493189671) (lf 56631493189671)) (node (lf 3252619) (lf 10335338522) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573195) (lf 747687702794911780) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 1026906483658801180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042086981) (lf 8456585268) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177933) (lf 1130534358420930582) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293049477) (lf 8053489671) (lf 122058944790596) (lf 95118293049477)) (node (lf 1333091880732491784) (lf 105557411659816) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 1026940568519524410) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1130507971886301232) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 125351036780568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91880723694654925561987088) (lf 94566053478444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 8265105231896812109908) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 82468069883912) (lf 3293463) (lf 3293463))) (node (node (lf 2214830101) (lf 1080987063388209176) (lf 2214830101) (lf 2214830101)) (node (lf 483373) (lf 126450682773556) (lf 483373) (lf 483373)) (node (lf 1008928926708973774) (lf 138001863180296) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375445) (lf 7969669061156398088212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 85764591550475) (lf 122056797306916) (lf 1089541)) (node (lf 12013887651) (lf 8265060165114212745244) (lf 12013887651) (lf 12013887651)) (node (lf 6912794691) (lf 8265006136212335362102) (lf 6912794691) (lf 6912794691)) (node (lf 61030076833839) (lf 1130496975696117792) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 9060565050) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 112155286781992) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 126450951569466) (lf 14698602707) (lf 14698602707)) (node (lf 25233924184) (lf 138003608961118) (lf 25233924184) (lf 25233924184))) (node (node (lf 84023517546408279848181766) (lf 116553870114840) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 94566456180780) (lf 3691421747) (lf 3691421747)) (node (lf 123159866687700) (lf 1080980467258097748) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309861) (lf 101166210138120) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489035404) (lf 85769020833820) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823216705583) (lf 963882476215304244) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958095064) (lf 138001058463756) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440993) (lf 1071957876316946452) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 3489988619) (lf 12349423658) (lf 1105927)) (node (lf 125355869642914) (lf 8486484144393913319452) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 100064014712886) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 134702523777060) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 112157300195368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 954868682575216704) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227907) (lf 138002265882694) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233365) (lf 123151745237016) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578646) (lf 8265123224305089069100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 8855446081551400173658) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 972885277557686280) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 774704905868115996) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 116556688949300) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542244) (lf 1130496974890811412) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244399) (lf 972878684648833046) (lf 3244399) (lf 3244399)))) (node (node (node (lf 352267) (lf 105557411659783) (lf 118759604551750) (lf 352267)) (node (lf 88859811120685952419553286) (lf 1080949680529866780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 182524098199564) (lf 112158239719482) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 1130514568285077542) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 123154363039840) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 126452293746728) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 8855392030659290234956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 693631310173929480) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 116555346771992) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701903) (lf 8456700010) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 90169349013516) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 819740897981153308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6644359235) (lf 1026943867054456884) (lf 6644359235) (lf 6644359235)) (node (lf 15504007335) (lf 1130496975025029142) (lf 15504007335) (lf 15504007335)) (node (lf 3449251) (lf 828752502127362080) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 882806692772347936) (lf 90117)) (node (lf 123705863954589) (lf 8264961085922410414108) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 123153758814260) (lf 15235375299) (lf 15235375299)) (node (lf 16108011748) (lf 1130507970141470742) (lf 16108011748) (lf 16108011748))) (node (node (lf 1663115) (lf 119852807651339) (lf 15973417070) (lf 1663115)) (node (lf 1035923583015338118) (lf 94561892663336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 116555346772026) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1130500274902138922) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 85765396856856) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 819749693805723692) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621101266) (lf 981896876067078220) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211535) (lf 101165002031112) (lf 3211535) (lf 3211535))) (node (node (lf 981871590655615114) (lf 1008923970718318616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12886417590) (lf 1035927976698888244) (lf 12886417590) (lf 12886417590)) (node (lf 69825364418639) (lf 137998775795720) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342663) (lf 7969786150348663422988) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 3489857543) (lf 792723699068698660) (lf 1597573)) (node (lf 2886000675) (lf 85770363158556) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 954863182198292534) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 1130500273828397082) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 100059450884103) (lf 14898937926) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 125351036878888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130856783569098) (lf 119855223881786) (lf 130856783569098) (lf 130856783569098)) (node (lf 8523800631) (lf 16845766704) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747794) (lf 94561892663320) (lf 116558702747794) (lf 116558702747794)) (node (lf 132503030849709) (lf 819749698637578284) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 8855419056655101018196) (lf 6510288981) (lf 6510288981)) (node (lf 3195163) (lf 10334978056) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682651) (lf 8456699928) (lf 121506840682651) (lf 121506840682651)) (node (lf 434221) (lf 918839882200645684) (lf 434221) (lf 434221)) (node (lf 1004422578034032798) (lf 138003205521416) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3539285) (lf 90169885884436) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 864776894657298443) (lf 96768163708966) (lf 1409392645)) (node (lf 55528088969251) (lf 918820094346887196) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821735768159698950) (lf 954863184614424630) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332299202606) (lf 1130511269347491872) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433739) (lf 9060679738) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 125351036928040) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8456585274) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 1130514569895690302) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 126450682724376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100067571941522) (lf 864785694508711980) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 1008923971389489238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 11408850952) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 6715389547731715719196) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 112157300195380) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 16442818572) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 9932685332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 126450682626059) (lf 8781623050071129653290) (lf 1237127)) (node (lf 1368103) (lf 1008892085552283676) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1008911876090232890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 1130514568150859812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 1035947767908483112) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 981890280339488832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 16443326538) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421438472) (lf 8456192024) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 1035947769519194202) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 14496235528) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 918820090991247388) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 117654858416180) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909316706469) (lf 137998641971220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408241) (lf 87971265249306) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548871) (lf 3408255) (lf 7969849211738563002400) (lf 548871)) (node (lf 123708011454621) (lf 819740902544556060) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778560579) (lf 125352782102580) (lf 6778560579) (lf 6778560579)) (node (lf 61030076604459) (lf 137998776188950) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 7113965575) (lf 12751257662) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 1035922479140667432) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 981902372551442490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 138000118366250) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 963856087935844376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 954857684640104492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553951382) (lf 1008918474770874444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 972858889278226440) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 117655797940248) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341803) (lf 105557411708980) (lf 4228341803) (lf 4228341803)) (node (lf 123710025195735) (lf 137999715434504) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195211) (lf 9395814412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 117656804573208) (lf 12349374500) (lf 1204363)) (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 1026920777309962294) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856929839) (lf 137999044624410) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253969) (lf 112159246352442) (lf 122059347443786) (lf 253969)) (node (lf 783720904639398026) (lf 8456142888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 1080987063388209210) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 138001461477438) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1026915279751708696) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 981879282807029804) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385241) (lf 1008922871877861460) (lf 5973385241) (lf 5973385241)) (node (lf 3178785) (lf 101165807435784) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682645) (lf 85765799608348) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 1008911876090232884) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1130485979237498892) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473755) (lf 96766955749396) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 85770967646236) (lf 7969849215037097885734) (lf 10000375941)) (node (lf 55528894341157) (lf 8855392004271011168284) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973254153) (lf 8855419040162426601526) (lf 5973254153) (lf 5973254153)) (node (lf 131957436039342) (lf 16845635616) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695879) (lf 105561572507659) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 8053538856) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 918839884214009920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 1130534361105285182) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768341) (lf 8456142872) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 8265096202707324796972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 1035945570093285462) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 11811553288) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 7822194192156302082076) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550638) (lf 963886874261880884) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 1103464382010146836) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 84672461881366) (lf 3457383) (lf 3457383)))) (node (node (node (lf 22541666230281) (lf 94567328546860) (lf 11811733552) (lf 22541666230281)) (node (lf 56628003282983) (lf 1026906485403975708) (lf 56628003282983) (lf 56628003282983)) (node (lf 927853687049044106) (lf 1080969471201902650) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1130534359360454692) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1035947770123173978) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1026943867054456872) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 8855473088855513284672) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 16443441240) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 105561169854488) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 1026915281496997932) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 1080983765792981082) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 81373255860236) (lf 3522871) (lf 3522871))) (node (node (lf 53328528793625) (lf 1008892084880834588) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624206496) (lf 1008926169741606964) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003074083391570215076) (lf 1130525562193559572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 972878684917268506) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 85770966892555) (lf 111061412429856) (lf 286739)) (node (lf 1008911880453079196) (lf 963856087936090140) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6778691653) (lf 126452293746740) (lf 6778691653) (lf 6778691653)) (node (lf 1630361895557480490) (lf 1130522263792844822) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293082253) (lf 131948911951879) (lf 13153910852) (lf 95118293082253)) (node (lf 1333091880732508196) (lf 94566456066088) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 117655797940282) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1130525563669954602) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 85770362912792) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 1035922479140732972) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 112158239965260) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 792716001010696200) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 119855223881752) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 119852807700532) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 16443179016) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440973) (lf 828744804740546580) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 131950455947288) (lf 11006427172) (lf 1597587)) (node (lf 11476983971) (lf 7822338307344378200092) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 100063611666486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574767) (lf 1130534358689366042) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 119856096297018) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1026920777309929512) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1080989262411497530) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161176) (lf 134704671424600) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447000599) (lf 3892740120) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 94565114003500) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769369) (lf 1026937271326900308) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178789) (lf 101166075904008) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489084564) (lf 981870486713860124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 69823350956087) (lf 105561169854516) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212065) (lf 1130494775330652172) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342687) (lf 12349243412) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 94560953106443) (lf 122056931524646) (lf 13221666949)) (node (lf 125905692565667) (lf 8265105201110486532124) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1008906380545622070) (lf 1663051) (lf 1663051)) (node (lf 24696987758) (lf 1130494776941264932) (lf 24696987758) (lf 24696987758))) (node (node (lf 7600842271574581133446) (lf 1026932874287022156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 105560230330408) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 8043735284817523802176) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 1130522266879852612) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233367) (lf 112155286781976) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 8265105209906579554348) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 117656200872022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522861) (lf 12751192072) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 8486276978811053899804) (lf 10805829783) (lf 10805829783)) (node (lf 105015575691422) (lf 116555346772020) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 1130491477332590612) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 91269531746326) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79790579942186610048679940) (lf 94567329103916) (lf 972881985465417790) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 1080949679992946716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 963882476215304250) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1130507971215212582) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 125352782102568) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 1080969472141819968) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 16846274670) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 963886874261880856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 94566456688684) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 123153758896224) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309887) (lf 828750301761896460) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293661) (lf 1080949679992504348) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 1080983764853276724) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1130491477466808342) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 8781623041275036631066) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 85770966892568) (lf 91270471270436) (lf 1106053)) (node (lf 1335331) (lf 1035913683047759900) (lf 1335331) (lf 1335331)) (node (lf 46734412128261) (lf 131949449314356) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175177901) (lf 1130491477735243802) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479093893) (lf 9060679732) (lf 130855037943876) (lf 112710479093893)) (node (lf 1400875) (lf 112155286732840) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1035947767908483130) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1130511270421233712) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 7113867288) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 94566456131628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348761) (lf 963886876543598676) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 10066509832) (lf 3326231) (lf 3326231))) (node (node (lf 2214830093) (lf 123153356161048) (lf 2214830093) (lf 2214830093)) (node (lf 483357) (lf 7114014772) (lf 483357) (lf 483357)) (node (lf 8265145767599913156766) (lf 16844898312) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391829) (lf 84672327663636) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 85765396856839) (lf 8781623046772594769956) (lf 872488965)) (node (lf 15235113123) (lf 8486421093999130017820) (lf 15235113123) (lf 15235113123)) (node (lf 5839118407) (lf 8486367065097252634678) (lf 5839118407) (lf 5839118407)) (node (lf 69826438324303) (lf 1130500274231050272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 7114014731) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 116553870164008) (lf 3020251173) (lf 3020251173)) (node (lf 14430134467) (lf 1080990361923141690) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 134706147819630) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 117653515960344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 8412580083304722071596) (lf 3959857203) (lf 3959857203)) (node (lf 123159866687700) (lf 116556689244244) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162407) (lf 91264163037192) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1080949679992406044) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 981896874993221684) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764448) (lf 1130507969470382092) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473761) (lf 7969849205141493235732) (lf 3473761) (lf 3473761)))) (node (node (node (lf 73735) (lf 3892641799) (lf 972878685991010346) (lf 73735)) (node (lf 1026915284114751620) (lf 981870487788011548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 918839882200645690) (lf 58829979639883) (lf 58829979639883)) (node (lf 24696987696) (lf 138001058660388) (lf 24696987696) (lf 24696987696))) (node (node (lf 3288473613) (lf 1026937272333533268) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 1080976068271767592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 8265123235300205346880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 2007110) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 125351036928024) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512780695877238806) (lf 8486484153190006341676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 1008926171352268890) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 573448) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 774704906270769180) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 981902372551442484) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 1130500273425743892) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 107762206408726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 105557411659787) (lf 13557497930) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1080949680932519964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 112158642372666) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 16443031590) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 126452897874022) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 131948912394280) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 954875279242330188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 720652908340805640) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 1080980466318344216) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 954863182198259764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701855) (lf 137998104625160) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211591) (lf 7969732107153134878732) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 7084369465202851627036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1035951066443415604) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 1130500273559961622) (lf 16040911015) (lf 16040911015)) (node (lf 3473785) (lf 90170691190816) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 909828290536620064) (lf 155653)) (node (lf 123708011454623) (lf 8486322014807327686684) (lf 123708011454623) (lf 123708011454623)) (node (lf 1017928978064244931) (lf 125351439925300) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1884388) (lf 1103489670912180246) (lf 1884388) (lf 1884388))) (node (node (lf 1155085) (lf 125351036878859) (lf 999917876880851032) (lf 1155085)) (node (lf 1035927981061849222) (lf 864785690750451752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1080980466318344250) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 138001058709546) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 85765799510040) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 94561892728876) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176150) (lf 8855419052257054507084) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244303) (lf 81368558239752) (lf 3244303) (lf 3244303))) (node (node (lf 981870491076804746) (lf 1026938369496236056) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1515702) (lf 100062672109620) (lf 1515702) (lf 1515702)) (node (lf 105784551419033653416149022) (lf 137999044263944) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408201) (lf 12349177868) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204359) (lf 9060122648) (lf 96768029491236) (lf 1204359)) (node (lf 3422871587) (lf 7527136358968959959068) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 963870381587251254) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 138001058578458) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 100059450884107) (lf 15972810822) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 7113965608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1026943867054456890) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1130525564072607792) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 132504104607919) (lf 864785690750566444) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 981901275053113428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 738678302235164680) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 774704900767809564) (lf 86322065875085) (lf 86322065875085)) (node (lf 434205) (lf 954868679756480564) (lf 434205) (lf 434205)) (node (lf 1843297) (lf 138003608223752) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 7969732111551181389844) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 7969786164642314584102) (lf 2483134469)) (node (lf 29140078370853) (lf 8043735265026314502172) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270597) (lf 963870384271835190) (lf 5973270597) (lf 5973270597)) (node (lf 131957436235982) (lf 137999447277600) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 8053538827) (lf 1695883) (lf 1695883)) (node (lf 3288702989) (lf 126450682773544) (lf 3288702989) (lf 3288702989)) (node (lf 46734814781461) (lf 131949449314362) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 16443228222) (lf 1941725) (lf 1941725))) (node (node (lf 963857191810515078) (lf 7113965592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187621) (lf 864785694911365164) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 8855446079352376918102) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424553) (lf 972870983906312200) (lf 3424553) (lf 3424553))) (node (node (lf 2080595991) (lf 774704901707366428) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 1080976068271767604) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 16845471756) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 111060607123476) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 9060679720) (lf 972878686393663536) (lf 1368199)) (node (lf 30239321546787) (lf 8855446047466539712540) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416455883) (lf 1026926274868150330) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 16443015204) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1035945571099918422) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 119853881704488) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1008911877701107776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 16845979722) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 963875879145439256) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 1008900881645305900) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 1080983764853407834) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 14898937864) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627843104918) (lf 954848888547082268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 1080981565829988404) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676933) (lf 1130514567077117972) (lf 15906676933) (lf 15906676933)) (node (lf 3457393) (lf 7969732114849716273178) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 107762877497376) (lf 155659)) (node (lf 123708011454609) (lf 864776894657544220) (lf 123708011454609) (lf 123708011454609)) (node (lf 5704884293) (lf 126450951569460) (lf 5704884293) (lf 5704884293)) (node (lf 1630363545429098570) (lf 1130514567211335702) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 9060565044) (lf 118760007204926) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 94565113888808) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097415308) (lf 1035945568885194810) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1008892084880637976) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 981879282806980652) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1008918475173527628) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 720658405899026440) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 117656200593432) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341787) (lf 112155286782004) (lf 4228341787) (lf 4228341787)) (node (lf 123710025195727) (lf 137999849668616) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260747) (lf 118756651761676) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 123154362794008) (lf 972878685588357156) (lf 1335435)) (node (lf 11476967587) (lf 8412580074508629049372) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1035927976698921014) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574823) (lf 1130514567479771162) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 112159514787898) (lf 8781623067663315697738) (lf 253963)) (node (lf 95669055742090) (lf 100059450884136) (lf 95669055742090) (lf 95669055742090)) (node (lf 5704933395) (lf 123153356161082) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 16845832262) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238247673875) (lf 94566053412888) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607889) (lf 1008900880973905964) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 8855446078252865290324) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211553) (lf 87965628104712) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682637) (lf 864776894657396764) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 1026926274868150324) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315872) (lf 1130488178260787212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490139) (lf 7969786154746709934100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 85771236081692) (lf 107763280150566) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 954848890963263516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 180325813108804) (lf 981884782781349942) (lf 180325813108804) (lf 180325813108804)) (node (lf 1080995317645164718) (lf 1130522264463933472) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 954875280248963148) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 8456192040) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 8855355995265201438784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640382) (lf 16443277380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 100059450884120) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 954857687056285740) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1035945570495938646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 972874282441244680) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550622) (lf 981901273039798324) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 1130485979774369812) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 87970996813846) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1677860873) (lf 94567328596012) (lf 118759067680816) (lf 1677860873)) (node (lf 56628540153895) (lf 1035913683316555804) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982156300426) (lf 105561169854522) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1130496976098770982) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 119853881704455) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 123153356161064) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 1080969471202246720) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 16846094424) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 963882476215304216) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 1035922480751755308) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 119855224127578) (lf 1826911) (lf 1826911)) (node (lf 3309885) (lf 82472767504396) (lf 3309885) (lf 3309885))) (node (node (lf 35736342732825) (lf 1026906483658752028) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 1026940568519524404) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 7969849208440028119066) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 118757993938976) (lf 548883)) (node (lf 8265006124671624773776) (lf 981870486714007580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5704818693) (lf 131948912394292) (lf 5704818693) (lf 5704818693)) (node (lf 13355938164155175485482) (lf 1130525562327777302) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112710479126669) (lf 131948911951883) (lf 111063828348996) (lf 112710479126669)) (node (lf 1333088032240467976) (lf 100059182432296) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 117656200593466) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130534359763107882) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 94560953106456) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 94565113954348) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106603545) (lf 112158642733132) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 101165136265224) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 1026943867054456856) (lf 1946378253) (lf 1946378253)) (node (lf 532539) (lf 123151745237044) (lf 532539) (lf 532539)) (node (lf 122610245099727) (lf 16845832200) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457357) (lf 675621312663830548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 9060679704) (lf 7969903257133114802212) (lf 1597603)) (node (lf 12013854883) (lf 7896125283639350624284) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 100064014319670) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438324327) (lf 1130493677161185312) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 125351036928011) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 100064014286888) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 125352379449402) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 138003206307928) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 105557411659800) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080969475564880016) (lf 1080958476085575724) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901657) (lf 1035944470581657684) (lf 8120901657) (lf 8120901657)) (node (lf 3195173) (lf 11006148616) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084556) (lf 1008892084880736284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576148527) (lf 105561572507700) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179297) (lf 1130496974353940492) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375457) (lf 972878684514615316) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 3489988615) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 125905692565637) (lf 963856090620674076) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 8855473083357955145782) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723713584) (lf 1130496975964553252) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187857) (lf 112159515148364) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 1080969471201902632) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 1130525565414785092) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 116553870163992) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 963864885371519020) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 8486511200076538052698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178801) (lf 972881979022753800) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 774704904928591900) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 1080980466318344244) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130493676355878932) (lf 1876069) (lf 1876069)) (node (lf 3506539) (lf 96767089967126) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106507) (lf 3892740107) (lf 13154844740) (lf 106507)) (node (lf 88859811084653856798556166) (lf 85769960898588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1008918473160097850) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130511269750145062) (lf 2056437) (lf 2056437))) (node (node (lf 3422740499) (lf 1035951068658057312) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 126450951569448) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 8043735291414593568844) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 1130534363252768862) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 1008922871206674456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7010591510958326464662) (lf 100059450884148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034719) (lf 123153759010912) (lf 53332690034719) (lf 53332690034719)) (node (lf 3350935) (lf 87970325725196) (lf 3350935) (lf 3350935))) (node (node (lf 53328528744465) (lf 85769960456220) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 119854821228596) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 1130493676490096662) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408249) (lf 6125057710773940551712) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 9060024344) (lf 7969741127546529169444) (lf 1138821)) (node (lf 2617548835) (lf 85769020981276) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 131949851967540) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 1130493676758532122) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 8053489675) (lf 8781623064364780814404) (lf 112711552835717)) (node (lf 58827026571307) (lf 116553870114856) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 119853881704506) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 138000521019440) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 8053391384) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 819749694074175532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901719) (lf 963886876946251860) (lf 8120901719) (lf 8120901719)) (node (lf 3424537) (lf 972859988789870600) (lf 3424537) (lf 3424537))) (node (node (lf 1946329101) (lf 123153758814232) (lf 1946329101) (lf 1946329101)) (node (lf 532533) (lf 131948912001076) (lf 532533) (lf 532533)) (node (lf 1008928926708973726) (lf 138002265882632) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424597) (lf 720657308937617428) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 85770967089180) (lf 7969759143044550311974) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 918820093004709916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912860231) (lf 864791191127326774) (lf 6912860231) (lf 6912860231)) (node (lf 69826438324271) (lf 134702523744288) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 9329000506) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 117653516009512) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 126451891093562) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 138004682702958) (lf 2056429) (lf 2056429))) (node (node (lf 118208171532435) (lf 119852807651352) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 14564376788) (lf 981902373625217110) (lf 14564376788) (lf 14564376788)) (node (lf 3211559) (lf 11140382728) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 85769960357916) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 1008918473160097844) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958095008) (lf 1130511268005314572) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490145) (lf 107762072190996) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 117656804573224) (lf 11409080362) (lf 188423)) (node (lf 125355399856260) (lf 8855419025868775440412) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 954868679756480570) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194349) (lf 1130507971080994852) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214731785) (lf 1035944471588290644) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 112158239719464) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 8486484164185122619456) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 2056262) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233353) (lf 7114014744) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091763) (lf 981879283881033772) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 1008926171754922074) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 118753161953288) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 819740897712701468) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 1008923970718318644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 195719848296484) (lf 138001058529300) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309935) (lf 10066903062) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155211) (lf 112159246352436) (lf 972888582535184458) (lf 1155211)) (node (lf 127005875298467) (lf 85770363666460) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524098150412) (lf 963886874261880890) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056439) (lf 16845684774) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 9329115242) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8053932072) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748119) (lf 954875279644983372) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 9395339272) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 116556286296088) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 981884780365135924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 134700106678280) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919820304) (lf 7527091322972686172188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 123152416636980) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 134702523662358) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506553) (lf 6494001599448057430048) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 12349341728) (lf 286725)) (node (lf 106113677893777) (lf 819740901202378780) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1080989262411497524) (lf 1613893) (lf 1613893)) (node (lf 1966310) (lf 1130511268676403222) (lf 1966310) (lf 1966310))) (node (node (lf 42334217805837) (lf 126452897726516) (lf 1071975470918910040) (lf 42334217805837)) (node (lf 1035927981531652230) (lf 981879282806915112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464516) (lf 116556286296122) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 864776894657298456) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 864785690750517292) (lf 16040452263) (lf 16040452263)) (node (lf 1108004270019068054) (lf 981896877006602316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260687) (lf 909808493555515400) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 117654858416152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12886417590) (lf 1080963973643681844) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424664121374) (lf 134700912082952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457353) (lf 972878683977744396) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335431) (lf 9060171800) (lf 7969786163542802956324) (lf 1335431)) (node (lf 6644097059) (lf 7822284264148849655836) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 981884780365168694) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574827) (lf 1130507970409906202) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980976582794) (lf 864791188308672523) (lf 999917870841004102) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 131948911951912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1035951066443415610) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1130534360165761072) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 963864884028997656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766673) (lf 954857684640153644) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 981901275455766612) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 747685501624123400) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 85765396955164) (lf 121506572230797) (lf 121506572230797)) (node (lf 368669) (lf 963875879145439284) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 138004682096648) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359067) (lf 91269397528596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 12349390886) (lf 4630683653)) (node (lf 55528357437477) (lf 8486457122796149047324) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294601) (lf 8265123229802647207990) (lf 4765294601) (lf 4765294601)) (node (lf 131957436235950) (lf 1130514567882424352) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302663) (lf 8456192011) (lf 1302663) (lf 1302663)) (node (lf 3020201997) (lf 7114014760) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 131949851967546) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 137455329968348) (lf 16845881406) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 963870385950048390) (lf 131948911951896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187605) (lf 8265060173910305767468) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275482) (lf 1008923972329013334) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457321) (lf 101166881308680) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 7084324429206577840156) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 112158239719476) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 1130525561656688652) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 118757188632596) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1677795333) (lf 9329115176) (lf 107763951239216) (lf 1677795333)) (node (lf 56627600613411) (lf 1008892086491807772) (lf 56627600613411) (lf 56627600613411)) (node (lf 120410282221763) (lf 1035933474257109050) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 16845668388) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1035945568885194763) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 119854821228584) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 1026926276613275712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 1130525565817438282) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 981890277923356696) (lf 32437539397651) (lf 32437539397651)) (node (lf 135802505339063) (lf 1008900882584829996) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832804045) (lf 119854821359706) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 15972810760) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 963856087936040988) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 117655797940276) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 16442884116) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 7969759136447480545306) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 7969876233336327274528) (lf 286731)) (node (lf 864779649745649808) (lf 918820090991296540) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6778626117) (lf 1080990361923141684) (lf 6778626117) (lf 6778626117)) (node (lf 1630363545429098538) (lf 16442900502) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017453136398098442) (lf 7113965579) (lf 8191327250706466537534) (lf 81000834017453136398098442)) (node (lf 26940786663433) (lf 1080958476085461032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 117654858416186) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 16443064362) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1080949679992307736) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 1008900880973856812) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1026932873280389196) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293461) (lf 738672804676943880) (lf 3293461) (lf 3293461))) (node (node (lf 2214830107) (lf 1008926169741606936) (lf 2214830107) (lf 2214830107)) (node (lf 3959775259) (lf 116553870164020) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195679) (lf 138000118136840) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375437) (lf 8781623033578455236620) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 123154631229464) (lf 7969849213937586257956) (lf 1597579)) (node (lf 12013838499) (lf 864776897476165660) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 100062672142390) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856897103) (lf 16845586458) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647179) (lf 117657073008698) (lf 122060286967896) (lf 647179)) (node (lf 94569476931722) (lf 963870381587218472) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 123153758814266) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 2007224) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650343447) (lf 94566456066072) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 1026915279751823404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967257) (lf 1008922872817385556) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 10737680392) (lf 3244321) (lf 3244321))) (node (node (lf 121506572181645) (lf 918820090991149084) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956091) (lf 105560230330420) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556769312) (lf 1130491476795719692) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277151) (lf 855785094202769428) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 85770362912775) (lf 11140644902) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 954848891365916700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 180325813108744) (lf 8855446061760190873654) (lf 180325813108744) (lf 180325813108744)) (node (lf 131407076245678) (lf 1130525562998865952) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 963882479503720524) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 918839882200645672) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 918839885153534016) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563509310) (lf 16845930564) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945346069) (lf 100064014286872) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680279) (lf 954857687458938924) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 117655798104150) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 1507336) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 8264916049926136627228) (lf 6375858207) (lf 6375858207)) (node (lf 105565935485086) (lf 1008922871206674484) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 7969714098252183502870) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2751602697) (lf 963864887317676076) (lf 8191327243009885143088) (lf 2751602697)) (node (lf 56628003266595) (lf 8855473069064303984668) (lf 56628003266595) (lf 56628003266595)) (node (lf 981896882577490058) (lf 105561572507706) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 1130500274633703462) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 119856096542810) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 123153758814248) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 105561170198592) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 16443490398) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 112158239719448) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 94566053920812) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 1035951067651424352) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 84671790792716) (lf 3244351) (lf 3244351))) (node (node (lf 53328528777241) (lf 1035913683047710748) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1035947767908483124) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 1130488178931875862) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506547) (lf 107762474844186) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 828753601907441700) (lf 548899)) (node (lf 1008911880453079184) (lf 1008892084880883740) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778560517) (lf 8053932084) (lf 6778560517) (lf 6778560517)) (node (lf 16175177957) (lf 1103512760656707606) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552868493) (lf 131950724382772) (lf 118760409858116) (lf 112711552868493)) (node (lf 1333091880732508168) (lf 3892740136) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989319) (lf 1008926169741606970) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 138001058758704) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 3489988632) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695639569) (lf 1080958476085526572) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288983) (lf 8043744303011894837332) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 882787994900283400) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 123152416636952) (lf 18143888187405) (lf 18143888187405)) (node (lf 483381) (lf 125351036928052) (lf 483381) (lf 483381)) (node (lf 122610245099679) (lf 138001460477960) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490125) (lf 82473304375316) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 9060728856) (lf 118758262374436) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 8043699236229295472668) (lf 15235080355) (lf 15235080355)) (node (lf 5839052867) (lf 8043645207327418089526) (lf 5839052867) (lf 5839052867)) (node (lf 61030076833871) (lf 1130494776672829472) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 126450682773515) (lf 1187979) (lf 1187979)) (node (lf 3288703019) (lf 105557411708968) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 125352782102586) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 134705074077790) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 112155286732824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 94566053527596) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 116556286476372) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227941) (lf 972867685371379720) (lf 3227941) (lf 3227941))) (node (node (lf 990878240020267148) (lf 1026906483658653724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823216705591) (lf 954875276826345524) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 1130500272888872972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408225) (lf 999900282278887444) (lf 3408225) (lf 3408225)))) (node (node (node (lf 882795696851353733) (lf 9060122664) (lf 7969786166841337839658) (lf 882795696851353733)) (node (lf 94569074278532) (lf 8265123215508996046876) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829040083011) (lf 1035927978309894198) (lf 58829040083011) (lf 58829040083011)) (node (lf 202317723713584) (lf 1130500274499485732) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 105561572507688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 954868682172563520) (lf 121510599237829) (lf 121510599237829)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 119852807700504) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 963864886713696300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 1008926170412744794) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211569) (lf 13153894408) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 8855211860285916020764) (lf 14966595743) (lf 14966595743)) (node (lf 4362592305) (lf 116556286296116) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542276) (lf 1130494775867523092) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539307) (lf 12349259798) (lf 3539307) (lf 3539307)))) (node (node (node (lf 221195) (lf 9328607284) (lf 1507398) (lf 221195)) (node (lf 88859811120682653817520134) (lf 85770363551772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 182524098199620) (lf 112157300195386) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 137999849930790) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 123154362990688) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 1080990361923141672) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 8265096220299510841420) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 675616911396012040) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 864791188308672564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 126452293894246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440961) (lf 7453223273088327909388) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 85770363109404) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570617411) (lf 119855223881780) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 1130494776001740822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 6493992592248802672672) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 2684551179) (lf 7969759141945038684196) (lf 1204357)) (node (lf 2885984291) (lf 1080949679992553500) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8456699956) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 1130494776270176282) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 9329115188) (lf 13556596806) (lf 112711552966797)) (node (lf 58827831877675) (lf 119852807651368) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1080983764853276730) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 1130514568956166192) (lf 8523800679) (lf 8523800679))) (node (node (lf 85771907383428) (lf 8456044568) (lf 85771907383428) (lf 85771907383428)) (node (lf 91882494649641645491159056) (lf 8412535047308448284716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5973401625) (lf 8265123246295321624660) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 720660604922314760) (lf 3490073) (lf 3490073))) (node (node (lf 88521223397525) (lf 8053932056) (lf 88521223397525) (lf 88521223397525)) (node (lf 532525) (lf 8053538868) (lf 532525) (lf 532525)) (node (lf 1008928926708908190) (lf 2007048) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 87970862596116) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 85765396856843) (lf 828759099599880230) (lf 2483101701)) (node (lf 1351717) (lf 8855355975473992138780) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 864791192469504054) (lf 6912925767) (lf 6912925767)) (node (lf 69826438291535) (lf 138001058627616) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 131948912001035) (lf 1695889) (lf 1695889)) (node (lf 3020251149) (lf 119852807700520) (lf 3020251149) (lf 3020251149)) (node (lf 14698569923) (lf 126452293746746) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 1130511271360757822) (lf 2056413) (lf 2056413))) (node (node (lf 118209782145171) (lf 123151745187864) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 864785693569187884) (lf 12282388643) (lf 12282388643)) (node (lf 15034163414) (lf 981902374564741206) (lf 15034163414) (lf 15034163414)) (node (lf 3227943) (lf 972868784883023880) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 85770363011100) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 1026932871938015284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958062240) (lf 137998105100300) (lf 123709958062240) (lf 123709958062240)) (node (lf 3514795) (lf 7969876226739257507860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 123154362794024) (lf 118758665027626) (lf 319495)) (node (lf 1026915284114751620) (lf 981870488727535644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 963875879145439290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 1130511269615927332) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 116557293224020) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 116556286296104) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 8855419045659984740416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 138003608223814) (lf 3285391) (lf 3285391))) (node (node (lf 10330573011789929414664) (lf 131948912001048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 981879284820557868) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1035947768177016922) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 13556596744) (lf 3326257) (lf 3326257))) (node (node (lf 12819095703) (lf 85765799706652) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 1026938369496236084) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789637) (lf 1130507970007253012) (lf 15369789637) (lf 15369789637)) (node (lf 3342703) (lf 111060741341206) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1269899) (lf 112155286732811) (lf 14497022040) (lf 1269899)) (node (lf 127005875364007) (lf 94561490010152) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 1008922871206674490) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1130525563401519142) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 85764591550488) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 8456585256) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881943) (lf 963882478497087564) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 675621309442588680) (lf 3293453) (lf 3293453))) (node (node (lf 711654513434574986) (lf 116556688949272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653868811560468630) (lf 1008906378532012084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 137998641561608) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260743) (lf 91268860657676) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919787536) (lf 7822239228152575868956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 1080987063388209204) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 138001058545686) (lf 16175128805) (lf 16175128805)) (node (lf 3539321) (lf 91270202834976) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p31432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c1f651c58c4e358a8e1ce791b3a46ac06f90e2a3831c0440086f6a37f32fc3138cb8a37b1aec6b08cbb02d629ba8ddc49509323b62371c783016a1b8c38551b98db646de38280b4a36b1fc43be51b38b3e140a8d8c05f00c239da8d7c49d0b4546b610d82b0a357088c13a51a987ea13d422151a780620ac28c3c301056144ce03e9133230e46968b58e3aa26706f40df8e23226637ea8d1c4991d39468630583f50a86118a8cfc07f2265467638a8134a32703ac079914d1c411186079919280173bcc00584611d612bee57d829f15914616039800502691d763ae80b4a307022418c86f922ff200c3ab4461a2ca098418280650d7e1aec1b1915107960f4c14083d50182033c0dd81e303b600d410d822b036a11c4230917f1c76388c6db8e571d063a9474f818d0a860af44e6517f80ba45ec8bf9183056a0ae46d8517f80ba398c8c2917ea2f71afc0da86bb1b6a39547108e391d1a3a4c161818d0a862732230c1df018209848bd8df880170c14032800b045611828cdd1970169464e8c980b4a3331fc438a4ceb99e633b431a8cea95ab2b4c56b862715a9465e38a91958fe21c128c9c70721ba04d23aec709063a1b86370875ca323464471881cd1bdd46460e281c91c29463e174913100ba0184705518d80ee01e4710518b81be36828c4c6351625461e71181c51bf5460671081c51bf145f603e81a9224d457e4008710a25701cc05a912b0dd9002e182800b00ca11862308eb0a24303847254871860a0194230c3630501002e35e830500fa45e416c8ef30d7600840188035229a21c48c080bb019e06ec0f181d5014a028423884730312002c0ef9120801700c48a6821b0d7a0c148bc82d900f20bbc8be805d001646147118ea51d3e03cc24d85430c1611848af8172a30b0a4415a8d9d23070bbc03c86bb092a182c5ae82a50e961b5c38180b501c2386c2a18e4e8017395c70e8e351cd2398c07980e10015460618283d306c6396c74b82911b2945f635e830522f20b648bd83d306c60dc46ff517b8062453401a86bb019e078c0ef84711bf637d46f78e0d1c2a0ad4305854316b944868bd8df890e31af4182807d22f20b64779887106c609f45459121158a3a12890c6bd15ea2bfc316866315f5397e72f8d8b088e3982562c29f159a18d45624a8b951a2a4c31a8a8a90e300c48a6803500421af4182807d22f20b6435d83cb22420f4c1ea80a50142033c0dd81e303be0754239818908e245f46fd8df91be638546fa8def1c1a0ba403c80e10936150c15a8871226145f635e82d900ba45ec8be917f85de01e474f8e631c8e3b9c15a80e1093644c28bec60b151a0e64563517b9c723a0c7108e931d1a0384174807701e6002e24d8543001545e611982b0a2ef17b4221517587aa07e28b9c3df06c60f2a8b8d0e1063145be172805f016a44c438283d50db60f2c39f834d04e545b61ea834d079545ae0d09158a2d30c648708272a2cf200439d51658d7a458e16d82df01020c0436f478d85be1b7e11682b088bf200c381400b82e61c8c39386d70dbe1c0c3c680b50016117a8b0c1d505f60f8c1e7515f8e4e1f6c3c6514f81e601748a7515b81c2456a8aec3cf01a60f54247915b83f202d4895872aa2b31aec8abc07f030544a6894818d00fa37228aac3cb07a60bec1f6515381760cba8a8c1d507c20f3a8a7c7010e061c1436986d70db61cac391871503f605cc2b78136a29b076c88a514b81f2050a8a4c05f02a20a3c09a8273228f1c5c3ed8740a28b04d403991438e222004376470d90061c32130c08104c1436604190d8a2831b843a1513f901644f640287cea2770d940a151398e8602d43708708a2671aec899426186020ab212cc2590042098289bc36507c20f2a058c0b3016244d61118272a26704040c35131863244be05a912d8eaa44ae4008700a25306240c5818d1bda3724893c04b0141449624b8ee0a24744747355121817602f41e9511f860a447611582808fcb136c09246e58dca1f9288dc6970dd61b3288cc023222f00d412b51158d7642ee03f8186879b1a5c85d43cb879a03341e5476b8a5e43ca374c6e90ed508d611a82370d21444e26491118f421adc373c6e70ff91bae3758806a21f1a64359510d8d2e1b3a885c7f50ec320143b046eb8dd61fcc35b51098d2e1ada883c22f006d441635186ce8ed320243b451038b521e6c40287b6a20312bc2a350ff8952132287ec13306b11fb63f686708f3b1fe43ce471f8dce1c7a3d3c8090f4d43ee073832ea1f3082c2e047a590121e92196c32d064a034a87bc65d0d8d43d63658653100e20243f050f38d6643c62d490ef8fee1fe43dc50ed8a2243ae25384c6a1d3007c019842ca1cf03f408f50e581f2047a871c31b21c31cec4008754a1bf02fc0678210a1bb1f6c38b4231818a032c01b422f845e08c434850db8106369486cc49d08e1435e25080d2a1ab158c24450d383a6084210cc5630919084e10c80bb0425142607383e50669141628486810a0943466ce85431b4916760eb82110b661b1a2ccc59d019e1662867c6870cf243362b586c6a1970c0c15650c988b21842863c6b50bb243163fa87c1900a1f02861c6212183158c36350bf88b2152a85ec0ff021206ca85dc6b50d9a42e63f990b79012201a85ac52f0d7112d625a84b7006d42ce2b784af0a89) (ReplayFast.packedGroup 6 0x11c476151d985623a1a8cfc3d523b2467c66151f18a6e13828f2d1d918d1477602f913504e646b471051db87be38928ecd1d9075a0edc67851d998b20ebc61e519f876630ba8c0c20b07d545f635085770d9d45c603f9170a2f7076c1e95171855e0ab401880cd222945be0e8916aa2a307648cf513780fe1aec89b513b80fe1aec01d803d1b76377c89bc0fb034a0612893c0e322f936a60a8814d1ba645ac6d450e39012201c88650db9c42182c7164a5b88b23b92496cef11dca150c7174853815a3ac222dc2e305ca39b2056c30d015a47a41848a5b22a2188c1d5845b06c637dc71b8d8d02a2214a22dc0ad061a47a422d892d0612454452d8aff04c246341e583d307aa033c0f1864f0c9619442fd8df71cda479473f805d05c61d746ccc4971ced296e0ef836507a524b618691e90612076c8a683d30062007c1b18d8d04ae23fe1488e52903f03ec8a6445b95060e5c53f4179872e2712058c0bb0182449a056c0b1015a0c248a882610d7e44840bc801f229a463448d881f08b60a3c8f78d891b06013402881b51af635fc0cb814b120105e60bc88ff1237018c0ef913a91ff09840bc914d231a02b41849151224202c440f845b051e3682429c92f079a24b240fcd8f1c7237e414781511229116e18482e500be088c8b7848f0c9e192c2f6865121c646aa0bcc0ad0612454489080b105ca098c02f82610d7600c4015803310a602ec06781e30c9e192c23885ed0ca205e40ed80a1231a095c8f7917b0d762a1c546912f08b6470a0bcc02b00661aec067847100620b94131805f02f2463412b91ef150e2a34897845b103d214e019802b006202b41849151224202c4172826300be098435d83cf07aa095c8f78a87151a214c898848f08b6193c32584710bda194440fd1c31d1902c6056830922a20b9413081bb01562a2c1e983cf069a0d941ea8aff222a00c400f825723de45c405845819c8e06fc70643f396660e5c58a40ad903e02b40dd82e500be098435d88ff16ba2a345998b71051e47bc0b685811b1e36141119115054a00c400f803301d603ec3a6825b21b635fc3f885e91b3a1b646cc83f3008e006247fc81f03763bcc13186850cfa23fc52d8aff222a00c400f825723de246a57fd1db1bde06f46f94a5b9de6207c47f81bb04c61a1433e919f15fe06f452d8d8895ff098c342867d14b63612545c1bb1c7206f40df8e21233e37e247fc81f015a02ac7798261226e454406180d111fe46046c7828f23b923fe13186850cfa182c47f8a5b851e246e2fe8a8a91ff06ec35d8d831b3a07142388d850066445240fc30d0da518fe02f87070e8202d431f827a8db70e5c58d46d794b647646da46d39de647a447f86d71b42038414786d301020c041588031006a453436d91df00ee207c0a88dee8db71aec247849508e23b92369c28f0db6464c36946db80f2207c0a88df88da70a3c070805f05d202d438087050da61b6c376873f158a37e40a88073123e246c003863504e92b1602f82e9016a1c1436d873f0e021b4c3aa8223235644d48b785ed069a2b141e58aff07aa18b418f46d7a3d2017c77982e900161a1433e86d72242362414785fd1c8a12642f9886315ea2be48ef86271c722b1489751df81020c0415682b10566086c8b746d783aa45441f080bd041e1b5c8c9c4991db91b5e1f083cb069a454418080d10186017c17486bb0dae11c48c58033229a463405a87050db61cfc8c9828f1b1e366c11185f304f5464e02f913504f217cc74546d787c20f2c1a691510602017c17486d71b3a3a3406f828f00f202d48ca9134a1a31fc439f46d783120f841e5834d22a20c0406881d511fe0ba403d919322d6462c8f8828f1b063614079805f0d7602d48f891e70e060a3c27486d71b0a168c39190d102e5464e03d818903aa017c17491f3016a1c0c38286d70db61d2c38a873f23f237e48c991df033e47da8fcc07b00be0ba411191350c160a3c15282b91af547de6fc8dd91b1e47d60a68134a3e7037c06d8d7aa3e3463402f80b50e0a1b6c39f91351bf2464c8ef8e8ca3df0a2c1478d8a94b70b0c15c8e5491ff077c1b2913707960f4c1ea80c301a20c04890919f231a018c35f8a5b1c4238e40a180f91bb206cc6c7818b051e055c47f51ed8e5e47ae3f886f094b7467c52d8e1b233e018c35d8143006603e42388dcf1b0a38b414781570c16246a52dd19f00c61afc35d8143029200cc07c8471036647ac36986ed0e5647c452d8d7f23de379252dca5b23d947c635d8d891c8e47be147860b158e2b940b589b894b71aec0c5815702b236746d1860b09fe434452d51eda3ae36240c581f8a3d7017c17487010e7602d424c8d9b051e46ac31b863f15fd475e02f828f23ad47a60058e7ca3cf017405a91970275479606f8d8ca3c71aec27484f50b4639fa8f0c3fb091933ae06783d299d333a4675862d19e1477e03d86bb2302388405a87030e0a1b5c36d87230e2a05cc09d854309d2168c74951dd84c2076c88a80fb1bb245640c4805f05d20f848b583cb1b6a0d3402180890dee1be436986d70e761d5c13c831b0c4a18b45b851db837e071470d51d9856a36c28ebc03d00e54756344867d03aa45441bd83d2a3a739e42f98ed8a3a3200c37c512fa25e0c6a8e7ce1f239b17cc71551cb809a02828e4c8030e9546568ca873ea38f)) (q (ReplayFast.packedGroup 6 0x197c735477383a20a34941927b03ba06ec06780cd0182016c1ea927d05e24a049458e551cd245c492682b1065236c410d864b00ea1dcc73586c907854a2e91c8e90a51302d41e18707250f1f6c3b852859c7248e471a528381ba392a940c2f124f6059405681d103ba06ec06780cd00b6499c3ed87170e621dc41e1926f1c9e49fe36492491ca149be0dd80c100b61aec0a8926ea4fb49ec0b280ad03a207740ed81bb019e0334060805b0d76390472e80dd02a248e474392670fb61c5c398926f826a07e4075926ea4f7076c93a927986a63b1a93bd2391d0e033c05d80cd01821afc35d86bd066a483432f8ecb0c163b0c8f0c46d23c211c288fd15103a237cc0ed8e0307b6077470a92710376033405a91310e020acc40091710eaa37e418f829f0ca2447c6375275a2a2384222bd15103a237cc06780c10d7600cc07580fb08e200646e68e0d08ae065c0455175a2a2077470a927103b6380c17881d11be603740dd805b019a49cc05a870110021cac37691371b9a00f40ab8073051a37d48ba91f0a4e701e403a8df9249a36aa938c4971c1549be0c48184a4db076c0e88e4102a2077476481bb00b649b46ef80ed026e13d4760526d83b6074472080dd03ba3b240dd805b226e36ec03a8e96a4033a641a98dfaa2eb06240e89151037637d46f99175240149ae0dd80bb019a1af416e8e3522ea0cba933c2eb044601e43838741016a09ec2f686370c9e499a934c1bf22b21aec03f818701f61afc0f381b901ca03ac0c482eb044601e409a87110e2e20043ed872b0e0e1d040fd80b504f6169435d807f030e0094247863701a6167c17e9267a24a3bd2932c2fb22f5498e07981c500f20e4c1a981710eee395e8cc872488bf006405a845f0da9191e32f86468dbf395c74180810dbd1dce3b787730fe21ec439f870904f602d42f6849b224a0bf4327525da4ba38ca91cc22d247149862388e62a4bf018c0f084ff028949761c98e94a4b711c474f4729838e01dc3945259845a0b6a92bc65f0a11495607c891aa4a70fac1c452518eea1e0a927c65f0669493603e82cd0559492e17e92498cbe192a872c1a921c91ca61df81710ee61ec439451c1a38202d2923c04d059e08b412b52458e0602d2921c3e5071145be06e80d71c6e45bc6d9524181de03b470f91511bed48fe74183931d3148f60409178a47706240c691f11b7148e604082cb055d48760a6921ca46f47b40fc522d86c60faa438c22b10e145560a68ddc9bab47ac37d477781e604d23a4cbe9072e32523a2c065100d0f860ed82fb079d0f7625484c6830701e415140ada3f602b491692332436060c1f0915100fe1a2433e86bd03ce07448b5920306f20dfc131917905b60c341f282930e921d143bc87f90ffe1ddc9088cef19820ebc1ee418387c2486c8a8922d246e37d403f86bb03a2060c0cf8dd5029a455291bd21b015a48d412b91510d1219f4018822b229a0dfa91ac07f0d7e1aec00f8051009a06140c381d1037148ce60c8397198548b691683e0a45348a45cd522da3f648b4122923187322e6a916d21b00fe08fc0e8916b222a00c491683f2a45f0e5c599522d8d7a0b7c16e922b85ee0ac2914c395175d489e1cb839d18d1488e1ca8cf087c3486c91183e122a948963d887091d2f02d4709c4971db90f868a88e1307c2077433e86871d2e142c29f5223a43636a48aa522180b603740df81f9026a4664397521f8fb61d3a6d4c07f0d76060c35f911501f606e404291511b52373490ec1571be5486e6c2915500e247ea90cc751242f1ec437f52159c3a483607282d3065d482e1cb8a1ca3e301f407282d32395467e8b08e22a2f308cc17f82b0a2ab25741cb8944a23f454406781dd0c96444e70a86c91c31393617c82808e8f1f9c3a34e139c2637cc0ae8d829c2705540a98d8887c3384c72681511b4502b61f08b8507c202b41db920a8ceb1afc33a868723e13a5e35f85bc87c30f841c291fe917312a429691128dcf1b9c3d0480785f244721f0cc2f015a0d4c8cf91e507560f8471746d3852238721f0c8bd0d760f8407d8185033e0e141f443e187c225746eb86d31ba605446bf46d3917222f435d8c9d198607440c381830062082c1408ca901a215cc2cf8dea87c325740a683851b2902b605683851d5502b64038b9b117222f48fd83cb015a0f840ed83d3060a0bec36991551ce23a5c1458e5a8da7201c6178b9b079647ec45e88b9015a0f84369895c87c31afc7128dcf07c206cc50e810f12b902b635e881f1c4a484c711911f1c3a091414580ad1c3e0b641829178a23f207c9098e23223e483470f52018d7e033405d81d124020cba909c3df0795201e4038b85872e2e12908c6970d6945568aa8e25241f07548b0914d22d600c400f916504ad45568aa81db1c4948361478d84a4030b4c0dc4807872a201c1cb8bae8f5320143d44807872e482c60b86a30d7e1aec1cb8bf10d6a1fcc4048807221a0e6c2b6857313e22ff410585bc8da7454435f86bb07c20f7c0ed818307a606e41848085240204bc6d486d31b2148066f9920102ae360a905c3971831482687786b68fef1fe43fb52078e1202d2902ce2722a2380a901d16122c9480690081df22a20d940a180f91b9d48066f7881f1b9947fe6ff91fda2a238923cdc8050f3547ee5638397154947e61cb8ac6a3e7) (ReplayFast.packedGroup 6 0x33406086bb0d1219f48a881db03ba074422b8c4d07621be41bf916f1ce639fc71b926d22ea39b48b882b1056600c401a818508e2062473c807b1ba60f6c9498e6f251a49343ed8db30dfa02226e9c15124da45bc0fc92210e6249043ed8dd70dfa44dc0448db28df348f488f8daf1c261be26d7c0791d211be637c877fa47a3a4237ccc4d03a2076c8a881bb0182016c35d92770df248740a88e411b5e374c176803b01f602d40c287010312200437b808905660af491a8e348df349dc1d88c4d03b606ec02d86f9000a44ec09a82ed23351be693b911f076231340ed81bb019e033406380c100b61aec37c8185006200cc0758471026a1c5c3ed87070efe02d417682831d8617b48d48ec08df30744935912103b649ac93e8189223e0ec46268165015a07440dd805b016a1c04382870724de20043f887db0df21cac38a877105720a7c09c8e3b1d3207ec2bb83c4a4fb0bb41718e98a4d7062488f81db0376016c935927724de02d41768ec6a4df0ec462681d10376016c35d87010e0a1c1c40087f10fb61cac38a8135027203b46d7928d24de07ec2bb927b872a328a6d7cdaf226e374a93bc1d1250549ae0c4923d02ca02b40e881bb00b6021406b86f905660a7415e80b50e022004395926b246b08ac91a82568df3035c88f83b1189a076c0dd805b01121bec37c87f110061c543818139016a13d41768ec0a23f077477843b1876207741a684571cfe48f47498165015a033c06680c701821aec1408035114e11c477a860b1dcd0ec6626845703a2076c0dd80cf019a030402d86bb223e45bc7398e3702a2366493691751cda45c415882b3006200d4116818508e2394c0c48e7900f60ec440186f9011236cc9268e6f07b60b9c938c29122610ec6381872d016a0ec40fc517588ae366462681db1ce645bc0b280ad0376033c066805b00f20bb405a87050fe21df48ba8e790c163a0432785ed235239da936c03b007a36cc89b8dd6a2eb115c06780c10d7611c473b83fb088e39d288fce13247a31340ed911f0efa1dfc3f887db0e0a1c5c8ba8e8724da0bbc4538ecaa2eb447c3be87f10e0a48f40e881bb00b649c471c80dd22ea01ec45380b524e70bd474a5271a23e1df43f8870503a206ec02d807905da4a0c05a522587b60c7a8d6c0cf01821aec731847107f6397a8bbd23d223a395288fd11f22e90a2606780cd018e030435d8ec308e23b0401a83ef09ea45dc1445175a47a0d3462681d103ba076c8a881bb019e033406380c100b61aec33e8687050200c401a818508e206247238ec31d1a03740a8807905da02d438088010e5607e476c850b07660eb427a8c94a23f48f41a68c4d02ca02b406680c700b6447c30582870bda46a4745511d819a031c88e511f869a447c6265123869a03340639122a23f0334063805b050e17b48d488a71dc1313622b8165015a45446fb923d1bf2447c706860b1899447e06780c10d7611c47058e0787f6111c7034c4d9c32229e06780cd0ee717ec327445782ca02b40e881dd03b645440dd80cf019a030402d86bb0d1219f4131837f24f61dcc6f98e031c2a03741789271114e49cc8ba80b51b561c0438187050076200440187f10dee1b5439f8c4d051a37d491c8df90446115c13d81850bda062432780891c320a7c3648c34989b0334060913504e646b46fc48a7a2a2076c3b98e0305e207446f980dd24f61a2433e826306fe0594056805b07d637ec14783db114e447a3b9c1d10ee63134890c0dd224238ea626c77324f645440ed86890cfa098c1bf8165015a07440ee81bb019e033402d8c4d051e0a3474c8ea51c761b7c93387db0e2e1cc4946929324dd313693d81d103ba45440dd805b189a0bc4558921d02a2374c72791371b5e01d48a292250e85451606680c1226a09cc8d68e389563016c8c287b10e8609cc009800722891dce93d81d103ba06ec06680c100b61dcc62682f124ee2ac47278151230a1ec43a1913504e646b4749518580b61bd438c9184a4ef1dcc62682f124f607440dd80cd00b6037406b8daf226e49346e98e39029a03b489a914702692ac63b98c4d05e249ec0dd80cf019a016c55887db0e0e1d041398279001e17b405a864f156b126c8924ab18ee6313493d915103b61a2433e826306fe2ac49469277156946568ca8278a4ef074406780cd24fd2ac63b9927b22a2076c344867d04c60dfc35d8ab0989b49ec8a881db0d1219f4131837f03a207740dd80c100b61aec89d8e411d9203740a880730dda1bc437988010fe21f6c388872f251a04d409c8c4d01d615dc945477382ca02b40ed828d0ee649f493b8e5ca4fb49f406680bb0ee60cd40e8828d250649ec8a881db0d1219f4131837f02ca02b40ee81bb019e016c94080790446499c3ed9293252a4a44947920d1cd14a560e881dd252a4a3432f8ef4a52b197c72852938d7631341d78c26a523016c0e8828d2506059405680cd019e06ec0ee927b2502499c3ed822300f2030435f86bb0d7a182c94791e11dcd4a3e178927b22a2076c344867d04c60dfc0e881bb00b61aec24d86c9016a313438287f10e7e09ec2f98e45251b1cc438b81bb0182016c35d8151026a04e4075856f251706140c481faa5034a2c733527d819a02ec3b9833503a20a34941927b22a2076c344867d04c60dfc0ee8c3f24fa4a049458e690d92))) (q (q (ReplayFast.packedGroup 6 0xec470f86870d9200e47368393186a258c099850b192900e60018e3703ae39fc066812b23aa39cc36482f51b320ec470f80770376033c060805b0d760ac41568035045a0acc2388e531cf2150c6718e7107ca39bc06f927080070ed40208e7d03c6054406e83b10376033c060805b0d7609dc22b80390e5e1cc43f887db0db21bc438a873f0e0e1d6c0018073051e09a41328e231d4a01dc07980b50032124c1f7925a800705440dd805b000a04dc001828f0c5d000e001862f9d4a13d474e4003800e000c06e81bb019e033402d82e5063e02d413a86510c5e192c779403988ae054406e81bb00b607e40c486fd0e221c5c40087db0dda1d543838741189601cc01c8003000e00ec75181bb019e02ec06680c105ca0c6418f80b504ea0acc328862f0142192c6e44c4b851e3a8a37ec1bb01ba05440ff845703c60ec402d86bb0dfa0a3c7118ea501e604dc2b7857713251bf60dd80dd02a207e40c481ff1896078c1d8805b18aa03cc09b86fd1de1315670e8e310dfa04dc07580ed1b9e014408f4c4b88ae054406e83b103760334060805b051a312437686f110021fc4388872f0eb207fc0fc8c4b1c460b9418c82b3056a0ab47104c4b8312078c0dd80f30316063409b86fd1d4a371c6f582e506320acc05846fd8d7615bc2bb8ae888af09dc1a681e302a203741d881bb00b6484c7128eb901e6115c72d8c490dda2004388813709ea3ab222bc3b11c4a01dc0a880dd0376016c91c923b1d0a453c1758e9684ef078c0a880dd076206ec06780cd00b6397c37e80ad04ee388c70e92391c42499c3ed87311c4a07e41ef818908ad1bf60dd8e5f02a2037402d807701e61ddc91087110e2e06240c688010fb6115c37687070e8231246e983df0df9312602d828d007e01ca37ecdb923e2396a1dacec703760ed437e804102a203740f380cd0182016c1788ab1051a31241568c4b01e61ddc9108715031206343f884570ede0fac1df83931b6a47c472a4c4b876238ba624c6fd037605441da80dd05e22ac41468e5f02561a2433e837f0082079c1d880cf019a1afc3428c49015a388c70e82d3036a115c194864b1c66473c2fe8c570c4e3152624c1bb02a203741788ab1051a079c06780cd00b61aec03b80f30eee488438b871503121f6c3f884570e0e1dbc1f58329016a0efc325839302d638d4624862918951bf61da81e702560ec40f2804102a203740dd80cd00b6387c73980f30eee1bf491087151b6606240c587f11bae1dbc05891171cda0bb41c983be876b079c09583b103ca49e470f8e73031e0ed288bc2b300b649341678e6f1ca60b9c148803f063201cc8f58758876b1bf46d983b11c3e01040a880dd03760334060805b03f21c9439883b507261f6c736875b05620ab4926822d056639bc729829106311bf61d88e1f00ee01040a880dd03760334060805b031a07e4392873107261f6c73686fd055a0acc01d80888e4b03cc03b872502e101061ea8041069a0f2c93c9116a26f0334060821b04464762392c6bb0e4a1c8c3f888030e2a1cb409b912183f613a42d28598a22f0f54020834d0796054473983ad0766258a020c3d50082115c73e46f98076445a22bc3b10376033c05d80cd01821afc35d86bd08ae397c37c8e23015a09dc70e9239066a197c71991e121b509de0a880dd076206ec06780cd00b60a3410e8ab1230a0bcc3d88e330e8609da37cc1bb1cbe115c0a880dd00b601dc3bb87110e2e20043ed86ed0e0e1d0437c8db71ba600ec14680729cbf054406e828f05ca2ac237cc05b02a206ec3bb87170fb61d0438888010dda1bdc22b80dd019e033437c8e5f156201cc1798007007e38d413bc277223f17b43274e5f81ba02ec066805b051a0cbc19a82b3223e397c179865f1c69447e03b80cd0182086c00382b11b6a445e0c680889cbf1c1c03b81bb016a1d0406780cd0d7609ec2f6864f1c6a18dc31f8d69198605ac53b4e359d2a48e473546f980b605440dd87770e2e1f6c3a787410e0e01dc06e80cf0176033411182eb016a09ec2f6832f0c9e0acc15282a324ce18dc1c981e31d95115e0a880dd037602ec066805b08ae01dc3bb87110e2e20043ed86ed0e0e1d043a786f9051e0a346e9924d065e0cd490682b31caa088c175865f054a02d413d86371cd5374e0dd80cf019a1b7c11182eb016a09ec8d185ed0c9e3a9a020c3d503ce0ec435f81b51cfa115c03b86bf03ce0ec40da805b02a206ec22b87770e22200437687170fb61d0437c828d051e1c543f8872501e60624066804102e605c42a18dd30dbe3a9414d81e3247d374e066924d241a39a472a81e324c6397237cc15101ba06ec06780cd00b62ac403982e505d60bcc003803f0dbe09dc92685ed0c9e3a5222bc15101ba0ec40dd80cd08ae2ac417282eb1c464934710445787620334147828d0df101060c4815101ba0ec40dd805b0d7601043ed87170e621ddc09c81fb09d216942cc8e2b09ea38c2020c1e702a20374379804108ad1be690a8e2280831d0435f81e7076206d406780c10d76010437c846d09023b3a37cc03f000e03347318dd3051e1be26e9c15101ba06ec06780cd00b62ac413b82f3189b17b43278ef288af1afc1d881b50366033402d8073051e0a3422b8e630df3483474f44578096033c06086bb08da11c42408e5f013e445a1d8c1bb019e) (ReplayFast.packedGroup 6 0xbc41728711986e3a6237cc2690072077c73982e7186e39ba134c03903be09a42c3c58705e60bd473945879d020bc4765426984d200e40e981df00da0ec40dd80cd0182016c2c38e811c6639447658ef5224a01dc05a87050fe21cfc37c8e950562086c1168e6b051a09cc1a683851d791be61d88e3300ee06ec02d9125016a1c0c401874b0e46033c05d80c10d760e4c11182a3056644a40ba85431dd211c477083fb0c7f111c76b458784d200e40ef806d0762161c73f8ec91c6218fc74983930df2126476f46f98c7e3a4c11183b11c6201dc0dd80cf0182016c35d80b50e06200c3a582a90c161b7e77384711dbe0fec2238ed48c7f0ec471880770376033c06680c100b61aec1588035043608b42388e691dce0a3424a82650be63b7a2c3c2690072074c0ef86bb0b0e0fac31f86f90e221b7c71b8e731cf239bc3648aac8dbf033461288cb051e0a3436f4c2583be074c1f580cd01821aec10d821d226e0ac436f86c91c723a34556c3db0a86338a465c49b0376016c03b80b50e0a1fc439f81df03a60fac13282730be60d3476086c911962ab472385430081232e3648aad07b6232c0204aad80ee126c35d8ce3184a232e2a18e9e8df300e40ef81d307d6126c1d881bb019a030470f8e271c36388c71086c9051e0f6c15888cb0436309231fc03903be074c2c383eb09360ec40dd80790c7e387c7138e1b1c46088c14783db1849161e24d82690762033c06086bb0b0e02b470f86f921b611c471589fb87f61c662238e288df30ec40dd80cd0182016c158924d2472086c6d68e1d00ea0a348e682648b0f126c134803903a6077c0dd80cd018e030402d8077016a1c1438387f10fb61cfc3d7863f0e22161c71b8e411c8e38e494286c90a860ac4146858900624514274834d028d161e24d82690376016c03b80b50c7e1c4438387db0f5e1c0440086ed0dee00e40e981df07620334060871913f61b242c385431d1a0ab492682b30df237024fdc077019a030474382ad249a0acc37c8dba8b0f09a401c81d30376161c74883b1019a1afc35d924d247206d453081ef031a31246d847198d7e1aec7398e791cda1b242a1924d036a36cc0c68a608e23033c06680c10d7611c401a83fb05623a242238e8a8c7f1a1433e85fd0072077c76386c9072618be65f85839dba0ed62f98e7c84d300e40e9928284cb44e413a406d83c200e670880038d1219f40958003007201b438883ab06a60dfc31f8c35155a160c06b83b506a60eac09583b103ca18bc079835305e2033c06680c100b609a41c9826504f209cc2f6821b043a193c15886df1caa3a546da86c923e2080461f426583761aec3a1873f0f621fc438c876f02760f0c2bb857d04ca0814623458386a618fc61a80f300ee0bc41d5812b076206ec02d83b503ca18bc4fd821d04e61d0c39f87b10fe21c2438c876f016a04ec2c183c298731264722462f87560ec40f28eb91d4a0f94132862f18412ab6001803900da1c441a9812b0d1219f41d5837f0c7e30d4178805b01be30e462583b51dea01dc1788c551d260e4c5564c558376033c06680c10d760ac41568035056611c489884951dcd312e02d82f106a618fc06f8c39186a01dc0dd8ef30d92126c9444c39819e0334327864b0bda19444a6c94d04f130d617883b10376033c06680c104ee477439d873f10021fc43aa876f07861b24719864b0ca230dc71180df063d18fe1d88e2f051a0a3c1a982f10376033c066805b00ee30e471d9283250a088c1c98c35077e1dbc3b887f10fb61cfc31f827b223e394261cc28d051e0d4c17881d71de227ee066826907261b7c62583e504ca30fc0b5857313f6080c61c4c4b9d0a48e472d42698d7609a46134c37819e03349244c2585e6016c06f80b50e021c1440087f10eaa1cfc18f82750ca218942f68ce894170b9406780cd0c9e192c2f6865104ea2536870831e8fd7075c0f18e4080db01b4388c7111d8d1d6e1d081728e8320143f586708e23000c09580cd23aa392a036c039000604ac344867d07560dfc03683b51de11bf611682de8c5f01dc17880cd0182016c1c9816b1d260ac4156924d04360acc6e3827301ae00ec0448457a42e1d0a1dac1d71c9509de71881d71c3501b61a9929305e204ac33e86870ada01b413b83af0afa142c6124277876209dc27a8e2a84ef15b4095867d0d0e142c622406d875604ac1d8856d03ca4a4c0dd807701e609a41d7816b1416080c4a78c530ade15c403691e684d303cc03b81bb186a15fc2be91e700da253201cc00302560ec406780cd01821aec344867d0d0e387c71b91d503ae0dfc7398e7f007201042a18e7908e239dc285803509ea0ac47368393184a0ecc64a40418d764a4c1d683b3194500e60018e3703ae39fc6cc80cd0256475473986890cfa0dfc1d88e1f00ee06ec06780c100b61aec01c8e810c9619440208e6d05620ab401a82b308e239e42a18265065239bc06f82e70eb9099635d8c3719c60edc6304041800638dc0eb8e7f019a04ac8ea8e730762387c35d867d0d0e0e4c0208c6f18c215f42858c5e8083033409580031c6e475473982ed019e00e4740864b0ca2075c73f8d990402010473783e51ce101061d88e1f00ee06ec05d80c100b6037c3ae82b305720ad46d991cb1ca500e60018e3703ae39fc066812b23aa39cc344867d06fe)) (q (ReplayFast.packedGroup 6 0x37b413b8dcc840b031c0dd8003076248f48c682690e4a232c453805b016a27ec62a81d303ae317c223870310061d2c1d580cf01821afc35d86bd15aa081461c8c3f054e0acc0588dbd186e1222153c3b1000648f48c682a3054e087c735860b2359081606380cd000609a41d5923d13f631540e98ad501761af404282dd0a760814197453b93f631540e981d7088e1a1c33e850b08923bb476784db0a75317e343867d0a163a546fc82771d252b56344867d100e490c1bc49fb91960ec406780c10d762b544fd847098ab317c62a83b1000648f48c687250376016c46588a7016a1c0c40187230d7e0e4c223817101e611247768e111d9e07842de8ce901de37a2674c4db0a81337e71c818b1bb1317e3bf800298ab063c7254c4b829a04da623c05b02a204da61fc0cf0176030435d846d014637042a18dc69873014c02584471b7930de1fd8470986b38546f58dc701e606440b84ad5800648f41d88a8d815a436c71948a785da49ca3adc34d05011c9646586f989323bca36fc1510e491b4e3f58ec903aa393a1c7d1731bfd09a60018269071e3a64453800a871f000c134838f2346229c753438f84d20e3c74e44618c160aa41538013074e05c21e1c2ed0726005400b817708ba0aa21c7c3b1000648f48c682691d060bb40dd805b016a1c1c3ed87710e0a1fc438a83b104d2388c001923d1d060e4c0dd80cf019a031c060805b0d7a229c753838f1c760f0c75281e11bf6054407981350e4a0d340c4818b031a376c6db911d05b202c21e1d23d1d060bb41c986bb0d92328c1e28543069a3a7c238803505010e3e33e868703a6075c6fd850b1d4a09de27a86c9192909a600188a704d20ec4001923d231a06ec02d800b00da09dc3f58e411c4e3b2c7438ec903a61be470180b501e61c0c14488030a861c8c1c7817684ef1184001923d001601b413483b1151a1be413b8e1b1c720fac1c98c6f18d2182c36f427783ae09a4001800b247a01b42308a8d076246340dd805b016a1c0438388010fb61d543b883c30d9209dc7498393077e0d3488e875b1cd10f0e1d88003247a4634005806d0376016c05a87070fb61dc40e9846107820f0c6fc83931bdd0f0e1d88003247a4634005806d0376016c05a87070fb61dc423083c3069a0f0438088010eaa1bb40e98269151a1af43699177223a00fc14882d9063201cc36b814d224e3762369c3b1000648f48c681bb072602b414f911d0da6463a546c3b1000648f48c681bb00b6394474a925d03ae3bd489280b50e021c1c40087db0eaa1dc41df91230eb70a4415a831888c3016c1d8800304d2002c91e806d07ae118236fc0cf01821aec36486df03ae391c2388e4507f6111c72146df819e030435d86de8df330e424d849903ae3b7a230d23d231a06ec3f58e411c4e3b240e98e131c0602d4079870310061c8c14485430eb50a260dd8e13016a1c143f8877d05120d34760831389ea479a187c003247a3a1c1d8918d019e030402d86bb007e087c00c82a507de182c8f94269800648f406780cd01821aec35e81e7186e192c00583eb00da0c3c189826907b60c547658e871d56118401a822b08e20b64761860b1519118600183b11c4e48f48c681bb019a031c02d8281069a0da47608e03093205442304269986e000c06780cd0c96002c0f383eb061e0c4c91e806d07621af41348ad51c663a5437c82d90456000c91e83b124ba38cc0dd80cd018e016c1408ebd069a0da41df8e190ede054407987f123392b561d88003247a46340dd80cf019a031c060805b0d762b548988291186a0a048bb91e5006a08ac3059260986b0ec4001923d231a06ec02d8ad5016a1c1c3ed8771069a0f0c1df862724360e4c1c48e8484d30ec4001923d231a06ec02d8e271d962b5405a826922612b56314863119e10c4e06780cd0c960c4c1888c3515aa3b2a61ac31106262adc1888313019e033432583b1000648f456a925c861f079c00180cf019a30dc325800b07d648f41d886bb186a0c3c6798cdf18d633b414f8e951c423a1c364816f02d60edc74981e11bf22bee0a89220861f48f41ed830f15f63a1a61ac003247a033c0668c370c96002c03681e707d60ec40dd805b186a46343ae8cf318d633b431d925d1d9530d61ed8ecb23260f6c1d88e27000648f48c681bb00b644bc05a826985221c1472e82690fe244747018715069a30d261bc6bd1196198a61ac1510eed2ab68dd8ee109223ba2505cec903c2380a378c05b007e0a4403986f10fe21d6418d9225056a3a1a465c8a700051c4638080b48df30f6c1c98b2484d339747558369223901b693e82e71d0d00e605a912f0e0220043aa92251d0e0ad472e40039cfa0334134803903a601b4060805b00061be472780dd119630dc75283db1416086c11182b11d251be637c80cf019a09a432785ed0072074c1d881bb0182016c35d88cb0e22386c06e8aad184a0ac401a821b08e2099403d8e2c984b4634710822304c92ab624b8e2a8e2300e40e98e4b01ba01dc46580030df2033c06682690c9619440dd805b186e2ab438880b507b644b418f4aad819a030424b8e9d07b6282c10d822305623a2a465c28f0e2309a461b8ea280071be406780cd04d2193c2f6803903a6077c03680030376016c9028e41226e3b2403b80dd1c26099414787108df309a401c81df0df2) (q (ReplayFast.packedGroup 6 0x47a231ec6df1d81160e33e86850bfa160a317c62f0c7a1dde06e80df1d8e3a8c392d1611c951bc67798ec11cee162474e463d80722ad403b81c9011e18bc77982ef00b602d438287f10e7e3b74177800300b639f476382230be60f4c1a6827a8c5f00e433e86850bfa023c2c1c3931de61b24317428987f60394246408f80722ad40e48077000619f4343808f1de60a2491e8e8b1d0e0c141e983cf00161c941a6837107aa45846fc850b1c7203cc27a8afb23ce05ac647863d19290a26047826901061aec748858301a20c0423882891d811b7e2238ebe8b073a4401c8ef304d2000c39285830b0e0ba417983cf1cde0f7c73845838d76020c158803508de11cc15682b30cfa1a142fe8ab5039201dc02d86bd016a1c0440086f70e163714240924d013e198c37886df0b0646f236fc6270c5a46fc0b58a6c811f1dfc13480830d76023c0688471006a1b7c17b8777055d1ebe06f8ea28eef00e433e86bb04d21a142fe808308e20fec236863f0d921bc635f86bd091a198c04f86f102d6330c65f8625198d18fe31f8ee08dbf00e436f8e94811f1c943bf808e8e4b037c06b8e911d4649346e2408f80720eac2c3867d0d7609a434285fd01062ad40e4807700b61af405a870110021bdc77986c90dbe0ab415882b3006a11bc239808f02d6330c65f8625198e198c9268dc50e1700ec046408f88e60acc02d80b50e02200437b867d0d0a17f435e808f1b8a493404f86630de329ec53b862514e11b7e36480390cfa1a142fe8e8b1cda17cc1c68cbe8da713a40a44589851e2b1229dc28f063e438489a403980723bc21c7c05b092e46e41c743b181be035c6db438f80b61cfc2238e751d36088c1478274807300e406880c30a861aec772827788e20fec1878edc840b088c0b7c28f04c900e601c80030d7e1aec35e816f04ee192c3278269010611b423880350052008c1fd80d3091a025c07285ff04b60814187c4471d9d0a9e00183d3069a3a7c2fd82e31cf2475411191491c8d09de2a1849f1dc900e613b83ab00061afc35d86bd02de0a6c17682690106127c23684710c96193c01a802900460fec32880d3091a0354071809701ca17ec2ff825b007239847058e451d3a0544378427780c60eac00186bf0d761af40b7829b05da09a4041849f08da11c4069864b0c9e00d401183fb01aa194424680e3012e03942fd85ff04b63b7401cc1c900ee016c24b8e671cfa392c751828d007109a62a18ee4840b3b047308e9d056a214a0f2c08106060ac401a86bb093e11c20ddc3031d2105be2a186bb1dca020c24f8471006a3a4418182b080070ec471780031db902c677a84f51c31000e46586870162075c33e81d30a160754001923d1d22384476383931de609dc77840b1a50602c20b3c70b016902c676e89fb040a232c001923d0d7605bc0b380b1193a06ec0f18e871d9616243058ec2837705bc05887af0e4a232c1d88003247a46340dd805b061e02d4134853b01e63842058c16f02ce1ebc10281bb00b602c40f281e30fd61b7c70141e58e4a232c1d88003247a46340dd805b03ca282c05a41e5816205bc0f240b182de232c0b480b103c6282c153416f8f5e08144658003247a1aec33e868703ce07540eb86d31d0e3b2c2c48e030a1613d4761860b0a8634f20b3c1670f5e081439288cb0762000c91e918d0376016c0b78269016a2b54187c6bb0cfa1a1c285830f1de509a63d7820504d20ec4001923d231a06ec38188030e4605cc079838f1c0505be0b382050e4a232c1d88003247a46340dd805b02de1ddc05a8a0b15ab078c74382ef1d95282e001923d019e030435d8ef305de3a4c2a18e8d08e20fec2238e888eef08140dd86bb0e021c1440087f10e561c540f2856d03c61fac50581512242311a0f2c7050fe21c5438088010e561ebc1348003076206ec02d81e522e638fc56a815103f245b43bb4ad58f5e033c06086bb1c2a150c7068e0708e11ebe102872511960ec4001923d231a06ec02d812b03be282c7438ecb05de02d438188030f1616248d08ec28b13081406780c10d7611c4144c44707f63afa0b3c20511960ec4001923d231a016c35d867d0d0e05ac0b3853b03ce074c0ea81d70da6380c2858e871d9613d41778d3d0c160a2229dc0b103c6232c0588ef303be000c91e86bb0cfa1a1c28582a7061f0bbc6fc8e9309ea34f431e8d40854f02c40ef8269000645cc39283b1247a46340dd805b016a1c143f887151c7e37fc62384f51d7102c60c482050e4a232c13483b1000648f48c681bb00b63a1c7658e4105de062c0c680b51bbe36ec38191f10162200c72e82b30daa1d2c18742058e4a232c13483b1000648f48c681bb018e016c1d588a7016a1c0c38388030fb61c8c3a587af13f631540e981d7054e081429d817118be004c07780f3054637341598ad5224e37d415e8daa8a77000c91e83931d210a9e8c686bb054e328c0bb80f322250a9e92e83931bf23a4c36484f50b1108160c483b1000648f48c687250376016c46588a7016a27ec62a81d703a61c1c3ed87710e06200c3a5872304d2031c0b58c5f040a14ec61b8c3518720acc1534c39819e02ec06086bf0d761af405080a70046013c2388486986b1a1c33e850b186a372413b8daa986f48f445391f1100e30d46e4834d0d920f1229dc6870cfa142c0428191186a) (ReplayFast.packedGroup 6 0xebc3138e9119ba358419482ac811f39f40e3807700b6023c9258587016a161c01c80030d761a1433e85fd0da61b7c2f988eb1abe326c6b183930d92189c74986471ac11b7e38188030e961c8c0e3803900ee1b7a047c1c7007201dc02d86bb018a03440478587016a1c0440086f70dda1ccc7788e7d1de61b2465183931d2209a491c82b1055a00ec73380210062086c159828d18920934044810f0312047c6f446df8dbe0e4c111830b02e9023e06880cb038e00e403b800300b61a2433e849f1dca3bc473e8edd07ea0bc405a87030e0a200c3f887230efa0fbc8d484431c2213a432f808f0a120ddc0a4475f8ef6200c3c546f1810611b2369c6bb0d0a19f476f8ee10bfa1b246b18ca31ad223c431283931ad63a2c323c2f701020ab42c1c32b01a51186073821087df17b4323408f819605140e380d1018a01dc01880eb01f20ac40bb81730726337a01cc08f0eee00e476e43c1816a465c09b416d8006016c18483cf07a6192c32783d5069a19442f68e9d1cee0a3c4a640398da6023c1e080390c86160a01cc3c10da600e403b805b07de3bcc24c83b506621df43f88705016a05b433e86850bfa1af473e86630be611821f7c3c10d761b4c37883ef0922111c772808308e20fec76746f19cfa0b9475143ef878200e435d80030da6168c274808f00b63b1c18483cf0c96193c1ea86510bda0fbc73e8ea308860a3c3c1831f0eea1d7a1e0c08f07821bc2392c165037a2bfc720837107a51bc6369808f007201dc02d924b1de6126437883b50efa1fc438280b5037a1dc43928e408ee3458476343b5876a0fbe1f783f51dca1c2e35d86f9810611c2378c2f31cf90ed624c86bb0006168c274805b076a110a369cedd011e00e42508ef30d0a19f435e8ec70da63a8c331800b1cfa17f42f9828f15ea2bdc3138af88da7000c068808f1d8e19161e783df1d6111868df8cba86630ba41798e6e811f3b7401c808f01ba035c6e2807d01be3a8c134839301aa000c35d84610b3e18bc198846d1c9612042da82768c5f019417c80d288c300e424e84608663492c7728ef30c160cc2134cdc504d23a42230c08f01ae037c01c81bb1dca3a8c6e282691d220e4c305806f158d0cc6342867d066239f21e1c0830d76127423883fb061d09de22484471da5023e35d8039011e127404182768433020c35d847107f600a423686bd05f2034c0728218811f18bc0478edc86170e9c151408f8616023c1768077038e016c05a870310061d2c3918ee507260bb40e3807708c10c2e01c830b07863ba41e2c4a10c850f0e37883071de50c2e1e2808f05da01dc0e3805b016a1c143f8873f0e06200c3a58393007215b41858e791d3e088c14782a92356172430685f50f9e201440586cb15990c2e04782ed00ee071c02d80b50e0a1fc43be870310061d2c391870110021d5414d83ab0072000c35d83c303761b4c2d1859f061613a422184490bda19143288e7d1d463bb414785b5244a392a378c08f05da01dc0e3805b016a1c143f8877d0e06200c3a5872300720f0c36943c580721bc41e28ee88de3023c1768077038e016c05a87050fe21df438188030e961c8c01c83c30da60bf477946d38006016c35d81bb0b4613a4626844283771284779408f838e00e403b808f03763a440f2863f8df23b720ddc6bb000612742d184e9010611c41fd83ef0756016c748917903ca161c05a87050fe21df431f8edd00b6110c22385f31ce9023e0dd91bb0efe06ec17a81c700723a440478edd01020bd403b81c700b602d438287f10e7e1df400186f11cf2474c74f828f04ea09e410d8017069a0d4c15884431c1a032436946f180ee39f40b4c3f50102016c05a87050fe21df400186bb0be6110c27485a301a20ac4751821b02dd023e040807700b602d417b923904d20ab415882b30436023c76c870310061b5438088010dee01dc02d8e611b7e00fc0b4408f80ee016c05a870310061b5438088010dee1bc401f870b1cf236cc1fa808e8e17016c2f9828d04c91bc638188030daa1c0440086f700ee016c7318db107ea00ec047c08f011106ee01c81bb1de51b7e38287f10e7e3a5404091791d020eac2c3800300b638d417b828d043a0ac4139802700620d341a981431c3106ee25081bb0c870c1c3b941bb878a115431781ba8c7b0d4c558462f9dba1244772445585ce0bc473741bb878a12840e3807700b602d438287f10efa1cfc0dd8e8b08aa0c0c88f445580b639dc7458e9d01020c0c158828f043609d20ddc6bb000612842d184e900b63b941fa84430bda06ec32743c58942492a01cc0391de10cc62fe85f3197109a617b924c82d31c2c0448455011f05a400c4039811e00e41348331078a160e0058ec6878b00e4047826906620f06763838fa2e63ac2198c1c900ee0e4c19882f90f5e0cc417c82ed156a016c05a8ef30e0e1b243ed8771071d0cc61988ef30d922b34035896286630bb414d8ab500b602d438387db0ee20cc477986c9071f0f0435e86631d46331c18a8acc86632ad402d80b50e121ec43ee87070fb61dc40328ef30d920f141e0834d07aa0e3c03286bd0c86194419a80e5100e0b74198438f8bda0a1a134c08f007218bc2c1826901be3b1c17d8ea284d300e4134808f0c5e160c77980830d76034423883fb05c22ad40e480770c7a0bec378838f0be6))))) (q (q (q (ReplayFast.packedGroup 6 0x19f4343808f0a16081474f8e791c1a3b9c14784f506a62aba102c05b00f612447488e7d040a3a8a18fc0d1018a1aec0018725030e00c4065831f0bf60a0a036d27d00da3a0a18fc0d1018a1aec00182190e4a061c01882b101f603ac8a880390942023c189848f00b611543238079016a1c0440086ed062639f47088de91d460a260a691d684333b1c10c80030d7e1aec35e8723063e48f417c82a30e76020c2368471051218ba18fc7230072000c35d831f0c8a020c2388e2b0066061a322c31f0432161c3918039015a000c31f82a305ee3b8432291511d1a37e40e587178d7601fc001818701f603ac8a88039015a016c03d84950c1639b46ec8df9029a0d4c09a87170fb61c1c05a80dd01ae38e48b58db4877300e404786bb00fe000c0c380fb01d6454402d8e951dea1b4c03c8ab50e2e1f6c38383b901690c7e391803900061aec38c87230d76000c18f85a309d2167c10c8587007202b433e86870e864544151850705ee16d418987731dca182c7484773800636a48a88039015a016c70c8e951d0239441a992688e872ab401c805b1c66387c716873b0be60fd491c84431c3a1e0410e828d0f621d0c13a4719810611c401983fb222a1c623b8c6bb00fe000c0c380eb22a200e40478e1901623a041a991e70773037406b83b885471afc35d82a28e7700e45464723843200e4384808f0e4648f44538edd019648f439291510d7603140018187006203ac384848f1c9a0d341898ef11c223a4427a807923cd1cce6fc8afb1c711c9601c8e2e8e471c2418f8edc8e1303440628039015a000c35d81bb093a38bc77281870c1600c41588e90863f19f410c86850bfa00e43438ef31c5e39f477885f322a21b24708850b09ea3532134c67d0d0a17f4749831f04d11b7e2478039015a016c3238079016a1c143f887150da6182c73c8e0d08b63792369c05b1c3237b422d8e808c8f123c06880c500b6086c7368df900f60d4c05a919723ed18fe01c8e2a8a77072c70c8e0d08bb182c6fc445b86a647d21dcce5122d6372218fce950be639b2134ce951cda37e4364835318ad086676382fd249209a4189803900061aec33e8687018a123c24f84a1011e086471786471dca45440c3807b1c22142c07584f51a82322c1dc845a843300e4250808f091e032c062831305fa000c02d86bb043238ac03c82ed22a2061c05a8e0b01d603ec3828de30fe2053438a8135063e0d4c73b445b876e479a1f7c4f5189509a61348ec6854701fc8ac8187004a03ec15180d284d30c4c134924a862700e400180dd01ae392c6e2916b1c5d09a601c84a1011e123c06580c504d20bb403c800300b61aec05a87050fe21c54189831f1c5e191c8a881871c2203ac07d83c389ea312c6f4431f8072000c02d86bb1c5645440c38e0b006203ac07d8de3029a04d41a68e4c862709a403c82ed00721284047848f00b602d438188030daa127c062831f06263b9218fc079007202b4001805b0d7638ac73b8ed9030e088c22e80eb01f6006401e8de284d31dfc13442a381ca039c0dc4269a49609a417e8039018a127c25082a30432086c04782f1062509a606b8268862701ec24782fd0072016c05a87050fe21df4717864707de45448d48e10843300e400186bb1c56086474542a38072000c35d8e1f043239b210dc03900061aec7168e8d0433469c0c3408f8396073c70a91511c6100e604780df1d4600e404780dd0c7d00e604780d701be00e435d8ea31d8e09a41c98abf011e00e435d806b12ad072602d853a82eb0624107408f9dba023c24884971dca0f0c778408f811e00e4399817503923bcc00587250d761a1433e8ae915ca18d42fe8ae282ef3a441808176839305d4399800306120f4c10c82e303920d3403b8e7d06e2190c7088edd0c8e03cc0e2831283931ccc10c82e3000605d418483d3069a0f3c1ea807700b60a3c89a87430e761ec440087090eaa02d418f81c90ca2191c325421982ea0c24399817780060f4c1a683cf07aa016c748808122f209841588e7d0566086c14782e522d105d6763817702ea023c01c83930d76328c64e86bd0cc6116c77941778efe08620bac6df00ee016c399808f043248f403680b50e06200c3a587230efe3b1c01c80770d760e4c459817702ea004c077818905460acc15c82b51bd23714733864300a202fc05042199dba086404780390cfa1a142fe86bb0d7a39f43318ef30be61b4c6b046df838e3b1a10cc6df0e6600e435d8e7d04323b1a36fc7331cfa3a4476382f101020c0c15882ad038e086c15986de8e67023c7514219851e0862392c28f23d11b7e03b805b016a1c143f8873f00720a3c8988273069a0102369d1c51abd116e3138c9e871f3a9427a8dfa86630cc4779430b88b60bac737421987262afa047c003011e0c2c76e848f0922125c35d8ef11dca08642cf430b811e0be4001830b038e1dc4392430b811e0e3c185464789423bc2185c08f247a00e402d80771d8e0c2c74846458c163b62185c39305da02d438188030e461d2c0ba817700260c2a31fc00305f60f3c1ef91611c7d023e001808f05f619121dad1950169023e763808f091e492c31f408f811e191c0e3807700b6492c2c380b50e0a1fc43be8ef3076a3b72323c0390d761a1433e80c501a2128424e81bb1dba39f477285fd0be6357c64d8d630c16) (ReplayFast.packedGroup 6 0x4544020806d15f60734727406d9be6070c70a4041800e05a4189804100da02c606a800a80db001c0b483130082000c18283d306e20d341e783d5247a020c35d9161016245640c3806d05460624075849f0e660bbc77940b18006001c189816d008305a404180030d76023c0208187006611c4068848f093e0cc4058404182d2023c003803900b61a1433e8e1f1c56388c14782e500823bcc2fe84990be6309443191de82d30c4c003816900060c141e98371247a081410c8ea305c605da10cc6bb0e4a01fc001818701d645640c48007103e0f4c1a683cf07aa00e405686bf22c236a439981b905420a744ab8923013e296c4a94205800e05a4001830507a60d8c1e7806500b61aec102807f22b2061c40f80eb00da0fb410380d3091e086405a807900f6086a10cc00700060c141e98363069a016c38287f10e2a08648aa81348433001c001830507a60d8c01c91fe80db1aec03f8003030e03ac01891590312001c18283d306e20d341e783d5247a019402d9161054636a439980bf091e01e48ae80b500da37ca102c00702d2000c0b6c30507a60d8c01c8e2482d3001c344867d02d205b48a883b107c249941ef837a82db037c06e80070072467c70d4169800e000c35d86890cfa05a417083cf07a60f541a6816d00fe45448ac818723aa0dec0c4803101d60f7c158830b0e6505b6003800305c20f3c01c8e1f05ca476c7114169800e000c35d872500fe061c018918702d2023c01c80ad00b605b4779816f0932125473e86370c5218ec745828f159a0a7c8e1416d82d2123c35d872500fe000c0c380eb22b206240039151011e0c2432783cf07a647541ea834d0e6605b424882a71c1905a6392800701620c040b4807900f63a320b4c039015a023c003872501620c04184816f1de6016c05a870110021bb4102860b0b1239e2058c6bb00fe000c0c380eb006245640c49151000e016c1e783d323aa0ac41ea834d1b521ccc03c80b50e021c1440087f10e561c540fc81351be5023e003803900061a2433e82fb079e0f4c1ef91fd06f501b602d87050fe21c543ad8134800f3b1c10c803900061aec00380b1247a01b40478edd0d76020c001805b02d21c940c383b1006603ac07d8471091e12741348daf016909a602d87050fe21c5470883c31de105a68a8872481ab127c32140b18d76001c01c80030162023e047849d0b461c2c23683fb22a213fc13b8e2a8163086422a86bb000e020c01c800301623a747158e7701be45440c3828f01f618ba058c00700821aec04180030d1219f4343872522a2061c1bf803308e212747088e7d1de63bc428583530d9213d462240418072000c24f870b00660fec88a8e29088e38aa003c0b11db2035400380b1007202b491e8ee10c163a2a003c0b10c7e454400381cb1c15001e10c80d50162161c31f86bb00fe000c0c380fb0762454400386471d39001e06a8587043202c431f91510d1219f41bf8169000e12547794007a2e20acc03d86bb00fe000c0c380fb01d645640c483b122a2016c05a87010e0a20043f886f70dda1c543698269000e49b46fb8dd7011205346d98073059e23fa003c07b00b602d438287f10e7e1c0440087550dee0acc01c80ad051e0c6c89886250082099413c8459000e08741a9808d1bea0b3c6d5426980b637ec6ed845b1cdd05a638b8ee08163035410c8039015a05a491e873b22a20ec429d873b114e2ab40588ee50d7601fc001818701d645444538039015a016c33e868700f60a2405a87050fe21c5438485a30b3e13a428385b51b5204da058c73b0d7601fc001818701f603ac8a88aad007202b402d826900f602d438287f10e2a0a24187860b0162312c6f6430f80b637641f78e928513117470c426980b63a347068de51dce01e40a684f5078105be74f8e830c163a9a0b4c0390e4a45440b4808f0e1211b20b4c21901aa161c39283b1155a05bc7728ef31cfa01ec0b4871682df03542c382190e4a01fc8a883b10d76000c0c3803101d603ec18f8aad00b60e3c05a87050fe21c5418780d50432161c3929151071e1aec03f8003030e03ac344867d06fe0ec4556816f04d245c41598288871f1a1c33e850b0d0a17f403d8ee91c1a3b9c8e984f511cd0a26147867d0d0a17f402d8771226244bc2f991bf075a0ed2134ce9f240237ec1c7807b23cd05be392807f22a20ec435d8003030e00c407580fb063e2ab402d828904d20ee474f80790446474c0b7431f81a20ac436f40d5863e190c10c831f01aa18fc03f915100060ec435d818701f61912317ce0b0c5e378a322c4551d3a39dc2368e0b0c8a378a06ac31f0c860c7c392915108da08641d886bb00fe000c0c380fb0d1219f422a837f01aa0c0c1448e9f0c8f39e47068de50c8b0a3c317c353029a2ac2236c03900061aec33e8687039607040478df30b46167c2da85068763000c06e80df234a0ec2144c3f5092201ec22a86bb00fe000c0c380fb01d6454402d80b50e021c0c382880110061fc437686d50e2a1cfc1028289061f37dc6eb91e318950a2635d807f0006061c07d80eb22a2016c1118019007a376c6e6828f06a644d2102c6bb00fe000c0c380fb22a23a0c6ec8df9051239b206ac6bb00fe000c0c380fb0066007c012803122a2193c32580d3056217b42ff80d5040a168c2cf867508620c3a102c4550072)) (q (ReplayFast.packedGroup 6 0x3d920eac1d501a523fe07381d701a523c687187f291d7431435a48e780c61412469c40d0826234a465c655116f1b943fd48a78f3a1f42444c0510249218e23886ee878301741e048538ba2203e356869084f30b8c18c8279030504e60df919b0271190e321880f0f5617ac313860d0cca1b2a31dc2d501ca02922bfc57f0c761b2a40fc2fb07a51e6640085770f32202685b86ca900f2e841d18b38900b2e541d18b2c900728441d08c5c9003129c28784c88ff3191440747f18ac21b1a3f7c561071d1fb625c83ee825303ec0bf41238252007c09147eb8c4e1b323f4c67d0d8d1f9e259838e8fbf175c3eec6d70fa110d635d86c6885710ac01184348fb7120421a47d38ae616aa3e7c55b096611523e6c79b0f82175c33584c68f971a4c36347c989660cc23e2c6d50f6d1f0e357850a8f7f1abc1bc43b189620ec23dec4b108a91ece21183b88c23189c30847b184160fa23d7c79b0aee1eb63db85a88f4315cc2a447978fea1ada3cac5cf0b9a00da2c1c4b30785082619185828407082410180d28f230ca41f5478d91120e5c45b478b8652198a3c4c07b00ea11e23c3c07b00f21dfa3c1c6b30f031fdc3e8477f8b8e184a180c30122f51df602f8781236a45043bcd1b7001e09d23bbc07d01c6034a396c01f04ad07e60fc872d01111dd602780a28ee7014412e47718d2609723b6c56503711d9e2ca84b907851d6e310848a8ea702fc05e864a8ea307640a142a187b60704150474f83960d4c09a474ba156125c84f47438ace1cfe34a86c68e7715a436347398ac6121a39bc71108591cd6258838e8e671864363472783c61c9a396d1d10e591cc61b9836d0d211c9e18490d68e4b47b40fd42a58076035c1524723845e0972390d0dd0031179e2f386c682e704dc72b81728e3b0acc052417581be0b8c03c82b9007605d238cc5670d8d1c5e2f484308e2b06f40c5803d05410a96044921905491c461ff83fd0d211c26172828b0e051c1e092856903691c0e06d804505861c0a1bec4a9081a131a0e3c04b0352071a1bac3750d060df2382c74f250e0efa381c075230501b603a806c84cb017c13241c985ca07220b8c2ed02e11c0617392248dff06fc62346df80a2095a039c05b00e509ce02f8272811b01d404642a580f20a920b9c07702e5022603a808888870184221427b80be09ea13ac05f04e904ee02e813a826f017409b413980ba04e209ac05d0269022e03a808a88c701ec23146dd8ff21fb236cc7f90e391b5e3fc87c28dab20143c844958fe21252369c7f10e6d1b46400871088df200423746758ef21d9a338c7790ea5191e3bc87208c8b1efc3de46438f7e1eb231fc7bf0f4118de3df87968c5f1efc3c445eb8fce1f4a2c4c7e70f95161e3f387948b031f9c3c345578fce1f1226fc80909bd155640487cc8aa720243e445518eea1f7a29dc7750f650ea63d883a889cf1ec439c44e58fb61cc2238c80308e1138e401873489c31fbc33844df8fd219c21d4c76d0751006636e8018892b1b6400c44718daa0062237c6d100310a8606e805b054111b618082b088d701448734469810611a2054c07d0151029603e80a485030194140445d810611aa22dc08308dd0a16032828485070194141428780ca0a1a158c08105610aae04082aa855b020415642af81020aba22ac69509c10fbe35d855287c31aec2aa43c58d76155a1e1c6bb0aa1050e03181428293018c0a440a380fa028a050c07d0141029e03e80a6828f018c0a3414580c605121dcc6930bd50ed634a84e687631a54271438f8d2a137a198c69509c9060603f818082ff01fc0bf418580fe061218fc08124550c4e0018da4861f000c6d1430b8006366a17ec0031b190b860018d8a8553000c6c142a7800635fa151c0031af50a8691b8072853b074c031914a8513037c8eb42698c3a1b1a0e3c0e300fa028c05090c3042105d6152874b0ea2200c3d887570dfe0c6404483d502e905c603c81c7072609a40b84279a2fe1d2a134c269055109de2cf85a10972155a134d21f0e4d086e2bb8b508433000c6ca42058492431a0ddc05d00be37da0c3c06503a60da40a141778102432a0b7c0031b1105b60018da682d3020435e878d055903561ed9130816b000c6c840b18e0e02d2056c05f24c502ae0018d84811f000c6cb406da3820232020c0031b3900e60018da08017000c6c7400785fa493a001c003000e010401c8305079e0f4c1ea834d06e2002c047916115fe01b424e82a2811f002c01c80b1000d002e003803900060c141e98363079e48f404780ab07da45ac8b2800b10a6483c36b400b8072001c055800b0006023c03f830500ca45641e783d306c60fb410380d309420dc40208dfb039a3a92055c08f000e00e4001830507a60dc41a683cf07aa48f48b082a301aa06ec036408f800e00e4001830507a60dc491e804123220f1439d4039800e000c35d803901061c948a88187006611c4068849d079e0f4c8ea83d5069a01b201cc00700061aec392807f030e00c48c386bb0e4a01fc0018187003e00c48a8808f000e00e405680ab1de605bc06a916b22ca214c12b86d681ab010401c80ad1516182c2c040ab800e207c001915922a2023c02080ab01661afc18483cf07a647541ea834d151606e4899806d0942192c32881c91cf901b635d807f0006061c07591590312) (ReplayFast.packedGroup 6 0x20ac4088835087e13cc27b843b0d661fcc112822705e60bc488d883681e73f2457284e91bc20a9c03280630052006c2c58f971f4e3ef47e387171b6610b42da8fa31b7e3e7c7cd80dd110203cc62491430dfd0d56416853511ed089e0df80b1240e13948a081bf04f60d34099838707aa07fa112c227044a137a00ad1b7236a110c00a83f907ee479c1aa819e8ee717cc17991b7236a110c00a83f907ee479c1aa8351033f1acc26f87f2809316940cf8f090b4a067c7ad8dc70091179e06580c90bce192c7b34171844605c22f3cf631b76150426c869521ee3d9a024c19f0092179a36cd1b50885179e6dd80250036009c6cf8f351ec6222426c85e704b916b635c88348093067c0248dc70b5a1ee43fb86d902c642d441a462f8d1619fc2834049833e0122096c6b908a202be31787fc80930324063806500c63cf478d80491ec614bc291851711be23a46d186af19be22a2024cf651b3e36ec2868ce91eae15041f8804909b204b40578f4b0e7b09cc36345f18c12181c2e583b884e7032405c86610c12187c19940af80c63c6c0df80651e7a087414580e1015e03da096c07500ee204477e8f2303de069440940f785ca016492292071af611c48a085f50be203d407b827309be04b43f986b3106902be0328f3d05ca018c78d80c700b20094057843d092209d47af873d08e203cc791854f2175067e03280631bca35fc6fa8ce90ee6067c2238857209a209c7ed485799d21c0e06380b900ca40348268df304220f940d483d50312419c3848f88833f032406380b900ca215c0cf904f20220a342848df3042206a483583d503123e2c1728702833f150426c86951b76032c06380b92146404410886c7033e36d413b485780ca018c8278fdd104f0a340a8881c8ee735fc6fa854109b21a546dd8027104e111c81985e70ee5209e6bf8df519d240c46bf8df51bca150434a853f0a1a36ec01387730bc216a41c287b719721d8419b834b104e01c442b4df59bea11246f58df89c07019482882e5051a018c7f080c70172054480a8211042e06240d483d50e063e326fccdf50892111c6bf8065004e425c6fc8dfb8bd21dca6fcc8651bef40dc14690509beb371c8504def8d56368a6bfcd7f1f8537b62b387bc9aff111c2248fbd1bde37b46bf8fa29bdb01946f68fa69be7031c05c82169bdf01947d385e91f4637b614688651bd743c435c4de18052006c34a8693086237826f2cfb31bca37a683f844920ed37962a084db1bc7362483b47178052006c38b4ddf89d214e26edc5e91afd376624286c69baf36cc3634dd38cde19a427c4dcf8bca1b1a6e6c6970d953726146881c82730d4c17881389b8f14bc29888349b8b188404f848c8dc71b8c2214dc1875e44326dac0cb005236d26dfc0c7004a43340c04dbd8ab61b1a40bc05906a60bc440b81389b77032c06386bb0b3e0c4a6dccdb91df6064478f4db9832e062c77c4db78052006c30c85e5085d36d630c845c825f0ca41f6412d825e04b422f4db38052006c2f284309b63044c2664dafa0320a448204dad80ca3cf480d8291208536ae291851111c536a6145828d1e99366e06580c700c616846cd859e9b4f0eac1bf4da59b4a147c29888e29b4b20b428b882a9b47018c25885069b433684416852310513686295853111b1218621f88609b3b42bc22490a29b3712e4283413b84f6451c09d4d99804a006c0924d97829a3f5a6cac4d90d8d097e00d80270c3a188412f488182a2055c7cb4827904a0e5c413483d907a22026c8c55f0d8d363e0388f2a9b1b20c421f882a9b173d3c6c4c44720e93616147828d2041360e147881c9aff006c013825c8e33186438c4801822620026bdc2e504c935a62af81b89ac715a41c74d3d819e02fc10b4cf385660ae41558f4299e3100c3484ced80a610ba66fc34d06a60f4c7a941c58aba11943b34173838a03cc0c5814b02e533761ce8b9c998f14dc2dc4cbf840631323d5c5eb0f55220640d8829022a209241ec881107a044c42348818222043c4404cbb8fea1f042eb4cb98962323e35786909917104c266879f0f46155c33a85db18bf19b41a54c57882631562e385d6989b15942de4c4b881e175a623cc470aae1764332866d0d6a442c1a54c478ec61fec1a586690d69190e2b986430cd6199c61bc60d227e1b2a321c5730c8630da622c4130f9930fe2eb84770c6e1f1a61cc6af0a051f7e31385c70fbe183261bc5730a8930d631285c90c193096310809f05b521de02780a890db04341a5486b90d621dc43648b3951a22ca435c39910d52b8e2b18ae289c313845a8c63f098d00ae03e802b003a01fc09281b695ff185c3634ae38c322b8a435c39710d52bde03e808105b60b5c30f87fe941701f4040832914152afe03e807f157d21de1d1887695eb021c22c8f7695cb158429b87bc95c7020c03e848895ab091c562c5c70bb12afe2b2820b03692ad622c860c956311642a24aaf8a4e43fa546c08300fe156c54646a98d5243f2556c4590c251c1e03e802b003a01fc38381b0951b12cc1e24a8b803a00b412b4a0b8c360b6a3ffc01d005a0972374c3590dd21ffa2a3c5730a8d27ee25c83c492af065c0c58f6e929b0bfc11982828ebf0be43af423b809e029211cc23904761a423afc22b0505118e24883f508861d7c231446f80be087423745a78b4e))) (q (q (ReplayFast.packedGroup 6 0x15b406580c700c600a401286870cfa1aec154870b222a142c27a892d11c1124e012801b0d2a04946be42d1916e194a0bac02701ef019479e402780ca03dc827802701ee000c0798fc31db605d2138c1510e4a01ca0bac02500363654092402781ee009c7e181750446087482e8271206505d607980f7009215b40658063005209cc7ee906b09d6073406f828f02ea0b4440a86090bda35ec30e849308ba1d2a275c6c50ada018c02c8fdd20d640442de81cd02a214fc408882d09d200142bc8836811b0b0c04641758192031c05c801b004e186430d865d1b6a05d2168c0cb0192031c05c80290036009c300861d0c3e117432481758556029484f90a520ba05d47c5427185a21b7a0bac60b02e9096e3fd86b881ef111c01d804900c603dc12d882b09ea3f6a12dc03b088e018c7ed807101ee169c02440f7888e00ec7de80490ada13a42238497000600ec079850d00ca018c01385e720ea3f6c82681cd01ee150426884d90a161aac357860704b61c0c36390310c361b7a12dc05901ba05444088835102e21bc41b40f781e614dc6cc406d8bfe3634038886110b900ee079801b005200ec21785e5085a136c15384d709d5019e28586af070900ee079802500361f9478480f30092168403680f709ea07342b1849705e61434032825b00763dac2408fa71f563f1403d83f500cd00ee179849708e6158c07b81cd04b600ec7d5425b854e1cf207bc0631f2d01b615380490b42125c17980f300c63c247cb81cd00da3dac2418dd880cf0b9414780df00b200148db8067236a03dc221801304e2479a036c2a705e611cc01d8fab04e61b1c26b85408077035c01d80651f4e016400d8027051e0b9437d806d1f460acc2f4825a903316942a045a18b423f0a409c6510c11195e1ef865f0cad16862d080f28f73018c345867f0a1502be057844c89db086436344eb85e61b1a26ec68f0d06142a098c6e7098d03ce09880490ada239c3dc8813103213ac07990a100c636ac22590931fba137427688d689d715b440988e7115236ac22484eb088a235c26e8f56915315b4473806500c6009c7b18447212e41447f08dfb09ea40dc146885c9033031c05c81ab0421204e012801b0aca15840904131809204c43dc88131ec615b447385b91b49204e2b688e700c6206440990a11fba41ac27688a8903315b4473806500c6009c2238449212e41447f0906d1bf6206481b85b91c05206624b8059039a13d440c800581be0a3c17286d107821bb4002807291530a3c42e486f8ee6446a098c1310f733c247e184491f8d169e27a885c86ab37a47a741318bce00e439e40f38ada239c0318f2d1eba169c78c84ed11c5012606480f306aa01243dc800310de111c2248733115204c484b907f0b821424455cdb70d8d22a6454909682631ee443780f3009204c2399c2f31da104c622484470006019403180590052006c01390511dd6425c7f0906d0d8e37ec06f828f1b6e17946d99037085e1ccc01f84730c4212147c682c302621bea437c0f300921ee403180271026428422590931fba37ec0aa88219b9240ca3dcc04906aa03cc7ad87b91ec504c6410813110dd1ee67a78f650f72018c2228f1b1eae13bc45548c391e24842455c8a91b3e0324014801b004e17046cc86c71b6e1794284842f0e663d2c242862110de33cc77e48a98052006c26e887d8ac610b2412c4e30ead202630d86c68df70b9410e82c300da023421e86fb21a209d23dcc0cb018e018c343867d0d76141c2d147339bde1802179c02900361a543498430809301241798f648caf032405c83348c7b186c30445e7804a006c34a812485e70d542d880490072367c36382f307f318741fc42f3809203cc1aa8d9909b63d5c26885b105e6009400d811f0bce18f42a781a51ebe11d477e463d819600a422e83c485e703cc17983548bcf21f41cb88aa89e7234c466840f11b50fe630c860885e7032c06380250036168c29b8124844f226c1cb88c2809314341aa80f300ca018c02484471b3214dc851904f1fba16d480880dd02a206fc41a882b0d361acc3fa87f30ec242dc3d28dd3106e1b3c178863d051a0d2c412404981e601242d09074809303cc1aa80490bce16d439985b107f2000c2868d990d2a14dc26d882b0d8e20d434d881101ba0194031805921263f6c826843f087613cc35987fb0fe61b94112822705e60b9484d86570cba20ca399c5a12019179e84c85a189b636621fcc02500361f9403190991fb616d40a8900c86ab01243dc80490b4223d41aa850d07f203cc0328f3d0be6179a2d0c35501e633a402487b91eae0d54079853f0d5601243dc850d1b7601942d086090b9617f431185e68b43150426c86950bfe23cc207873311a10d561fc80490196031c45483550892202447a8def0b423672404c065101241421aac8a907f2012406580c700ca0d547b48f3f101223d46f785a0901323dc2fa85f30d661fcc40488f89153012447b88d90a523d8c02488f711b214a41fc88a910af019438b88569153111c84b43f987f23d6a42bcdf710bd0d560248354904f0d4c845481380ca413a1fcc0490f7103ce7e18f09009203cc22383f91f791ee6416807110bd0fe61fc8ddb1f450fe60328fa7051a217a079cf09088e1124024806301e63f247e385b51f3e037444080651f4e3ecc0318f9700b2) (ReplayFast.packedGroup 6 0x12408685a503fe2b940e384f70d661fec372881d01e6000c179806d11561822036c5e900da20cc32d830d051e36b20ffc0a101ba009c1388043029606fc076853d09d204dc8cc872f03fe0f541c440a184e2101c286802700ca00a400d83f5087610dc41a80a108621c5c29e85cb0bfe1aac2fe881d10661ae431187fb0b021b942288659051e0a447fa40a184e2009c21d8437080e143405084510b021fec2d640a184e2135c0138049087610dc050443b87ea010c138850d0092009c6ed843b029a11bc273843921de16b2273c14d021a01942da81c709ea414c6e4903888df101c0648029003610c42ff881d0a12139c2778dac8877010c01c82711bb60fd4203850d0092032403284511e7a3cd42c087fb087616d47b284f508de1aac3dc85fd24ae1ae47a5828b10c911be35c88e888770bcc6ed8f3500ca3cf406380b90052006c2a08df30422135c363873d07aa06242f28f4b0e1210bc2428efc87eb00e413882f3087611bc1fa854109ae1b1c6db85e50c010fd6138850d080e009c0a684510b021fec0328f3d009204342da8f6509ea0fd457288e511d217d435943f584e214342038027029a11442c087fb00ca3cf402483f50bea1acc46f8113113511be01c827105e614340248027021a20d46c6883109d21a6435987fd0c8a10e407981c71bad10ee13884070a1a01240138437106a20c434c86b30ff61ff42c0864508a210e407980a0887314342d7882c886f053479743f591ba044c44343c18dd61b2a144c6f707ea11ba137c36706ba1a420fcc1bf01c20f020b9c2570771035e06c81f8816706fc06e80ed05120a3c17286ed23d6457c8b386ff087e10ec3bc40a1888e13ac01e80ed00ca01648068fff01423dd403a80d71bb63fec10e80b3189210dc43140a18142376c7fd40a180ca3ffc01e8003051a08746ec80a081670874146807501ae3124376915f22ce11bc09b8439016609d2002c271004e03b400284d7011605cc6ef86fe82e700a400d842d08e6037401e80650e2643748e886f302ea01cc7bf828d0e2e3de2002c049088e09c42868027018e0094002856b0aba159c0c085391fde13a40b9818b1096211c09cc6b9026312a4098400584e201242238065209a06fc06e8027007a03b40658059005200142af856908d214e484a84e900f612441fa86ff07821c4c38d847124a209bc221400584e2010c024844700ca41340df80dd0a1a009c05c80590036028c7c48075032e212442586b90ffa19142d4849709ea04e400287732112419c32b909a89df0a3481244eb85e63b32273c30d00ca0a3c6d687172099097e064825e84e3139c02482710892111c84b80f30e66009c001804301921704275825f20d913ae0329051029a360a273c4e704e2009c0a6883489cf009c1388049088e11240868063212e13ac282856d09ce37ac42b44e780c6141406580c709cd13ae02482710892111c84b806520a2009c08680cb018e13ac27a84f7215e1acc2cd87fd0f9e191438b9037051a16a442f44eb804e09c40a6882a890319142d742718092009c0868f63088a3d5c2408da50196031c031802900361414138842d09cf1f3c2cf44819ec6009c0a7883500923d8c013814f09de0434294882b15ca20a2138cded1b41097e33086c68087009c021806304be365c78a425f8086009c0a68f4e8087010c7a741c795ca20aa08cc42d085e135c6e74043808601bc40e40a1817200a400d842f014a09c42ea82b30e1e139c127408b8052006c24184ea808701940218de3208e31246ed902a80871bbc2d380a1004e018c7eb80ed0e1a474401e80c70052009400d808b085a09c42618f850232010c0c481c68117031c012847309023e1404581890322071e0bf8fe88143009c02480631fae03b4032904706aa1bbc38686ed007a0164014801b20f601ec1fa846f038e40ac82c87170bd2130c26b842f02320624050825f091119260e684f5026d169e6c48049809241da138c0b90052006c051842d03121922024c0271eb6018c024814d1fb907ee242842e82cb0b0c04440499eb601249218065209e360c8354049a022018c2d38165009206fc7ee40499eb6009c0ab80dd007a0194031904f1fba41ac0768289051e1bb4138915f0b4a1bfc02481fb21411926261811882cb19242d38f5b004e01940319077209e3f74076816507aa0f7c4138afa82cb05947f880c901720cbc19a861b1db60c2c06380250d8e157c85d416580ca413c0ab810d019205940d8920d104119262d38f5b004e055c40d44e582621aca0fdc1bf01da055c06e803d0dda1bbc379915f0e1a139437f811903f613a426185a50a71169e01380c7004a06240c5817f1fe113ae26b842c8927375414442cf851a408a0bac19702e9028605c801b059e02820e3c079044611c20bac0d90115010e0218191023103ce014801b0ac221f2033c68b0661012628b851d11ed00ee2b384b10661009e0138f4f009215b403180271e1203cc01d85410a7e1344033403b804e00ec02481750c921b7c7ad8f5707e213ac24b85a70926032c06480c700b23c242d08f2f039a13d436381c71dfa19847a586fb24a2110c2f685f31ece197432646618cc2142237dc07505ca036c0b346df804e3d3a324c0270b4e01240f385e78ada16f22d3c025003615842b281211e1116860318f1a89d7)) (q (ReplayFast.packedGroup 6 0x189c31a8c0e8cb312f434846578a82140a326cd6d1aee354c21f856f214d192625e813f0f85190e20986378f9a1fd230ac573118517d61d28a2c8b5b171c10245a78f4e1ed22d0c1111171166e011825c8b0b127c3314543a222133229dc395172d149e1cb8cc08a37146c1cb839d18b9146e5c783951749145606682168a130e545d044e789ce1422287c8f10d6d14262e486350c290e0e20990ec84e70e0c13944f78c7e1ff488444f58c4e446a279c255077113be7d78fb90d923eda275c7f72421139e36e87d089c7109c24644cf874a2922249c7dd0bb1121634b90c685530d44154447f8f02184223dc9f107422eba239c1f7120511be5ce839b13e511a61cb890488af329c31a8cae887710dc21cc3a5072e285a21bcb9507f30e6c4f543c187820fd61cb83a514210f064f2839b171d0e0e1d2920a86a30e741d2839714190bce1ce83a5145d0b3e34b869d17110b265cb839b13d90aa613a825e851314942878be684eb0e841ca89de84e72e6c138c39b13e1097e4f0839b1715093e29285271291089635087988393037c0e4421d8c4e190a0ffc695197107ee0ab871483cb038438041cd8ad637120e3c1010ea1068603b807b1c5a38ac03c8e21247a387c0f28e330d0a19f40d0401b8bf2006a0d0c5f30bfa1e320bac397117505963fb86b48273082c626407582ea225409c81a100f601d430f862102c90686434831110b105d603d80750c32185c0b2c88f10fe22143c387d50c6e103c23d413980ea01e408c88950c36185c434888f110a1e1c3eb86710592091c42c412d8b8e312a08cc89d023201ec03c88a10c22223a08cc7d10fee484445040f785f20a1a079c031003e0972065c65b116e1ae201ec3e50079032625081e30b3d031e1cb8395126902e602881268167200c1ca839b144d0236352869b0d4235da045c4b307dd01b62e9803680c730241cb8cb480b31a5c1e040499b5e0a3c16740478202246a021c043008e270412489d0808f091412389ec808726944db824b134d00f6073820f042e0cbc19a80298aca2022013c0f906c2050a00dc67f0cee1a14345823505f20a0a00cc5150a36148469740158d32171465d86b4800b018c0248005002a16842248fe0802b018c00282a90086012406380b900ca00a400d8019004e00f46c08f111e1a37cc108801507aa0f940c48f130a82376c26b8f0f0d8e1c242f281fb1ded00f603182a90052006c2238047007a046400a403d888e0164046803c80b3031c05c80630ad608447e6403d888e011c03182a9018e02e403280151fa63f347b68ddb1be6084439e8fd107aa06243848fd4804f018c00282a90092009c032806d007a111c0ab804700b211cc04580b31fa63db439e817509263f52059c04700c60aa4362855d1b7e159c239806500c600547e98f6d1f9611fc38b807502ea03bc7ef82891fa1022e02c80b301160052059c447011b011c03182a91bb2005202cc447008e055c06e803d00c60aa405c80650052006c00a8fd3085a10bc26b85d50bd21cf47e88fd5051a087462486ef23a2138c02c824f0e3a3db2036c0050b4101660cb8164808f018c1798e048033018c0028f1b0092001400a80f300c6010c013810d007a00647e68881000a0124031801505e60aa4023873d1fa9011e002806300ca360c7e9401980c601947e980f305e60aa4014801b1bb63f44146821d04be3f5406f82e5003236dc2f2842f0c0211cc24285ed1eda09d422b808c8033018c15486c6802b018c2d084471fb50016024827100da00542238005008e40342da9099039a0062023c00504e2012400a844700da13ac032904d004e05340018059037e02cc00c9067213209cc2d886c6800b09c400a806d004e0534286810d0a7e15042d684b10ffa0cc43228005087100962b38330803316940138015029a012422382710a1a03b4086849709ea19240e3871b105214ec41a81390b090056013810d009209c403680190296011c01280631e5e16d400a80a18cf219cc285401580da09c401380190296011c79785b51eca009c024804304e201b400c80a10296011c79785b7021a009457280390d8e0054357883d04160e0a00ac049004e00640a5806d1e5e03dc0218271008e04340128ae5019219847a582e5025a3bf403a80db0196012403680f7039a009c0768497021a09c400c814b008e009427491e706a23cbc2da87b90a1a019402c8f670bfa17cc00a88fa8197032c064865d0c9504b605c801b014a187c2798f568143052c0238f2f0b6e00e40504025807214f434a8561066212cc79785b50196031c01480251eca3d5c27a88e10142233c2348f5f0a8611d47918efd03420602050c3f90d8d011e29f810d018e02e42a084b1066215a41088f2e803301b41388027003214fc2a0810d018e02e4012801b09620cc42b485670ab6084440d8181014636e200cc83500da09c42868049004e043403280191056363429e84f509ee158419886b30d021a2c3f985fd216e188c3658836803309c428686b90ff616043f98027021a2b94414881101da0124032805908a20fc402384c5106e1a5c79e90b7044a006486e86490e9e1b3a036c2710a1a009c20380a1029620d409682710086009c050814b0a1a018c036882d0a7e15042d684cf0ffa19142d483850ada1f0a036c0a1004e09c40a588350a1a) (q (ReplayFast.packedGroup 6 0x425a275c4eb1b9937161d9911a99c749ec6714dbf8aca1b1a6ddc5290a6a24924bcc5290a6a25e24b9c5290a6a25ca493c51d0a6a249a6dbc52b1345354634b869b1aa136ce14d8db29b6b11648564d4b8d3e352a6d9c4530c25369e80f90350c1640ea6a0c5c70c191b3e35086ce99ff116467f4b4182663f621e8c2fb07a12bee57d8b409a4f189c46591089a3b33641ce8bd89a3715b409c4cdb8496307266ac0bf0b452d3e25484af1a3525a62b484548f570eac1f3472981de1ca20cfc19f169d152630687ab0a911746355869100db1744036471d99aa336c38e89688d9f1e9485b84af0afa13ec367812b1b4d275620389d496c314844ce4a1789d6285a557c5330a32249a15bc627056d143e12388e885771a5c287425b84b617620cfcb6109522c6c0cf8b2284b7155c12d42b7856e1f8c3e0913d158a0aec6d746d78dae36ba472c8e50d71067e34e819e91d31acc472d0c515892196038829890c7044c4324217842e3672400c24911d1124e249856f131a2abc68e44939a82349c400899285830b041d188e48583218c58d42b78b8e195415b82c1092636ba57dc39d15f52d065a08bb0843715cc10d49818ae615dc4c04b3d8c6a2cf26d7c5c70c1d36b63128c129b57091c48b4b4187462d026d2c5c90d4e18946d1c26d0bed368624f84010df121063d5860c907b21045d64815902a20f26cec1b3036a012c09249719a2e25c2270c5c909c1059634c816518690c5618a80ca8f071e0c2a24d99893a1bc26cbc4070be10c4618880ca9b1b189c4e84d8988a6101c243447b976e2f345e9845908f51ebe29187af21d91eb629187ac9b071034291910307b935fe24e845c9af710348764d77938e22dc8874aaf82262aba3a6c21f092a1d340c14d1186720d623d6c4a9081a34441ee84590f362d143d64d17895211642918d11881a33c2679c1c301ad33c626384770b0e1e7a674c57b01ad337e31386529977008401a842c901f1a4c2e5880e913715b445545478952151a443c52b16ad19a644d888689cb19bc33484e489c715ac30e809b09c532e6698853312fd32d618889d098a3148c6284ca786721a741ab4c8b8a5e3352636c699182531ae6ad84a91a5d31666248c010a462f5a624c52f0a522f3a620c52918812d5e4cd852312f92d466ba8d711a8e35bc21f8635215100665a885230a5e25f400c8d1a96a32d5c2948b5096af346428e8d2e96a314446a34173806a008c2e68172968b30642b98bf096872d0c5fb856f17d12d0e2bb857317b52bfe29f838e95d72bac49f852117b92bee58b839f17612bae299851912752a4e05b80c1042e1c1a544c5350a3a260a543c0d1017e0cca542c1b3036e038c10b4a49880a00da517c69315fd285e3138dcc843b116410e49e98ade1e0c85949e585a244224eac4a5071d27464659210938f18b432949b78afa1b2a497c22f04ad24b630e90cc91f70e8c5ae48d38d2e1a7462c4815873a205240bc8d3102e27c247cc3b322f923de12582491511221e4438bb291eb1ab42e9869091e7092c1248a9091e315f42b98d4691d71aac29f416380e2058a473c68b0d02239a474c24b150d239e13e85fc91cb091c55548e3a18a1aca376c6ed104d238634b86991a21237e355869091bb091457548db8ab612cc406c05500a20cc23c5c6170de2116c24f878b1019236630d878a91af23ac62a483d907a2c523e3cb510f8d20ce2538d3e902320cc4084831849609245424811902220c2419c39d074a20ca40dc3a51035234e1d183a513a9234608984c8919f0e8c5b8489b873a226a466c055086122ae31a869f0d95067e19c819e915310643e6489b87462d0a443c39f16312206440839d07462d12440cb1b073e2ed243ecb2316ae04cc49748758222252a437c5630b7121a658583a713c921962958c8a90c709245494861874e277242fc3a713d9154e2a987f290bb17245fd48578b8a1a64863484b8c8a15dc2d44849897230e2423c39d13d921061d18b3a907b0e7c5d746478f46191c0b14837983e18d46084835a3122c6a419c3a3138d20c64e0839f13c120b634c86b4905720744f248298c46198a200c40119e1203601a80231019209e2e486350c1920861d38b0890230e84408481d8746272a40dc3a313a1205e1d38b14902b0e8c59f4811874e2c1a406c40307f605ca401c42d07711f9602680a28fc30c3416c47dd93c60e845d147d7849226b23eac7d5074a0e5c42047d5907e0e6c43a46fb8d5617f237bc6fb0ded1ed6297853513291b5e3e886d718a91e661cb8c6a8f1b0c4c0b686c9011d1e0e3d487ac8f030e545ca4779972a0e545d54773872e321a3a8c39d0e951d3e1cb8c6c8e970e5c637473d872e3182399c39719451cbe1cb8c9c8e4b0ce41a5471d822622e238dc3891cb115562aa87e08d471a8c1d986cc8e2f1a7435a47158066008c092470f88061be2386c39b13d1139e2e4869f09cd1c2631f87c68a971eac2a5447b979a11ec5e947038d321e0c61a44eb89d62032080c1d902020602380cbfd0ae61daa37fc66f09911bee1d2839d14611bde4fa83a117651bce1d28a4a8ddf1fd435a447b88f62f62376c69702cb05943e846eb8fea1ae236fd13d0fc6194a36ec69f0c5a1b2a23dcbd5043a2f3a179c2f308f519f62b985771a2d19c61d28a4e8cc3045408989128cbb) (ReplayFast.packedGroup 6 0x30ec4b3871c827b19fc34583d90ada1ee409e80369067150445c4751859a1ac615884e18606198a098c55f09c103f66fc861707fa0ee412984350bfe1a4c07e84e50261165683990850d92421a272c6bb1b211386260817d0b2a0dce6bf83c482630b4c04c809f09c204c41b984a510ba13946304373813e04c462e8539061e026403e86910d6213941138037130606bc0d681a702160e241b9898e89cb027c3a844e180fa04c462e84e1097a37a2270c4e113050f2e1e583811866150483944e18d7e06b434886af07960e042a0898e81fb185c1fe83b904a610d404c809f0bfe1a0c347807d09c2157c27285390b2a366c01b80fd020e247a2cac55f1bc20fbc22e817d046113962af868900fa13942ca859708ba09dc0be8de889cb1a0c347865689c30cdc0988c5d09c221742728b4f10663492272c3d9073a19f45a184a717b913860988c5d00fa13841138b6d07960e04619907089c31a0c34783d90ada195a21ac6170d26319c6fc86930c2e0ff42ff85cd07720b4c272843509c11e060bd83ee89c3027c2708c6309761d4463088368ea31d4462e83d9073a2d0c3c04c638b0a101241bc74b1ada377c69d8d751a2e35e2270c09f09c1139604f855f106e101425284bb0a722174272864d18c3334c19d8d851be919362cc864c89cb1d4462e83d90cfa13945a28c5190520f325a2c3af081a31cc2bb8c7490bb04c462e8b450d720e7462886970fe62d0c26f885d17f931461ce83d9180637dc6864b45873a334a41bc55f0b0b161437844e1826231742708b4516020e5c41b8c16968b0e741ec8c8b15d32d142b9863517dd13862708c6115d23142630cc27072e376262ecdd7072e31746318c6118d2345c62d44e19a3e31446b88d6f1a5e31ac34f84e098a30f341ce8c509a3f347c574c3cd00b20e741d78573172504c63a58df702622ba2374c6970dd244221fec5ff07f938563568b6d0d21361665685771925085e85d821695c32b847998d85202d2a262978a889c272f3c1cb8c7e9c230dec082c1050d2138366f686629c17419481682b520b52b2e6f7824515fa0a7c5654def973e0a7c60b4af995f2420259ec3891bdd0ff61fe804f167a039405280391bf715ac5174d5d87ba2d6261dc3d918752db619f8d5c967b185c5b68662833f0f2c0cf908720e62cf41d7850096e32d9c2918b4c8a032cc431a8b3289fb140427e8690967f0e5c5964b3d967a2cfa5b6c3fd0c2e1a4c0278ded014a15ac4c1419f96e62dc45b685c9033d37b605e80bf0c9d36ee25c8de09ae736ec4434bb396ce15cc5af4ae195c22eca1fec5e907f935761a080369a630c1c1414d1d98f20e5c5e34d0d95d234746fd90f30cce131a645c39508ad319e6df84a3871208621fecc2d07f904f6251850b027a034a616c5690c2e1a4c1c484ec96af07dc2d7491f9bda2a121fec04f013e247c30b869307fa260e01c86c6930315dc69f467d8cfa260a1fec04f013e10b401a86bf0abe15940d781ad0cc60c8c14183890a820ff400c8599117242148048f511f6a055c4c048b9871222e4824902d051a3d421fec54107fa101c6338c2d0ada30e41c38b56985b15041fe8c2d0d5e1c44283836116af37e483f4887910e2d5c2988d2e98cf150465c8d310ada30e41c3907e985b30b46458c3b1a3130b661683951be90f66908805911861ff41d7864508ae0f642d54c3d9ae6343422c8d5c987701644618c3b076e319a61dcc3d0c6a30ea633cc690c6a319a616d21111861fcc1d783b3216e30bc4558c2c88af115c65443d987b2230a580ccc10c6a32f257cd0830d9241c2574c39519912b86148828b1e71247e30b891f0cbe0b6248fc6170d260c0c158803500721cec21648b996022b8457c8ae91556247c089869911711a8e36686a30d95381e2b484b5006e046c22a4ab7956e38161ca839d152d380e1cb8acc956f2adc54c4cd3978e30045eb8bf519a6360a68ccd1919c937ee31f87fd073a42d46014d1f873a309a65ccd1f0a5232e26e3cdc7195d37e6645839d18b119363268d749bb337e46434c2798022fd42b98dd88d471a8c1d78c290ae6309a6fcc40d18f11dce3b98bd69bef377c2068d1c9bbf0e745e44dd59bee3222671ccc9072e307a098c6b919c604c468e4d319a621ae46b68d3b1a2a360c6ba4d318fea1ff43cd86451baa0f742d48d309bab16a46ae4c51875e2e52621cc511885322e6458cd70a463392645c5291915347e69d85231ae934666ea8dde99a72fd42be8be6931f41cc83283db2011259e7d9857312ce044c66949839a3215f468f49819302263c2be8982976740fc6c28f46824b014c092474f8e9e0e741ca8b9e8e9f1d3c5d94c3387660ebc6194df7872e2f623e1c1410f8537d66438ca118f2360c6564dd599c215cc67247518ea237523a5c74b176937ce1ee8ca081ff03f407f86909bdf0d041bb4ded83ae06ca6eacdd517ed37a600280368eb715ac3ad4de587120dda6f1d0bb036137862af83c29b8f31ec6e38c889bbf333c6708d8319ad376e1cb8cac9bb337646ed84eb17ae2f1c6c18bf49bb72fdc5e48d8317b1376660080591805341e6928dc71a0d375e5d58ba917462e942b98d829bab300c5e48bd91686360a6a6c6991a9931b635a921118d9374e1cb8cc49b9f2e741ca8bb09b930e5c5654ab7872e2ada6e3c40d0a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48e42a080ad069a3fac82d8fb5033e41ca056c74502863d447f5904920b63ed48398fd9029a02b204dc00b012a185c04d832904a6072416d409b844e026a077c1db2175026e00580c91112002c064856b0abe02540d890bb03b607740ec83eb0f16150427380ef01361c744d0897f12e2264a077c961072e252204dc541247217fc32f809b034d0326018872c814b34fc67f8d4e8017025430b86930d9a02943638541061e0a8c1708d7305860af405a800b064a0ab2052c0c9034615ac2af8617012a1b3411386170d9a06b430b86cd0dce17fc052865f0f5608c2052c78b0a82079c2ff823107560f9c19282ad014a03bc88487fd0c8a16ac2b986c906760e347f940a588ae141405246e78c2e17fc1f282178dce32e410b8c588dcf06b433186230e521b9c3a5c50510091ca62808729106d140602c85730a021eb41cc8b0c8db714bc2948c7e8a0b44243fa879b07322d2c5a3837d16b1115e63a8c9708ae36d4654433b993a326c31a90b0858f116c2e683fb077103262b5855f0c2e025436685ff01920fa41d58231846232e462c826f0a021d42118c1ad034f08c41638d71195a2d9c0d38c00858f217488d423181de442488d87f3216e44342b98ae9074608c2064c095019232e462c86170d9a157c2b585ff042f085c13741a798d6342c6b78d5b053e0cec0d3426f87462cfa10bcc590a0203ba064c0950192185c366855f0ad606b60d686b90fea1e6c3a581fb87321b6a0d6cd3b035a35d2064c617012a1b342af856b0bfe0f541c2834d0a820b1c311865f07d60eac0b9826101920d8c1b283cd04de1414203821703f50b1e2a08617012a1b342af856b0bfe1ee442e903b1f1e0b1c5968397161d1ee62a080ef10660eac3dc83eb064a0ab482f4833918621c41e6409b8f72026a401c021006a200a077c0ef10172fd41cb8ca089cf139c7d08f0b02a23e62394c3a3184d1b3619482de89cf06bc78e81571f9d06be0a5814d1e6106b66bc8d151a2e35b20d3c45909cd04f61c2812e812b1be404a40ef906e15cc1cc8df4814b35c44198da6812b025430b8189014a17fc326855f0aca15ac0d781ad034e03bc027842d006a1afc09e41fb879a1b34613880b0f360e5c6f98c86827b185c09e823a81df185c2ff83d5077217342e786bf01de0fb400d8541044e3ed47f590491ea240240fd902c8d7f0ca416c81c988da0faa077c45b0cfe1a2c15780ef07be072428680190cc6032428141c987be0abc33183df0756116c1ea86511a6205cc18480cf07a615041a6836504de072438e426f8c46446c39440ef87aa0fac32f801b01de089e62c83a31ae503be2a080ef044e1afc2a0826f0f7220cc565883690e31404574485d88ae0e5c1cc8b0e906f2d245af8b4d1766360a419cb6715da091460047b98f7214041c587ad971e2e4c3d68b8c8a030e5c1d18501165615cc27547b9871620123a8c3a316e11afe7f68f552096402c0fd8fba84df0e2c6e342279fce3d1481e90011f5207ee14681fa81df407c80e8da71f4a3f94077902e814b02942b2864c814b17a42ff80950d26089c32686bf0ad606b40528329025e0fac2f0826f07091d2e6448ca306fa31ea373cddb1801029630b80a48c9b185c249c6931305089e2ff80950c2e1a4c34390cf0d8e157c0d680a5012604bc923878b0c2e17fc052832907d60eac1ea807d0ca20e142a0834d078e0f244388365044e32e438e88d9039332e42a080c9039214143268b430d721b9c249471d95de30f44ce80711ec1089e2a0832907aa1c74113888701a62364394c6510942072428288f11a0e356a38ec3cd0e1f188c46c40a5809a0292284c74b073a142237cc6170d26195a351c569071e12d600284b48cfb12c429f40958d26025430b86578ad2260a1fec6870d8d0f6e2978c40879f103423e432f81763352118cb5d0c6a2d6a10bc08d1a95067e176819e812b025430b869318cd067e1c9872882e70c243274095812a185c07ec69309c9026e83186c920c102560cf809b02e603f41fe8617009a095c01880950ad6121c37c80cf042d067e04d804d01fa17fc30b80a5814a04f60728e0c813703f41fe8617077220dc09e8c5d0ad6025441986930c2e0ff41dc86850d1a19fc3dc809b01fa173c0b985ff055e19fc34584870e1e436406880cf04620a0c1e78b3d0cae0e0400c85391c16067a09ec61707fa17fc07e83b9106e04f434287ca827b19fc345856b035a0f6c072865f065e033406882fb0b3e1d4406880cd0b3e04f429c867d16a21c742b989808cfb0f6433e86a30d924232351d091168a427209ec54102790f6e33186230d4612841ed46a38c46193c066859f07b71d4433483d90d46446c2a08c390cfa2d1480783db20d120de07e888090670cbc24380d10e1d1ee66d0848682e703f41fe861702e507267b4906120de072482a47518a1a140c00c471d9bea0ebc84746a38d2e484485c86a2886b42240b8cf53088e422a077c0ef02e103f630b869301fa0f2e2b2898281fb37e407e413d819a03448d940fd81fa173c21a8099013e01f409e81311bd104f607e85e1013e10d407e85cf0132024c2ff86170d261d4416c83230cbe260c00d81af034e04f429c838920fd04f6346868b00fa20cc09e82271a3200dc085813f079504f622d868d0d161a5c09e8dd7000a00dc085813f0702) (ReplayFast.packedGroup 6 0x44f43a385810c8a11dc23c844f0b5e102420880d903ee0afc53884430b961dec1dc91d1058a022215fc7030b92183430986390be60afc3ae8296858b159c52185610ab6298422c89bf047e29f453490b50fea1fec36a874708f2244c1628864965b17f43118058964b0f846ba4b1f963e2c94794828d1ff92c96148828b1e4d2c7e7fb8f25051e3fd2201c40308b517663e0876118be176257fc4190bad1096212802495ef199c2644aef8c420b7a3c1c7830b52199c9044aed8066008c08f4a4b9496044408989f29497292c0878bd489db084407383e682b7077485d415589da05547c9815b1e2905560aa814f1e05254e1cb895295d30ca41f34ad18c3e0ee2374c3b7067a04cc29086e8959715a457f47e98ce61fa2473c39917291df6346867f06ed075618481d480bb038402e431b8c2e198a039c2e300e504ee11a828280e70ad418d405d85d246da008c77d0022110a009c33f11ce23d2007c0df00e500360e5805d06a600348db91e721a2004c13d400d801a003c09d410582060412173c1c105ce1b420c1c39703052ac684b84471ec5221e44389758a5214d42978974950b14b42998d28873f271c1cc839f171527460aa815b02ba3e424e5c66112fd249649289d11396044c4e049d1821e04445854925924a240408a89208f03157c3c04083895e020a4e3c39d07460e5c59244338ad6121a063c0c712a20e7449942379f8a11d47b54217806a08dc10b843290eb0ca41c48eae8fb7013c34986950fb5049e02981268cc3198443a89f693432a644188ad091c712c446f4841818602dc03e8081066a0b6a062c61d018906b62548111099103162b3842307b5020e22c88410a8901fe35d80c50182020c03f81ac8fbf2bdc12b478d8c42433237ec25d05ad12263138cb488cb00d4019834280cf159c21180670d610c0e4718c5482d3027c3108329184a43340b49165019a0344181859f0f1905f62468489080e114c3ef417b813e18840be817b006e119437e8c2488cb188432c84650911267635d8c9c931f187c3e544f38c3e10a4279498185ba25c607280a292cf1a4c304496581be3a8247bcaa117f2091c58748dd91ee23745b1491f848e2c2a478c3891b2516ee10585ba8a97293408989f48a93152422c90c90cd6152a2a4c4590a911a9e3538da28fc30a6c3f047cd861a17aa39dc6950e75077e34a837706f6077c70881ff02891e5e3e6879685031a442fe823505010dae79a844920650a06182836b050122e649f839712b120962b38423071d0c6602d805d00c23c62126c0df05c6087c01f82b505220c64412824c91131a5435d8dbc910315cc6e648718d3615bc879485d965e2c141248a82906f1a5c46b483398ae14a4471482f95ca158429b880580a60e3a401c4af15611f9e313860e8eb712843ad47b98ad20cc23d9c30305611eb65788aa904962a423d5c245048e3022394c7290cb51d7e3af8b81048a2c7a3afc249048e2c0a039c03f00e51d6e184864a8e7f158439f47518ac216f2039c29100e51d2e58b82ff872e2cd213cc21f056a09e2132c93f127615dc4a5423384660bfc1404017950a074c0d940118022005c13247218e4207dc0f9890a8e4325940f78a288037006c3af83b88d97126c2d4435b80ba017c1ad46318c360b6209bc35b026e017439043078c6215e436540f981f2051a143c307050d1c76186865a89ef129c28984f709910d5e34c86350d9504de1ab835b039604da323c64709991be61e689d107561be2057c0af0d651c1625e8506872348443fd86e5138d08a61c882290e0a060a2f5c5c70aae17ac38e85d88357189c0d583eb061a274236fc6df0c191d163e0879b0bba0d24265472d81020bfc069408b8ab6022a394c8b70d691c766d7823f05360b6237cc30d07cd1b9e11c82b08db7027c3ad46b18c3a1eca13ac39d04e919a62ad87e68cb30c9c19080d28c172e14617412180a643a409045158f821772282ceb30d8d1406294852f1a5513b67da8f51029a3f62245c2df05ba0c8415844578ae64412202c0cd019e192a1edc07d0106122a1ecc13f0a0d0bae2978535105d0b86105876c859712a426542a587b6310a04ac4b3096e42ea005c00b185a17fc0058389012a08646fd409580160e2430b8693012a13b2111c0bd0a2907460e890ba815b06e40da80fb111102560058389015a0acc04a86170312157c2b282eb04a60b84165875f054a150411142a588b61bc4019888905490bae30b83d8854b033c69e8de28447197c6fc905b20fa41247c38f51210e0bac111860b05490f8647889811ab50f66161833b8b9e085a191c4bb08090b8635882da811b02346a642c385ba0b7c19182b0857b0e5c36d42b9872a2c12151c52f154109de1cb8c7a84631aac32c42178c2e200a0edc6bb03b5080610090571f060af4813420184020ad41618f8084033dec15c901e83b72db40e440ad807202b451741d985ee0ab20e4c4b9191d06b613b83e0834f150461c40ad8ad21594056800b1bf102b62b2800b0ad615a42af85ff110231740d3866907b21b2405641ab87560f320d1c0cd22a5002e30b800b01371594249400b8df2185c34989830016025430b809b0652094c16d819f85620c0c46c409b8ad6157c04d85ff0c2e085a056c5010e95026e04d800b034606ac100818907ca0f8c11383d50192)) (q (ReplayFast.packedGroup 6 0x2bda0e5c6b50fea44f40e582b50c1d1c4e24187748e17013412e45f78fba0e742fb470387360e5c4fa47018a6a14744c446cd89b6048a0bcc3a5074605e235fcb73074e29f20d8ca4b121e04544a340ef836206e42af80ee83bb077424e911500661c2a2e2c5c518950426412868b0d6104060c281010212142a33ac1dd22ad198617486cb2261058e29881628c83172c568415382a63bfa16bc07d05ad18de2948a4e821f19844e58a4f021e2f62085c68d0d1604fc085463189621fba2a5c6310a9604440878bd68c6325f448881151291183619a82d68bef0e9451245ef8d0619ec344868f0dcd11be23785bb872e0e9450f448189020f122cbc3b722f9163e2c78b910736279a2c7c3a5072e284a2c6c6950e31160e1f08d6c86f31a7c1bc45798a22212a011c5690045154634a88e2826300c4098439f85660e7a2a2c6190e7113ee194863080cb019439644f98c361b32238c55b0b0506060d48180889712c441742c38c361afa0d7c61b058504c600f8130829f053c0d741c98d760722046c6970119111619f88f48883038c3ba443380a2441a208c5630b810fbe1f78ab1089211147ab43efa142424c2258f5a875b047408d806c852710642928796848715142298432838b18dc35c406b80d648a20bdc61b0e7502261d6824280d7306460b806b17fa02245f185770d421daa07ac5d50c0502262208597182e0a4c23889f101ea022460c841117e212e43c08dbb08ce15ac1f781c5111a2244310809f0cb205ec16f82550c11104634b806b0e010ea61d4920681132f0c60b806b17fa03d460a847113e2222c44786b90fea1fec3fe86d50dca19142d485af0ada070c60c85970ae615e41598bf10ca6196c6dd863301c2114c922847708f24744208808888e3062413940f58b2e186c07a8bd304e6064e01c873a82d3186c194860d0d9903d660b844101ea301462286ea81eb110407a87f5221e17fc60640f5888205a407a8bc282d31e6c36a840d08fa13340ce800b13e103d63d4879b088205a45e98c45180a3064349806b17fa002c4f880f50aba2fc42a3819321fd05a603585970d2a159c0c780f502d23062220c06b17fa14c44a2429784da0a5a1d7c69b0a4a43ca149c56d18321a5c149433d8c322222149c06b17fa1dac60b427184fa08f2035c06b182d090e19e86a880d701ac60c41cb91961ad209ac56521f101ae035856d111a224490888c30fea0eac3d48b9b075e2ebc138820b07d60e641c68b15039619642c9858f0269072e035856d0b22163409acbe322022fc2056c5cb0d6101ae5528243180a01ac60a8c190396143460b91090ff61b9432d830d0b0204d45d7894506222c542208bc30ac6188413d86950526082c05644418a1a103c1a7c07108a10a4e4f889450d2a2f4c09181111bcd090e60c8c17128a0a4c4f8803904850a4e09a8139175d09ee2b18982826b01ac60a8c170396143409a40ad813e02b416f41cb83962ebc110827284871a5c34983a7162a187c36386b50ac215643fa8bd317e21e6c29681ac844315942dd41cb87aa0bcc2b285b882cf1c741f64135862a2a9207ac03913e20e9c3638621162901be2908b4080d748a41398139182e01ac3c18bd30a5a2512035c78f182e19d43c985f70fe61e9485b87fb0e8e1fd4331830d0ada2a9403787030b1e164c5f88c1917c612bc34b910d09f213ec24c806a80df2a943c78c170cea1e4c2fb87f30f4a42dc3fd87470fea198c186856d091e16442c68be317e2306434d84af221a13e427d806b83960bd4445888f00de30342f785f308821d0414b829301ea0d3c01f822108be11c40358713026901be0e582f50ca2222c44785ed0bfe190460287d90aa243440b3806f05320a5c121835304f51c0e33a87930cc6223444887028f1f305c2b6878e8e070cb438147938c46305c2b684eb18311e3e02c8c188f0719d43bdc5610d2a260a381c209102919d630d85968bef442460c4597a4622c52281c11509990ffe2158431009e43521bdc6ab0a0d0de62e486350bed0c162cb878083c314744b941438b96237a09dc37906f60c1409d402789621ef41c78053085e00cc1ff85030a0e07840a18027007207fa31cc397166d184e33a834a8c1b096412e861b24b108d611a83428b4f0e5c5644575872e2b0a2b8cdd31835136608e84db149105ce2508172850f17ec143448182fe06140ee83c28887014c38a84308813189c6d742a185220a82162c1b5009606ca15fc051009a06da10ac05b051e0b948954195816e030410a418f8c3622220c0c0e301b3012c05140238ab6159c0c781951a2a008c22c8d6c8047159c0c780d909ae13642ad85611346008c86f86f11f8a043c60f40239aea268c0f7818100461bc20c0cd75134607bc8094023819e02fc22d803300463e7c80690110302028c2238db8832b35e40c7c0d9031e0e6c661418f81b2063c0ca8459057d063e06c818f032b159c1d28bc8831f06540c782bf8ab60e945fb41958ac20e94601418f8a1a063c23c81950cce1acc3fe819b090106560cd81950b5e169c85f418f8f261e3c2c387f70f4e1eec35985af031e199c85f40d98ab6159c5218a7714c2116406c8a6b0b8e103c61f40d994fa15842b38a430ab6298422c884f10a229a426b86c50a1a27a44df8783122615d42b880710d721fd43fd87fd0daa) (ReplayFast.packedGroup 6 0x9d630b89f084bf084c4f08bab126a07bc6c742058d3a1acc3fe8645040a0e741d0890307422d5c4f5406f842614fc037836f201108161a8825e82c7047408d87948167002c00b40898c3602f419585ef05b1005e00b82050a760e741024017840a0e1c00b808902c61a7435987f50f82315c05941638d3a1acc3fa87c118aa101c318839d042611cc71f858d0bed022615c820501120e7434e850e8113005c34e86b30fea1f0462a8407040a44f42588631073a1ee415c810d0606022413a8163025a24da0b1c7fd0e3e07dc0b14275825a2ef2044c12d1535005e1028275040a1a7435987f30ed2005c1ce89e70112143e35987f50f8244f44aa4017870e005c2fa82b8811325440448b050a1e2a5a2fac61b13e1005e102839d0ad21a7435987f3216e0e1c1ca82b9002e2e442fa893f11f2252a2fac1331bfe05ea102c2050d3a1acc3fa87c10bea2b1412f83a50fad08164ca869d0d661fd43e08831227a171c5628c55047e101c36d869d0b8e20f4102812d174520f60968ace906320f45628721906226841238b06836306c4525897a8d07189432945f78f8204b42fb45f58bea2eb20a4c147029200c406682b0860723a42e383030ccb08fc20386da81f30e8c898406f80de052407c81d3134513665d383a514510dbe3908a52863f1a0c1b7422b8a4a199210bc22b042d04c6019813085db0b7c18f82dc8543134426c421581be085201fc03f05410b9e07082e6842f008410b400d85e20032114c2ed045125562e38c55158a04b44198407047e1b6c5db401781f2005a4a8c39512651b6e3e68db30db511ce1d0847313d5241e4f089f3168e27da482c90707420e544824907920e0e6c4a848518a5225542908c7c8d031a0442849738a6a14744c349458c361cfa094c94508ba033c09489728407080c0d94b5fa42219543fd497f8a5214d44bf4b5d8826103c6384b5b847e23a25acc5290a6a25ea45cc52f0a6a22e25a8cbd5072e3212585c39907462e7225fc4bf16160e645c744bf874612fa3cccb510f322ec25a8c39519b926564ca8c65072e2eb25a3c6271b8928b631a8dc493bf2d1c4e0839913bd20761d2881c94130e9c58945138a4a144c5ee47b1874a1ec44e1488f874a2822423c88f108e28b2542cbf90a4a2f424e5c61b139613ea4f4c68b13d21e524d2c9a513a60e6c59849a5874e0e6450d490f921e26941d189a692ef2a144bb4807874e2ce225bc3b5047612da0fdc1fb100d2c7658e8399169f0e5c5814b1d963a0e8c5ba4b11954a271e5cb839916210ae64e3839f05722c1a5a3c3a7168b0e6c5824b41883233423d8c3a310c1162e2c587b0967f272c16c4b3d94ae29a259bc6c7165f0e1410c4b2781c60b6a58ac6210e852bfe19785bc95ef28945644aef970e0e5c6184ac9962e0e645ce485f8d2a217a535c3dd17e51e063c08a6b074e27ca54cc1151ed526b654c83a513592b0e005881095632b1c1cd89b8954b0e5c1d18b2e93af1084417494d929a275a541c04d00a206e247fc42111fd29ae1d1878094d32c4c1cc8b9894af0e8c1cb8b30949314a4696853312f528961d182fe8dff1adc3fa879b0ec21bfc1a545a78b4e2a9a4ebc9d7050523fe2e5842911fd27c610c873e87b30f6408f49e982361ee24f3cba7072a2e424ebc2f905b10f6635783d893971f9416d49bf88521e524d1cf511f6a055c8044995872a0e745cb4977932a14944bb49998ab21b1a4c4c4b10a1525ce045849d12890c1625c8304928b12cc2ad848101f60f1249dc93b072e0e8c541493b952e0e6453f491390022a7a487c39b074e2a0a47fc695096a212a47bd22700d50dbe347836f0a151c2e16c870b05b5068e43a81a2900b04fc08f4455900a115247ac6970ae643ca471c8e3127214845e548e38a2614b449d48df91be3524299898c91bf14645b048dd8afa37021d7c577075d232e4658d450a422662465c5330a322622454cc0b11230e5c65b488f87420e945d6488d8792034a2e8c4bb0ba1222e04c842e903f04343dc47b18ac2331a318c5370c61078e8e387b1103e078c09c48718a1a04d23f6c55f0fd9219604f856b03691956313865490bf12c42e8429f853e1dfa05fc0bf019e083a25bc5690f9e115425b81b683a33e1483d847520e906de0e881b68cfb0cc433e83b4802f071c00b48518d1617f201bc0e5014d001600280368867001421943ad800a0eb226cc00509b1213e0028cbe80db001403645d1800a17420eac00503a9212e0028e148f2b00143ca4659800a19620edc00503b520be0028e06903700145b64815800a23fa104c00504111dde0028776840700141014727800a1c9a196c0050659034e00280d28fef19ac57f47c78fea0d143a0466588320a4c33286670f8e175a168c52d05a11f36310809f05b9195637287cd0ca91bae1cb806a85a322a437541d183a206e20a2c2d10d65041608281448fdf111c82647dd8ab228ba3ecc51910e11f260a8814b1af91eee22390108f4f156c3e447a58c3e1cea3cbc09f15dd1e4e2b085b88f1f0a4479f47839036217c588478193ae0e9458b47398c52194a1dac56907691cb61368ca68ddb1164376419191ba23da0c6c72d032206347cf472d9ed6062c7ba44c194ae294c2be8a68897f0e5c5934037898212fc01b47198b82075c2dc41278172049c1dc42b58f36))) (q (q (ReplayFast.packedGroup 6 0x2bc4ee8b7f077607bc49843118c3e2e1c10ac215019502be40b8145055200dc34e86b50fea1b5405783111216187c48884378e5208561868660815f05141548037062210dc34e86b50ffa19143fd86e50b02051401b861f05520f542f88407015e27cc41f883b069e0e1a057c0370c3e17c421487190466101c21b869d0d6a1ff432287fb0b0205144808bc510fe1dac05785af08a2070c24b81ef00d2032c10a82912035240601b84370d3a1cb630f85f1080e1ad43fa86d50a1e0eea330c2df010a365c23e4437902e10da188c4fb065208cc0cdc38515c105160a2819b052f0e5c4d5419b874a05120b3c3a51369051640b803705660aa41ea82a31542215442c89a7152a1ae434e87fd0c8a16bc0f481f1028a2a9c0c78a9f11ea2aaa0a2c6b90ffa19140658661028900de40b8907033600dc0b389510c2e0e9444489cd11ea276a0b3c19b006e0aa40b3898083370e8c01bc72d006e205c4878297161e270458183bb062217fc58980f704da066c7bf429790c2205c396890f0d721fec3a3830d062217fc1d389ef052e01c44804311862225b2396c817120e25544bd82a9121e26144a886b90fe61da42ff83bb03ce0e941f589c313a60eac3964985968a27024bdc3a313bd2556487881712aa25ea4c0c38520fd25ee483896d8d721fec3c086e50cb640dc1488f6292ab205c48782a906220e8c0b3c9510f02143435c87fd0c8a1fec37285af03ce0e140b34951902e0e944e743118a1a1ae43fe86450f0225442d78311138207bc480495197fe0c445874937848a2bd249ad02d1ea20a4483248178d2605e430f80390fe105e60bc89de89eb205c1d283a307ce276c1d584f482532bb40944869920214b440ec81d10d124a62948bd4922314bc5ff490d8a6a240648683a507462402486c921074e240a485c52f1779241e2978905920a273c1d189ea920b0e9c1d28b0e91f30f74530450387ba140c54f48e993660f744d840d98d5e00e434840bd8e32036405e82b0814f029c6f687f690f70ee443cc6170c0d201e29483dc8c1b18344038a228c1b0e641cd89da847b08f434840c3810201f405b80c30c1908f611e84b49087264422c896e907b26f456e8087152101260248f3b05163d22418cccf19de116467047179902320c642855318450a4e55d8ac105262ae22a4c16b0a91154e38b85531b4904ce09985330a42294a408caaf125214845a947f7806e198a3f7c5d707d505fe067817e8fbb350c29089968faf0f7467c478f82963c5a218c02f08620f6a1f0c3e10f1e07dc53347bb99ee23d467a478f92d60f84518477f9e5e1d6e3dd900c894312842d141f383e624423a6c64f0cc51cd628687350a2d1d1669b8d350c6a34ea39ecb0119911c664c082d88b07160c699840d0826343a2c1c40f082633ea1f0c1ef03da33920f9c99b03e625aa0dfc6bb133106f61f08b250b0615bc6a9406d8d5601b42fe40ab837a06fc93a80aa865b164c2c8832c846308c42e88de88dc73ef42238fc2846f08dc7de427d8d5609f428546d9806610c2077c0ef07d51aa62b4856b08551a9e8f782fc8a873f6c2a18f1a8a2f2a2428b46658cca36a479b828f204d1996822878f2039184602984308bef10ac1f745f59e7a112482745558aaa3cf22ebc0bd019a0842199c0cd066515563f7904e8a87111c7ee453b8c22155466f451f9b1641da28bc51f0a62145c4c5451f9336147c6a345138c3a1d0a140c0d119d509f63ad828083bf09f40ef450f833611f2278c795103607fa26cc429023a1e9a211c0c5084627a224ac56310de151438c91ae88e714d428e8984889f1f0489e8c551b1235021e2c4b301160fec1e243f790a601b442543bd80c20fdc27886e2877714bc2d790ef21690ede33584ca875314942d743938fee1d121c3c6530b5e16a432d86cb05d2070c8ad4373810201f416e436f8d76263a1a8c5c711ae199456243178b9218d435343038c3e2222177c39718b509d639e8ba881fb187c07e425f8f0e35043bf82ef0e9908162898bcb0a322f3a0e3c5c70bae275426f415f880e057a02ec49500b9062e1a48ac482bf18742f84149876e13d2045c4b306e6022a099c90d0a32242a059c51d12d9005e0638535002d01be1d1806a802f23dc00b806f073a0e545ba406f802e2ddc1cb8c20802f005c1818904802f005c181806f07420e74483406f8606204410283030166005c34e86b30ffa1c7c3f9876900de04cc30f869d0d661fd43b08387135a048c0a483a5174a04440388f028293289c18b89e082670e1c4d6814900e209d426c813302be058478a818b038e3c820a4c9e1067201c413a8a2902661aa478a81c702923c847a08393141901be109869d0d661fcc3b487fb0dca16242c08387135a369412f8339074a0d6c421806f145613a439c80710ca63cac32d8451089e07ac02e83f10db10cae2e58550862f1a7408985430e4a101c11f85f086070c0c10283151c090c0e00b879903121a7435987fb0dca0c0c19582b910f221ec1598bb50e7213d469383bb077a0edc18b83a886570e5c00b87990d3a1acc3fd86e519be31ba181ccdf15ad081600b87988167182400bc0b3040a005a13ac5371ea10816102838704ea0e741d083030bfe27ba181ca2d13ed09d634e86b30fea1e6c1a889e1126a09d40918ba5022206b46ee87dd1751) (ReplayFast.packedGroup 6 0xbfc6818d091a4e1f843f342ff8c561aca167c037002e085430f869300d203f401c8dbf07aa059c0c4869d0d661fd41598339059e101c56885c30b960bfc3a042cf8d3a1acc3fa879b059e0c4217fc69d0d661fec2c483bb09520bfc69c43bb9ad6359418b8d6086231f5c68242cf8d3a1acc3fa879b059e1ff432286d505fe36c426683dd022e35642d483bb19d211f217fcd2d11ea348a167cd6b07ba34e2142c61f0b9e1e5404c848a81fb085407e803684670e5c595421580d20e8c0348215002e0e5c0fd8629166508560b382ff00d107ae6ae8b4a83630e8c91740698d3a01ac0b386b50ff61b940348bc501af337c5e440698d3a059c01b80170362026c03583d50312208434e86b50ffa19143fd85890b021fd436a82b317fe30740f585cb15a2244420385a908a20eec23e857b00e201a406b41b18d3a059c0d841ef94d62f520f5cc1d062e303a04dc61f013506c603586b50ff62bdc0fd86e519bd066e58683991725059e0058036828b239c58740cb859e2e2435980af916e337a01bc0af006e032c19d8167028a17fc154819b136105161d2814483370ca40d84167806e032c40e4145815e00dc065833b05522a740f5881c8197051401b80cb015e17fc19d82850552059c19483a5033626a20b3c14501961ec20a2c0cb015e2a5401b833b055207ac0a240cb8d3a0aa401b80af0676032c0b38c490d661fd436a89df09f202140f583cf153507ae19485ff03630a140cd4167819602bc0b389a70bfe27bc136869d00d614a435987fb0b120de44fb416781961a7405786170d2614a435987f50f36059c54d840d0429059e15480af019600dc19d85290bfe0a1430b81ef0d3a1acc3fd858900d6029c0b383171411059e5e48b1b1826021c13683851ef9032e01b80cb0d3a02bc2ff833b050a0aa41ea85290d661fd43fe86d50f3619141d28167135e26d42068db1099a16bc2d4847d0746045c679416787aa059c1d183a5139e2724206885482cf0ca40b2c5410cc9032e29482a9006e02bc34e86b30fea0e943cd85ff06760a1430b8693037e032c194819b135e103447440cb8746140c20689c8815f02bc4478037015e032c07cc6f317a9032e34e8037015e032c5e289290d6610343fa879b03621332065c0af01960e944f983390d3a1a4c35a87f50f021e6c30f81bf14ba12a43a085c315a2101c29484c681971a7406583a5015e1e045ff872d1789032e34e80af05520f545398a6513e626ec35a85250ff60e8c3c08589019629bc18b8a7a819727cc51f8a650b962b442038900815f00dc05780cb01f207ac1d28b7900d60e9448586930c3e06fc5be84a908b2059c0b28b8283d7281c4ee89fd0f621a4c30f81bf140212a422c816702ca28120b3c5cb15a2101c2948cf0819702bc01b80cb01f3243c5bd40cb819602bc1d28b7f02ce2de429286b90fea1b5418840cb815e27f450185250d72059c06587f50c3e0c3436a8660815f08cc1d28037015e1a7407c40af84661a7435a87f5074a02bc3fd85890f361a4c0f589af147a0e8c6d289c91476187c2e581bf15a228dc20388068c53189c1c286f883d708cc34e839707460e9441089c4815f1a7411980af074a00dc07cca33104220aa057c2330d3a1ad41d287fb0dca02bc51e86530c4e290a057c2330d3a1ad41d283390fe61da41ad87fd0c8a1fec37282a907aa18a441c80af0a4a194c32d85af0b520e1c24d82e901c207ac07c462984661a741d2803705520f541d18629080e20844e78d7310ab0e8c48048218d6a18ae3fa86d512a118a634e86b507460e943fd858905520f5431485cb15a214a4482840d120118a63148a6314da14946bb8a768c5336941cb8a1a84671a7435a87fb0dca01ac4bd806b05520f5434e86b512aa08cc31485530d6a00dc1d38c5912da172c315840715a21034410462b8ffa19143fa879b0daa13340cc819d08fa16bc5de462980d61ff432287fb0dca215442c89a7015e0e9c29286530cb616bc314862b03e207a4898423380d61a7435a87fb0dca08cc4bd83a7073617c430f8b0484672554035869d0d6a1fec372823312f7337c4fb4233880e1ad401b83a70fea1e6c349897b1612187c29481bf046525ee35a83a70fea0e6c36a8951160925b635a87f50daa2f044a88b1292ab00dc34e86b50fea1b545db881d12a3187c21b488f911e2e1a487c3a513fd242e1d38b02920f36c41c3487f872e31c2281c81d074a0e8c0df850290c324cc1cd890290770e941cb89f8902f269c1cd8a96877b125c1de450387ba2732119cbb707ba2eea10ac1bf0a05059e3d8814590c22c0a057c167154100de1548037015e13ec119814503df0ca40cd40af815e205c10a81ef0a5e0e9450141ef842a02bc40b81ef0a5e20ea0f7c215006e02bc40b852f0d3a1ad43fa86d50c3e10dc0f74215842a1ae43fd8581006e187c2f884290e3208cc20380af028a21fc1d28a3e90ff11440658291051e406a41dc3a51471085635c87f50daa00dc30f82a90be2101c0578145102e0f5441d82150d721ff432287fb0b021fd436a82b310fd085610a8c4e907700dc30f85f1080e02bc0a282a905660f5441d89018d721ff432287fb0b021fd436a887f877616a4228847d038601a403883a501ad20ee40b8037015e187c35c87f503de1a7436a843683df0e9453240af902e)) (q (ReplayFast.packedGroup 6 0xc9c194861f0be21dd401b8069002601140778329061a2d644bc8d8d12fd036e214842109e10116349804501b605dc30f865682ef15a4009850d006e05dc1758a890e6a1ef42148421023600e4278417783d6032a06dc045006e03bc30f82d905be036c2e585ff02ed03be4868012808b004c07780450c3e0b7c16c801312f225fc0c18b59035611042f841838676067a022c013008a03be443850d230208841d5856d118625fa022c869002701140098037001606c407781830c3e17c4214842100d201f4166881b047600c4417853f0c0e00e4195423b850a37a4118c1670c0d01a60348606843f15a400f811d036d03be02281b10ad21a4c07e8045041606c42b4800b00262a1c2e081390a6e087c19780ee843f00dc0228013027206c42b4820b0b82076455f869302621364272863b0f2a0b840da84db0a9e21ec0b382a084370e5c1d18922836301140058013061a1a4c0c1861f0be2101c65d809b0916021427281b12466086c1cb8c89194632bc68b8c7a843711ec5e48c031a2e2fda0d8d1090fea1b543cd82cf1a4e0bfa0c1c0450016004c1868af703f6349c093c1b100d501160098037008a172c0bc832715a21dd409380698c3e0b742e58ad10d5a1a4c245803900d208e2093c1790c3e01142e58ad100260c9c3ba82dd064232ec15840ff81fe049a077c3330b45011600981790652181a009c0370d2601142e581830026187c16c8ad10cae02563568cbb247a1ecc2fe4013830600dc02280ef03d617fc2e58693012a086c2f886bd07ce004c1f68167040e21ac10f853f09621cc413e421b806e0114077886b043502560c18037008a03bc0f585ff0d5a172c349886b043617c435e801302ce0254103821f0a7e12c42a887b906be0d8408e80b30ada2cb40fd421f896e047435140958ad21ab42e5869307d60d741e483630129086e2e58693007223fc009816683d715a435685cb0d26471c1058abf23020d741e4836304c2124c35e8095847a203c04a82c481df060c01b804501de17fc2f881eb040315041f741eb8d8a1af42e58693238e082c8c0835d0792203c85e8d9d217615340e4853d044103be0228183006e1ab4349821b01de150449a893a81df32ec0c18693006e0114356821b055e17fc87484070b961ae42a081250fea1ff4187879b0c8a087c077820103ce07ac2f284e483d716bc0f5421f8d5a08ec02787530e6e0d7c2fe421ba1d215948e3820b230236741ae8125229a03bc0278736830700dc02285ff0b9605e430f82d905be05de5688775247a1ab43a985fc825304a43d34167867e09c2059c2310d1e142a009c2af02ee004a022c0cb008a00dc05980db81b6181c30f82df04360b0c0108e0d0145036e30f82df0d2615843f881bf0d0a042c568877508822bfa059c0db0166060c30b821b07d902ce0b380b30307181c30b81670436060c1f5421b8bae437c3a64183806e059c30b8183008a222405383ab043e14fc100843b0c1a086c15d421f86ca0d9c1d586170d2612c4283821f10f61a143638c510045087e26b864c830709843f782ac82cf011430b877a82172b9422584b10a6e0f62080c7fb0dca02a615e8af6808b032c05480450c0e187c16c833b0586037e2eb82b081b711bc3068d771349011630380a90a820f54328833b055e011443b83ee808b048c2ea8201124a3dac7d28fa91f5a011410f82e301b60c743ac87570da647240c18250815302a4065c00b0c0d02ce3c084f513bd02a643c80cb0772173c05482d90f66198c30340a981be032c01b83b90b9e0abc0918167003e02a4059867f0216455c2c9810082cf032c0918607077217342e780a700ae21ac6f440cb8196181a06fc693037d02ce1ea853d0165032e30b800b1c1a1dd427c800b0c2e1a4c20381fb22121fd43cd850313bd02ce10089251f5a3c2c7d28fa901be0a44126839704f101a626986c680bb14d40594037806e0174034861f0ad21a4c59b405d80ba0a8c152805d0546059c3058aef00d2187c01b801707aa06246cb86b90fea1fec3fe879b0dca191406583971846228c61488a5120d0a8e01b86930aca03f4034cb1d00bb00dc02e806900160a8a17fc06b08fa0e5c63b42a38b4e1a7435a87fb0dca0a8a167ca4908fa0c42151c2cf072e01ac55582a302910b3e5638cdf15990af615e83970746295c3418b32857b01ac3418a68842b13cc4eb4069806e1594349806901fb187c4c140699276017601b806900ba03f410a82bd0a5e09ba10ac03700ba059c0348215057b00e43d242158d3a1acc3fd86e507462bdc1cb8b3319be2ce207ec037002e01740b3806906721a741058abf070a0fa48e3813507560bec286853704321acc1d187a50fe62a1c3b4884f06b215b4461887c80bb01a401b8693042a187c02e80391b7e0af202ec21502ce01a417f8ad10b9601741cb871680bb1a7435987f500d20ce410a82ff15a2170c3a085cb0d26187c07e803700720b3c6df84a9079e017468185531a01017625684ab0d3a0ce435987f30ed20d6c3fe86450ff61b943fa879b0daa1d841dd841b098a0d2c12085af0cb6194c2d4878903861b2c02e43cf9aae154c6aa43bb899a0d241c2902885ff0b3c07e8037042a187c349869d007236fc0b386b30fea1b5430f82ff086e1eec67e42ff880e1acc3fa913d0f36187c26383dd0cd6) (q (ReplayFast.packedGroup 6 0x25611d85d5012a06d407a8609013e0ca427c818f184a08b410f825c8293176412491f881eb06d404a80f5024f00e42c640f58476078c10582970fea1f0407a840718aa049a07ac0950476078c10582970fe642dc3fa81b501ea00ec0a440f583c608ec0d480950ad612340da823b012a15ac0f1820b052e1fd43f990b7029212c41c7829d023621ac34a86bd01ea23ac1d682bf03aa1bec4c486230ada150c21a855509d60d4c18e41498f8209bc11a81fb158a072c17f828102922d3a140c74b0396336a0f1c1b5012a0a040f142bf875607ec0e583cd024e189c3a54281965e163211ac06b07462d945998b551642165c46741e383c6049a0eac2350d2106d611d80950ad6075404f81b505020f8c9018c250f2e1e34180822d057e1dc2140c1d50baa0a0214bd2110d721ad434e82e085030e145748608844f06cc21941b5847602540ea813d013e15ac0da83290f220c0461241d583aa049c113828103f62bdc0e582ff02922c72140c1d5044e025430c823b03aa15ac1c285411d6a14120f1c1fb03562bda0eac23b070a078a0d9c0350b35025604a813d8baa1822023d255008e06ca04ac23b0baa010419587ff0652025414b828111b2075409e431d863a2e22195c25900810b861708c5284770aa411d832785260a92190c623089d0c761d18b22847709cc0bc92110ff608ec310865508de484413981790476188413e87fa86231c3c2f542ffa4221fec3728cdf1669072e90887f50f820e8c03585c7158a2b2434b862703950bae1c28ae885c314cc4a742cf8aee2942156c413100d00ce01982ac84770b84167823a85c70e5c50742e1847a0b3e16783a5059e0e6c162823f05c2431c2e3806a85c31a745ba42cf858a08fc170883b0d3a0b3a170c9dd0d3a0b1411f82cf8d6a1fd43e082ba817b02f417642c98832132a162c04105510af62f68604855f0abc430426f90220e8c575414584de0512158c55b0789022e2ad808a82cf174c0b342ad805e1742101c56504050a8619489ca852f081c150423184620b2213bc135102d07161cd89a682cb23640bc4135874a0a5a020c135000e01040b288911c0609241cb9233195e171c12d853312c5059602081351c06071409a8165008209241cb923312c6171c623825b021a2b942908c94838b0ab40b28041026a09dc1cb8c89083221c40e242ad808204d4149c3a504ff0e5c5114165808204d40038890808309fc020822102ca0a1601c817a82cb05940208221026a0a1490887f50f821a5c14982c505610a4e90887f50d2e030c1cb82930b5a320a0b2c221026a01040038165055a15d20b2c221008204d414284fb0652001c4bb8575247a0592020c041026a001c11892110ffa19143fd85810fea1b543e083a5072e10ec0ec8a0e85630e5c1494041a4221fd43e08135000e010411882b1057a0b161cb8249158a31da15ed2110ff61b9456d8cdf15b10ac690887fb0dca1fd41d282b1057a337c4dc42bd8f82092415dc40f0bb90ac634b89bb0b5a29ca061c7c1018508ee1cb83a5141d010609a82210c3608ec020877b0d2e254c43f852d02260e5c37f82491571010611d8221026a0ca430d82bb0e7e063c1588585156201041d2845913650aee1fa82d1055f0e94234423b826a001c118c397074a286209ac23b000e302c5e481351806252c29982310d710ab619484fb055e05ea09ac2bb0476001c6058bc900d6252c1688bd9055a1a6c5f4853702690aee11d82a5854a27da158c61b065213ec39f82afa47a1a9c05a42ad881e235a152c39b17410a8e3ee85190a66261a11dc23b04ff001c304423b844208ec13f806a85430e141f64285865246041d58d1b118509fe90887fb0c3609f619488290bd509364148880847b278c1cd8b8c8477088400392110ff61b9411e8bbf049a08ec0358cdf180e186c194818f02f62fb42c28a5a849b001c5df92110ff616045e8824d150a2a8c4a08279881a0d3a126c23b000e48443fa879b041609346038271835601aa126c20b000e2efc5e88aa306521e44097842b0a520d941b18941081a01c458f878f099908f611e92110ff61b94110800717f208ec1268c0704c3337c035424d970248443f990b7065213ec04a83ab0602230c22b917d0ada2fb43f68bde847b0884003823b047a301c314806a847b082c09e423b800e0b22110c1fb044208ec49d83a324221fd43e0839704922b14599423b844208ec49d92110fea1f0456a806a83b317140ec423b96124844118c7f50f8204b6096806a8443001c58841eb8746077e1cc8ba083b314bc2d4840f025a15cc2bb847708c61132065c249162d030e20c8392812b0e141f34007806e004c03480cb0b962b442ff80c3000e13cc210881b0d5a172c1c4821903be23fa003c0690b96032c568861f0bfe004c01b8cbb0d5a0bb402780950e320b640498335000e09fc2fe41b1872e21420cfc6930d762a342598669088a23fa0c1c6bb151a12cc4254177827e04ea065c013057101a6065806882c70e545d1413395d60e9409940bd809602f2077c51d0a6a2632034c0130551011634581630f71004e009850d006e0114077800b026a05dc30f85f1110e10a4210806900fa0b344178031047505de009850d008a03bc0058135006e07644ba856905d62a2439a87bd0852108408d882f0f2a08c2077c04501de) (ReplayFast.packedGroup 6 0x185c349801d005e00e4363873f0b620a2a009c00b016e0204150807d003a00b412b801311de235447e8867113e213449b8872814b02fc0878121001602942ff836701ee411c2f9907681ef17fc01b861701ee0be40858216824317fc052810f00720d9c01b856d009210fc51785610b621d142889078814b0e2405f810f0c2e17fc1b38693007236fc19480a50e79043e01c8037000e17a451785b107dd02fe311831a814b1afc31a839b14e901260528d4e806f158c326401b8c2e1a4c13d810f071200dc2f4864d0aca15642b085b701c6185c2d980490cc617fc00d810f01ce02fc107812322c21bc40e981d102aa0dd400b896e821f19342db85b3009215940b240a58b92043c6a980a50c6a30da087c69f0d4a354a01bc1ef248607bc34981d922c2039c01b800b041e075c0e9861704321b1c39f85b705ce048c2a5810f02aa13bc6db897c806f00dc10586170d26086436380690e7e0b9c090854b1f6500de0f783e30d26185c0df83290416039c2ff83b900361a142e6865f0efa01a439f859d08b61fdc01b81230a9608dc2778d1483df185c33181d98c9a16dc2d9804882871a4c0a141a78ebe2a54540824b156505f61608af316d60914605413184760f3a07ec56b0c4205f2065cac9183a48443fa879b0c12032c5ea80050a5207bc2068bc5072611ba002c6090d2600145ff8b0b037e187c58b40338a1e16ba002c0cb17aa149430480fd000e169457b86b90fea44f444b825304aa001403586bb0d2611bc0988235183a0ebc5f281d90ada36ec2298827181e00cc0d3846483b3032c5ea85251bd5060e2ae861d0d761f2a07ec46f07fa1822065c46f0196301c2b4869501fa2bda065c18317fe032c5e289470a661ae43fa87fb0ffa1f0436a85810c8a076460e421591ae01aa0c1c1830a6a251a0c1c0cb042a2fcc1f480070802102c46d86bb0ac21a542e58183131e4462205c21517e6307488487f5227a1fcc85b8c0f081611c444d806a8817114c413806a8803307410a8bf30b162f945c38b9d0dd2251a1f4cdcf183a1a5c60380cb07d108560658c1d0d2e0854603879907d301045ad806a842b032c0038c1d112e44243fd87f30e8e42dc237840117622bec12983e917ca18c429b85e30429100606580070d2e224c44a806b0afe2b24105856107aa08fc159898f154e000c14a829902de0eb417280e10eb9032e23780cb18390ff61c98ac887d31fcc85b88dd1739032e90887f5227a1f0434b806b07d2301c562835101950fa61c98af684bf189c4f240eb882e102c2038567129618642e3882307d200ec0258949242212143fa913d090e114c413894302b2240c08f83a7073603ac12f41a5809603ec0d2811e87d314fc1f743d98c32198a1e9c921073224ca1e7c92b1282091448c42e78ac6159416241018d32040435a42e3933e34dc0888a7484df0b8c4f141e583ca0b9c3aa4205840a09ba1e4c5410ad219f21e2c04b21c905f604f817c87771a4c49643b7a2c60f9a1dac03900d10eb6055816e872715ac1c7c61f09250d9e1b38cbc86d7176c31f83b682d3082c2b284f9150605a21b3c39718210d963508627136d0a8e18483d2822b4144836828f1ec501262dc856510de0124162879302290a2e21683ee80931e4c4378049022b0fbc2f4842a8093012443787930bed01264378793067617fc69885b90aca1b142df865f07de110409082df05460d9408a8aa913ea2c643328049010e112477e4115822a2b7c4de883d153104561518665048a17d408a828b1f550d9656e8bc7048a2d22087c1230b2a043c7da43358f5a0cd43d588f316310cd657887ab16d10c8611f804085470dac81b419595260652143c00b02f108d612a82531bd1089e6e48aa881c7038c3f24221846a26845d68245167505660d486ad0235049e02a804f05d9046e0ac861b0236049c2b4869504421ae43fa87c1044e101c1fe8330844f177462a823f00d601041ce824915a5088630d85690d2a14344b483b50f7a1a1c2038dbf11be20dc1514159824e175412c82208237089c26a85d5024e046c1c484db06a9046e08d869502b1089e1f786950236134409385d502b20e2428f415980821ffc01c822682a7158c30c83210cc501a634980688177033405d414f89ce27440a9814f02b23c320a9c9d102a63c0205dc0bb066903de07b82870cc5007e00f86d880d31874860406780ce01a21acc35906c906360c68fe3031a255c7cd43658c3e0bb202bc05707710d8e27683e8859f15cc16741778d5e206c0bb8de886b7187c12a84290be10d6630f85cf04a60ee21a9c68b09e612d21a7cb27167d0a0e2b9910321fd085e30b801b042e0a0a199cbf513ea2c645e38b9f00d637bc2a44243880e090a197c4b30d761a5446d892e863b15dc180c5a90ff21b72022c9bf0089015e02b879485ff107c213881a822b2d3408a89d8848f092448f4097812e03a2065c24701962a3a123c24704962a9a170c9131002091c586423b84762454124892085af1b8c78442bf8802116a14ec413176d0a5e2958db085131c0c5cf83a514410a061408b1907322e7a140c3a30c7109be600828917ad08ee1258daa846b1754390422d8cba01aa10fc08100fa0b6a0f1c099043d0756313844e8397007421840cf819a033c32741b581020b5a0d4c095002d03d62a088871d65))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c85d41d1858a0a220e6c14106da0d841b141c7858a084c1c481ad208e400c7fc8f2b200a3dcc146847515b906b61f081f2830304fc35786cd0e0905ce2e6832282d717bc16d41658226020a0b0d22d07d904ce27484c10aee0582084c3a5135503ee124841906961d8c3b2855706d503be1cb8c8c814f00b41cb8082811b117424040618c360ca409783b7030208643a1405d951225cc02e80ef006e059202ec97300c20acc0f08a890ac201742e381a9069a029c286808d0d2e48443138d8d142e1fd43f983cd0f8244f40e381cf07ae08a43f3408d8e92148434d805913261ad486384af0f8d018603083a3124d018629a806080bb171c0f0850d00ba232c07d856902b2237c0469211090a1fd43f987c1038e0d1457540fb826601762e381e10a1a158402e8d510d6a431c3fa87f30f82071c1a2812a80bb029c02e88d70d2e03ba02ec50d080e1254207805c814f07844b9816b0a1a2a343e78669080e0ac407d853501de1a5c46b84730212108411a80a7124d05ae4b981e10a1a12cc3348825080e03bc41b847282cb1c04009847282c315bc53040c7958a01aa041c96312ba25840b0913d0f821a5c0b28ac5047e020c15783510082031a0b2c16b055e002c0b2416b805a0e5c4ad4165805a00dc1cb895e82c31a5c377415588da0dfa084c109000d051e34e8d10820710343d740a582060292095c0cb183502ce35580b2822314c413c410f8e6a221a07bc0f70029042e2f4871309f103de1cb80d2802b30043bc810b01ee00545fc40f781ee2ffc3bc81450e1e00e40a2877901ee2ffc600898f021e001c27c851309060802087c93f1802042c29a8bfb0d321acc3fa913d0bd208040858bfb028a03dc5ff818f0a262fac5de806b0b922ad2085c0f717fe17fc600877901ee2ffc60192110ff60514194861b17f20c4403540f79802194460192110ff61b941308bfe802b2fec06983f910ae005420380f7039a17540c840f79802300c90887f50f822ef4600840f0642177200ac015180103c635c8643097d03ae1e4821281a732b407886b908761fec37280d3001632ac0758cae81e332b429a895881a725646568535194a034c5ca86b90fea1f043cd80f10ace2b0412485dd188e10e4203810d0cf903c67098413052d03ae66f8ca881a732b463a8b95194a103c45c86b90fea1f042ee8249158102de3588006814f0e8c016408786422b12041c21b005b2524041802d128d020e4a480591282004c2ff894318da1fcc85b8083129609941ab806a810724fc03580611282021c4a580831292150434b86b70ff61fcc2c490b70bfe250c48b863506f222ac13688810ada24c4424893c810f252c03585ff1292002c4a189030c6a13ac1d385731242063c49e4083929201642978941002624fa030c94900b3031c03585c7005a251c4a5869707a6484424288d70c360ca43fa823f05be01040a9883301d624e2024c06b006f02bc908402d806e1fec372802c806f48444a5402d80d6337c4a5401b841609c2009c6930c2e06fc0058273001600dc04180b70bfe012400d801307360e9402c8b990fea20b200ec02d003a1f7a02cc79b078208f45c9840d014d004e04180b70bfe00dc00580131466291c52286ed149d004e00580370106004c05b85ff0092006c02c863f0ffa48445388637221d0166003823f010e10341f88061108a290c4708a37135e28ec31a84a90a5210fc21e910f082a111c2e490ff2236016451a87f50ff61ff41d581cf0e821d1c2c4871f066e03c418b837913fa098c13582670d5e0dfc22f8299121204ac0708160810f034c043863711f1034e4038a58810f172431a80a70a52443c88d87f5227a183c1c58a14810702dc2ff8049006e006c1b380f70016021c53a8a41149a297c041840d104e1f443ce80a6810f043c07b80b70bfe0d9c0438adf15ce2bf4206891d0222051a043c10f01ee002c2ff80b7006e042c3c58121010e349422c897d0a96048c06940878bfe02dc1b380f7021e0484206800b0a96021c0a3c4590596229c41341218a4e01aa085c1211a6e33bc206899f05c614ac038810a82430d9c1d0883119c2335c41387d112d61e7429581ac821f00dc68e410b83da191a07bc00b14fa0e9460f40d380e23c1a053c3dd0a1a16fa040c38506ba494a009c049003616fc05b853d00261abc1c29076802702dc29e80a70092142c26e80370d260c2c15f801b189a048c00980070a963f047828f9d1f2a054404040138bd2147c185853d097a12ec34982bf0712004c11a8178814f029c05b80490036313409140a7816e14f418585ff009200dc00d86170d2636fc07b8007058e0cec08583850712034c32482c3002613f405385df00ad042e2a58fb081ef0c2c34985e90bc213f428f80d386c20e1205bc04900361d42052c361028d021e1d28bf4810729d452f845914810206421899e8093020c2ff80cf0102029401b856d021e0d9c024843f2149020e04084a101062364087800b0ded020e08785ff06ce029401b80810c2e002c05380b70ada19d419980870b920e5c6498ca1010631e205bc081094217fc0674081810202dc19685ff0036185c1f581730cc5021e6898d67198229d45b7808702d63dc205bc081158616442c98617041202dc05fc5ff1c1902de2c885930412002c01b861701a6138459f4081806e) (ReplayFast.packedGroup 6 0x2c602283bc8147011409b409d808a07e204cc0450161024602286d0811f01143ae408d808a44c2040c53f001a150203ec419049203ec336866f0bb61c24164407b99ce2d0466c4079881e0a7203bc4d70a3d01d6397806a80db01840cd406797e60e5c64f4061874608ca02bc73317ed01562718423016d014e2ae826880a34464064808c809b172431286de809707a42bd85aa808b011402592110099013e02e86b88097014c02587f500a2013a025c6930fea1ea403b807b00aa0e5c349812b00261fd41cb801500ea1ea403b807b11421e84025888280ab22fc46386170026034c3d088b109ca1f52028d13d0f0e0142029c05302ea0462029c04d008a01ec03c847f2421014637588ba809f22d41cb8884809b0134463404b89ca012a026c3971141012e1cd883e808b22741cb88c4800b07ac1cf800500820acc2ea8258800b00141598178800b48443f990b7074601141598145000a0e645c9888100d60adc31a8b9d02b22cf2002c3a3008a0cf400282b700d501161598145097e1494078403b8d2a03d2017c3c71119008e01c817b0326187c3044021a4b20b7a006c021047e009c00686af09621a5401c81ff045e008c225805500a2203402683b10f721b1401786090652458c38580df0f2100be28685c30dee096c423402389621a5401c80270d5e1c8c010c039004e18f4017800d09621a544298021004e008c16e82d9007a2c5401d888b0f7100f6194860880470dcc017800d03fe17e42588695088a009c022885f00460bdc23686af06fe0ddc0a0803d0165008e006802115ca1abc16f804f0132027404882c508da0dfc86983eb00450116357813f02a900be01386048043008430d80270c11008e0d6877e80430084357803909621a546ca850680430dcc013800d0d5e12c434a813f0042014c01c8711085e37a411c87cd00450086010811d008a00bc1c483290be100be09f8021023a12c46b184ff008a246c1b48373004e003415982df078a069401781a106160c4c17e91b1011e02d40b783ad092e0bc48c591ef01a900be34a802e808b04fc1b98027001a12c434a8219005f0fdc3024021900a0084017403b858a1bda017c04b05d9009e006802703fe00ec30f837300ae04fc06d85cd09e2112c022802f123605042e782ed012208441c487910be1015e006802703fe18bc02b84d7131d015e00684b1004e050c0ff803b0c3e00bc2e786af071225342f8815509f500ee00680270bc207fa017c00d004e07fc2e685cf0962050c30f86af0d2a04ec09f802f0ac2159c2b4855b080600ec0bb80db046a0d6c4a68057009601840e34057801a009c0ff85cf0962050c2e686950d5e04ec09f802f0ac200ec0bb835b046a036c2b481410c3e019c02b8091042204bc0d690068077187c1b985e30a3d00be4c78027801a12c434a868501b1008e0c0811e801b1a3403e802f0c3e13cc01d83410d12028c303800d108213c40b9888900d90036017807d0d1a187c1dc80a30c0e17b4279823f007618c40138341066e1a2425884e9004615a43dc8707021e0434278817308a601b40068081017a0d2c3b186e50ae2337c29340bd80d600b40958aa9173e01c428f853b1eae0d741c5817081031ae43fa8761069601ac12f8004801b0cdc67186b90fea1fec3b086e50696147c3bf801500d600b4002836106be0d740fa87390a861554006843480db3664378849f00d9008e017807d0d1a028c279803b0c62009c1a084b10252047c0c283b10662143404080bd0045020604083ec817b0c344b880bd0d721fec372865b08dd02f60c68a791482299c53a821d14bd028e0178027011204bc1ae87908113002c154402f807600bc34480ea805f0cfc044823f04ba00bc28680c100fa18c401380a306ba02ce1c487910c11022603e833f09620224198863d0179022603e81290c620b14013833f0d8a02f417683b101120b3407280a307120a8430440a3a00e06b4097860881131b1403e8631004e0cfc34486af09621a5438586e708da1ecc06680d107d6008c2cf838915f100ee03e802706820cfc34684b10ace18841ed80e3007637a408f832310ca119c0ad407d81660cfc1a080e700fa37a434480db03661074304808902f6028a075c17b0c11039e0738609067e187c2f482ec81cf0cfc0d785e9067e06bc059825c818308c447282728167009c19f80e300a6015402781270d8a06e40e8402781660cfc01380e3005e112c34684f30c36049c07381af00a203ac19480c081cf012c048809901d6175c2f782a081c712c4310809d084a014417640b3804e1a342798608805f12c422a86c50ad2049c1d8846b0179009e1a086890d5e2c5401780b30a6e18c42b080db004e0d52059c0b3044602cc071861b005e34f430f80e70c961804036c341063e01b2073c0e30c3e0cfc2f780b3005e34f40eb8777102a1bf2071c0b30d121cec10940b38d122c5419f80b301c61cec2eb85ef04ba1c62071c61b01661822060c33f0d121abc25886950e761c2c2eb86e6816700bc3448b1506821a3430f87a501b60ee407180b307ca175c0b540b38d1a187c01783410d12036c1dc8b150f4a038c19f8695076e039c194859d039a02cc303402f8d12030401781950c3e1e94230821e832b00bc0ca8a0b0c1100be0178689162a2b943188561131e33b20adc34102b6)) (q (ReplayFast.packedGroup 6 0x1fcc85b8783007f005460589c7001e0ca430d824d09ca007a015c5810221007e015801f04e900ae1ca839d1725007e015801f0bda1754302401f80920114405802b012a013c3fa87c1003e00fc020823f158a35946af8d0302b2030c690403f807e202c0158095009e1fd489e87c100ae1a5c00f835100e9012601f8045101600ac04a804f0fea44f43e080570d2e007c5f78bf302b22f3402c82d117760d44035403f901600ac01f8094808b194409e802a807f013c3fa87c105c22b1447d80c6806b1a5c35a87f3216e0c1c3fe86450ed21fec37287f50ec214bc39286530e521dac2d786330d9215dc0a380ed02960272015c02b00da00d40228397007d0116405804900ad00fe405805724221fec37280350c3e007c022803f04c10116007820b1b7e06ac4ce403f9016015c90887fb0dca00d401f8cdf1aad00fe01a880b00ae48443fd86e519be23b43fe8645003e0e4c003823f0d2e0f540c480231a42140406286fe806b0074033402b99320e5c5f6401f803e0e5c386401f942a0e945c9401183ea16ba007c00f1b3e112476d400f9b3e003c00886930d2a10ac766400f801e3b34008c4471db5003e76d86930d2a007c36086c3039600444b3802b1dd602442da83d91c9200fc1ff8ee3006a12440228e65001e054492f8e0e808b1a4c0d9400f9c9200ac750896500b600444b386510522003c02286f51d8a1b84393830900e6025c1558e8e807f39240158ea100221a4c34a83fb0fb618444668dc301d2379c732872702ae065c01f8ec481231a542a08eea8023367c04880bb014213a47758edb1dde125c757802b1d42259436186930d2a111c2a08ecd0b7a007c0c3891b1cf63b1414782e5039e0af4008409181761a5404840bb8d8614342dc8695110d00ae6cf802b0d2a3b6c22480918a7a3baa01dccc9198a189c660402b8056033434986770df6197c304402b81a202ec1ea80cd0cf619e42fd80a700760dec06c831901820f7c01580911be205346e886930d2a110c3ad40918d2a03740ab81511b96382470b8e010246126417a81c103120244395881903f900ae066867906f6028405d86c30d261a546c08d870f92048c0158609065a1502060c0d51bf900ee06880bb0d260da401d8e59007a096201dc0d106d202ec06685fb0d2608fc01e860900760cd419580cf018103661f283e30f7d03461c28eae8177034405d887512cd02ee05d83810d26096472c8221034e0f440be83b31d5102ee0d180ba81a319cc33d80d105f60be46f240d192ce21d487d869304b21b0c1c488f10e3638f411080d1026103566c981511c7903460a8815d03ee37f4759819109fe16f2067c69306d20dc427f8e591d763aa475b86c902f9033634986048067103406684cd0f3e1e6c2c387b7006503360cc819d0b5e1f1423e40c9895215cc12183dc818b044c05940bf81ee265428d822b017b03541ce82ee814b17a428f408f85a60102045c095046101462ad84b322320324028817f0115022609984c1059e2952030c01d011100b6154801d8026187c349801d001600b430f8329017d00b601c86c7021602041f7401d8c3e0ca433185ff019e0a8c175401b85ca023a00cc0ef17c1000e00c8003036200641cb8019003a006c001804f0ffa0e4c30e8693074612fc59481fb0af20f2c069401b8006006402787f50f360e5c0168c71003631ca016c019009e1fd43b08007047e0e5c001879b00c20d2c05285ff005902961cb80a5015f0e5c0b240a5809e1fec372805280c3006402787f5072e000c3fd86e50f3619bc2ff802d068e1324029cc8919be320a016cc851af6324200ec0030032013c3fa879b072e21441e0858f0037129c4688082800700740bc8019072e007400d80030ac2156c06983a50b1e1f6450a401b809e1fd43d480c5115e22f445988ad100615f446440038b9602dc129801d047e0064356804f0fea1d841a9801b0d121aec001804f072e01743fd874702120a54131804f072e1fcc1d28a13142a1b3c511401d805a002c2e580b70032013c1cb87fb0dca007412983530bd2026c565401b8b961a4c35688ff00361a4200ec01d0e3a2302016c0190bfe013c2e580b7072e1ab43f990b7065e0e8c0308b2916662cd41b281fa80371a3c19b886d066100662ff80cb0032006c5f48bb51556147418a401b80d617fc06580af009d006606c8019003615841c7801b019a01ac0bc820b0355006e2e58019016e1ab402787fd0c8a0054575801b065e2d0c2d4401b802a2bac02787fd0c8a16a400c8015168602040cf401980360064016853920fd00b600d853900320c3c2e580d10c3a00b42ff801b002a14e400c86ad009e1ff432280a500a6053c1dd80bc814b172c34986ad06d20294082880f080a1a02029c69303ce16ac0298b4281ab058c5c640d1809e1fd43cd80d501a203662ff80ca81a31fec3728260803703440fd80d102f2004c065801b057103461da80130196013c3f990b70fea1e6c06880d501b62ee406c8bba81b7013c3fa879b076a034406a801301961fcc85b80db17962f6c471837c81b703646bd8bcc81b30d9403540d597d22f646bd8bc881a315641b740698d7601a2066c1df1635013e02780cd001a48440fd40cda42225fc35c40c195c621bc208832d041a0f6439383e6817b1a4c07f4045808a0792059c045070d) (ReplayFast.packedGroup 6 0x960028995000a00940078b10804b00cc0148025009e1fcc85b861b000a0ca403680f7003e09344544029800a2c42012c0051329004600280290aea00a409a81890052009401a852f009e1fec3fe86e50c8a0e5c42d800b0b4e0e8c1ce8011016500a601488170016169c55592110ff61b9466f91fa805300145514025956e009400a893b152e003c0e24025956e0e5c49d8135001e034a00dc52504be07ea002c0290352013c3fa87c10036001401882c4800b06a402787f50f8200a415d801b047e01040028025047e06d418681a9008e186c02787fb0dca196c3cc4025807a009411f8005008e186c25981a9009e1fd489e801f0052175402188f70b8e2ab414d81e30c06059c25a4047807a1a1c39d8024807b17540198047007a013c3fa87c1005204b41248ab6808f013c3fa87c10bba101c0128ac5007a031c2ec881f05e500f600d80410052013c3fa87c1006308fc15d4029808e025402787f50f82006c020823f158a00c2012c1a9007a00a401282d1010500960128047803602f2021c01b008100a601e8029009e1fcc85b87f5227a006c02180470d2e01e403d8395199a1fac1c5840880f70e546654079809e1fd420c80c30429011e02192230086006c02787f50f82175462a839500f5010e375804f0fea1f0400d80868053013c3fa87c1005208fc562802511ed00f6012851a8053001400d82c5004a00f42518028807b006c01285d5017d00c63758c76804b013c3fa801b008208fc28a8079072e2d7200dc01b0352013c3fa8005004a00c41cb8023007a320c2098514806300c4012920b0035009600d83a50352013c3fa913d0b8e00143e08ac5047e315420386db18ae00940218a11001a284a021c3970035009600d81a9009e1fd489e87c1000a00c402380250b8e31545628407047e1b6c13f4025803606a402787f5029206a402787f50f360e0c012801b021a010a023c1a9009e1fd43cd8383004a006c3e08047021a062c021c397190600f402187a6808f00c40d4804f0fea1e6c1c1869b004a157400d913d0f82001431085d9072e00f41a881d5143e063c1fa4031874a006a012c01b072e006c0d4804f0fea009408685d904920014045800d157a00c4012810d0352006c02787f50b8e176400f87f30d3612bc0234031803606a402787f5004a043401e85d8804b06a402787f500361f040188249011a006c01882490116009456385c7003609240d48005001a2af4252801b0352013c3f9869b008f0d1426f4031800a06a402787f50036022c01887c1008d00c62b38621013e023c0db848d0062101c176823f0a29023e04f85670f82188408685d9091a101c62a803c811b101c62a8ac6811706a402787f50f36007c156801b227a1f040028c8319121a5c1a883f4808f2b141394043880e145201ec249158d006e0d4804f0ff60014310806b003609f40d4806b000a18840658b5f009e01ac00287f50f82315420380c7047e44f42e386db0549006e0d4804f0fea1f04063823f227a01ac00285c718aa101c36d82a8800b001403783f3000b0ae404a804f0fea1f042ea8ac502fa0ae404a804f0fea1f04562823f18aa101c09e913d008200f400283a315aa006c2a2403d807a007c15c8095009e1fd43e08ac5027a1fcc85b87a90baa21741cd8043008e03dc1cb88810c2a29fc41a838d02b2151c1234047827a0ae404a804f0fea1f04562823f0082186462a84070ad60f6c3f4808b007a054c09c8545064a436424e81dd0406046c38a403d827a0ae404a804f0fea1f04562823f008218640368178805f0f0c00f401b88a60a7c54b400f81361594046808f01262afc10582b307aa0e1401e918102c2011c017848f0036003c304401b8c1205bc05580b505fa06ec32880e10035023e2b291c704320b5401f408d82d21822045c619007d01d63108563007d00462d486530cb6126c1748010801f003c4044073801e06fa036c00f09c900a6007802880d3003c3c64067801e0722030c00f03b501660078dbe80af003c3484055944622ac50d4049881a11da022c113056a1bfa01ac385006a0294019403f801e1b1a01ac033000e00d402a8033000e00d41c9803f008a057c4ba86b90fea12fc3fe86450ff61b942c0879b098e199c0fd814515ee1dac1d486530cb611346bb857b0c6603840584045801e001c30e83ca806b00cc0038035015a00fc30340358066001c0228529007e18742f88407006a1ae43fa879b07ba007c3fe8645009213342378057074a06642d7801480af1ae43fd86e50ca6189c14989f6809301a400340458066001c02283b512e9011601f80f9006600fc003861d0be2101c01a825f0ce22f6201ac06b099e234c35a87f30ed21fec2c087f50f36001c29483a514e6281c53b89b906720ed4531829721d6131c2668035095a12ac08b845104820a34051403f80660a1c0308033802e025401f8aa5006500fe045803f012a0e143da80230a8241fa008c5a90b5e00440e1808c807f022c01f80450aca082c024810d0eda023c8c083ab0bce230a024c08b007e48443fa8761008a00cc04a839718560c843924045801e00e43c6403f806602544484033801e025430480330116271c01c80288067003c60592110fe642dc00a852f007e27b402283290c36093400f86bb031e1b1c5e8855d00662efa022cc0b2422))) (q (q (ReplayFast.packedGroup 5 0x14e1cd801a800300043b940518002018a027c0011b9100ee000803a809700042b840478002089a022c00106cd010e0008334808300043a7403d80020a0201bc001051100d600081bc806700042c140318002152a016c001113d00ae000889880530004649402780022f9a012c001178d006e0008b9e803300045eb401780023322009c00118f100460008c868017000460f4009800227d2003c001155100160008ade80070484000c0130036001400085cb016e00d400180270d5a0cbc07b801f03f614bc47a40018036001400083030036000400481fa80030014000800b003e00d4002801b002603dc3ec8031072e0e8c003802702022cc2003c01919220e4464a40018002006c0028303000200140088183000d004600d800503060142000c327003e009401a804f0ffa19143f990b7069a006c00b83d50026001400881790566009c02e80f70c2a22043e986cb00960bd4000402582f200d402787f3216e006c00b8013000a0074013808909d608b41cb80551439006e01a801b064e00a400d804f0ff61b942378cdf04e5006e0098029000a0044016802b097e009400d8014804b00140088013005200b4015804f0fea12fc019823f000e18740fd87fb0dca1ea43cd8245028a0d241cb80c9015213dc594801f0b9600940334033809e1fd407b801b072e0114041401b8256006c035402b809e1fec37287f50726001c11f80f7014e00cc095806b006e00ac06b403799be3752019c397008a014c5a84031809e1fec372812b00d6194c66f8dac805b004c4ba40258abe004c03f80050c3a0e4c17f85f109c60092014c017000a00741434017802e00140058017000a00b415c40178f32005c02787fb0dca00a40358cdf0a1100a600b804f0ff61b942848cdf244d004e0148013064e004c00785088053004c0fd40258bc2181c545911900c2000a009c02502f200140128013006200a413940318b76032a014c0050026009430f8029076a001c01882531b1a189c0d5830d069e1ecc0b6873f078100c690887f500e6007c89e869708de09cc6c6862703560c341a782af05361684864826e80530aa4012c005002600940078799001e00dc47b4025804a48443fd86e5002200a466f83f2805312240374025800a004c51280ca801300240c180048013156c35d8005131e001400392110ff61b94004800b065e00d435680a8801300140288006800b00940028230800307c490887fb0e8e00141d2839b077e1dbc94386d30132017c02d80010012094414a4025800a0094035839719610096012802924221fec372800500620e5c66f8cb2806348443fd86e519be04aa014c0051151) (ReplayFast.packedGroup 4 0x21420383588037130c05381250a82044c7e340198012050a00ac037004600f2006c0510492001c021400b8abe007a004c4b9003d0016002804a800f001c002812a800f204c004800b00360074002803700820e6c1ca812b001e0054003804500460064127800f002a008c00683010ada36ec229804d0005003600a8027040a0c72003c00700460062003c0070b9604ac012800f0abe1aec30f802d098600ac36a879b00620c140068c59081a012423e84cd08a60214086876713f635a432c8107040e008416d83430102019408a4031802a040c013402b800e1f8c3db8785098600540158c59022202ca00ec005003e187c005812b003a005401b803900b10076001821d004a0074004c39300a6002200ec051043a009400d839b01fa0022006c4b90d56015a002c03d0082001400e8075001e00340188123054d007600e800d085600cc002800f006a13ec07980b900620b5a01ac3290c36198c311801d00a20a6c36b8002800b003400e80510c36029c2a08887061e00fc01a803102463c2c0388007000a218c209823f1f7e13e4241842a806b186c00688870a820c3c01f80a7003a01a435480331eb201c4023400d831e0a1402a800d00b6166401a80a70102145c13b80711ed1016e01c894480ab186c02a8039007d01561c2807706a9)) (q (ReplayFast.packedGroup 2 0x34c01c80050726004c00c80450c5a1a7c87a86530ada15cc3f1800b001244f40178453186a000a00cc523081a0a0c26680190f460cdc309400d807a0014020800f072e005c0698001047e00341c98013003a0114320852321d2006a00ec62d0d3e43d4329856d0ae61f8c00580090daa00bc229847908ee) (q (ReplayFast.packedGroup 1 0x42000c04f000a1944020803d001e0e5c00080d3002e000c014803b0449000e01e8005072e005c000800d0012014403e801301fa000a004c041001e) (ReplayFast.packedGroup 0 0xa803d000e00dc0008397015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31432 : (runProg 6 (evenMask 217) (s31432,get4 s31432 0) p31432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,Z7430,(R u1 Z3 1)⟩,⟨Z787,Z4958,Z787,Z787⟩,⟨(R u65 Z1703 65),(R (R Z5401 u90 90) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z6198,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4274 u90 90),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z964 u84 84),(R Z5058 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z5546 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6448,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4734 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2225,Z5727,Z2225,Z2225⟩,⟨Z3382,(R Z6733 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z647,(R Z4868 u76 76),Z647,Z647⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5321 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2417,(R Z5962 u68 68),Z2417,Z2417⟩,⟨Z3649,Z6978,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3982 u76 76),(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R (R Z4977 u93 93) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1746,(R Z5418 u93 93),Z1746,Z1746⟩,⟨(R u126 Z2818 126),Z6248,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R (R Z4311 u90 90) u127 127),(R (R (R Z7823 u40 40) u99 99) u104 104),Z294⟩,⟨Z1038,(R (R Z5081 u84 84) u90 90),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R (R Z5564 u93 93) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),(R (R Z6514 u40 40) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4768 u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1210,(R Z5218 u117 117),Z1210,Z1210⟩,⟨Z2252,(R Z5764 u117 117),Z2252,Z2252⟩,⟨Z3439,(R (R Z6769 u28 28) u68 68),Z3439,Z3439⟩⟩,⟨⟨Z680,(R (R (R Z4900 u76 76) u117 117) u127 127),Z680,Z680⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2452 u127 127),(R (R (R Z6012 u40 40) u68 68) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,Z7078,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4067 u93 93),(R Z7581 u99 99),(R u1 Z39 1)⟩,⟨Z866,(R Z5010 u124 124),Z866,Z866⟩,⟨Z1779,Z5466,Z1779,Z1779⟩,⟨Z2848,Z6316,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),(R Z4412 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1087 30),(R (R Z5108 u84 84) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2128 121),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z6576 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z538,(R (R Z4793 u76 76) u90 90),Z538,Z538⟩,⟨(R u121 Z1277 121),Z5244,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5795 u127 127),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3503,(R (R Z6819 u28 28) u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4921 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1577,(R Z5368 u90 90),Z1577,Z1577⟩,⟨(R (R Z2506 u104 104) u128 128),Z6080,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3776,(R Z7152 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4170 u84 84),Z7682,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5035 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R Z5513 u93 93),Z1895,Z1895⟩,⟨(R u116 Z2917 116),(R Z6376 u99 99),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4590,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R (R Z5156 u84 84) u127 127),Z1129,Z1129⟩,⟨Z2185,(R Z5630 u124 124),Z2185,Z2185⟩,⟨Z3326,(R Z6652 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4824 u76 76) u93 93) u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1370,(R Z5291 u127 127),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z5829,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3564,(R Z6870 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R Z4939 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R Z5385 u90 90),Z1638,Z1638⟩,⟨(R u116 Z2590 116),Z6138,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3826,(R (R Z7283 u40 40) u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R Z7449 u28 28),(R u1 Z10 1)⟩,⟨Z799,Z4963,Z799,Z799⟩,⟨(R u36 Z1713 36),(R (R Z5406 u90 90) u124 124),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R Z6206 u99 99),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z268,(R Z4295 u90 90),(R (R Z7771 u40 40) u104 104),Z268⟩,⟨Z969,(R Z5066 u84 84),Z969,Z969⟩,⟨(R Z1974 u104 104),(R (R Z5550 u93 93) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2960 121),Z6464,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4740 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5197 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2240 u99 99),(R Z5731 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3388,(R (R (R Z6743 u40 40) u68 68) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z652,(R Z4873 u76 76),Z652,Z652⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5326 u90 90) u127 127),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2427,(R Z5972 u68 68),Z2427,Z2427⟩,⟨Z3658,(R (R Z7011 u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4010 u76 76),(R Z7523 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),Z4982,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,(R Z5424 u93 93),Z1758,Z1758⟩,⟨Z2828,Z6264,Z2828,Z2828⟩⟩,⟨⟨Z298,(R Z4362 u124 124),(R Z7829 u99 99),Z298⟩,⟨Z1049,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R (R Z5568 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6534 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4777 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1223,(R Z5226 u93 93),Z1223,Z1223⟩,⟨(R u36 Z2256 36),Z5768,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3447,(R Z6782 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z689,(R Z4906 u84 84),Z689,Z689⟩,⟨(R u30 Z1521 30),(R Z5344 u90 90),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6032,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3735,Z7114,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R Z7593 u28 28),(R u1 Z45 1)⟩,⟨Z879,(R Z5017 u117 117),Z879,Z879⟩,⟨(R u36 Z1827 36),(R Z5484 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2874 u117 117),(R (R Z6330 u40 40) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4420 u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1099 u54 54),(R (R Z5112 u84 84) u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,Z6592,Z3231,Z3231⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u30 Z1305 30),(R Z5266 u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5801 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3515,(R (R Z6832 u68 68) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z720 7),Z4926,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R (R Z5372 u90 90) u127 127),Z1585,Z1585⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,(R (R Z7164 u40 40) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4191 u90 90),Z7708,(R u36 Z157 36)⟩,⟨Z922,(R Z5041 u127 127),Z922,Z922⟩,⟨Z1919,(R (R Z5517 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6392,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4614 u124 124),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u7 Z1139 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,(R Z5643 u117 117),Z2189,Z2189⟩,⟨Z3339,Z6672,Z3339,Z3339⟩⟩,⟨⟨Z606,(R Z4831 u76 76),Z606,Z606⟩,⟨Z1375,(R Z5301 u124 124),Z1375,Z1375⟩,⟨(R u126 Z2393 126),(R (R Z5834 u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z6878 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z762,(R Z4944 u90 90),Z762,Z762⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5389 u90 90) u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2602 116),(R (R Z6152 u40 40) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3833,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3895 u76 76),(R (R (R Z7469 u40 40) u99 99) u104 104),(R u1 Z14 1)⟩,⟨(R Z806 u76 76),(R Z4969 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1725 36),(R (R Z5410 u90 90) u124 124),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6216 u40 40) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R (R Z4300 u90 90) u117 117),Z7793,Z285⟩,⟨Z982,(R (R Z5071 u84 84) u124 124),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z5556 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R (R Z6476 u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z453,(R (R Z4749 u76 76) u124 124),Z453,Z453⟩,⟨Z1195,(R Z5202 u90 90),Z1195,Z1195⟩,⟨(R u36 Z2244 36),(R Z5746 u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3422,(R Z6751 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z4881 u76 76) u124 124),Z657,Z657⟩,⟨Z1458,(R (R Z5331 u90 90) u93 93),Z1458,Z1458⟩,⟨Z2432,(R Z5988 u68 68),Z2432,Z2432⟩,⟨Z3672,Z7038,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u76 76),(R (R Z7541 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4989 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),(R Z5428 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2833,Z6284,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z311 7),(R Z4391 u93 93),(R (R Z7845 u40 40) u104 104),(R u7 Z311 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5094 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R (R Z5573 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R (R Z6552 u28 28) u40 40) u104 104),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z500,(R (R Z4784 u76 76) u90 90),Z500,Z500⟩,⟨(R Z1230 u84 84),(R Z5230 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u36 Z2260 36),(R Z5773 u127 127),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3472,(R Z6789 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R Z699 u94 94),(R Z4911 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1558,(R Z5349 u90 90),Z1558,Z1558⟩,⟨Z2481,Z6048,Z2481,Z2481⟩,⟨Z3756,(R (R Z7130 u28 28) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4119 u127 127),(R (R Z7623 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z889,Z5021,Z889,Z889⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),(R Z5492 u124 124),(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨Z2878,Z6348,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),Z4526,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,(R Z5121 u84 84),Z1109,Z1109⟩,⟨Z2166,(R Z5607 u127 127),Z2166,Z2166⟩,⟨Z3317,Z6614,Z3317,Z3317⟩⟩,⟨⟨Z551,(R (R Z4813 u76 76) u93 93),Z551,Z551⟩,⟨Z1355,Z5277,Z1355,Z1355⟩,⟨Z2342,(R Z5815 u127 127),Z2342,Z2342⟩,⟨Z3524,(R (R Z6844 u28 28) u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),Z4931,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1604 u127 127),(R Z5376 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z6110,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R (R Z7210 u40 40) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4221,(R (R (R Z7736 u28 28) u40 40) u104 104),(R u36 Z161 36)⟩,⟨Z932,(R Z5050 u127 127),Z932,Z932⟩,⟨(R Z1923 u117 117),(R Z5532 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6412 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4646 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R (R Z5181 u84 84) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,(R (R Z5649 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3353,(R (R Z6680 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R Z4858 u76 76) u127 127),Z620,Z620⟩,⟨Z1384,(R (R Z5309 u117 117) u127 127),Z1384,Z1384⟩,⟨Z2403,(R (R Z5848 u117 117) u124 124),Z2403,Z2403⟩,⟨Z3610,Z6931,Z3610,Z3610⟩⟩,⟨⟨Z773,(R (R Z4948 u90 90) u117 117),Z773,Z773⟩,⟨(R u1 Z1663 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6174,Z2629,Z2629⟩,⟨Z3854,(R (R (R Z7378 u40 40) u99 99) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3939,(R Z7494 u99 99),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R Z4973 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1729,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2812 126),Z6232,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z290,(R (R Z4305 u90 90) u124 124),(R (R Z7809 u40 40) u104 104),Z290⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5075 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5560 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6500,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z462,(R (R Z4762 u76 76) u84 84),Z462,Z462⟩,⟨Z1203,(R (R Z5206 u90 90) u124 124),Z1203,Z1203⟩,⟨Z2248,Z5754,Z2248,Z2248⟩,⟨Z3428,(R (R Z6757 u68 68) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u30 Z664 30),(R Z4886 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2448 u127 127),(R Z6000 u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3707,Z7049,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R Z4051 u84 84),(R (R Z7558 u40 40) u104 104),Z35⟩,⟨(R u65 Z854 65),Z5005,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1768 36),Z5436,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2838,Z6304,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4406 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R (R Z5104 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6560 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4789 u76 76) u90 90),Z518,Z518⟩,⟨(R u57 Z1239 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5787 u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3495,(R (R Z6808 u28 28) u68 68),Z3495,Z3495⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4917 u84 84) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1568,(R Z5364 u90 90),Z1568,Z1568⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6064 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3760,(R Z7136 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4127 u84 84) u90 90),(R (R (R Z7647 u28 28) u40 40) u104 104),Z88⟩,⟨(R (R Z912 u84 84) u90 90),Z5031,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5505 u117 117) u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z6362 u28 28),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),(R (R Z5144 u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,(R Z5616 u127 127),Z2175,Z2175⟩,⟨Z3321,(R Z6632 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z559,(R (R Z4819 u76 76) u93 93),Z559,Z559⟩,⟨(R Z1364 u28 28),Z5285,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z5820,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,(R Z6859 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R Z4935 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1609 30),(R (R Z5381 u90 90) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6124,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3821,(R Z7253 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4261 u90 90),(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R Z5054 u124 124),Z942,Z942⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5540 u93 93) u124 124),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6428,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4670 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z5714,Z2210,Z2210⟩,⟨Z3373,(R Z6715 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z626,(R (R Z4864 u76 76) u117 117),Z626,Z626⟩,⟨Z1390,(R Z5316 u90 90),Z1390,Z1390⟩,⟨Z2409,(R (R (R Z5871 u117 117) u124 124) u127 127),Z2409,Z2409⟩,⟨Z3620,(R (R Z6954 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z779,(R Z4952 u93 93),Z779,Z779⟩,⟨(R u1 Z1675 1),(R Z5397 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2643 116),Z6188,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3861,(R Z7401 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R Z7445 u28 28),(R u1 Z4 1)⟩,⟨Z788,Z4959,Z788,Z788⟩,⟨(R u65 Z1704 65),(R (R Z5402 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),Z6200,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4283 u90 90),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5059 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R (R Z5547 u93 93) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6452,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4735 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5193 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u99 99),(R Z5728 u117 117),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3384,(R (R Z6738 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z649 u93 93),(R Z4869 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5322 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2418,(R Z5964 u68 68),Z2418,Z2418⟩,⟨Z3651,Z6988,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3985 u76 76) u90 90),(R Z7515 u99 99),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4978 u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5421 u93 93),Z1755,Z1755⟩,⟨Z2825,Z6252,Z2825,Z2825⟩⟩,⟨⟨Z295,(R Z4313 u93 93),(R (R (R Z7824 u40 40) u99 99) u104 104),Z295⟩,⟨Z1044,(R (R Z5082 u84 84) u90 90),Z1044,Z1044⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5565 u93 93) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3031 57),(R (R Z6516 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4770 u76 76) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1212,(R Z5221 u127 127),Z1212,Z1212⟩,⟨(R u36 Z2253 36),Z5765,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3443,(R (R (R Z6774 u40 40) u68 68) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z682,(R (R (R Z4903 u76 76) u124 124) u127 127),Z682,Z682⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5341 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2453 u127 127),(R Z6016 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3715,(R (R Z7090 u40 40) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4071,(R (R Z7583 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z868,(R Z5011 u127 127),Z868,Z868⟩,⟨Z1791,(R Z5471 u124 124),Z1791,Z1791⟩,⟨Z2850,Z6320,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4414 u93 93) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,(R (R Z5109 u84 84) u93 93),Z1088,Z1088⟩,⟨Z2136,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6580,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4794 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5245 u124 124),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,(R Z5798 u117 117),Z2310,Z2310⟩,⟨Z3505,(R (R (R Z6824 u40 40) u68 68) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),Z4922,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1578,(R (R Z5369 u90 90) u117 117),Z1578,Z1578⟩,⟨Z2507,(R (R Z6082 u40 40) u104 104),Z2507,Z2507⟩,⟨Z3778,(R (R (R Z7153 u40 40) u99 99) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4171 u84 84),Z7684,(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5038 u117 117),Z917,Z917⟩,⟨Z1897,(R Z5514 u93 93),Z1897,Z1897⟩,⟨(R (R Z2928 u104 104) u128 128),Z6380,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4594,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z5167 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,(R Z5631 u127 127),Z2186,Z2186⟩,⟨Z3328,(R (R Z6654 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨(R u126 Z2388 126),(R Z5831 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,(R (R (R Z6874 u40 40) u68 68) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z4941 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R (R Z5386 u90 90) u117 117),Z1640,Z1640⟩,⟨Z2596,(R Z6144 u99 99),Z2596,Z2596⟩,⟨Z3827,(R (R Z7302 u40 40) u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,Z7457,(R u1 Z11 1)⟩,⟨Z800,(R Z4965 u127 127),Z800,Z800⟩,⟨(R u36 Z1715 36),(R (R Z5407 u90 90) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2735,(R Z6208 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z269,(R (R Z4297 u90 90) u117 117),(R (R (R Z7777 u40 40) u99 99) u104 104),Z269⟩,⟨Z971,(R Z5068 u84 84),Z971,Z971⟩,⟨Z1975,(R Z5551 u93 93),Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z6468 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4742 u76 76),Z436,Z436⟩,⟨Z1177,(R Z5198 u90 90),Z1177,Z1177⟩,⟨(R Z2241 u99 99),(R Z5736 u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3390,(R Z6744 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R Z4874 u76 76) u124 124),Z653,Z653⟩,⟨(R u30 Z1449 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2428,(R Z5976 u68 68),Z2428,Z2428⟩,⟨Z3663,(R (R (R Z7017 u40 40) u99 99) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4014 u76 76),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),(R Z5425 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2829,(R Z6268 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z304 7),(R Z4378 u93 93),(R (R Z7834 u40 40) u104 104),(R u7 Z304 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2091 57),(R Z5569 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z6536 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4778 u76 76),Z493,Z493⟩,⟨Z1224,(R Z5227 u93 93),Z1224,Z1224⟩,⟨(R u36 Z2257 36),(R Z5770 u117 117),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3469,(R (R Z6783 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨Z691,(R (R Z4907 u84 84) u93 93),Z691,Z691⟩,⟨Z1553,(R Z5345 u90 90),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),Z6036,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3738,(R (R Z7123 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u124 124),Z7601,(R u65 Z66 65)⟩,⟨Z882,Z5018,Z882,Z882⟩,⟨(R u36 Z1833 36),Z5485,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6332 u40 40) u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4467 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,(R (R (R Z5113 u84 84) u93 93) u124 124),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5604 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6600,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R (R Z4798 u76 76) u90 90) u127 127),Z547,Z547⟩,⟨(R (R Z1312 u28 28) u58 58),Z5270,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5809 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,(R (R (R Z6834 u40 40) u68 68) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4927,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5373 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z6102,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,(R (R Z7183 u40 40) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z158,(R Z4192 u90 90),(R (R (R Z7713 u40 40) u99 99) u104 104),Z158⟩,⟨Z924,(R Z5046 u127 127),Z924,Z924⟩,⟨(R Z1920 u117 117),(R Z5518 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6400,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4630,Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5172 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z5644,Z2194,Z2194⟩,⟨Z3341,(R (R Z6674 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z609,(R (R Z4836 u76 76) u124 124),Z609,Z609⟩,⟨Z1378,(R Z5302 u127 127),Z1378,Z1378⟩,⟨(R u126 Z2394 126),(R Z5836 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3579,(R (R Z6896 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z765,(R Z4945 u90 90),Z765,Z765⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5390 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2611,Z6160,Z2611,Z2611⟩,⟨Z3835,(R Z7358 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R (R Z7474 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R Z4970 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1726 36),(R (R Z5411 u90 90) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6220,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4301 u90 90),(R (R (R Z7798 u40 40) u99 99) u104 104),Z287⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5072 u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z5557 u93 93) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6484,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z456,(R (R Z4750 u76 76) u127 127),Z456,Z456⟩,⟨Z1197,(R Z5203 u90 90),Z1197,Z1197⟩,⟨Z2245,(R (R Z5748 u117 117) u124 124),Z2245,Z2245⟩,⟨Z3424,(R Z6753 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4882 u76 76) u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1461,(R (R Z5332 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2434,(R (R Z5990 u28 28) u68 68),Z2434,Z2434⟩,⟨Z3674,(R Z7043 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4038 u76 76),(R (R (R Z7547 u40 40) u99 99) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R (R Z5429 u93 93) u124 124),Z1763,Z1763⟩,⟨Z2834,Z6292,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R Z4392 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5096 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z5574 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6554 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z503,(R (R (R Z4785 u76 76) u90 90) u93 93),Z503,Z503⟩,⟨(R Z1231 u84 84),(R (R Z5231 u93 93) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2261,(R Z5777 u124 124),Z2261,Z2261⟩,⟨Z3488,(R (R Z6796 u28 28) u68 68),Z3488,Z3488⟩⟩,⟨⟨(R Z701 u94 94),(R Z4913 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1560,(R (R Z5350 u90 90) u124 124),Z1560,Z1560⟩,⟨Z2484,Z6052,Z2484,Z2484⟩,⟨Z3757,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4123 u84 84),(R (R Z7624 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z897,Z5022,Z897,Z897⟩,⟨Z1871,(R Z5493 u127 127),Z1871,Z1871⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6352,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4530,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R (R Z5123 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2167,Z5609,Z2167,Z2167⟩,⟨Z3318,Z6616,Z3318,Z3318⟩⟩,⟨⟨Z553,(R (R Z4815 u76 76) u93 93),Z553,Z553⟩,⟨Z1358,Z5278,Z1358,Z1358⟩,⟨Z2344,(R (R Z5816 u124 124) u127 127),Z2344,Z2344⟩,⟨Z3534,(R (R (R Z6851 u40 40) u68 68) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),Z4932,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5378 u90 90) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6112,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R (R Z7222 u40 40) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z162,(R Z4248 u124 124),(R Z7737 u28 28),Z162⟩,⟨Z938,(R Z5051 u117 117),Z938,Z938⟩,⟨Z1924,(R Z5533 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6416,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4650,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R Z5651 u127 127),Z2204,Z2204⟩,⟨Z3355,(R (R Z6688 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z4859 u76 76),Z621,Z621⟩,⟨Z1386,(R (R Z5312 u124 124) u127 127),Z1386,Z1386⟩,⟨Z2404,(R (R Z5849 u117 117) u127 127),Z2404,Z2404⟩,⟨Z3611,(R Z6936 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z774,(R Z4949 u90 90),Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5394 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6176,Z2632,Z2632⟩,⟨Z3858,Z7394,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R (R Z7496 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z811,(R Z4974 u93 93),Z811,Z811⟩,⟨Z1730,(R (R Z5415 u90 90) u124 124),Z1730,Z1730⟩,⟨(R u126 Z2813 126),Z6236,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z291,(R (R Z4306 u90 90) u124 124),(R (R Z7811 u40 40) u104 104),Z291⟩,⟨Z1023,(R (R Z5077 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5561 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6504,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R (R (R Z4764 u76 76) u84 84) u117 117),Z473,Z473⟩,⟨Z1205,(R (R Z5207 u90 90) u127 127),Z1205,Z1205⟩,⟨Z2249,(R Z5759 u124 124),Z2249,Z2249⟩,⟨Z3430,(R (R (R Z6759 u40 40) u68 68) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4887 u76 76) u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2449,(R (R Z6004 u68 68) u99 99),Z2449,Z2449⟩,⟨Z3708,(R (R Z7063 u40 40) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4057 u90 90),Z7563,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5007,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1770 36),Z5438,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2839,Z6308,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4407 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1081 30),(R (R Z5105 u84 84) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2123 121),(R Z5578 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4790 u76 76) u90 90),Z519,Z519⟩,⟨(R u57 Z1242 57),Z5241,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5788 u124 124) u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3498,(R (R Z6811 u68 68) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4918 u84 84),Z705,Z705⟩,⟨Z1571,(R Z5365 u90 90),Z1571,Z1571⟩,⟨(R Z2503 u128 128),Z6068,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3761,Z7141,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4133 u84 84) u93 93),(R Z7648 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R Z5032 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R Z5510 u93 93),Z1885,Z1885⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6364 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4566,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R Z5145 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z5625,Z2177,Z2177⟩,⟨Z3322,(R (R (R Z6634 u40 40) u99 99) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z561,(R (R Z4820 u76 76) u93 93),Z561,Z561⟩,⟨(R Z1365 u28 28),Z5287,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5821 u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,(R (R (R (R Z6864 u40 40) u68 68) u99 99) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R Z4936 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5382 u90 90),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z6128,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,(R (R Z7267 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u90 90),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z5055 u127 127),Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5541 u93 93) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R (R Z6430 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4702 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R Z5187 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,(R Z5715 u124 124),Z2212,Z2212⟩,⟨Z3375,(R Z6716 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z629,(R Z4865 u76 76),Z629,Z629⟩,⟨Z1391,(R Z5317 u90 90),Z1391,Z1391⟩,⟨Z2411,(R Z5956 u68 68),Z2411,Z2411⟩,⟨Z3644,Z6955,Z3644,Z3644⟩⟩,⟨⟨Z780,Z4953,Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z5398 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),Z6192,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3862,(R (R Z7406 u40 40) u104 104),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z7447 u28 28),(R u1 Z5 1)⟩,⟨Z794,Z4961,Z794,Z794⟩,⟨(R Z1706 u99 99),(R (R Z5404 u90 90) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z6202,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z247,(R Z4291 u90 90),(R Z7763 u28 28),Z247⟩,⟨(R Z967 u84 84),(R Z5060 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,(R Z5548 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z6456 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4737 u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u99 99),Z5729,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3385,(R (R Z6741 u68 68) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u93 93),(R Z4870 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5323 u90 90) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2423,(R Z5968 u68 68),Z2423,Z2423⟩,⟨Z3653,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u76 76) u90 90),(R (R Z7517 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4980,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5422 u93 93),Z1756,Z1756⟩,⟨Z2826,(R Z6256 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z296,(R Z4315 u93 93),(R (R (R Z7826 u40 40) u99 99) u104 104),Z296⟩,⟨Z1046,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1046,Z1046⟩,⟨Z2083,(R Z5566 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6524,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4774 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1217,(R Z5222 u93 93),Z1217,Z1217⟩,⟨Z2254,(R Z5766 u124 124),Z2254,Z2254⟩,⟨Z3445,(R Z6779 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z683,(R Z4904 u84 84),Z683,Z683⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2454,(R Z6020 u68 68),Z2454,Z2454⟩,⟨Z3716,Z7091,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,Z7584,(R u1 Z41 1)⟩,⟨Z875,Z5013,Z875,Z875⟩,⟨(R u36 Z1820 36),(R Z5480 u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6324 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4415 u93 93) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1090 30),(R (R Z5110 u84 84) u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2145,(R (R Z5584 u93 93) u124 124),Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R (R Z6582 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1293 30),(R Z5246 u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5799,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3510,(R Z6825 u68 68),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z716 7),(R Z4923 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,(R Z5370 u90 90),Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R (R Z6084 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R (R Z7158 u40 40) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4182 u84 84) u124 124),(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z5039,Z919,Z919⟩,⟨Z1899,(R Z5515 u93 93),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R (R Z6382 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4602,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z5636 u124 124),Z2187,Z2187⟩,⟨Z3335,(R (R Z6656 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4829 u76 76),Z599,Z599⟩,⟨Z1373,(R Z5294 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2390 126),(R Z5832 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3569,(R (R (R Z6875 u40 40) u68 68) u104 104),Z3569,Z3569⟩⟩,⟨⟨Z754,(R Z4942 u90 90),Z754,Z754⟩,⟨Z1649,(R Z5387 u90 90),Z1649,Z1649⟩,⟨(R u116 Z2598 116),Z6148,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3829,Z7316,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R (R Z7463 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z804,(R Z4966 u93 93),Z804,Z804⟩,⟨(R u36 Z1723 36),(R (R Z5408 u90 90) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6212,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R (R Z4298 u90 90) u117 117),(R (R Z7787 u40 40) u104 104),Z270⟩,⟨Z973,(R (R Z5069 u84 84) u117 117),Z973,Z973⟩,⟨(R Z1976 u104 104),(R Z5554 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4744 u76 76),Z440,Z440⟩,⟨Z1182,(R Z5200 u90 90),Z1182,Z1182⟩,⟨Z2242,(R Z5737 u127 127),Z2242,Z2242⟩,⟨Z3413,(R Z6749 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z654,(R (R Z4875 u76 76) u127 127),Z654,Z654⟩,⟨(R u30 Z1450 30),(R (R Z5329 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2429,(R Z5980 u68 68),Z2429,Z2429⟩,⟨Z3666,(R (R Z7027 u40 40) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u76 76),(R Z7527 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4985,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R Z5426 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2830,Z6272,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),(R Z4380 u93 93),Z7839,(R u7 Z308 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5088 u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R (R Z5570 u93 93) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),(R (R Z6544 u28 28) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z496,(R (R Z4782 u76 76) u124 124),Z496,Z496⟩,⟨Z1228,(R Z5228 u93 93),Z1228,Z1228⟩,⟨Z2258,Z5771,Z2258,Z2258⟩,⟨Z3470,(R (R Z6786 u68 68) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z693,(R Z4908 u84 84),Z693,Z693⟩,⟨Z1554,(R Z5346 u90 90),Z1554,Z1554⟩,⟨(R (R Z2479 u40 40) u64 64),Z6040,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3739,Z7124,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4116 u124 124),(R (R Z7607 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z885,(R Z5019 u124 124),Z885,Z885⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),(R Z5487 u127 127),(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R Z2876 u127 127),Z6336,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4514,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z5605,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6610 u40 40) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4799 u76 76) u93 93),Z548,Z548⟩,⟨Z1341,(R Z5275 u124 124),Z1341,Z1341⟩,⟨Z2334,(R Z5810 u127 127),Z2334,Z2334⟩,⟨Z3521,(R Z6835 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5374 u90 90),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,(R (R Z7197 u40 40) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4200 u93 93),(R (R Z7723 u40 40) u104 104),(R u36 Z159 36)⟩,⟨Z926,(R Z5047 u117 117),Z926,Z926⟩,⟨(R Z1921 u117 117),(R (R Z5519 u93 93) u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4633 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5176 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z5647 u117 117),Z2196,Z2196⟩,⟨Z3351,(R (R Z6676 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4850 u76 76),Z615,Z615⟩,⟨Z1379,(R Z5306 u127 127),Z1379,Z1379⟩,⟨Z2401,(R (R Z5837 u124 124) u127 127),Z2401,Z2401⟩,⟨Z3603,(R (R Z6912 u40 40) u104 104),Z3603,Z3603⟩⟩,⟨⟨Z770,(R Z4946 u90 90),Z770,Z770⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5391 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3837,Z7366,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R (R Z7479 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z808,(R Z4971 u93 93),Z808,Z808⟩,⟨(R u36 Z1727 36),(R (R Z5412 u90 90) u117 117),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2745 u61 61),Z6224,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z288,(R Z4303 u90 90),(R (R Z7803 u40 40) u104 104),Z288⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5073 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6492,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4751 u76 76) u84 84),Z459,Z459⟩,⟨Z1200,(R (R Z5204 u90 90) u117 117),Z1200,Z1200⟩,⟨Z2246,(R (R Z5752 u124 124) u127 127),Z2246,Z2246⟩,⟨Z3425,(R (R Z6754 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u30 Z660 30),(R Z4883 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2438,(R (R Z5992 u28 28) u68 68),Z2438,Z2438⟩,⟨Z3675,(R Z7046 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4042 u76 76) u124 124),Z7553,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z5003,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),(R (R Z5430 u93 93) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2836,Z6296,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4399 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R (R Z5101 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R Z5575 u93 93) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6556 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4786 u76 76) u90 90),Z514,Z514⟩,⟨(R Z1233 u84 84),(R Z5232 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2262 36),(R Z5781 u124 124),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3489,(R (R (R Z6801 u40 40) u68 68) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z702 u94 94),(R Z4914 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1564,(R (R Z5351 u90 90) u127 127),Z1564,Z1564⟩,⟨Z2487,Z6056,Z2487,Z2487⟩,⟨Z3758,(R Z7133 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4125 u84 84) u90 90),Z7627,(R u65 Z71 65)⟩,⟨Z909,(R Z5028 u127 127),Z909,Z909⟩,⟨Z1876,Z5500,Z1876,Z1876⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6356,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4548 u124 124),Z334,Z334⟩,⟨Z1118,(R Z5124 u84 84),Z1118,Z1118⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨Z3319,Z6620,Z3319,Z3319⟩⟩,⟨⟨Z555,(R (R Z4816 u76 76) u93 93),Z555,Z555⟩,⟨Z1361,(R Z5281 u117 117),Z1361,Z1361⟩,⟨Z2345,Z5818,Z2345,Z2345⟩,⟨Z3545,(R Z6852 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R Z4933 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z5379 u90 90),Z1606,Z1606⟩,⟨Z2560,Z6116,Z2560,Z2560⟩,⟨Z3808,(R (R Z7243 u40 40) u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4259 u90 90) u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R (R Z5052 u117 117) u124 124),Z940,Z940⟩,⟨Z1931,(R Z5535 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6420,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4654,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1149 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z5709,Z2207,Z2207⟩,⟨Z3357,Z6708,Z3357,Z3357⟩⟩,⟨⟨Z623,(R Z4861 u76 76),Z623,Z623⟩,⟨Z1388,(R (R Z5313 u90 90) u93 93),Z1388,Z1388⟩,⟨Z2405,(R (R Z5852 u124 124) u127 127),Z2405,Z2405⟩,⟨Z3613,(R (R Z6941 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z776,(R (R Z4950 u90 90) u124 124),Z776,Z776⟩,⟨(R u1 Z1672 1),(R (R Z5395 u90 90) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z6180,Z2633,Z2633⟩,⟨Z3859,Z7398,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u76 76) u84 84),Z7497,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z4975 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R (R Z5416 u90 90) u127 127),Z1743,Z1743⟩,⟨(R u126 Z2815 126),Z6240,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,(R (R Z4307 u90 90) u124 124),Z7814,Z292⟩,⟨Z1027,(R (R Z5078 u84 84) u90 90),Z1027,Z1027⟩,⟨(R u71 Z2018 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z6508 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,(R (R (R Z4766 u76 76) u84 84) u124 124),Z484,Z484⟩,⟨Z1206,(R Z5208 u93 93),Z1206,Z1206⟩,⟨(R u36 Z2250 36),(R Z5760 u127 127),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3434,(R Z6760 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4888 u76 76) u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2450 u127 127),(R Z6008 u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3710,(R Z7075 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4058 u90 90),Z7574,(R u1 Z37 1)⟩,⟨Z859,(R Z5008 u117 117),Z859,Z859⟩,⟨(R u36 Z1771 36),(R Z5439 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2840,(R Z6310 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4408 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5106 u84 84) u93 93),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R (R Z5579 u93 93) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),(R Z6568 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z532,(R (R Z4791 u76 76) u90 90),Z532,Z532⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5792 u117 117),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3500,(R (R (R Z6813 u40 40) u68 68) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4919 u84 84) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,(R Z5366 u90 90),Z1572,Z1572⟩,⟨(R (R Z2504 u104 104) u128 128),Z6072,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3762,(R (R Z7147 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u84 84),(R (R (R Z7668 u40 40) u99 99) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z5033,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,(R Z5511 u93 93),Z1888,Z1888⟩,⟨(R u116 Z2905 116),Z6368,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4570,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),(R (R Z5146 u84 84) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z5627,Z2180,Z2180⟩,⟨Z3323,(R (R (R Z6636 u40 40) u99 99) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z564,(R (R (R Z4822 u76 76) u93 93) u117 117),Z564,Z564⟩,⟨Z1368,(R Z5288 u117 117),Z1368,Z1368⟩,⟨(R u126 Z2382 126),(R Z5822 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,(R (R Z6865 u68 68) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R Z4937 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5383 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6132 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R (R (R Z7273 u40 40) u99 99) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4270 u90 90),(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R (R Z5056 u124 124) u127 127),Z958,Z958⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5542 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R (R Z6432 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4716 u117 117) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2219,(R Z5716 u127 127),Z2219,Z2219⟩,⟨Z3376,(R (R (R Z6726 u40 40) u68 68) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z632,(R (R Z4866 u76 76) u124 124),Z632,Z632⟩,⟨Z1392,(R Z5319 u90 90),Z1392,Z1392⟩,⟨Z2413,(R Z5958 u68 68),Z2413,Z2413⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z782,Z4955,Z782,Z782⟩,⟨(R u65 Z1694 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u99 99),(R Z6194 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3863,Z7412,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R (R (R Z7448 u28 28) u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z798,(R Z4962 u117 117),Z798,Z798⟩,⟨Z1712,(R Z5405 u90 90),Z1712,Z1712⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),Z6204,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z267,(R Z4294 u90 90),(R Z7765 u28 28),Z267⟩,⟨(R Z968 u84 84),(R Z5065 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u104 104),(R (R Z5549 u93 93) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4738 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5195 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2239 u99 99),(R Z5730 u124 124),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3386,(R Z6742 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4872 u76 76) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5324 u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2425,(R Z5970 u68 68),Z2425,Z2425⟩,⟨Z3656,(R Z6997 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3994 u76 76) u93 93),Z7518,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4981,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,(R Z5423 u93 93),Z1757,Z1757⟩,⟨Z2827,Z6260,Z2827,Z2827⟩⟩,⟨⟨Z297,Z4319,(R Z7827 u99 99),Z297⟩,⟨Z1047,(R (R Z5085 u84 84) u90 90),Z1047,Z1047⟩,⟨(R u57 Z2086 57),(R Z5567 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4775 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1222,(R Z5225 u93 93),Z1222,Z1222⟩,⟨Z2255,(R Z5767 u127 127),Z2255,Z2255⟩,⟨Z3446,(R Z6780 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z687,(R (R Z4905 u84 84) u90 90),Z687,Z687⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,(R Z6028 u68 68),Z2461,Z2461⟩,⟨Z3733,(R (R Z7102 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z877,Z5016,Z877,Z877⟩,⟨(R u36 Z1822 36),Z5481,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6328,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4419 u93 93) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1093 30),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5585 u93 93) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6584 u40 40) u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4796 u76 76) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1294 30),Z5261,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5800 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3512,(R (R Z6829 u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),Z4924,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R (R Z5371 u90 90) u124 124),Z1584,Z1584⟩,⟨(R u57 Z2512 57),Z6092,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,(R (R Z7163 u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4184 u84 84) u124 124),(R (R Z7707 u40 40) u104 104),(R u36 Z156 36)⟩,⟨Z921,(R Z5040 u124 124),Z921,Z921⟩,⟨Z1902,(R Z5516 u93 93),Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R (R Z6384 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4603,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,(R Z5642 u127 127),Z2188,Z2188⟩,⟨Z3337,Z6664,Z3337,Z3337⟩⟩,⟨⟨Z605,(R Z4830 u76 76),Z605,Z605⟩,⟨Z1374,(R Z5296 u124 124),Z1374,Z1374⟩,⟨(R u126 Z2391 126),(R (R Z5833 u117 117) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,(R (R (R Z6877 u40 40) u68 68) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z758,(R Z4943 u90 90),Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5388 u90 90) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2599 116),(R (R Z6150 u40 40) u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3830,Z7339,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,Z7464,(R u1 Z13 1)⟩,⟨(R Z805 u76 76),(R Z4968 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1724 36),(R Z5409 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6214 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R (R Z4299 u90 90) u117 117),Z7791,Z271⟩,⟨Z976,(R Z5070 u84 84),Z976,Z976⟩,⟨Z1977,(R (R Z5555 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R Z6474 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,(R Z4748 u76 76),Z452,Z452⟩,⟨Z1193,(R Z5201 u90 90),Z1193,Z1193⟩,⟨Z2243,(R Z5741 u124 124),Z2243,Z2243⟩,⟨Z3418,(R Z6750 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u30 Z655 30),(R Z4876 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u30 Z1455 30),(R (R Z5330 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2431,(R Z5984 u68 68),Z2431,Z2431⟩,⟨Z3671,Z7033,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4024 u76 76),Z7535,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4987 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),(R (R Z5427 u93 93) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2831,(R (R Z6276 u40 40) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z310 7),(R Z4388 u93 93),(R (R Z7843 u40 40) u104 104),(R u7 Z310 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5093 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5571 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z499,(R (R Z4783 u76 76) u127 127),Z499,Z499⟩,⟨(R Z1229 u84 84),(R Z5229 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2259 36),(R Z5772 u124 124),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3471,(R (R (R Z6788 u40 40) u68 68) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z696,(R Z4910 u84 84),Z696,Z696⟩,⟨Z1557,(R (R Z5348 u90 90) u117 117),Z1557,Z1557⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6044,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3754,(R Z7128 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4117 u127 127),(R (R (R Z7613 u40 40) u99 99) u104 104),(R u65 Z68 65)⟩,⟨Z887,(R Z5020 u127 127),Z887,Z887⟩,⟨(R (R (R u36 Z1843 36) u40 40) u52 52),Z5491,(R (R (R u36 Z1843 36) u40 40) u52 52),(R (R (R u36 Z1843 36) u40 40) u52 52)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6340,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4518,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R Z5116 u84 84),Z1108,Z1108⟩,⟨Z2164,(R Z5606 u124 124),Z2164,Z2164⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6612 u40 40) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4812 u76 76) u127 127),Z550,Z550⟩,⟨Z1353,(R Z5276 u127 127),Z1353,Z1353⟩,⟨Z2336,(R (R Z5812 u117 117) u124 124),Z2336,Z2336⟩,⟨Z3522,(R (R (R (R Z6843 u28 28) u40 40) u68 68) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z4930,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5375 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,Z7198,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4218,Z7727,(R u36 Z160 36)⟩,⟨Z930,Z5048,Z930,Z930⟩,⟨(R Z1922 u117 117),(R (R Z5520 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z6408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4644 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R (R Z5648 u117 117) u124 124),Z2198,Z2198⟩,⟨Z3352,(R (R Z6678 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R Z4857 u76 76) u124 124),Z618,Z618⟩,⟨Z1381,(R (R Z5308 u117 117) u124 124),Z1381,Z1381⟩,⟨Z2402,(R Z5845 u124 124),Z2402,Z2402⟩,⟨Z3609,(R (R Z6927 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z771,(R Z4947 u90 90),Z771,Z771⟩,⟨Z1659,(R Z5392 u90 90),Z1659,Z1659⟩,⟨Z2625,Z6172,Z2625,Z2625⟩,⟨Z3840,(R (R Z7372 u40 40) u104 104),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨(R Z809 u76 76),(R Z4972 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1728 36),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u126 Z2809 126),Z6230,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z289,(R Z4304 u90 90),(R (R Z7808 u40 40) u104 104),Z289⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5559 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z6496 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,(R (R (R Z4752 u76 76) u84 84) u90 90),Z460,Z460⟩,⟨Z1201,(R Z5205 u90 90),Z1201,Z1201⟩,⟨(R u36 Z2247 36),Z5753,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3427,(R Z6756 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z663,(R (R Z4885 u76 76) u117 117),Z663,Z663⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2440,(R Z5996 u68 68),Z2440,Z2440⟩,⟨Z3677,(R (R Z7048 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4046 u76 76) u127 127),(R (R Z7557 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z5004,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1767 36),Z5435,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2837,Z6300,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R Z4403 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1078 30),(R (R Z5102 u84 84) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),(R (R Z5576 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6558 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4788 u76 76) u90 90),Z515,Z515⟩,⟨Z1235,(R (R Z5233 u93 93) u124 124),Z1235,Z1235⟩,⟨Z2269,(R (R Z5784 u117 117) u124 124),Z2269,Z2269⟩,⟨Z3491,(R Z6802 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R Z703 u94 94),(R Z4915 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1566,(R Z5363 u90 90),Z1566,Z1566⟩,⟨Z2493,Z6060,Z2493,Z2493⟩,⟨Z3759,(R Z7134 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4126 u84 84) u90 90),Z7639,(R Z87 u68 68)⟩,⟨(R (R Z911 u84 84) u90 90),Z5029,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1877,(R Z5502 u127 127),Z1877,Z1877⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z6360,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4554,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R (R Z5126 u84 84) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,(R Z5615 u124 124),Z2173,Z2173⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨Z557,(R (R Z4818 u76 76) u93 93),Z557,Z557⟩,⟨(R Z1363 u28 28),(R Z5284 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,(R Z5819 u117 117),Z2346,Z2346⟩,⟨Z3546,(R (R (R Z6858 u40 40) u68 68) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),Z4934,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1608 30),(R (R Z5380 u90 90) u124 124),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6120,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3809,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4260 u90 90) u93 93),(R (R (R (R Z7749 u28 28) u40 40) u99 99) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R (R Z5053 u117 117) u127 127),Z941,Z941⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5538 u93 93) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6424 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4666 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R Z5184 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,Z5710,Z2209,Z2209⟩,⟨Z3372,(R Z6714 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4862 u76 76),Z625,Z625⟩,⟨Z1389,(R Z5314 u90 90),Z1389,Z1389⟩,⟨Z2407,(R (R Z5868 u124 124) u127 127),Z2407,Z2407⟩,⟨Z3616,Z6953,Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z4951 u90 90) u127 127),Z777,Z777⟩,⟨(R u1 Z1674 1),(R (R Z5396 u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),Z6184,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,Z7400,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3979 u76 76) u84 84),Z7508,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4976 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1744,Z1744⟩,⟨(R u126 Z2816 126),Z6244,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z293,(R (R Z4308 u90 90) u124 124),(R (R (R Z7818 u40 40) u99 99) u104 104),Z293⟩,⟨Z1032,(R (R Z5080 u84 84) u90 90),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5563 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6512,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4767 u76 76) u84 84) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1207,Z5216,Z1207,Z1207⟩,⟨(R u36 Z2251 36),Z5761,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3437,(R Z6764 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z679,(R (R (R Z4899 u76 76) u117 117) u124 124),Z679,Z679⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2451 u127 127),(R (R (R Z6010 u40 40) u68 68) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,(R (R Z7077 u40 40) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u90 90),(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨Z864,Z5009,Z864,Z864⟩,⟨(R u36 Z1773 36),(R Z5442 u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2842,(R Z6312 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),(R Z4411 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1084 30),(R (R Z5107 u84 84) u93 93),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2126 121),(R (R Z5580 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6572,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z535,(R (R Z4792 u76 76) u90 90),Z535,Z535⟩,⟨(R u121 Z1276 121),(R Z5243 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5794 u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3501,(R Z6814 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4920 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R Z5367 u90 90),Z1574,Z1574⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6076 u99 99),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3763,Z7148,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R (R Z7678 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),(R Z5034 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,(R Z5512 u93 93),Z1893,Z1893⟩,⟨(R u116 Z2911 116),Z6372,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4582 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),(R (R Z5155 u84 84) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,Z5629,Z2183,Z2183⟩,⟨Z3324,(R Z6644 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4823 u76 76) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1369,(R Z5290 u124 124),Z1369,Z1369⟩,⟨(R u126 Z2384 126),(R Z5828 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,(R (R (R Z6869 u40 40) u68 68) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4938 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z5384 u90 90),Z1637,Z1637⟩,⟨(R u116 Z2589 116),Z6136,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3825,(R (R Z7278 u40 40) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4271 u90 90),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,(R (R Z5057 u84 84) u90 90),Z961,Z961⟩,⟨Z1955,(R Z5544 u93 93),Z1955,Z1955⟩,⟨(R u121 Z2955 121),Z6440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4733 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2222,(R Z5723 u124 124),Z2222,Z2222⟩,⟨Z3378,(R Z6731 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4867 u76 76) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1393,(R Z5320 u90 90),Z1393,Z1393⟩,⟨Z2415,(R Z5960 u68 68),Z2415,Z2415⟩,⟨Z3647,(R (R Z6966 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z783,Z4956,Z783,Z783⟩,⟨(R u65 Z1695 65),(R Z5400 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),(R Z6196 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3864,(R (R Z7418 u40 40) u104 104),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31432 ok31432)
