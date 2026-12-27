import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s38039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557561364520) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 123155772080218) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192781) (lf 123152416637018) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 882806691967041556) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9740061028098951421958) (lf 116555346771975) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11879702699) (lf 131948912263208) (lf 11879702699) (lf 11879702699)) (node (lf 8191327264458147414166) (lf 134700107169812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 972859988790345750) (lf 3326221) (lf 3326221))) (node (node (lf 10805715081) (lf 11543052312) (lf 10805715081) (lf 10805715081)) (node (lf 1564847) (lf 1080990365949755494) (lf 1564847) (lf 1564847)) (node (lf 53332689952801) (lf 134706147213416) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 123152416636952) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564253893) (lf 112157300310092) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642343) (lf 828744804203675660) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457393) (lf 1071978764487606352) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335429) (lf 116559776407636) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1117019161895043174) (lf 11745419427) (lf 11745419427)) (node (lf 14295916739) (lf 8855473106447699329120) (lf 14295916739) (lf 14295916739)) (node (lf 974935) (lf 8191264177221939052564) (lf 974935) (lf 974935))) (node (node (lf 1207006482650996746) (lf 123154631229530) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11216124826914795094032) (lf 1117024657037197352) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438565912) (lf 1103478676735262756) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293463) (lf 738678306798600224) (lf 3293463) (lf 3293463))) (node (node (lf 1677893651) (lf 11543461912) (lf 1677893651) (lf 1677893651)) (node (lf 14161584323) (lf 1008922877649223764) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 720650714149552136) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 999892582744703018) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 116558702215208) (lf 4228112407) (lf 4228112407)) (node (lf 927853687049044106) (lf 8265105231896812109908) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 7969786150348663422988) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 116561118584916) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 117660629778472) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 1103463281693196296) (lf 121510330785941) (lf 121510330785941)) (node (lf 1121531563521802424) (lf 7969687076654419230742) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 123152416636939) (lf 647199) (lf 647199)) (node (lf 417829) (lf 1117004869317623884) (lf 417829) (lf 417829)) (node (lf 1558297154224209946) (lf 134701583761450) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7969903254934091546656) (lf 3162407) (lf 3162407))) (node (node (lf 84023517438318590189256710) (lf 954875276826345496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14295802051) (lf 12885770330) (lf 14295802051) (lf 14295802051)) (node (lf 1603336999258325028) (lf 792708308187611144) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 999906881764573252) (lf 3440987) (lf 3440987))) (node (node (lf 1297054836638023696) (lf 131952939335792) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112713566560397) (lf 8486529211176512684116) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759)) (lf 12885098503))) (node (node (node (lf 7231862348606289805445) (lf 112159514902604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 116554273030184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1103473177566429196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7453277321781414592534) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 136347495776263) (lf 1695919) (lf 1695919)) (node (lf 135252682260630) (lf 123156845822042) (lf 135252682260630) (lf 135252682260630)) (node (lf 6510338079) (lf 134706147819630) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 792723701350400036) (lf 3375413) (lf 3375413))) (node (node (lf 48929945329673) (lf 1117009263874179096) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 136352327729258) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 130854232637544) (lf 3359079) (lf 3359079))) (node (node (lf 1008911880453062800) (lf 1117004868243882060) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5302214727) (lf 8486511197877514797142) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138960) (lf 720657311219318804) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 116558702665812)))) (node (node (node (node (lf 548869) (lf 126452897726504) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 131951865233498) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502292496) (lf 1080989262411497562) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 999900282278887444) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 1117009263874179083) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 123152416636968) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 1103469879702585366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 999881587628425238) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 117653515862040) (lf 1204243) (lf 1204243)) (node (lf 106115691323553) (lf 1117024660526923888) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 828743704423596040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 999900283486847014) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 125351439925272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14497136836) (lf 8855446073854818779212) (lf 14497136836) (lf 14497136836)) (node (lf 62129454227497) (lf 7969669056758351577100) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424627) (lf 1071978764487688286) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597575) (lf 123156845821963) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 12886310952) (lf 26940786663461) (lf 26940786663461)) (node (lf 963886882651390098) (lf 9150666047623862812768) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2040055) (lf 1071938082557263892) (lf 2040055) (lf 2040055))) (node (node (lf 95118293049477) (lf 9060565082) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 12886311002) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043093) (lf 1103490771363348516) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 828759099197227040) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 11543592984) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 1080980471687282772) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 738665111048454152) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 101166881767472) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 126454307012648) (lf 10805829783) (lf 10805829783)) (node (lf 113263322349706) (lf 8855401042256591503444) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676909) (lf 972878683977744396) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 12885639179) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 126456722931752) (lf 11611234467) (lf 11611234467)) (node (lf 121510330671253) (lf 1103472077786349576) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 7010483406417541988374) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 12819308711) (lf 1026937274816561236) (lf 12819308711) (lf 12819308711)) (node (lf 15101305037) (lf 134701986218032) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 972865487422292000) (lf 3309863) (lf 3309863))) (node (node (lf 10671546515) (lf 1026932871938015256) (lf 10671546515) (lf 10671546515)) (node (lf 125908377182403) (lf 1035951072483262560) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 999900281473581064) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 117660630351958) (lf 106113677910173) (lf 106113677910173)) (node (lf 130305886822541) (lf 1035944469642133588) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 7010438369321756573716) (lf 132507192058031) (lf 132507192058031)) (lf 117656804573208))) (node (node (node (lf 319495) (lf 112157300195339) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 116555346772008) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 1103492968776024076) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 972878684648833046) (lf 3383707) (lf 3383707))) (node (node (lf 2214731789) (lf 10469310488) (lf 2214731789) (lf 2214731789)) (node (lf 1556650) (lf 131952938975322) (lf 1556650) (lf 1556650)) (node (lf 105784551419033653416149022) (lf 134703462613062) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 101166076461092) (lf 3522869) (lf 3522869))) (node (node (lf 1270031589404983306) (lf 1035945568885194776) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12027736546106338197510) (lf 954875278302806092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 6493920523659648335884) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 1071965570347958342) (lf 3309929) (lf 3309929))) (node (node (lf 2886000675) (lf 1026937273742819412) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 8486529212276024311894) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 7453223277486374420500) (lf 132507192107185) (lf 132507192107185)) (lf 10469851147)))) (node (node (node (node (lf 548875) (lf 131950455947304) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 123155772162144) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078755344) (lf 1117019159478976602) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2040053) (lf 7453367392674450538516) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 1008923973335646294) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 125351439925288) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 134700241584150) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 720660608143589402) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 126450682626072) (lf 10134659219) (lf 10134659219)) (node (lf 106115624206496) (lf 1008918479602712652) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 8781316786604770230280) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 91266445082662) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 1080990361923141656) (lf 1302559) (lf 1302559)) (node (lf 14497136776) (lf 9150611993433217990732) (lf 14497136776) (lf 14497136776)) (node (lf 13282160193960349040680) (lf 7453205258689818394636) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375481))) (node (node (node (lf 1335443) (lf 11543592971) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 123156845821992) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 1080989262411546724) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 999880488116797460) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 136347495645195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 12886311018) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 134701181108260) (lf 15101272277) (lf 15101272277)) (node (lf 3326235) (lf 999900283084193824) (lf 3326235) (lf 3326235))) (node (node (lf 116558702747794) (lf 116561118134296) (lf 116558702747794) (lf 116558702747794)) (node (lf 55530505150531) (lf 1026938375670366294) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 6494001586253917896712) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8191327243009885143088) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 12886311068) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 116555346821204) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 8781541968785162420236) (lf 7584211051) (lf 7584211051)) (lf 136348502523915))) (node (node (node (lf 11074084997) (lf 125357211287563) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 954875276826345512) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 134702523547656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640652350) (lf 7969714098252183502870) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302667) (lf 1080989262411497483) (lf 1302667) (lf 1302667)) (node (lf 16577405095) (lf 1117009267364134996) (lf 16577405095) (lf 16577405095)) (node (lf 14832738461) (lf 134702926594110) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768341) (lf 1117004865827602456) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369674949) (lf 1035953271506518116) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820014244) (lf 74773770665992) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490145) (lf 111063023288394) (lf 3490145) (lf 3490145))) (node (node (lf 123705863938193) (lf 126456723374182) (lf 123705863938193) (lf 123705863938193)) (node (lf 1062970472097464460) (lf 1117009263874359380) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436039342) (lf 6051225691885624573972) (lf 131957436039342) (lf 131957436039342)) (lf 7113736203))) (node (node (node (lf 1368199) (lf 963886874261880843) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1026938369496236072) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 1103512759985618956) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 7453340372176197894166) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 117658213859352) (lf 3288473609) (lf 3288473609)) (node (lf 12752076954) (lf 123156845903968) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926440472734) (lf 134704670638160) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 999889284209819684) (lf 3350935) (lf 3350935))) (node (node (lf 10671579283) (lf 123151745499160) (lf 10671579283) (lf 10671579283)) (node (lf 13893165251) (lf 8412679180088710447180) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365720846502) (lf 7305577262904345001996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 1071965570348154950) (lf 3441003) (lf 3441003))) (node (node (lf 11476983971) (lf 1117009266290393172) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 1035945569153761366) (lf 16040714443) (lf 16040714443)) (node (lf 16175186096) (lf 828753600833699860) (lf 16175186096) (lf 16175186096)) (lf 11543052299)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886310923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1080989265364385892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704933395) (lf 8486529217773582450784) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 891794095449096212) (lf 991351) (lf 991351))) (node (node (lf 1155085) (lf 1080981567373705302) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 1080990361923141672) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769429) (lf 1103489671583268896) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 972878684917268506) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 12886310936) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 1080976073640771660) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 6051252706886319079432) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457357) (lf 1071947978162110502) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 1117024657037197336) (lf 6375612447) (lf 6375612447)) (node (lf 58829979639883) (lf 1080976068272013388) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 738667311682322444) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473785))) (node (node (node (lf 1089541) (lf 136350985707640) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 131952938975272) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544182333624451366932) (lf 1117019159479009382) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307046488) (lf 6493947550754970746902) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 253969) (lf 1026943867054456843) (lf 253969) (lf 253969)) (node (lf 1080969475564880016) (lf 112161729495116) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1117015867454570708) (lf 134701315129382) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 891800692518862880) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 125357211287576) (lf 1237015) (lf 1237015)) (node (lf 55531042021381) (lf 1117010368217940054) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 747672311913824264) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227993) (lf 972881985465417790) (lf 3227993) (lf 3227993))) (node (node (lf 14966841503) (lf 123156846313568) (lf 14966841503) (lf 14966841503)) (node (lf 1495237412451287052) (lf 8486511196778003169364) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210991) (lf 909804097522712588) (lf 7584210991) (lf 7584210991)) (lf 9060024344))) (node (node (node (lf 13221601413) (lf 131954281152523) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 112157300195368) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 134699302060040) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 738672809240461334) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 104465954029718) (lf 1035945573582946390) (lf 104465954029718) (lf 104465954029718)) (node (lf 6510338139) (lf 16443179088) (lf 6510338139) (lf 6510338139)) (node (lf 3211569) (lf 8781397866791225835556) (lf 3211569) (lf 3211569))) (node (node (lf 48930482233367) (lf 1026937269984591896) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289221) (lf 126456722964582) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8781650052977196253192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 999917876880851032) (lf 3424613) (lf 3424613))) (node (node (lf 1008894837821505680) (lf 954875281658249292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465227) (lf 117654858448982) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 7305631310497920057364) (lf 62129856913489) (lf 62129856913489)) (lf 10470088744))) (node (node (node (lf 22541666230281) (lf 1026937272333533268) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468971) (lf 123151745499176) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 1103473178103300116) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 8191246163922941165590) (lf 3195149) (lf 3195149))) (node (node (lf 5436219409) (lf 126454307012632) (lf 5436219409) (lf 5436219409)) (node (lf 12953575599) (lf 125355869159524) (lf 12953575599) (lf 12953575599)) (node (lf 122609909481630) (lf 134704670769240) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227973) (lf 8191147093527231856678) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682651) (lf 131948912263192) (lf 121506840682651) (lf 121506840682651)) (node (lf 15503843527) (lf 9150548943038434689100) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 1071967769371410506) (lf 3309935) (lf 3309935))) (node (node (lf 1351717) (lf 1035945572509204566) (lf 1351717) (lf 1351717)) (node (lf 1071978770998051014) (lf 1117010363385987158) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974899) (lf 828759098391920660) (lf 974899) (lf 974899)) (lf 112155286634503))))) (node (node (node (node (node (lf 90117) (lf 123151745089543) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 125354795368538) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750395921) (lf 1080987063388209242) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 909828289731313684) (lf 2023669) (lf 2023669))) (node (node (lf 9731907717) (lf 116555346771979) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 136347495645224) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571222) (lf 1103500665894404116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 82470352060438) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 12885229592) (lf 11879456905) (lf 11879456905)) (node (lf 1564831) (lf 1117019162968784998) (lf 1564831) (lf 1564831)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682645) (lf 1080987063388209176) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277897) (lf 1117004865827717196) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243881) (lf 7010438364923710062604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3482023) (lf 130849266532432) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 117659288002646) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 131951865233514) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 8781559987581718446100) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 125351037190155) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155862660448272) (lf 112163072344140) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12691900407449987498008) (lf 134702523777060) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231))) (node (node (lf 1677893637) (lf 123156845821976) (lf 1677893637) (lf 1677893637)) (node (lf 15235326147) (lf 1026937276158738516) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 6125057697579801018376) (lf 7181475939) (lf 7181475939)) (node (lf 3260753) (lf 101166881570864) (lf 3260753) (lf 3260753))) (node (node (lf 6375596055) (lf 10469720104) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 8412679184486756958292) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177933) (lf 882806691430170636) (lf 16175177933) (lf 16175177933)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 117660630179926) (lf 1409392645) (lf 1409392645)) (node (lf 1342097980609806346) (lf 12885639208) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 117112149942421) (lf 1103464381204840456) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905573990584) (lf 693636812966674454) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647215) (lf 1080987064931844192) (lf 647215) (lf 647215)) (node (lf 417813) (lf 963886880033259604) (lf 417813) (lf 417813)) (node (lf 1558295504352788506) (lf 134702523875376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 972865486348484640) (lf 3211559) (lf 3211559))) (node (node (lf 10256777027746147745798) (lf 963882476215304216) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 15369543875) (lf 131954281152602) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727093284) (lf 8781442887394336833544) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473755) (lf 107764488405060) (lf 3473755) (lf 3473755))) (node (node (lf 10625756950164884619280) (lf 136350985846904) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121509793849485) (lf 1026937270387376212) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 6051207677487115059220) (lf 7449927727) (lf 7449927727)) (lf 12886007832))) (node (node (node (lf 1105927) (lf 1026932871938015243) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 1008922871206674472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748167) (lf 1103478675124649996) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581133446) (lf 136347495776267) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711688377) (lf 125355869110362) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 134702925938750) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 8781442902787499622436) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233353) (lf 117653784674328) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630687883331) (lf 1117024661869101168) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 1071964470836527172) (lf 3408231) (lf 3408231))) (node (node (lf 1335331) (lf 963886878959517780) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 1008923971389489238) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 828752501322055700) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 125354795368455)))) (node (node (node (node (lf 155655) (lf 126450682626059) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 136349911810138) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396716465226540220432) (lf 1117018059967332442) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 101165002719252) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 1117009265149542484) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1080987063388209192) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1103472078725873686) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 8781650060673777647638) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 6040125464) (lf 1543675923) (lf 1543675923)) (node (lf 106115288670369) (lf 954875284074168396) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401054597152) (lf 7305577260705321746440) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 101166210678822) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084556) (lf 1080989262411497496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118760544960648) (lf 9150593979034708475980) (lf 118760544960648) (lf 118760544960648)) (node (lf 66527500738601) (lf 675616916899020812) (lf 66527500738601) (lf 66527500738601)) (lf 3473779))) (node (node (node (lf 1204363) (lf 125355869397092) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 112161729380392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 1035953265735155812) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 8191327227616722354196) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 7114276875) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 123158188621920) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272279) (lf 134701180911652) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 131952938975256) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 1117009268706312276) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 8191093033839028895752) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 7969885249331675054128) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 10469851176) (lf 12819112095) (lf 12819112095)) (node (lf 1679437) (lf 9150548947436481200212) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 999900281742016524) (lf 15906480301) (lf 15906480301)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 123158188318816) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 12885770280) (lf 11745452195) (lf 11745452195)) (node (lf 9003002018649834406084) (lf 1103473177297993736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16376496348) (lf 7305631311597431685142) (lf 16376496348) (lf 16376496348))) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 12819308695) (lf 1035944474071318612) (lf 12819308695) (lf 12819308695)) (node (lf 15101304989) (lf 1103500667773452336) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 8781623044573571514400) (lf 3326247) (lf 3326247))) (node (node (lf 14429642899) (lf 1035940071326973976) (lf 14429642899) (lf 14429642899)) (node (lf 14295867589) (lf 123158188081248) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820260004) (lf 101164197412872) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375457) (lf 111063023091786) (lf 3375457) (lf 3375457))) (node (node (lf 123705863954589) (lf 12886179930) (lf 123705863954589) (lf 123705863954589)) (node (lf 1062970472097464516) (lf 8855473099850629562452) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436235982) (lf 675621313334919188) (lf 131957436235982) (lf 131957436235982)) (lf 9060433944))) (node (node (node (lf 581639) (lf 1080976068271767563) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1080980466318344232) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 134699570298892) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 999900282413105174) (lf 3178761) (lf 3178761))) (node (node (lf 3288473613) (lf 11544002584) (lf 3288473613) (lf 3288473613)) (node (lf 1556634) (lf 136350985551962) (lf 1556634) (lf 1556634)) (node (lf 123710025162959) (lf 134703462809670) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244351) (lf 8191264186018032074788) (lf 3244351) (lf 3244351))) (node (node (lf 10404368998033136959498) (lf 117654858416152) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736550504384708614) (lf 8855392030659290234956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342697) (lf 972886378143219782) (lf 3342697) (lf 3342697))) (node (node (lf 11208532131) (lf 1035944472997576788) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 1026938369899003990) (lf 7449862223) (lf 7449862223)) (node (lf 16175186156) (lf 738671708118220820) (lf 16175186156) (lf 16175186156)) (lf 131951865233419)))) (node (node (node (node (lf 286739) (lf 131948911853579) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 1080987066341130336) (lf 56627600613411) (lf 56627600613411)) (node (lf 1728595) (lf 131948912394330) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 882786896194338836) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 1035945568885194763) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1080989262411497512) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 134702523695130) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 828753601236353050) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 7113867288) (lf 10403094675) (lf 10403094675)) (node (lf 106115221553312) (lf 1026932878112227404) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709890961569) (lf 828744803935240200) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342667) (lf 1071947978161913894) (lf 3342667) (lf 3342667))) (node (node (lf 2214846491) (lf 1117019159478976536) (lf 2214846491) (lf 2214846491)) (node (lf 14497120392) (lf 1035940071595622476) (lf 14497120392) (lf 14497120392)) (node (lf 13282196226605860044840) (lf 7969714092754625363980) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408249))) (node (node (node (lf 1597587) (lf 131952938975243) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 125355869110312) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 1117018059967381604) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264484952) (lf 8781650059574266019860) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7526974222789667537028) (lf 136348770959450) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 131954281644144) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930389) (lf 1103475378334548006) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 101165808025632) (lf 3178785) (lf 3178785))) (node (node (lf 116558232961156) (lf 117660629778456) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042021443) (lf 1035945574925123670) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 828753600028393480) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 972874283515314224) (lf 3359063) (lf 3359063))) (node (node (lf 14966579355) (lf 116559776546900) (lf 14966579355) (lf 14966579355)) (node (lf 44535388872717) (lf 1080980466318393428) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 909804095912099852) (lf 7584211047) (lf 7584211047)) (lf 10470088728))) (node (node (node (lf 13221568645) (lf 126456723202150) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 112156226453544) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834291348) (lf 1103486371437723656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014640521278) (lf 8191075027137100775446) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 16577405079) (lf 117659287634006) (lf 16577405079) (lf 16577405079)) (node (lf 1008927826794610844) (lf 134703329247300) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244331) (lf 747687703466000420) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 963886874261880856) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295801989) (lf 125357211336804) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 8191327221019652587528) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 118759604551760) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454621) (lf 12886179946) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707854107422429315212) (lf 9150666041026793046100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 693635711844433940) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 136348502523928))) (node (node (node (lf 1630343) (lf 1008922871206674439) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1035945568885194792) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631447) (lf 1103464382010146836) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449))) (node (node (lf 5435957257) (lf 10469720088) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 1080987067414872160) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 16442523728) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 1071946878650482724) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 125351037190168) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14430036163) (lf 8486466156383682871372) (lf 14430036163) (lf 14430036163)) (node (lf 1071983720075411622) (lf 7453151215494289850380) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 111057654382666) (lf 3457387) (lf 3457387))) (node (node (lf 15235080355) (lf 117658213892182) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 8855473100950141190230) (lf 14966972615) (lf 14966972615)) (node (lf 16175169712) (lf 747678908983590932) (lf 16175169712) (lf 16175169712)) (lf 12885229575)))) (node (node (node (node (lf 1106053) (lf 112161729380363) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 1117018062383415396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107619411) (lf 1026943867457142880) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 891794097059708948) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206973497100812292) (lf 1117010364392734806) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1369121227842846736) (lf 1117019159478976552) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332287332377) (lf 134700912476192) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 101165405372442) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 112161729380376) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 1117004870659801164) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062240) (lf 6125039683181291503624) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490125) (lf 101166479114282) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 11544002600) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 1117004865827848268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 828753600296828940) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506553))) (node (node (node (lf 872488965) (lf 116561118134279) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 136350985551912) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531270608053633044) (lf 9150666050922397696102) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437720) (lf 828747003898052630) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 647185) (lf 1035951068658057312) (lf 647185) (lf 647185)) (node (lf 1080969475564863632) (lf 1008918478260535372) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232909840411) (lf 134701315325990) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 891800694129475616) (lf 3326241) (lf 3326241))) (node (node (lf 47830433718291) (lf 12885770264) (lf 47830433718291) (lf 47830433718291)) (node (lf 11953868503918561476612) (lf 123158187999322) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603338648727339076) (lf 8781397851398063046664) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342681) (lf 104465953521726) (lf 3342681) (lf 3342681))) (node (node (lf 1318945) (lf 125355869569124) (lf 1318945) (lf 1318945)) (node (lf 1495239061920055308) (lf 1008922871877861460) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449960551) (lf 76972793921548) (lf 7449960551) (lf 7449960551)) (lf 2684551179))) (node (node (node (lf 11074183301) (lf 136352327852152) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1080976068271767592) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1103463281961631756) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 1117019159478976523) (lf 1695879) (lf 1695879)) (node (lf 135252682408102) (lf 117659287765078) (lf 135252682408102) (lf 135252682408102)) (node (lf 53332690034719) (lf 134704671424600) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 7453250307880231714852) (lf 3244337) (lf 3244337))) (node (node (lf 48929945346057) (lf 1035944469373550616) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311429) (lf 1080990367291932774) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1071931485487693832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 118759604682840) (lf 3457381) (lf 3457381))) (node (node (lf 1008911880453079196) (lf 1008918477186793548) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436465223) (lf 1080981565830021206) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 7453205263087864905748) (lf 62129856913457) (lf 62129856913457)) (lf 11544002571))) (node (node (node (lf 79790579942186610048679940) (lf 1026937269984591883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 125351037190184) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 1103478675661520916) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 891795196571336726) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 10469851160) (lf 9731940489) (lf 9731940489)) (node (lf 12953575583) (lf 1080989266438127716) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1103512765085892696) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 792724800862027814) (lf 3260741) (lf 3260741))) (node (node (lf 86322065875085) (lf 136347495645208) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909063) (lf 1008918473160212556) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243941) (lf 666609717644263436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342703) (lf 118754235842640) (lf 3342703) (lf 3342703))) (node (node (lf 6778298403) (lf 117658214023254) (lf 6778298403) (lf 6778298403)) (node (lf 53331750412365) (lf 9150666042126304673878) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 7305703368091958116372) (lf 811091) (lf 811091)) (lf 112155286634507))))) (node (node (node (node (node (lf 155653) (lf 123154362794024) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 126454307012698) (lf 94569074278532) (lf 94569074278532)) (node (lf 62127843418129) (lf 1117015860944044122) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007267) (lf 101165002522644) (lf 2007267) (lf 2007267))) (node (node (lf 79174032212100) (lf 1080980466318344203) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 1026943867054456872) (lf 12819243183) (lf 12819243183)) (node (lf 9076770979996205891734) (lf 134700107366420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 8191327228716233981974) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 112155286634520) (lf 11879587985) (lf 11879587985)) (node (lf 106115691389105) (lf 131952938975338) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 5534689829625983565832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 101166210482214) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682637) (lf 1117015860944044056) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564253833) (lf 8412724216084984234060) (lf 14564253833) (lf 14564253833)) (node (lf 66527500754985) (lf 7453160222693544607756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359091) (lf 999917871512141912) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204359) (lf 11543461899) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 136349911810154) (lf 15503581351) (lf 15503581351)) (node (lf 14430134467) (lf 1080987063388291168) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 972858889278717972) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 126452897726554) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783085) (lf 116561118855252) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509781) (lf 1103486373316771876) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490073) (lf 8191102054232423186464) (lf 3490073) (lf 3490073))) (node (node (lf 5704458261) (lf 125355869110296) (lf 5704458261) (lf 5704458261)) (node (lf 13624729795) (lf 1035944475413495892) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 6493992579054663139336) (lf 6778806339) (lf 6778806339)) (node (lf 3293521) (lf 972878686393663536) (lf 3293521) (lf 3293521))) (node (node (lf 6375858207) (lf 123155772080168) (lf 6375858207) (lf 6375858207)) (node (lf 113263389532298) (lf 8486466160781729382484) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177901) (lf 909828289194442764) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 12885639175) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 123158187999272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237781) (lf 1103466580228128776) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007277) (lf 6493974572352735019030) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 1080987063388209163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 303125) (lf 116559776006228) (lf 303125) (lf 303125)) (node (lf 12765570287405265141786) (lf 1103489672657010736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 87967910199328) (lf 3227943) (lf 3227943))) (node (node (lf 10256777031044749778950) (lf 112156226453528) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 117111747289283) (lf 136352327729242) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 891813890416492552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 999907981276201030) (lf 3490139) (lf 3490139))) (node (node (lf 1297089471455674384) (lf 112163072213068) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 130305886871693) (lf 8855464092651374805076) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 6124994653782087483412) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12885098507))) (node (node (node (lf 73735) (lf 1035940071326973963) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 1026937269984591912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 134702523580428) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 792716004769005590) (lf 3482023) (lf 3482023))) (node (node (lf 1187857) (lf 136348770959466) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 126455380754522) (lf 16644571321) (lf 16644571321)) (node (lf 6376087631) (lf 134703328395332) (lf 6376087631) (lf 6376087631)) (node (lf 3473717) (lf 972878685588357156) (lf 3473717) (lf 3473717))) (node (node (lf 10330573015638421438472) (lf 1008923970718318616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 56630687948871) (lf 954875277229064268) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 7969903275824812474438) (lf 3424615) (lf 3424615))) (node (node (lf 2617548835) (lf 116558702264404) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8855446079352376918102) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 7231862348601457147924) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 125354795368459)))) (node (node (node (node (lf 155659) (lf 7113867271) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 1026943870812586080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 101553901350691461298487312) (lf 126450951569498) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 855765300040679444) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 117656804606038) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1117015860944044072) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 134702523662358) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 1071939182069088278) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 123151745089560) (lf 1812111379) (lf 1812111379)) (node (lf 106115624272048) (lf 963882483328925772) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212121) (lf 8191020976244990836744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162443) (lf 1071957877524906022) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 1117018059967332376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13289160840) (lf 1026932872340865100) (lf 13289160840) (lf 13289160840)) (node (lf 66528037642281) (lf 7453178237092054122508) (lf 66528037642281) (lf 66528037642281)) (lf 3506547))) (node (node (node (lf 1335435) (lf 125355869110283) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 116559775957032) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369477) (lf 8855473108646722584676) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 972858890352525332) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 9329000538) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 125357211877476) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930391) (lf 1103500666968145956) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 7969786161343779700768) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 136350985551896) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235375299) (lf 117660629811286) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 738665112659066888) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 7969903263730184568880) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 131951865233448) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921925) (lf 1008922871206723668) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 101164465848332) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 123158187999243) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 131954281152552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406036) (lf 1103475376321282056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7449862207) (lf 7453205264187376533526) (lf 7449862207) (lf 7449862207))) (node (node (lf 1433745) (lf 1035953265466703883) (lf 1433745) (lf 1433745)) (node (lf 16577454265) (lf 116559776137300) (lf 16577454265) (lf 16577454265)) (node (lf 14832804045) (lf 134701986414640) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 999887085186564128) (lf 3457321) (lf 3457321))) (node (node (lf 14429708439) (lf 112157300195352) (lf 14429708439) (lf 14429708439)) (node (lf 15369609413) (lf 1080987068757049440) (lf 15369609413) (lf 15369609413)) (node (lf 1099004218327990436) (lf 882780300735184904) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 972888582535184458) (lf 3408225) (lf 3408225))) (node (node (lf 123708011454623) (lf 123158188490848) (lf 123708011454623) (lf 123708011454623)) (node (lf 990904631520952460) (lf 9150621005030519259220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957436235950) (lf 8191029990041315360788) (lf 131957436235950) (lf 131957436235950)) (lf 123154362794008))) (node (node (node (lf 1122439) (lf 963886874261880839) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 1103503963892465676) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 101165136936982) (lf 3211529) (lf 3211529))) (node (node (lf 5435957261) (lf 12886179864) (lf 5435957261) (lf 5435957261)) (node (lf 12752076954) (lf 1026943871886327904) (lf 12752076954) (lf 12752076954)) (node (lf 123710025162911) (lf 134703731048522) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277119) (lf 909817291662245924) (lf 3277119) (lf 3277119))) (node (node (lf 10671595675) (lf 1080981565829988376) (lf 10671595675) (lf 10671595675)) (node (lf 12027736550504854511622) (lf 9150539935839179931724) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359083) (lf 999907975907491910) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 116558702395476) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 8855464093750886432854) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990128) (lf 8191093040436098662420) (lf 132507124990128) (lf 132507124990128)) (lf 136349911810059)))) (node (node (node (node (lf 548883) (lf 136348502523944) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 1117015863360159840) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839167571) (lf 136347495776346) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 8781532965983954173972) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 117656804737110) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 1103472079396962336) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 7453250302382673575962) (lf 3277077) (lf 3277077))) (node (node (lf 14161191059) (lf 131948911853592) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1035940077366984780) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 8191029983444245594120) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375437) (lf 8191327237512327004198) (lf 3375437) (lf 3375437))) (node (node (lf 2214846487) (lf 131948912394264) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 6272631652368769122316) (lf 61030076801067) (lf 61030076801067)) (lf 3424633))) (node (node (node (lf 1597603) (lf 136350985674872) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 126455380754472) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522516036) (lf 9150666049822886068324) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161192) (lf 1071938082557460500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7527046280383705464964) (lf 1026943867054456839) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880044) (lf 136352328155256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711885013) (lf 1103478676869480486) (lf 16711885013) (lf 16711885013)) (node (lf 3211553) (lf 882793494874718240) (lf 3211553) (lf 3211553))) (node (node (lf 954848892909928580) (lf 12885639192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 117660629942358) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 747672310303211528) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 8781623053369664536624) (lf 3490135) (lf 3490135))) (node (node (lf 12819095703) (lf 117659288174678) (lf 12819095703) (lf 12819095703)) (node (lf 1495239061920104516) (lf 1117009263874228308) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897071) (lf 7969903243938975268876) (lf 62129856897071) (lf 62129856897071)) (lf 10470121496))) (node (node (node (lf 10000375941) (lf 126456722931723) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1026932871938015272) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1103489669972656136) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 720658410730946582) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695883) (lf 126450951569419) (lf 1695883) (lf 1695883)) (node (lf 12819161239) (lf 1008923975818674262) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 134703463465030) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 8191102056431446442020) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346069) (lf 116554273030168) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369543813) (lf 1080989267780304996) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616135) (lf 972852293282758664) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 122058139484240) (lf 3375461) (lf 3375461))) (node (node (lf 123708011454609) (lf 131954281513072) (lf 123708011454609) (lf 123708011454609)) (node (lf 1062970472097415308) (lf 1026938369496268886) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407076245678) (lf 6125039689778361270292) (lf 131407076245678) (lf 131407076245678)) (lf 136347495104523))) (node (node (node (lf 1122313) (lf 1008922873824018516) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1080981565829988392) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 1103469879568367636) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))) (node (node (lf 3288604689) (lf 123155772080152) (lf 3288604689) (lf 3288604689)) (node (lf 174826577051678) (lf 1117015864433901664) (lf 174826577051678) (lf 174826577051678)) (node (lf 123160269275294) (lf 134706147213392) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 828755801064947750) (lf 3178821) (lf 3178821))) (node (node (lf 88521223397525) (lf 126450683035672) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503777987) (lf 963882477557563468) (lf 15503777987) (lf 15503777987)) (node (lf 1108012517094375590) (lf 666609716033650700) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 972888577166475338) (lf 3506539) (lf 3506539))) (node (node (lf 15235113123) (lf 1008923974744932438) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 9150621006130030886998) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8781397857995132813332) (lf 974947) (lf 974947)) (lf 12886007848)))) (node (node (node (node (lf 1138821) (lf 116559776374868) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 126454307045478) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5839151123) (lf 8855464099248444571744) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 8781541973183208931348) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797105876965343236) (lf 123154362794074) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 131948912394280) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865689) (lf 134700912672800) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 6125057710773940551712) (lf 3227927) (lf 3227927))) (node (node (lf 945840594210685075) (lf 116559775957016) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 13356277955) (lf 963886881375436884) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844512) (lf 828750301493461000) (lf 123709823844512) (lf 123709823844512)) (node (lf 3178833) (lf 909820590197129258) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 12886179880) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 7453250294686092181516) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 116561118552148) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 112163071557672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1531272257522401300) (lf 1117024657037197418) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437688) (lf 7010456384819777716246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 385035) (lf 1035951066443415563) (lf 385035) (lf 385035)) (node (lf 417827) (lf 112161729626188) (lf 417827) (lf 417827)) (node (lf 1558297154224275530) (lf 1103478677137915946) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 8781541979780278698016) (lf 3227941) (lf 3227941))) (node (node (lf 47830836387863) (lf 131954281152536) (lf 47830836387863) (lf 47830836387863)) (node (lf 11953940561512599404548) (lf 125357211287642) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603338648727339044) (lf 828759097586614280) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359067) (lf 909834889216999492) (lf 3359067) (lf 3359067))) (node (node (lf 53328528793625) (lf 126455381196902) (lf 53328528793625) (lf 53328528793625)) (node (lf 121509793849541) (lf 8855446078252865290324) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833839) (lf 972854492306014220) (lf 61030076833839) (lf 61030076833839)) (lf 9328459800))) (node (node (node (lf 13221666949) (lf 136352327729163) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1117004865827602472) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 1103469879031496716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 1117019160754192486) (lf 1433759) (lf 1433759)) (node (lf 135252682408086) (lf 1080981569856733270) (lf 135252682408086) (lf 135252682408086)) (node (lf 6510338135) (lf 134705074077790) (lf 6510338135) (lf 6510338135)) (node (lf 3309873) (lf 828759099465662500) (lf 3309873) (lf 3309873))) (node (node (lf 18143619751945) (lf 116555346771992) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182341) (lf 1117019164310962278) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 5534689831825006821388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 1071975470918910040) (lf 3506533) (lf 3506533))) (node (node (lf 8265006124671624773776) (lf 1026932875696308300) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6376005711) (lf 1117010363385856086) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 720657309608706068) (lf 62129856716849) (lf 62129856716849)) (lf 12886179851))) (node (node (node (lf 9739988966106397196292) (lf 1026937272601968724) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 126450683035688) (lf 7449468967) (lf 7449468967)) (node (lf 135804116066455) (lf 134702523645972) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260685) (lf 7969903249436533407766) (lf 3260685) (lf 3260685))) (node (node (lf 10805715085) (lf 131951865233432) (lf 10805715085) (lf 10805715085)) (node (lf 12953575599) (lf 1117018063457157220) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 134705073422430) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293509) (lf 855785095410728998) (lf 3293509) (lf 3293509))) (node (node (lf 121506572230805) (lf 1026943867054456856) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044291) (lf 1026932871938129996) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375473) (lf 1071975465952673872) (lf 3375473) (lf 3375473))) (node (node (lf 6778331173) (lf 1080981568782991446) (lf 6778331173) (lf 6778331173)) (node (lf 62127843434573) (lf 1026943867054456922) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 7969786154746709934100) (lf 811059) (lf 811059)) (lf 116553870016519))))) (node (node (node (node (node (lf 286725) (lf 125351036780551) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 10469851226) (lf 125355869642914) (lf 125355869642914)) (node (lf 62128917192721) (lf 125351439925338) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 972878684514615316) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 1117009264881107028) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 1035951066443415592) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061472918) (lf 1103512760522489876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 972859989864153110) (lf 3244303) (lf 3244303))) (node (node (lf 792721505079361672) (lf 116553870016536) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106115691389089) (lf 136350985551978) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315872) (lf 5903624711100845686792) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 972878685722574886) (lf 3260743) (lf 3260743))) (node (node (lf 720662262378037388) (lf 1035953265466703896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564237449) (lf 1008918473831350348) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642341) (lf 675616915288408076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391859) (lf 1071975465952804952) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335431) (lf 123156846141536) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1117024659453182064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 1117015860944126048) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 81370840432660) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552868493) (lf 126450683035659) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 117660630483030) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384981) (lf 1103489671851704356) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 747685506053357600) (lf 3162395) (lf 3162395))) (node (node (lf 10182981044251920580612) (lf 126455380754456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 116561118314580) (lf 14161600707) (lf 14161600707)) (node (lf 6778806307) (lf 828752500516749320) (lf 6778806307) (lf 6778806307)) (node (lf 3342673) (lf 999900284157935664) (lf 3342673) (lf 3342673))) (node (node (lf 10805829787) (lf 125354795368488) (lf 10805829787) (lf 10805829787)) (node (lf 112163810721930) (lf 963886875604074580) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676941) (lf 101164465651724) (lf 15906676941) (lf 15906676941)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 12886007898) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 125357211287592) (lf 11745468587) (lf 11745468587)) (node (lf 119311307415701) (lf 1103469878763061256) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 828750302432985110) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 1117015860944044039) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 1008922876307046484) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305045) (lf 1103490772168654896) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 8191327234213792120864) (lf 3260711) (lf 3260711))) (node (node (lf 10256777031044682629126) (lf 1008918473160097816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 1026943873228505184) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 972878683709308936) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 108864000032838) (lf 3277151) (lf 3277151))) (node (node (lf 10625756950164884619280) (lf 116561118724180) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121509793800333) (lf 9150611997831264501844) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 828744804740546580) (lf 132507192058063) (lf 132507192058063)) (lf 117653515730951))) (node (node (node (lf 188423) (lf 112157300195335) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 1035944469373550632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 1103489670241091596) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 909828289865531414) (lf 3514795) (lf 3514795))) (node (node (lf 1140957193) (lf 1117024657037197323) (lf 1140957193) (lf 1140957193)) (node (lf 12819194011) (lf 11543593050) (lf 12819194011) (lf 12819194011)) (node (lf 6376087583) (lf 134703328591940) (lf 6376087583) (lf 6376087583)) (node (lf 3506485) (lf 999900283352629284) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 1026938369496236056) (lf 1269787) (lf 1269787)) (node (lf 12027664488512300269574) (lf 8412670172889455689804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 108858631127110) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 1008922875233304660) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792259289136) (lf 7305649324896429572116) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 126454307012619)))) (node (node (node (node (lf 286731) (lf 131948911853575) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 1035951070067343456) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396716473473078771728) (lf 1080990361923141722) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 135256306630866) (lf 8781505944386189901844) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 614411) (lf 1008923970718318599) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 1103500666028621846) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 125351036780568) (lf 1812127763) (lf 1812127763)) (node (lf 106115624272032) (lf 112163071672396) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025212065) (lf 666607518621007880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195211) (lf 8191246172719034187814) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489035404) (lf 126450951569432) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760544960648) (lf 8855464088253328293964) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860044900) (lf 7305631306099873546252) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3252619))) (node (node (node (lf 1597579) (lf 126455380754443) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 11543461928) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972369429) (lf 9150621013826612281444) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023639) (lf 8781623037976501747732) (lf 2023639) (lf 2023639))) (node (node (lf 112711552966797) (lf 131948912263179) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 126456723505254) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885015) (lf 1103503965503078436) (lf 16711885015) (lf 16711885015)) (node (lf 3293467) (lf 972878685319921696) (lf 3293467) (lf 3293467))) (node (node (lf 954848892909928580) (lf 112163071557656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 1008923977160851542) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 972874282441506864) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 136349911810088) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 1026937269984641108) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 7453376395475658784780) (lf 62129856929895) (lf 62129856929895)) (lf 117656804573195))) (node (node (node (lf 10000343173) (lf 125357211287559) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 136352327729192) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 1103478674856214536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640652382) (lf 720658409120333846) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695889) (lf 1080989262411497479) (lf 1695889) (lf 1695889)) (node (lf 12416508055) (lf 1080980470345105492) (lf 12416508055) (lf 12416508055)) (node (lf 14832803997) (lf 1103512762401538096) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 6494001601647080685604) (lf 3162411) (lf 3162411))) (node (node (lf 963857191810515078) (lf 1080976068271767576) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13758931077) (lf 1117015865776078944) (lf 13758931077) (lf 13758931077)) (node (lf 9003074083391570215076) (lf 8191246156226359771144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440993) (lf 999910180299456586) (lf 3440993) (lf 3440993))) (node (node (lf 106113677893777) (lf 125357211746404) (lf 106113677893777) (lf 106113677893777)) (node (lf 1062962225558880396) (lf 1080980466318524500) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317645164718) (lf 675621314945531924) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126450682494987))) (node (node (node (lf 1237127) (lf 963886877550231636) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1008923970718318632) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415255) (lf 134699570495500) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 116558702215192) (lf 2214731785) (lf 2214731785)) (node (lf 1392794) (lf 1035951071141085280) (lf 1392794) (lf 1392794)) (node (lf 123160269340878) (lf 134703731245130) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 90166933454884) (lf 3309887) (lf 3309887))) (node (node (lf 10537361555) (lf 1117010363385823256) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 963882476483821644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 7231790286609372577804) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 8781650087062056714310) (lf 3391851) (lf 3391851))) (node (node (lf 15235063971) (lf 1080980469271363668) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 9150611998930776129622) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990128) (lf 738671709728833556) (lf 132507124990128) (lf 132507124990128)) (lf 11543830568)))) (node (node (node (node (lf 548899) (lf 136347495235595) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 125354795417700) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107603027) (lf 1117024657037197402) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7453376399873705295892) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 117654858416139) (lf 1663115) (lf 1663115)) (node (lf 62125695688745) (lf 126450951569448) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882073) (lf 134702523744288) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326229) (lf 882806692369694746) (lf 3326229) (lf 3326229))) (node (node (lf 10403111059) (lf 136347495235608) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 112163071803468) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 675614717875765256) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391821) (lf 999890383721447462) (lf 3391821) (lf 3391821))) (node (node (lf 4228128799) (lf 136347495776280) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7453223273088327909388) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 136350985551883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 11543593000) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531272257522515988) (lf 1080990361923174502) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161176) (lf 5903651740395191353366) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046286980976582794) (lf 1026943869403299936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080961229026328720) (lf 954875282731991116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 134702523793446) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 7453376406470775062560) (lf 3244321) (lf 3244321))) (node (node (lf 116558702747780) (lf 123158187999256) (lf 116558702747780) (lf 116558702747780)) (node (lf 55530505150469) (lf 1080981571198910550) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 1071953475720249392) (lf 3178841) (lf 3178841))) (node (node (lf 14966579351) (lf 11544002650) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104460) (lf 8412724220483030745172) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211023) (lf 8191264172823892541452) (lf 7584211023) (lf 7584211023)) (lf 2684551175))) (node (node (node (lf 11074117765) (lf 12885770251) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 1035940071326973992) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775721031) (lf 134699301863432) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 8191093041535610290198) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 1080990361923141643) (lf 1302663) (lf 1302663)) (node (lf 16577454231) (lf 1026938374328189014) (lf 16577454231) (lf 16577454231)) (node (lf 53332690034775) (lf 134703731900490) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 747687705076613156) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768329) (lf 1008922871206674456) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377247941) (lf 1117018064799334500) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 999873891047030792) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 12348883024) (lf 3391845) (lf 3391845))) (node (node (lf 864779649745649808) (lf 136352328024184) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1695823) (lf 1035945568885227606) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 828750302298767380) (lf 1974385) (lf 1974385)) (lf 10469310471))) (node (node (node (lf 22541666164741) (lf 1008922871206674443) (lf 22541666164741) (lf 22541666164741)) (node (lf 4228243499) (lf 1117010363385823272) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 1103472078591655956) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 882787997316579350) (lf 3178765) (lf 3178765))) (node (node (lf 5436088337) (lf 125354795368472) (lf 5436088337) (lf 5436088337)) (node (lf 1581247) (lf 1035953270164340836) (lf 1581247) (lf 1581247)) (node (lf 1008928926440472734) (lf 1103503968992739416) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 828759099599880230) (lf 3195205) (lf 3195205))) (node (node (lf 88521223397517) (lf 7114276888) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430101703) (lf 8855401037858544992332) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365720617126) (lf 7969660049559096819724) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 999910174930747466) (lf 3285391) (lf 3285391))) (node (node (lf 1017906985415508131) (lf 1026938373254447190) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 16040845519) (lf 1080981565830152278) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 765693307493105684) (lf 974931) (lf 974931)) (lf 12885229579)))) (node (node (node (node (lf 1204357) (lf 116559775957003) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1080990364876013670) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 9150612004428334268512) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 909808493958610964) (lf 974951) (lf 974951))) (node (node (lf 9887797105876965343236) (lf 123151745499147) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660497424) (lf 136347495776296) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769369) (lf 1103473179177041956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 8191093047033168429088) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 117659287601176) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 116561118183508) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8191075019440519381000) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 972870984980430890) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 112160655638568) (lf 6375596059) (lf 6375596059)) (node (lf 113813212455107) (lf 963886874530332756) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 7305703363693911605260) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 116561118134283) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929608) (lf 116561118134312) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 119311307530389) (lf 1103458883646619656) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 693636811356061718) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 123154362876000) (lf 385055) (lf 385055)) (node (lf 417811) (lf 1080976072298594380) (lf 417811) (lf 417811)) (node (lf 1558297154224275482) (lf 134702523826218) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309861) (lf 909815091028377632) (lf 3309861) (lf 3309861))) (node (node (lf 10256524826167014998022) (lf 136352327729176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11953940565911115702276) (lf 126456722931802) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 13134550210374361710628) (lf 8191147077034557440008) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391835) (lf 107764488208452) (lf 3391835) (lf 3391835))) (node (node (lf 53328528744465) (lf 11544002666) (lf 53328528744465) (lf 53328528744465)) (node (lf 130305886871749) (lf 9150593983432754987092) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960527) (lf 1071933684510949388) (lf 7449960527) (lf 7449960527)) (lf 11543830552))) (node (node (node (lf 13221798021) (lf 112156226453515) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 963886874261880872) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 1103472078054785036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 765694407004733462) (lf 3260675) (lf 3260675))) (node (node (lf 1695903) (lf 131948912394251) (lf 1695903) (lf 1695903)) (node (lf 135252279607446) (lf 1117010366875762774) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510338127) (lf 16443179112) (lf 6510338127) (lf 6510338127)) (node (lf 3326257) (lf 8191147092427720228900) (lf 3326257) (lf 3326257))) (node (node (lf 48930482233365) (lf 1080980466318344216) (lf 48930482233365) (lf 48930482233365)) (node (lf 8412670172895966150788) (lf 131954281152618) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 5682263784414951669772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539301) (lf 122058139566174) (lf 3539301) (lf 3539301))) (node (node (lf 1008911880453079184) (lf 112160655884364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449747535) (lf 8412724221582542372950) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 8191075026037589147668) (lf 62129454063665) (lf 62129454063665)) (lf 116558702633044))) (node (node (node (lf 9740061023700435124228) (lf 1035944469373550603) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 7114276904) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571270) (lf 1103489670777962516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 909809595080851478) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 136349911810072) (lf 11879456909) (lf 11879456909)) (node (lf 12953575583) (lf 126455380787302) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 1103512765488545886) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 882806693175001126) (lf 3342661) (lf 3342661))) (node (node (lf 121506572230797) (lf 1035951066443415576) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 1035940071327088716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 6493929530858903093260) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408241) (lf 122052770775120) (lf 3408241) (lf 3408241))) (node (node (lf 10773348921001831055364) (lf 1117010365802020950) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192783) (lf 1035951066443415642) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 8781442893991406600212) (lf 679987) (lf 679987)) (lf 116557292929064))))))
set_option maxRecDepth 524288 in
private def p38039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c3ce866b00fe001c107510d855e038a885c10503b141fe062907f02810ea604b83a8a2132a642dd8a9ca20f01c414180e2a20b42540e350fd833a022c87e510389f610223b7c76f0f421e9c327510189f6103a87fc1050a3943f608786d8a1f7033c15c50f98076027a87bc22f05423f7c82850f587b2019418d8368a1e701941b450f1818a1a0c3ce871d081501f6032800900f91a3634680c4a1df01940ab8140a1db140427950eb8cde1c82874c45d07ce439e330836ca16b055c85a50e58d060312871c0c50d061e74335807e841f083c10c47878f421e1c30050e18e3a102286fc0ef0103019404050dd80ca08ac01f807aa1b719bc36d50d9a096020286bc15701de08bc13786c8a1ab019403e50d380ca010403e50638a02103a364c065210a1d2436482170026001c831508580ca19cc3509084a0fb41f410e46ed8eee1bb2834c0c520d2071a868c69d0d5541b600c80c520da196a36ac7490da9433e18282e4a19b0a1c2ea50cb80de06dc234814e8d5f067404586ae8df31e3c37c470b8de21c2a864c1811fc51abe17a81690dde1d243575079a0f20312863c05704aa43160f682048d0b1a14062506f818a41bc0b450c386160b92279c0c5081e13cc34150c1850e17aa85ec06501ce42f285fc63105c942f604d807d217719bc33d50b98836135c25f50b7882e10d2121c08d048542d603280ef032a070409f90b38d3a1ada858c06d009e410a7f4c06d009e3fa2857c7270de21a02856c6d50e9219fa855c0ff04b60aca847c09101fe096c84750a991f604944f646cd8f061b32853c0cb01ae420a81bc417093a40da333c6670e61429630c8634a1471e9c39fc7a10e7d428634e86d29fef141c7fb86368f2b1e5c3ca468b8d16031239ac7350ea61eb2395c7a10e55427e0e98310a13b188426e8652a13715f47d3504981fa41223d1c7a50f4640ca84cc3f709e91b0607d86c0a12f07ac10246cf8f3a1b3a362c78f0d89425635b866f8f1e19ba849c15703811b6603380c520fe051a368c6d10db20a7233cc79f0cf14246826829ca0b714f4300905b0ea9423e02b80b0a11b1e7c368507da0fa1b12845c069211541e6341879d0ced1b06048804d0161198e026804f0319198638580c50cc61a3232cc6c10d921964330866b0e1241e2343c687018941e683c807e8e0b1e3c382508b83d20862844c31b08ba0dba4cac9910b762652843c10f2101421603d8005027d1b663cf86d8a107013c0425081a0f6031234ec78f0d3941fe34e907d8f1e1a1a83dc6891fa604fa36ec6610db941e60048368a09302440c090488d331e7434c507780ce00fc077815700f6412e062904b0cd51ab63bb86aca0bf417c3605075833604fa839c28f05bd41c63ce86c08d531e7c35447018f3a1c02837c6a920db1e7c342506b81ea07040629069a0961aca833c0cb0565419607d80848d3f1a7c3bb86c6a0c704fc03d90618d32417e3ce866aa0bb1ad4348c79f0d21416e3d287849f9b025c7e650598cc21b2282bc7a720ab1e843b7505381ee0702107c6c9018a19843454207840e0084107505183d2085a827c29b209b031436b904b8f3a1a0a824c05501611e06038828f03d6089a332c6650f01411e30c86511f2f3e5c3195045804600d4102504382020212820c3f309f13e6e30c8f9aa07f186481ec48b0c6d40ee30a834b099a112a81cc1f30c1d18ee30884b50c7540de21b90358e6218dc333c6670f3519a633487a2a067186432950318f261b8e3d086e28cd319a43c88636a05f18a430882e30c7d40b630c8636a0573f3c01b474f8a0e10543a790298e5a10da813c1ed00ae0822812c5050e561e843a65023883612fa810c4990c6d407e20b8436a03b189c30884af0c751e263c486008e5b1e5c39646a58cce1a9280dc7290e7b1e9439e50198e7a1e943c85017820a0aca80ac6110c75404e0e9851ca023117c39487338f4a1cca807d0090c1d4036188900b85620aa40715009806200cc29a500783ea0a3412650058c0a3eaa801c2890499400626685a706ae0f2a7ffc33b00321bd43ce86569ffb193c2f087a30f4a1df27fdc6331ff314147fbc7950f2e1d3a7fac6130a9219242254ff3882a10d27f8c1ed05dd3fbe17582ef1fdb02540f6828b04993f9e1f98fe69fd701b47f4c10301090e8619283a09fcf119c7e14fe5812e0fb419283a89fc704440964fe1825a00c41054fdf8d821e7436b4fdd87e606dc23c84f09fb701cc241860f0aca0dfa7ecc0cf01be07627ebc009000a00041ed845b06ce05047eac7071fa71ddc34f4fd181aa036c01b4fcf83de183a7e6c3ef07513f2e039863b0c4a189c1bf4fc98bd617cc1438fc787ee038a7e2c4c907a13f0e0d684f08c8318943204fc1835207627dfc1011f7b01b40424fbb822204ba0f0c4c907a9076e0f080cb03b5190e25b86429f7316ac3254fb78c22190a7dac0dd03b93ece2048fb18e0213ce3ce871c890f0a1c2e943a1812e0fb41d04481890e182c24044ef89e6037c2774faf893e18da7d6c6071f5713443254fa9872e16727d3c6350a7a3e963c987578f421d5a7d1c6071f4316ac7cfc4c90c953e761cb84c29f3718d47ccc6511f2f1e447cac7a50f453e4e30e84970c6d3e4608d81729f1f3e3c5de848f17c93e3e249849917513e362108423006d3e2e26b841b0979) (ReplayFast.packedGroup 6 0x48d62588514a467022c04784c7114e483443f5231855a0c42917c7190e8548b615685eea45716944175229851a489e0f6824ca44b169c911c8d5243a2332910c08f01120eda90fc8d5243b023c046920ea4371e543b843b788020eda90cc1bb0621485e85c92158e82484e3ca8636a423023c04685a1119a2354907c5230b3d483620b84c2a41701a4384870520b21a1c0078218a413023c1f2870ca40f024407e80e2a40b007c10251818382460404d520380b202ca900c3a507520c7c0f051ff80b6082a8fec6790e0547ee18d91f986d247de88d807ea3eb0fcc0d384711f22074427851f380ce11743ce8fd5028d47c6021806701d2026c3c591ef8d3219da8f6c27105e947ae309820aa3d30104078823b00fd479e13891e58d16478e37782f4a3c3132c0c751df80820da48eed11b21a9476e02680b2a3b316ac1e951d7819e03342e851d5813646040e151d3834204fa8e8c0ed008e45da368c1e70da1473e0d4830903bd4736289864aa39711640a351c9807e01fa8e3c033022a0dfc8e2c5610ace183a8e1c5350c1d470608290490302015412e80b3026e46fe26691bd8c2a192a8ddc091031946e6267864aa36f0dfc1c651b589a202d2193c329064e183a8d9c70b06cd41be046827720dd46c626483caa35f417c10c47658eca1d0425e51ad9fe2082a8d5c4d7038543760f290dd2353417c10b51a787e60dfa8d2c3dd0e19468e03781b501c5468601d83b3233f43548ced0bb0139466e393840ea333016c7f15197803e3ef28cac287056544d60379134a32709e434351918b46192a8c7c19d02d146362d28266a3170bec0714fc783723f1a8c4c4a7083e40ea8c3c5030811461618b8366a30711540a751818cf21ad28bfc21922fb005c1b4516987ee45a28bdc26f0aae176c2e24fc785263f1a856c0f5008642b28bcc679013545de1d9809ca2eb140c0e1517382823f4c00c517180120d9a8b7c6110c9545b627f8459038642cc0a0516b88ba051a8b4c2930ba5459e2198126a2cb3fc41025163863a0dfa8b0c4550aa60dfa12fc25f0c95457e82f9050a2bb19bc03f515b80a23ef28acc55922af0c5c1b451558a423e9a8a9c3f501c51b4613686d1048940161a685a7200a152289dc69920e942b604d90ad048944860c2864aa2330c8c190860ea1fb015c12f83c9016943e60cf870ca1ef01ec8309074a1e7013c7de50ef8ea21412872c133099e062a85ed0bd029d435e0ab9074a17b18bc16d50898dda0bd204fc089013d083e034820ea0fb01a483e508381f2448283bc3e12231418e13790f68cb301ac32c4fe1832a41da7e5c0f308111e961ee90628f4309c4150479f84f643f23cec3e321111e5e04490bc8f1f18447e5478d80b63f823c5c19522751e260ca90ee8f07065486b477b87b643ca3bcc08921f1190e308864280ff019403f407b80ca01ea0b4c08b02d1085e034821682d7022c0b5436b80d60daa1b4c06b06d1026e044809a873b023c1ce436780d60d9a1b7c06b06dd0db6035836c843701a410d421f80d2087a10cc06904310876034821c828f019c0a3414180ce05020a1c067028505160338144827f019c09f439b811e0e6a04ec0890139028604480a0876b10041da4245811a09123bbc06f21051d963cb87888eb31e5c3b247538f2e1d6238bc7a10e2d19763c7865c8e731e3c39c46bd8f1e1af2349c78f0d251c363ce90e48caf1e7432b46f38f3a1c32374c6f30dd11d463a987508e8b1d4c3a247318ea61cc238dc7530e351dce3c187728ecf1e0c3b347198f061c623adc7830eb5197e3d2865e8edb1e943b647618f4a1d82378c6f10ef51dae378876a8e771bc439d47278de21c9a37fc6f10dfd1d263a487788ed31d243b446bf8e921afa3a3c7770e8d1ae63bb86b88cb71e7c32d46f78f3e1bda300c78d0c011e163c586008cbf1e1430040198cbe006232ec65d0031196e32d80188caf195c00c505180d2414283ac10f00ce41d28a5c19322954546312863aa00f02548035003812a400a7f3c5111fcd19063088640816b024405a454b8c26152a1d1c09707450e9e04b83a6844f01c4113424d812a0932226c615089902ce04880b28163024405840b7812202da0a7c06f029d152630985488aa3184c2a8454d8c2615322a7c6130a9d114e30a8452889f1854227444b8c2a112a228c61508a118f6308863c8c7f184431f4f9181263e420b9c09302e5453e3129014a08701bc0269042a29b058c0e1514b811604340b451498b4e192a832c04d00de41928a3c5ab0795451602a812ca28706b428881d886ff01cc1bf5141835a13e2375c69d0dd544fe22281368ddf1d2437747138de21c4a89ec6770d4f1e74353513b8216054409f513980660d7a89bc1fd1f4d44d60d480e2a26707ac105513183d60822897c37b09091a2614685d4818b1a24062512d809a01b4832512b80a23efa894c4ab0a39449e0288feaa24b01347f55079820602125b7c45d16dd021601380210109027e83c809ea24701bc0a7801f20851a563bb8694a0f70194062806520f544862ee840aa23f1444242511d811a1b6288dc7010cd54466032808f0cc243d288bc6a90e0543de03290f6a22b115427c5113a166071a888cc0109ba2f6283ed07d0189414613a90508e1f1e7c387510f812a0a0407143a5812e0e92341c065018a)) (q (ReplayFast.packedGroup 6 0x8629aec60d03ed45de0d7846d029d44f6076819f097645dc89e935ca6d7079413e8218a6d310248aed15d0e414d9e1ec83ad07360cec388c6f90e214d9606f80cf03bd4d8e06780cd0ba94d861e0935f863e0e8a9aec10d02d54d6e25d816aa6b3066c0878146a6af0c1c174535581fa05dc0585353884a4d46196860ea69f0084096534d84ea087a9a5c05d06be111c1c853498342051a9a3d3430c1d4d162558514a6870fc419683a2a68348dc818533f8ee61d0a99ec14f05c14cee47b812513d11f7e09287dea67301bc0a7802b01c54cde0388227005a038a99ac7930eae14ea999c61b0c654cc620f862f0c1d4cbe25a903aa65b17f4163532b8a4614ea818c4cb0a3117e62c385f90eb614f42fa85fd0c6a40c416345f98dca1e6416385f90c694ca60d5928ca64f136499385fb0bee1dbc2cc532789b2495498e53258c3218ca991c6490316062402a80b4a64314ac2a4531f8c5e11fa938c5b10a4649c42cc531d89b212f298dc5af0a52166298cc5ab015e099298bc34306aa00da89cc01f227146be8d7807ea62b1ca4989c73308c14c4613a870ca61f189431e46018c024c363988434a6170244015801d012604cc0c6530989a20f42983c58b1f4d4c16048809504ca09842d492e8a60712c422552fb8122024c97d512f8c5644ba980c4c7094a492a97fc5230a794bf62c68634a5f7132c0e9818aa5f3162429e52f7872e12f23f0c49b203d1ed63da81250fc14bd620a8491086d4bce1cb859ea1cb0244015801d012643940c352f18c92062a977d1eb04cd4bb62d28264a3f70f848fd52eb84ce4ba600e802d04154b9e26c84bea33f00ec8cf463f8c4e18fa972c0d3018e0ada971c28903e2089a970d061027d4b7e14192d2a5bb016405a52db83ea183a96cc60f03ea0bba96bc4d70e7e1d3428352d5811a09b434552d383d6089a968c51109ed4b3e082830b05654b362ad836ca597043c83f52c9811e0f8c38652c784763c2a962c27b034a1a1a961c0ff04a202d2960c61f0ca14afe08292bd8356038a1dfc3bf0c954aee08292b9835a038a95bc28104994ad66d680431c154ace3d18790a563105c25f52af8b0e150c956cfa50c694a76037929ca557148c2a052a9875e0eb46b752a7a436166a952c5e3254719943cc51dda3ba0d9a950cd7702b6357294fd0a3097d4a760398480a53703f46ba51f787b647dc1b646d18b2e1b4294cc03b252f0ebc04e529589760e6a868c10d02a64342949c05b026505a60cd810f02d14a46875840aa51f42ec04d51678092459a946c0950516038a945c10b021e357a944c65b0cd941fe033907ea50f042c868c19b02d243440a0528580be00da941c531250318b4307527f814e099293ec3e90aaa0da293dc5dd054149e614182b6a4ef166c93ac2f324e7090417452558e8a1eb43a187730b6216642fa864ea473097415dc0ff01690ad615d80cd0569489618781830c95488e17b82e8a43f1344057818ea423236c26e87291f2a193a3a7c48d0e9d416e290853c91b71054246843691af115c21b4893882a224a466c52120b522f626e909d0a0e229e3a887ac9127123484e843710ff1cb43d44865898e192a3f3c4c7089504de314863c826304dc00f81308f9f1f3c3f3480b8b6219423e7c80b0f9e1dd4432921111ad21963e78775011e023492a47cf912622f426587cf114e022c04780890e361d14906887f247240ec2258865065e0ee2405c893117a132c405916f11b5224e3e788a70116023c92487410e861cb438c8773244621fc20b9225243e233440588db203a40544498609091a49862a4832f08694896908922511ae4884432521f811e022c45392490e861dcc90f5223811e022c45392490e861dcc3e784cf244649841a8844b10ab18342a447cf914e202c46d808b011e122c42a9273117a136492487450e7e1eb43a6850703761f3c43f84a91126427417982e3061d1f3e2459247024a1f3a939c80b11b6229c24584b30f9e21fc0929246a4e314ec937c7530ee149b62d085f2a49b49341dc526b8e320ee2417c4d90a0d202e9358793214a20bc40588cca4d720bc4669055243d49a639587570a7617ec21a44c589c61312919c4150e5610d2417c82f0f2641549199261811e02342d0925511ad48ce41787930e7e498445e923324cf184c3255265815e0f52930c82f0f261cfc93052638b5a193a930c08b011e4924453525f8c5e122281ec62f05b920be30c903d105d40fe9269252905f40fc45e882f0c3218dc24c849310fe224c92cc3512457107c227503f905e496481f922b24bb0d44229525b820a14540d68fc8a4b3131c915c87f245640b2925c41f089948ae24e87ce9017162c40548d586ae153a417c7e7105e229c92588bd023e132c42a81d30c96185443f924709161472417c8a7249622f491588d7105e192430c808b011e02342d488d5119a494c2c387710eea1e543a284c109aa18cc92bc48b0a29495646a92538b621672928c1d3061d493e17982eaa49b1db438a524ba496127c3e74ff586a23fd2925c8a70c32022c04784d9242a1302924c4d9098148e6045808f082648e2923c08b011e4834814c41720521d02922c33d24871bdc38f52418256114291fc52f0a5a00da91ec499086a0cbc1ea523b811e02342ce510d854e443291cc4c3114d48de0e881cb01c5) (q (ReplayFast.packedGroup 6 0x207e3ed88c51066206c1d580b500aa4b74324808b011e1684416921d104a1dd43a284c3241a104c228881e918b206c3248645011e022404685a90b4a097c12c88d11db648743ba871b077214e478e48af8fa2488440d83ab115e033c1d248af90360eac442942b01691fc63f881fd105922163ed881b011e02242d485a511a248743ba871b07720cd44429429118a1fa426c88aea857008c1d354298c9248d2a12c0cd019e093401a83a2a4431f4426a87e890630fdc14680e28fd31f6c045808f0fd220cc2d0882d243a1dd43a284c110491fa6045808f0b521694468921d0eea1d1426088ae8fb7237c2d288308fa3022c04787db0fd21354a1287d1098222aa3f2c4010a091f463ed881b0c921d0c38c922111821f443f2851ca84f0b9c18847e98fd250963ed8856913f023c44b8f8b11551fa63ed87e9113e2302a08c48d0869227e3ed881b24421c5439e88638116023c92488aa8fd31f6c32487d10a2e1f960e987e88fa31f6c2588883096e12ac47187d1112e50843338f928fb7206c324808b011e02243ed85a928221dc43ba87950e361d1491083b9065e50943f28335284e50ac43b88630896104c261889e90c7122c4319429119550ae32485190a2a074c24584b70fda50a62c39324a84f19244269235107d5096a0887750e8a022c04784d5284a1304424542589aa206c3ed85a90116023c04487750ee61c6c3a287ab24420ee426085b109aa4e444588863205d22e6258851c8fb71924047808d0fb620642d892530eea1dcc38d87ab244220a40e9851d0a3212dc26a9391106d1f963f288511172508e0e9903090c712dc45c8335096a21da40dc8630b52169c40d4863a846218c2d5882ca847508ca1294270b4620caa13c81b284b16942d5886aa847508c2d58869243a148c3b8875325f21feaa11c831243a148c3b8875325f21fc2a10c12525e94be60fe92f8a83f135428a541d894e112aa0dc60b202950669298771282f1e54852541583a6504e25b851ca823023c0469252a81f41543bf85e2a81b00c400f820aa8171c340088366a813486c31b421ba3f2086aa03c62d05bd50160ab8576a80703c432c5401a0c243529ffc30b279d425e0289096a7fb0c5c1b54659a3f219629fdc3f7037213d29a6c1e926994fe602d8134a7ef3d447b085971e354fd619a92aaa7e7131c22653f1820a146a9f7c62d0a5615ba9f6c10305714fae177824f1fdd4fa6317847905bd41062389040a7cf140c20753e583ca09ec10b51db81f6476a9f1c04f1f754f8607683df013d4f7e307911927bb14cc01b4f978c323e5c32753db86320eb41cd500383e2400a9ecc04b0a720cf29ebc3ef09e94f564cd81fd13754f4e15985a505714f460bc8172a79f04140eb81df05660ae42e6c4cb2745172e2e580e10b994f3614182269bf337e468491271bc513ce13880f90bbe13ca9e5c3b3008e03b41ed83172796461438187050dee1c8419d849b08114f2e1d9804701da124424a833b248610229e4c491092a125c5df53358c36148499a8634a78f12642478890a36b032400d91b501611af633d86bd03fd4f162668450a787181c3018488a78305dc05946698cd2193a96ac2050a9d1b5612186d525a946060749180a77f10a430753bd845e20529ddc60b05c14ee60d1845d02814ede074809ca27b012489e53b5899246429d9c5492763183422852a3a54617829ccc3c727314ebe0f28216a75b16cc2ae53ab8c3a18da9d4c45d11214e9e0f4820ea11709d484550dd845643729d2d2b321494e8e2d2864aa74305649cfc195038d4e76295854a9a73183430484848fbf1f7c69c457784f61b222b9c5770c1215ca9cdc1951ab94e661e4864aa72f1a6409f5395878e192a9c9c62b26e14e4630c864ea4cb16ac93252cb83364b2a9c7c7510a0d47e600b800723f14e362689190a7170eac1af53898b4215229c3c04121aa4e1619e86f70cd94e0e290853aa7030ab41894eb180de01b4758537fa3fa027203bc07720d94df631482e30c794dee10593798b52192a8efc07300da0e42787c31723bd3b4e86d829c9a9f353c6a9c0db01ae13d26a7d37905c63b4c6a7806f1d0a4df468a80d70192077c763815700e23c543dc82331f09353e769937d1a9e354c7874f6d8dee0cea787cd1500de01c472e80d70192077c729816326f61ee26a9c2e326f1353e9be845b1da634540ad87b900e201cc78782331ed93456039806f00da354c68a845b1a9d4df69bc82e300de3b4c039848110854de67698fb69d63375c7588d0900de01b49bbc1511a253ac60378dd700da34726ebcdd702ae05746e34dd79bae054c723469f843e1a7c0a34d1f82ae3ac2686c06f00da34546868d1e9da73b4c06d80d7019212bc25a84f7026e4ddc9bc82e303bd4dde06b80db09ee009400d813300de01b49bb8d151a1b0544686537780de4ddc0ae8dcca6f708cc744537980de01b468f8e5326ef035c06480250036054c0ab82e303be04cc6ef4f6fa6ee3db42ab8f6ea6ef15642ad8f889da73b4c09b50ef9a82194a769c2e30f85350687787ac8fbf08a46a047b38fbe1eca415c1fd10553756038806d1bc237541198d069a533b4c1198d28a6eb08bc1158edca6e716a42a84d51845635429b8c07300e24dbe2958574a6db049446d407d8ce21c1c03e8366a3db065c8f646598cb2) (ReplayFast.packedGroup 6 0x4be6268916f072a302c60b852324a61dc43a992f915052f26a5a8bc928aa2c9aa60c34d115d5156a5a8bc928aa186481b893aa8ab52d45a08bc9815e13441ca942328aa2f3c5d88bbb0c3213645e48bc30b0e257424f94c10c6551560579423072a5154a4f94c4a8ab304c6008a7f0c324bf43c9872b12ee0494a499454a98b2604a61c619206d529e01494a6a96b1344a6194b522de2f42a5ac4d1296a45bc5b054b5882e13441ca916f284652d2a61c4d122de3052a60c7930f361cfc3a892490a0e059c0dd818aa97f40dc26894a9091614544be54a9882e52a281bc125206d52f624c94bb8a4650242cf54b9a91e283aa5bc41709a245bc1ca94b5984e136498e87410e7e1cb43a694b50a0e10dc0dd811f243d52d624d8996a86f0b94651523d8f2648f482a9436a95b161ca5654b38eda1df2a58c4d122dd52be20b80af09a20e543b887750e5a1d149068167031a047ca49843aa95b524c938548fa91e17aaa55c033004604caa54c6370f261cac39f8437241a047c0b3818ca94f036c1d454a5865a0ea291ec4d10f261cac91e54a389a2499aa4fc41709a251c43a0872d247952663a287ad0c9d524e19788aea91f0fc41d4831f115d51ce2648514a8cb1cc43ae5419a67e130a793c32d063e1522509c1f503da152a507cfe504820e5412394651e4e284c3099473141e3e7ca0c89ec941f184ca4c948f293e3e7c92985b10c321dc43b987950f56193ca499327104a524450754939402126426e933313e6524c50254a18c36502498d549f940e52747cf8a10a93b186424c949ba42a51c2a47ca25291e3e7c50a5499944628244129491143d2f2626c94911792525e2c09481292b505c3d453338b024ccaa49c52b291318ac2b754498c1a182423f48258c3e16ec41294890ee60bcca245489904a1dd43a29489241952461a69320a9170b7492bc1af022e05ca80cc32f26413e8e2ff843699ff3e2c80d88da94273c9ca3282471fca0e54a398241142613247d1864b0c064064a458cff24ae494c30c9408a4af132492b4cff8c06282c2d88cff09c627fc255847ea91727bc12089d514322824291859f0eea1d14906816728f70bdc175547387e2174280cc9ed1f46288c5128a07142e105c2c39019264a1e4c39590a9086d4066245848f08fe27ea509d01914265066a3d89e6942751cc50a8a0d2832284aa39d473291e1264993948b1405523e9938a0aa8e751cc50c501993da4064508548d8f2618d280cca23140e289480c8a16a833161ca0c548b8a46161c2cf87710f2a4c9280cc6190932161c80c548982ce0baa793cf27019e1844a328fe50c960f0c1de937d291140a68149470a913091c1c68fbd05720144134476fa8f22f2c5d9861f104a13643b7548782ce493aa42d05529071dfc2f054818c3e16cc327547d8a464be2a39c5230b3e1dd4a398a088fe31fc42f182290abd3c8e7918bce9e4f5194308864b078651f41d48023063e0cb412482471fca152410582690572040c1c64f238b662f22754cf231d521404793547d8752008c18f8fe528fa0aaca31547f9f7a0e2aa3ec3a9063e0cb4011824904d21524105547b93ca4c9c4f754798b6216ec5e5547789b213745cf53538c22189c9a95465a8ca51d61f885eaa03318cc20b9018a8e71d14a38c417263951be213860ea8db105c906901b086951ae213814b24bd51a609288eca8cf017c1055465a4420ea418f82af00463f94a31cfbd0719406680c931ca8c303e4878545f8a4644de2c59136a8bb008c105545b855a17caa2cc3f10bdd515e1459340a8ab126421e5453a56618daa28c5b10b0e3e5aa27c4dd0a0d51360f6854ea08f16c4823544b8ee651263d5865086b70d6ca23c2030a9d51162d992c0a887069c0715441855a4882a1fc35b07a950f609288f4a87718647d354398f2618caa1bc5fb0b3d50d614685f0a437486c9295433851a17b2a18c113026950be2498952a85b069c0ee542b869e0f52a12cc9d19fa140467953db85e60c429ebc28d0ba14da60799368a3ab03a48ea516d833245b2837c19d20dd4f4607993e6a76f0fc41d453358afa4cd2977c64525dd4eb630f93ac80fb03cc03e536786324d9a93dc0f924f54b1603492c4a29b03bc8a652118c4248428fbc0f323ed47ce0d191f2a38f0fd48e350ad84da42b283bc0f320ed418e0789062a6b7069c9e851cf820a473a998c04501394c9e2d89326a607067c9ad52d18c2a4cc28e5c1a323954b361f492cca57f0a1495f5279835a4b42932c0430135131620d84c4a443168c2f951a181da46828bbc27704851e9607b87a48f4303d43d0479d80d61e723cbc03b0f2d3b6e26393029b3b0f649ed4d9783664f5a6cac1b302e5231602193b6915f134493248858352053a416c11722ed206e08192788fe315ec82d478b80ce1e2a3bcc0e70ef11fa60d98f908fb70f1412c9425105a02d23e8c7d10fb61fa444287f110660224046808f1b3a206c2d4825711a2365c90e87750e360ee429c8db88fe31fa44428089011e16942d087f1040e365a3f8c5a10b4a1fc2442c7d12442221441985a10fa2488444287e910360eac044808d115e0e94070824d006a0e9a457c2070fe23652416c02100460934414c0e107452096294859e903f156c32c47e98fa24884457881f0c9203f428c87db118a1fa441484d91049)))) (q (q (ReplayFast.packedGroup 6 0x46fa1acc4cd06ae11442d394a70a5e0cb4a7d83a90226037c1ac817281630154058550f8b4645ba5eac4d917a954360fe8a30904b0a0c2f6476f8ede2092a85c4d9260d54260b382f30ca6428c92455078c5a14cc307550583fa28eaa81c4e309b22f9aa80d00305d10d66266809706b200dc18f83d502f61142a7dc2ef05d60a2c12654f58c9217aaa72c1fd14691dbe3b794e18b4646faa6ec4e317bd536619792ac9f4b3e9431954d58b424c82a68c62b0c1d52fe18082e8a97713643a087a9249252dea439032a5ab168496a54a98b76538482b92c0a93716842f5544d8c2218a43075441a89a09323b7c76f29365104a5183f1075200d4a4782f9051a0ba2a51c5a30bd5526e3b783a5074e03841f88035245a523e1269222a45b1694916476f8ede526c2d189c7291e2a92a4dc3a507e22a942d285eaa7a717ac9e985f0a8eb3fe499252ada55a4caaa31d4e120ae4c1a986d30d0eb9516620a8bdca8af07f45145213866a51b27d6c17f04cd290e81b89248edf1dbc2d18825874e0e947f2831f0046033ca31476f94861dbc3088825137e3eaca7a48258ede18447d6476f94861dbc4129212a6ab049421b5213a426508c4df5213a426132428c94dd26a9484ea6e83a4904b290c3b7882524262894a118b60a4270e5430c903728ae132490980af0a2a122ca545457874a0fc4916893a904b281ca118b408edf290c3b78824a89b14bca264825872a2b9ca2b8825184d515e578861928b12096a4e8b068edf290ca2b876f055a2092a2bc3a507e248b4a3a4825872a290ca2b80af16822094a5b5475872a2d045a5949d16c1515e5088a07293a2892521ca430c2217ac86083f10baa0ea419592829f5b192ca7a84d12425290e7d68a4329ea132428c947526ab529c04b83a92402008c07e935501620bbca2b82eaa5f3148c0fe853c9f5b53d4a4792129487290c7d692f8a60f16ec30f864e9f5b290c7d694a324253eb6a5383a7006a00cca684a43872a290c9838fad15fa53ec3a18773241e524e12092229f5b3f941ca8619293652fca4994f513723eb4268864b0c0652ec245848f08fe2b52a5fcae1072a126429186190c6e1e4c82a94e4a93f0cd4934549b95c652745765493a8e213643a187450ee61eb4907927520655166a3884d90e8a1eb4931d2630bd54c1e521839515522aaca4e8ab49487290c1569459074a1dbe909876f2631290ea4d8a43169e0e54909876f015e099c0fc8b57168a524ca384a43948618641ca92130ede02bc13381f9293e148c9838a44a93f1864a5f8bfc948718641ca92130ede02bc133949f03f22cf4a808a42a9370e54a4d8b4f16ae2d14a3887410ea62c6ca6c93f4a9371864a4d8b3b206e24daa4dc6190932526c59e8523161e0cd4a6a858b1485524e3a0875329264aaaa80c523260d53fe1ca8ae715e233fc56d84af205d53f60b382eca9f72baca388af4a9f303f405854f78c0618142b752f9a5aa4be2a7ad475074953ce22e8d78a9e3090490754ef8ed21c22a69d4d30eb90b8e91182f70c520b8ca7454ed89ba193a3b0c7610f21426e290861b2135430686085f2a19b43342f954eb8c4e4052a5dd223048252eaa74d00305b5539e315837b08fd5396a6b8598a9c712dc80a54c98c3653229a8c32b26a14b5601a802325a9537607080cf29b9538629485bb0b31537e1f880e2a9bb0acca2c52d5865a0c7c96a54db80ae02caa6cc1fd149d535e2d685eaa9ab14ec7d29324a9a71cc421e54d1812e4c5c2a48551065a080c01b4f279e4e0e8aa67d3170a9153360fe905aa99716b42f654c98afa18d2a62c1fd14d152e60fe899ca95b0cd47f9527f8712014c1c85213a972484c1de927f01be52b293fc76f05d2529c2f5809707e20a4c93f54b98ede484c1e18267281a0ba4a5a80df03620ea47f8945ca96b05cc17752138ede52d4a5c8519298a0bbc90981d6a9731dbca5a94b9138d531e0b384c0a9731dbc8b794b5072a52e2a62c1a703560bb2a5cd4b9139952f618182e8a973275ca4e89caa96b0ab4a2c83a900660bbc17481b102e549fe886927f01c552be1e1864aa95b0ea41968548a5f351d41d452138196484a920c0971f1a112c226831f025200da91ec4e30979484e0b980cf00660ea25eac4dd17a90d6626683592481408630c921297931dc43a9932a941f044c0964825a93e2d2a3b7ca0f04820e54a5c8bc925f21dbc41290211652494c3b88795214a1604a488b24a0432ca4a568b22904b1dbc97c8bc90482528c1ca8825295e494c1ca920f0c3240dc4c54825968652b459e476fa5f22f2412083952846209481094b50ede18649939253247a298a3b7cbbd29221dbaa5acbb314c21864929923d8ee21e5497e5021a04248f499394ad176d48f61208bc5177a483c30c84d90eea1dcc3a287ab2492521c3295021976652b45d74825a8460e54810923d295e494c057949f104a5244610523d872a48f430c92530ee21e54a5a849925fa29e2a5ad32526661634a488a7ca47b02bc1ca8c030c32126491e8636a04302bc1ca9021295e483c929949f18394086a5a861924a61dc43ca94ad20422ff2a5acc0918061864a5e52f99792134497c94b522de2caaa5ac4d1072a45bca118bd3176a4c9c5df52f997920904a6092f8a8ab04944cc52f989a245bc1ca92f9295e167c29192531869) (q (ReplayFast.packedGroup 6 0x564e1cb94baab0f0b8c57a95872b1e0b8c575947b02ce4b9c3a0872d104224b2ac8c37b0711563e1718ab4a0af415c2cd558da15e102290ad21525612f265e4941a8dab09b436a558b8afa162c54355898b5a166aac3c2e315a1561624e848f12c955de3998790aab755dc95555378482167aa80d46527e91d1e179951c89d303143a384e89547540416d42e385c62a8aa8ec6210836138c94f8652aa1f0e5c91e54ad80625472551caa3155552660fe8a2ea2a3122c80a4aa385c62a8a67fc48d29592b76a0d90570ca92a8e56e8aa909b22a8c558839728c62abc8a88cfea67b17dc25f4add89a22b7448c8aa923122a9409287e10e521cf4aad953695bb2b740b384d12a1e2acc99e8aa715522ac431090b90b6252625edc4d909ba2f6aa25c4d909ba258a99ec4d926792b7656e94f0a82f512ca0d4add89a20bac177950f282e184496c862505e6090456e87a720aa2ac4a0d85bb155d506e291859aa82f1344a0b94fb006a00c4214843f28352b7684e8add288a2b6296cd2d929f5560e80d87e0aa6f54dca7d558187de13c2abfc3f126a20ea2abed20d2af74cfc2cc515380e6454aabcd557256153c61ac8aaca8db0e5c19a90b728da1cbc0b3877329e20bbaabbc73d0ea955d62f99127071955ce193837eaae3120c24283f309e9554601080312aa149ae9358742aadf06240c5956d80aa04caab5c05f04094c5620a93149f333e6431b52178c3a485aab4c3f709e1559e1ca83caa4c71e9c93155658bc6558e3bf86d30ef955861f783a4aabf1094307555d8b625482aadc16725cd556634887028da741547ca892886b31b4c9be8358aaaf1d0439690b6a4c7188426e9262aa7b1374a4054b180b2063267fcaa515622aa45518397203a2a9c48c812519fd0d66a9e86d306b22a945588aa909b252c4551839728e24c9ca31874115662abc396914f29aa122c19790b6a963169ca585555a006554e16482e8aaa304ccaa55537804200c4a9b554f86aa1532a9ec6d305c62aaaa8fc3ef074550263cc87670abd49de2958aca95f3059c57c4821824a1f8240ec62b10411b4e80286d315d62ad457a881d15813fc624d892c906b0dec1c8481d960e0e5c41c883524ee13642d0946316064c849ce83550686547c7f885f30bd605b42e3900a8da72074a048ae08cbb079c32e86d3048550261ac8ac509322aa4573922304821864a9e84130bf6550c57285bb2812166aa9ec619093218dc3c9872b086e04944904ac783da4ada40ed005103a54f45635541a06e2462a9ed54128f6059ca9e55098a561532565c37b29112b1e30c903712452ade2d0939c942716842a8482186f615d240ecab7158e0d6456683970c3213649939463159e2b2c40e88210b4253549ce83550686547c5098ff12a120ba255bc359156d2b1e1ac8ac6aa9b0a0418847198e321cba7fccff90c6d552e0c4818d01fa02d2a9ec4992a79552620b8f9caa8f1004aa2c5b10bc154f630c953caa87184c2959280aa832aac5588aa3155254fe1cb949caa7b4854973c41725cd54ee1a3854ea54f4a9c31a5539950e1604545543f89a2169c055943eaa6f04cca0b4a13942654b2a9acf7b1d9214047c2552daa5a547aa99c093005a53eaa98c14f05b154be29485af0b3554661cb9518aa5b03641265417a82e0bac0d58188aa570ba41889529850203fc15b5527925a125456f55258126025417650e5818e03440ef90e4aa3f00dca8ec16f29f5546e06784f0a9fb2bac85c8adea377024c8dd54918a5e07daa0ec0e1019e0adaa0bc189031a03f40ef52a38b624e4293bc397264e2c22843c41f099e5072800c397264d2b4e033908686b30d441ac4abba5464c92494c5290b7649dc960435995a60d6455482e315d50d665698abb06b25244a0b900112524c9c1cb8ac105c62a8a494cabf16120e5c8a889289f5f0904a7e4ad395765244267951b1f5e2b9c5748ab90b621004a8e8ffd15a5547626e84931a824e427fec41f28393ebe30c84d91ffa547ca8e85b1264e4e441cb87a90f2a3ebc48d551d957e0e5ca8e8928aa3f2a8c1cb951e9ffb13645588b05157a10047fe8aff2a3b14aca3d92230c5a4b440b6816f20062bca7fec6190b6616047fe551b86b2400299ec4dd16592aee55d8ae095e70bdc99e4abb86a22bc4a929491099e40145798af5157654741cb951aaa4b0d44a488359099e2bcc5559001157616c430c947b2446059c1208fa90ee21dd43ca87450c6e3e7424595238826112aa90d2a52149547620f84a90895529e2d985810bc15246267948f8b42499a1acc3591b2f0fbc6cb84f5248306e41754f818b4e5242494c4d9264e518c5804359aa3a529c26789290ede523c57485b106b20e941d38ab907e200d4011840124823e0426e84a715a50d662d3835706b21522a47c395291e547e9938ab29f2f13742498f96aa3b523c555551b95aa546620d84e324aa12f2a8bc4e30c9d54567e7820486b318341ac44c382ce130a91ec41b247953fe31482e905d6400c0b6816f26792be60dd818892532be45788acd15620e54a8a8b0729fe04944945515959a527457354e9a4460bdca744af995f2505aa88c31f074d505e558937d160d2be63b78af12a220e5457c8ae7160a161ca0b94baaa232ac4a47d511074a0e9c0708035291d544e31b879b0ea2136428255118b4e) (ReplayFast.packedGroup 6 0x57962d0854aabc74d8c2f855d3812e574aaf0c0c701a60acaaebc0e12bad577e1798f9aabbb06bc0a755db80be1522833c0dd20cd57669b19194abaf033c159520580624812aeac73d2491574e18f8036aba3042c0a055cf855a09a2ae6c5970489572e19583a2ab930b7c16d81b5029d415e06590569aa7354c94e55c7851e089aa2cc2930ba942f685e82d89e733ce47ac864d1eb92bc6578945917694dd601e90d4973f2e7c69393751da1525616f90b58232183a77cc62f292911be23784650c1d34f608590b4973f2e7c69e4d3f9a7e3be411d8d369a7f08c41198d3eab8b0a441134f998c323e62334c6190cd151de26e8bdc975b51dc5d64b9f846a08a4699493192622e7aae1cd4b1e5208bc78555c18c5e51baadfc4cf1f1a00dc094844cab7b02bc9844bad9742138c5d6544ba89625c427189649a7b3bdc9ba8d3cab770174099525f829a497aadcc62905b556de265916eab6b0454307546da8da3bdc1198d3cab6713448ec55b185ca0b6aad5c8050b0a22eaad2c85b2a631fd42c28852a92b0b94a98546d846208ec6995201a92a4e428c5c2f92315404e265864a973f480459549319262123c498849d1265258e5cf848f093a258a514c1f5099602942459013014a122cad58a28a2a351b44054a299562454429186191451554689b8a6aa2a355440528ab50c5e4542aa8c0a5123a554455a4ba7974e123c24e896aaab7125c4af4931963a125c4984b9f92aa125c5cf5551814a122caad439f873e3f1296ccbd3133212445fd52019672124449f439fa4020e7c7e64ac38b1628e248ec91d091e127448f491d9586125c48e4ba7974e125c4ae4adf95a22b7c248892c8397132c80940a5ab4a029496c81f50c2a55440e584cb0c9650a427c83f303a256be1c8927f1f7956b6ab0876ea5b318540fa84cb2602107c31792d8ab5707d4265834b2076114c21084cb0a3a14540c08fcd0799569605284b103e9568627192a2aa5b0904a9652d9a5f64b62aadc629202955460fa84cb0a395506858838aaa67556c7ce552d872a167aa95c2e505b152b617282dea5f705d428e47478a461662052c7472a5652b40fa92fb03a6132c91182f706220aa4158824d0042009c099818f014a02d2a95c747295a07d40e9922305ee0c44140824d2a562aa6010813323c11d1e3a38aa515521864aa0548386f60e3e255838ea8db49d4a0d54158c5a15c2a09c58b14994a962d892a526492af60e984cb28251d1e3a38abd156a492e0fa912983a6132c89452198eae520a55ec1f5095b189c25690148e8f48643a38abd282a2fe45cd8c15082a0cd427184350e521cf425f8167249550569258167282a51b4575541597062de457884e3097e1d04396942112a12af690c8ad10e8f07d426594152496059c3a38ae7164e2cd420b84e3097e1d0439690b7066a2af23a3caa90e8e2c74a368b0c8e8f492c0b38746a9ff18a4a7147478e8e53fa925c1f509965544a7d5219aa6607d42659219156a074c92585a30a3254b427c80db07de0f44052c1f50b46132c0e985192a5a02947e4552d82da4902925cb0715d62b7c310924b0b622c22a78c6210e6a193a9efc4d528454cfe387871ea53f1894a7152198c524862925c4e3242a193c0b387a72b420bba90cd4e303e9485631084e308364a7c3275057819e13e25efc16d05d52bc620b841b17551efe267844c86b325f424b8bde85c74cfc7ce41f58f7e07d41ac8aec83eb0d6482b8af1099e54cc17187bf05ee488c90a841f25a207d412682812432122c225834106a654b290ccae30c32136431b879b0ea24864283521586b20b8c3df921509262b5a90acae315ae187426b841b2b493b7e2498edea0af0b8c3df835920ae2b8c26c8619242a2b2282bc49915913b7e24f896695e31efca7842e386b21efc1718afc945344dc5144ae18b324cfc260437d86fa15ba518c5df21211efe3df8af12b56148c51887bf295a54cc570950d2876209c20f84cf0c2a15f4577862b094e492c225812b27bd2b8629187bf1dbe52b4911947b0482400c0b68af30c2e18b456a8ae115de138c2dd90570c9d56ae3df82e315e956a6315860f27bb14c49ee55878b460d2c1e54a318f7e2bc429195870f7e186489b8a30aa4742642b754fd89c652da99ac32f2a453b7e3df8aaa946f0d1422847358e6a11823dfcedf146e126424f848b0f7e5142493c587292a4a8a3dfd4ad2a661efc48e8615099e107c925844b02560cbc99a89270c564f7aa28c49f0926247a710c2c51c4128dea7e8edf28a2136430c8637296e17ec89b8a36a8a353f476f85230c321364a2891370c32240451c90370c6e28b43ca94e129760e5c51555a78e4e1aeaad2d4b70c6d568e20b94b78f261e4439f8f95296e12faad0c24120aa506a878c0f721e1567e3959262a42b514c17982eb02ce4852a29c61928a5567617982eb2b37059c90b54fd95ce53f476f558f84e203e482754fd8c32148c89b8a2ea043427481087a8a6274c4c3c84edf85c60d64ac386152b3653f420f958f244651ec3178207200605b496d824d01c20a0427a84d9147607f476a8edf04623bc2a7ed59b05c652b4ac7922328f6400c0b3816d15e618b426c959d0e8a53f2acec7ad160e4c1c581559b85c62baa90bc493242d5666245924b0926127c4b15597894e492aacac5891505))) (q (ReplayFast.packedGroup 6 0x193a78ac61b22a93be60788ed300fd189e1ec840a8953189c25490149237049448d4ec789264082752c4c724692b465688ff115e92b7e48e8ade9d1b16c490c92fe9cbb3e342254ddf87ba0694ac74dd58b5a48b26e2c5b10c3214a48528f9b24021e4c3cc81a520aa1d9c332855d00d64c6a6cac0f907ba413a425c5230eb61dcc425853c9a9f16c4aef8311052a548269fc5a3221a4c6445780af069e09a40f680369a3f52142cc4d1580be574a686c48f2c39342e03782eb022e00da46cc55b0aae3d1a461c26f280522fe3ab872b0a860b1421d48b7848e07d200cc31900960062454c17b02e5229603290e2913705acafc90d491330eb49ec489583461164ae8488d87ce4612423c3db08b64612411c0950512038a3e6c3e106360d9a3e5c4ff033245323e4c1171b291f0e0d1916a88c310cc19d4215918a47bc3c5407981e201fa03bc06300ee085403c84610c62035c038802515e60b923d8c3510b524c823d7c67121a91abe37c833c88c3122c3e693ab0f223e54038806f213a0d8e17982d880f3085403b848b108640b43c88f95104601e433485ad245a22649518894842b0d8c357821501b6035c27b80630f9a1ebc45b885b0f6201c40378461060e0b823d8c06f1a1a1ec46ef81571b991ec60a9815d1ca51ebe3d887cc8d5f01dc3e68025003604cc35784b5116d1abe0318d4f01ae01c40128af310b51186038806f05bd08563e687d3042a353a1b1c363113501de03187cd00f2353c03b889b00e201bc23082f305c1118645f945280ef01e406d80d709ee01dc06d80d709ee34546a787cd019201c403784610fa6125478a8e8502ae3b1c0ef830b277a3cc2230c07300de39ac7ac845b1e8901de3e6849300e23c540378e851a2a01dc0ab80ef032a1f2c249862128a609ec23040778f9a124c3108ff680c7018c03b86310e6501de3e686af0f5e127c03b47af8d5e1ebc3e684950fa51abe03186af0e651ebe317889a8e671f3442d8d4f0c4e137442146af80c61abc31788428d5f018c35787cd09ae211a230c6370f361d443c887330f261cfc20d92171f161414230808b07b22b4a357c63100c6035c038802528a60bcc77c413b9cd6347c6a440778f86018e461862f111a1f3403b861700c604ec3d787c90c6e514c334879b04fe1d442838505037a06fc1ef91e48277236431694530cd209fc30b813b114a16ec454413b9f261e44399841b242e118409d86ae91b31f2cace9452918718bc03b88c30f99232617994529187124c45fc49f0f91223631780788f6313746a7436581de070484a90d486c7353c03cc0790f99085626e87c880ef18bc3e680771a9e01e626e84d9111901de31780db01ae01c4037889b00f201dc72d84f710e901de03c88150fa618bc037806d00ee344c1198e6c80ef226c3d887cd01b6035c039806d00c604ec09e862d11b213dc45b8213042a352403b8f4480f318bc40a88bf0f9a036c06b807100da01e43e984f7116e34dc78b81571a7e0c2c75240798c5e1f3406d80d901ae01cc31688d909ee22dc2ea8f6e80ef0d8c1b2807900ed22fe3e680db01ae01cc038806f0c5a236427b88b71cba39e42ac8e8891770d449c448b789ba226a44ec0db01ae129c27a929c91231364ad1487580e601c4780845d1e11209e0a981511a412016944807e8f9b201406b80c900e201bc012801b104e23246a7901d11224df4314863b0f9a077c43a8133024a375445b889d1b8922de039806d08ba055c685489d80de01b46e782331a09212ea0d81f90482098a413c8b72b56230c45f8827113a135490085ad245a212a44ec8b71176186c94e84a710ea1f3481b889c917f22dcad588bb0c3618d43c88f9501b60364039806f112222fc2ea85bb260e3a3422e8f70916f230ca22858b2c3622dc43a93930a564e249e38891065e587681692330f25511603980710ae616b47cd82f300e201bc9d4c62d05c1230e46180db01b21742461c8c3288a2324b0e88bb0b06353cb0e88bb0b6601cc037901d1d1a4ea47b847f18a421e9c3d487ab0eae1d6433287f0a88b230cb0e88bb0c364bf43c88f950f3219943b3879320aa1634a409445034a587a9d8c5a92762153ab0fc063117e4c6e2d9861b263614a42cd94a72a420f8c2af81e901f21b52b0ec07100e615cab0dc58d0b16230c45b96198b42585e1a89320ac2b15acae2407d87b601f293dc27324f547760a891dcab6702bcad95587899a561a1adc5ab06b523562d388d4a66303ac998526581d24992af7c5a92bdd479e08888849fb70c9c7ed508180ce42021e7c19723cd0f361e78649079947760ca95d08f13055c03e8fd30f12005400291dca597022c965561380a240aab08d01303e90a9615582a501c5583e2588516ac1b1c141b4560b850e4aeab04c1d50621433686685eaa64b381c6a381531cd14ace9599324ac0f488c17b824f0621581606e80df0ba1580e0a582deac03182c08e55ff81f602d2afec52d06921522afdc60905b957e6354866cabef15a430755f583a64782af9c417087557c63168574abdf14bc100854aabdb04540c655eb831e062c0899292a8ef540ca3b8c04aabf14bcaf25557806e05bc17553e1808e4f82a93c62f2abd51c6aab9470a6ef0b4c3074dd7aa4e2bd268ecdd71a3a4ddc68455e986ae0f52a37c62b28dd579e049809505dd) (q (ReplayFast.packedGroup 6 0x1f4e07980f119911ed688385708cff042c0a1453f978e07f45364509aa1a2bb2217c1fd135d0eee12d82068247184c30a8a2d03fa2b22075c8010776057c64e848b07762004075849d10de127c0b0815f0f6a047c3228123225a44ac0808953039e14fcb1f963d268a075c070842f054a09a2217c61327a9073e3098615176e07f45314123877605844008c5881d705840af8155023e184c30886150fa621f4092842f14da2f1c0fe8123116e14240e780eb19be0c2c33f8c551892081c02f820b006a07b498c835e8cff3ef48958053194d14263238509031d03ae19786150c22184c5e38a6d03fa254c6288c49060e0c2c62980eb02ee431c6228faf189903ae62782710c2a18443238645187e03ac04d867f0dba2f441ea8bb5053e40045b64953a25632c245bc61105ca323464b91ef18a121f608f853e8fa70494b1b453f8c2214fc1728cde8a7f074cafa8509a25a311a217c6110c2a04945df43bb90021844217896f0c2218544b088ff0866184c4c6891703fa1ed4245811f0c8e496c4c2853f1332150c3ae871b15a2142490f818f12a2026420083ba8a131844309898d130a245c0fe85430eba1d443aa873d0fa6191c30186450c0e06ecb1e8d3f08fe1354284840112a202bcade818d072a531c4bd453f8c22047c24587b50c2a258421988ff24b62614309898d122e07f43e986030c0e21f44c985210a7e1d54b26963d1a7e11fc45b82e526ca254a45bc8b707ee48b40fa48b7839e254c07188b726ad34fe308837719be0b949ab81cf116e038a4a9c6130c2a334c6518207281a017c10580351a7e0d7a217c8010916180c30a86072ca610bc483895303fa593c4af8f1512b60dec23f84d50c2a249c4ae564f8c2a241c0fe964f1e2a256ab27c48b10f910be4008433085e593cb29c8010916184c30a8959085e12644be90a52ca21354a5b8972aca3191c28a564f8c3222fca46564d8e7a1844aef816725ce25ea92dc6110c8e14740e9893e90df185492d886e8a2f074c28b53458c8e4d14071563f8c2a23c4b1f849d13c5592e0f2964984de0862b23c7010de959161e0835eac8703b43e683af26fd434e07990d2ac8307b468a563f8c2227fab1ec6030c0e06b40d48482a68b13ac9a2563b8b02262ab1ccbb9093e256ab1bc6110c2a27c2b1ac499093a25faa2ac12513e11ed608f86470c2a1ed24c1c499093a260a92dc6030c0e01bc0398484a377191c32291ba90f33bec2f54801900221e28ddc5f324b6147243cd455237621e2a2ac6110c2a58d45d551bb8c2618448dd812512dd46ee2c58bc1893a259a43cc6110c2a242452f849d14ed20062458613100221e45e0849d121e161c2be891510fa24425e0c879091620043088125122d21e624588010c2221e42bf858b0b122f04a2a887d8c0618141bd856f0c0e11fc1fb8485036e19142e4963910f92f06308888b824a264a443c5c90bd921e624588010c26184443c8125131921e624588010932127443c848b100212742c2861306f6261a43cc48b10f121f6037811f0c8e185407187b5a3761ed243cc6470c260e4493f8fbf0a3a25f2400c6130c0a180c30886150c8a181c400888710fa2f1c43c85850b1a2f04b1b963b1789221e30286030c22185432286070afe162c2c48bcd110e222cb1e8bd29003184c30286030c22185432286070ffe29944008a6d0b0e15f45358a672c7b0decb1dc4850ade11fc0db83f70b92038cb1cc5f302060e42b1bc6130c2a0dec5e056358c2618545d1858b14bd5066290861b226d413607c904c95c32b841cb8fa90bf65062570c39715c14a9e29485af0b024a9a425c295109546e630a91b8ac670cac1d45631ab6a00dab17c61505b60b7c0da949525a2053a934d269287158b612482eeac5716a413456298b52152ab05c10103b14906266835708954486ae080369df70fdcb054ee18366490276bc61322420f242d492dc8fbf3b5c3ef8d2c9daf3b5c117822b1dc13b5e76b82351df5589e258835e9d13066c0cf8e88a3ff07ac8ff539189b24e427fdc61d09ae3fea39ac4150c42427426e848d0e69589626581729cbb133c72e471186320e74388833cabff0134aff5623a602131c252962180ba112a808cff3082a4042b0fc41b25ed58762d8859aac37169c2a855f9899e1142aefc647031157765fa899309222f32ad5c27b0439567630582da903f0fa440f538580820c641d89385267b039c03f4edd9dba3ba479482291e153b7676e8237045a3bda76ecedd04623b4254cc4d91f2a1cf499e864e9527133422946bd951e1af454a8aa10af62a6a547d59d15322a4c2c08a8e953315f42c38a98ab3b16142c5858d1859545602895148d7b1af461a8583185d1af62bf85891875011602286bd26614ef601f93bcab1f08ec0405485807e4352a22c2930ba1500e11382d120714f1e0878140a37b131c8de50dba1b60a6a71ec1971c794ef611a807aa6370c6c1f08368a4f700ec86a504d84e6413493d5113832a444c09f529d811a09b482752898dfe1a0291ac0510416081490cc5a90a9147be08081a903bd45d607b9174a2d703347de5155822e57727f1c04f1fc5438e0278132a12b04040ef502187da0c941bf476b8aae4dac365876b0b213fde90583691fe3004400b820e9f170c7ca8f43eb87d60f7c2824f6f8b4a098a7a2c5b709be) (ReplayFast.packedGroup 6 0x4944a4401998ca31f429f8c9700da00640758455110a14fc64b8603191a0b7422d84590356335466e83f32335319600c90d093b70c5c93e453f98ca0ab48f7853f00e20f4430182af054e169416e963d0042089c2f585c70606466a29fc53f07a2006415782ad0b4a3b3c3bb89da8a7f06ec00c82ad19a21854871853e99270fd4649538b8c2644ca649d6150ad600d41bf4c6587a20ab47678c930376006415782ad0b4a1ddc4ed853f8c8e184417291272caa336c28e853f1945276e0dd8647219647bc89683871936337428c8c6519b2063c1ea83b30a02276a8f7c61105c944160ca845b0289434630a90e299a30f441568ece997f0f6c9f34c998c060b7a649c60305be184415682e490eb042c84043d18c220ab41728c9904a202441e880190c22185415782a7055a44148cf9655197e3344646887503b614fc0bb8cdb192612e422a90d090eb175c8f784fb02a600fc3238cd901e621d428a965325760f6c0398cd4a3df13ec0a9803f0bae0f5cb298cd899a306a40eb817705dd21d6032851119ba0f7443a866b290921d666e81a30216023434c870d2ba24ee413b827504f221d466a8cd119c20fd495f519f830231c2882d19f0c8e147430a8019193255b41568c972caa0f448cf84fb0c8e14648658c8d032a057407791052909467e64c83d10032185415685d7192e03bcab6965502ba14fc66d8cd9290a467c33a86990e4e47bc3d28cdca3df184430a84b9219611548ee8c8ca33f03bc01f866b233e336c0b19484a33f1c7433580ef0c22185425c90d50f4a055c66e846919193a761628c7c9933326407983d1007e184415682e519ca026c33d866f00fe08e466f43d1a86e0ab46728c99286e595c1278e9d0c264ba41e88019055e0a9c15685d72716467c1d98c9b8c22326a8cfc0f30c2218548cf87790d020b9494991eea71703cc30986110c2a017c1af83ab233e1de434082e52b7647beb2a872702a6102c64683d7226942ae073919e99cb18441728c6499330ab464c4c9b85ca334a64cc61105ca3362638c055026931b602c86130c2a5912633c3ad0c4e165c630c71f0e1e0e7262ec76f07f10f4615382ad07a203bc0738c95215631721e8cc710032184c30a82a7055a0f446558ce5193642ac127805f2bbe31ac74e938b233d0f466388019055a50dc97583d11932593c63343d1849e3a7432386130c22185415685a500be0d7c1e891ef0c26017c10581eb004e18541278e9d06be0eac00c82ad0bae577c63093f9233e316c01e90d50cea1c9c3d28fcd18d9318630986151d3a0d7c1d5864703161e5c63096590e4219bc040823318dd59662eb87a5081631b41eb81b32335591618f9644acaf0ab49754c7198e250de156825b25d71844a1b4c71855a4bac020832f0032191c2d285d707aa595c6358c5f049e577c74e90d50cea1c9c3d28c6d18e20fdc31383a318d1189e1d6862698e331c41ef951f08160eb4634565780320ab430894372c9f1e5caefc61502ba4a4cb2a52eb8c2247be1728c96a35709f41198682a337184c15785a5221a443c04892ea8033184415682e52c9e00640798cd8803300940158019221a47bc089964f0c265034651803f0c8e185415782ad233604c4b2b818aa3370f5c2eb91c103be319427d809b19b2466c340401981be47bc0888c8d0226324c0cd8613281a328cb278065021200cc00f802500561854aef81b9257e337400c813099af066c7e986ad0d7205048d5816a8033324c04586470c2618540c58251015e32fc1af83a303ce334c66b801909761ab40b555df8c060b728f7c0250056180c3088607055e0a9c15682e52bbe04748f780e303620b728f7d65b2c9e0ab430882e50c2650346518cd901e647baaefd65b0c220ab41728613281a328cb2a81172bbe06a4b2c55df8c261854aef933b03fa23a2b2cc2ad0c8e0abcb2c565bac9e0ab430882e52caa191c157815302ba323464b8117035259660eb818d2caf094417751efac9e00fc1eb80750066007c30986150b4a175cb2b90d50cea1c9c20583ab23dd595e1fa85eaacab18441728c7caca703cc20790eb21a914fe29f80eaac9f007c15782ad2c7914fe30986110a7e073c2478c1f03fa2a3229fc6130c22185424684930a7d59362478a70ac7f2fd42c58a72ac7b3ef476755c3a15e102a977c2e520793b3e30882e518a13a7601a802325dd34c600a83669a4f349c7748f0b0456352a693cd31046608b46934d319da208e469949eb91f204944f54d25a8da570a691c22d046634ba68cce9d0466346268dc239045a346a3efc7df1a623b3c69187df1a623b3c6924d318fbe08dc11c822d1a61348e1188d22ac6f0eac10a43bd877a3e2aabdc05d2a1b0444099450b8802142a42ac35110aa3b6aa63c7310f3640b2a23c3511ff9497626384b124b9509e0fa81d8a31b024404a918ca7ab12c49f953578ae21af29a2c3972af612f2976c5ab1f5549c6048809525d9496e314863a9d9f08cc11d82391d9d487e6b185391add445e06a80d109f11e763ce9117260547be1af838ca2df169c2a44faf8b4a45ba7d2cfa526553c56128828505de06c40714d3f87aa0f44197839524e1314e1a583d4989b509c1324c458b520d74a234ad184ce254e07f80b2916f184c9bc43bb8c260eea43ec335265521be4c2840112a1200608581a30281))))) (q (q (q (ReplayFast.packedGroup 6 0x472eb3c8d711af6176c118912b0706358c90f876aa14335946bd90a11ad208c4b3c8d71239644ac1c1921f04c235d4a7985df0aa2168451c56799af608c42c7c58f2cfa35da2c7cd7b225635d41c28d630b1e35c2850cd7b214235d41c2967f1ae142866b28d7700da35ecaf38efb1af20a1c0808d752cfe35c41fa91cb257e478489a8d671ada069c6ae81e91abe1164850458f8b1e59f4b3c56b1863222628e5c3f5020201b404a9329051a35b4071913504f606b40d38d5d1af24a2c8e586a120b25ac40f28217045a35ea8e5d1cb2d670e146bb56b1a256358ab57c2911afa038406e864d2d5b13e46bc56938342019c34f86870db21b14009821e8d3f0034007869ea8c31774a3053d1832a4f42848d1011ab91646046856b1ae201ac6bd80e5019e032c06680c70b22340c08091e11aea35846b483db0bbe09b411b9091053a066436f8d790e4e5a4c65f8d768b2335ec072803f047201fc33586730b221b746b4826d053a3f862ef8d748b2335d42c883db07be35c42b58d7c8b2304146b08d7501ca033c065803f0aa602342c88d7123ee5a0422a86710d723f8405f82771ada0b546ae815708ba35e427b84fb038d3f860328fe10e1a4f466ae819722030b546b64591820a35846ba803f2d02154c0fc866b0ce619d483887690e4e44046b2856b1afa35ec11c85d90b224f4490f9169870235da880c1e704ea08ac10c505fa0be01fa231c1031a0604146b08d7501ca0334b568d6508c65abc113446381ca040c68181051ac25ab46b280cd220235c42318226a20304146b081031a06055c0ca808d00ca35d407280cf01961e2422e948508aa35e433586750cde1c34393969f04f235b46be91690bae319688084f688c703940818d031aea04146b096ad1aca07cc01a8157019e316c1bf84631aee52142818c650ce15abe62d83d907b60f746b98d711af2570c81056ad82ae09d486e56ab8aa60db2b54c2950376041cb5291af1ab95a9e23c8d78a1db0f7487656a5820635a4b508d7b04625a8eb378d64ad4304046b08d75020635a41c28d7b1aee177c0ac8503122a24342f986490a394786036810301c51f268f087c8ad3f023413b8686841f02ec06083db07b20f741ef8d711ae635e46be809720423bec1078d68ad3b0b3c6b25285a2324a12b4dcd6b2d330b3c6ae569786d249f42a985591afa359404295c4ad2b03e439086270bbe35eab49c191032a064c6ae8d5f08d2045c0a75691a19635dab47c1b7029d5a361b4968b8ab235eab44c03f2d015a1e1ef8d7cad0b07ac6b19677010953ce6b18d6904c253cab3bc1f303e207e40818d6904c20e0c6bd854d243e53ce11b8a32a7b306ac9e75243861635aa891c1a92245163e18b83db2bce163cb3f85391ad203e42ef94ef0ab2359414893d906ce53cc1f88d730c4e490c44c54f3820201b489a80e31aba06b4a7953d98a72012c18b87030dee22649ec8d73075659dab41c239046e340cb3f8d68acef1c2c33a87090ed25a04681858f2cfe0fc46b485df2cee1642b40c0f300fd59de2aa8d7d0ab2359414880710e1619d438295e707b601ac07c91e92cee340c08080e3032206ac34382711ad953bea778368acff35acb3e8d77070e35bc8938d630b1e01b4af38efb1af20a1c18b810107b6316c18582b9279e06a46ae845d06ce1c0c37b88990ede35ca2c7d67d1aee0e1c6b783171afa0a7c2aa927d0bb235a438491270ed2487c2c78631218635aab3ec36109160e240298fbeacf703e42ef840eacf335dc1c38d6eacef023c6b9829f1afa0fc41d2567584520a72b39c2cf1ad553bea778590ace30fbcb19566f859235aa9d3c08d274d59b61188d7aacd703e413e822f103d59a60d68d788de30b9c6b3908b0d961bc4b3485c4a2f7155c118908b0d961bc48bd96698b2e3f946b9517ba2f6599e1ef8d74acbb176c118965d2ccb023404596639ace59861738d5eacbb09bc0349090a357155c1de91aaa35f0b2c6b547839aea154c13783bd18b61a0c1ed83df07ba35c46be8d79041e35843c18d5d036e59721dec003001e46ba107c553035a0fcc039856b1aca35ec13782312bce083c0718d750202340cb2f83bd1ae5597e04783d90d0559761bd8561029e596e08c9280877b0dec08083f324f20ef41c9420f9af615ac6b2823104de154c1468d67011a07a4845820f0d961c9c0d683f306f613dc27d8d750bbe0f642088d73077f0eac1d043bd863a547c1de8c5b077d59666ae92a10d91595e14f8d7aa1074b8c6b3429fa106177407c8273053d420e2aa85dd01f20f6c36d86df0e0a1c9c93e836d2106103c18a831b09ba0eac6b9951f1af1593e1ed8d74ac8b35ec11691271ac558f62ec8d74a23f447c24455df91de23d424c88fe88d7127424f8bb688c711ac231860eab8711c423b90389b83393c27e8e52994f056c0b081631b81317e6558ca70766317a849c0ef212542868bb90a126b150de0a693f98c5e120a9f3c8eb024a26ca8f7c41b2689466e26883ca9c274aa4709515da2ba387c1d88d74a2bb0ecc1d68d72a1a303cc8ae86268e230eb43884cd182ae051264dc0f70a06103c3918c658d724e8229fc0ed075e0f641e8d5c30135006615683d11d9e184415682e518ca191c3098615055a169463e91271946006466d8387225a339464d8cdf19b20f5429c83b316ce) (ReplayFast.packedGroup 6 0x35740da81af036e06a46b68d5f1af2358413d808b01ee439c68190ed0bae46ac6be96330aa6174ab19c659239708cc6bd51ab9aea439c68180851aca01a43cf8d5d0352358407b83db035e357c0458191036a35b413d86870cde1c148d5855b21aa00241b450e79aea0f6c3cf8d5d035e357c0458191010a359403481a91ac203dc0da8d6d04f61a1c38281b71af2037c06e90ed0bae45646bb845706da4b342a985d31af913ce27991cb1af91e7e6ba83db010a359403481912c6635dc3cf8d6101ee439c22e8d79037206cc6b68d5f251609ec045868721021c140ab8d0322b30e1c6bd91591add439e6ba879f1ac203dc1ed80851aca01a40c896691ada06c46af808b2d0a439cb428d750f3e3584b348d6d037235e428083db01ee02146b280df04fa09d46be8d6706da1c14390840f0bae4f5ab42c0852d163592b34cd750f3e35841ed80f7010a359413d968b2d251e7e6ba83db010a35943b581a7035a06ac6818d5f1af235b4079845d0f3d58ce6ba83db010a359422d96331ac21dac0d381ab1a06357c6b680f30f3d58ce6ba819102b2441434e86b722e944160ac9104a9df06ac0da8d6102ae3572a02c0851aca06440db81b9035a35746b694051ac1487e32485f2a2ef03d4078864d9ac2163c68142f187ba35d2042d67305e245dc6be864d019635eca778d710aaa021490f54ef9af645dc6be8d5d00ce0374b428227193618b42b28d690bb635ac6be82730b1e358407a864d0322037c62d82c91ada183c3d086d7241258ca44cd66f1ad90bc68bb8d7d1aba340c8d5889905e14ff67e98671010145de6ae864d01960374b34822727fa58542a98d71243e340c0ab8d61034e06b40d5928b1af235b48bb87c2a43f35ec7de8c9b00a2014c6b48d6f243e0c5c6ba85df07b653bab34c0cb00423ef468196c11ac25ae4b3456c191323572b5cc1eb1ac600fc0f88d67011a19340c88d61035635b413b8d752d3b03ccb3ec3dd114945de34d86a3211a1c2cb3e81e303e245dc6b3567d844e58542a98d71210b0f9cb5d42f19ac206ac6b681ad1af2193417893fd2cf90bc66b081ab034e07c417848999a06055c1819084810b032c042464dad36037444c8d030c9a46ac0ab8d7d1ac25b040d381ad03d64b4c9458d792c2a154c6b887c308ba0f9c83ac6a30e160db244cc8990196088c09c8d7b193635a411b915b1ac5226606580dd010a089a326cd7b18b65b0c6bc8d6b059e0b241688d5d1ada22646b081a71abe4a2c83a869b0d524c0c3268d732afe35f29fec0dd044e35ecb0a8d710aa6064406593fd2d725b0c6bc83e72ce6357422e969cad8706dc0dc81ad1aba22646b056b99af63ef41c380512a12487c48753fdac2a35c406e82271af635dc2a980cb2d865ae46bc81b7035a35746b0889908b644147de86a300a61c2c9fe8d6ead7358546b883e708ae5ae4484814d1ab95b0e6bb81b5037235742408d7908b22422b60cd63047235eab5cc4590322037411396150aa635c4b4ec1450d461c2cb5d44f39aee5ae4681858f1ac205646ae8d6b2d3a35dcb5c8d030b1e35840ac8d5d035e061c0658fbd00a2358c0298d7b243e08b427989a72a1226a2279d6b91a0635dc2c78d6102b235740d78d5f04f635ec034808b09fe064406f85531aea03dc27990ed1ad25af62eb8486a39706dc6bc81b523955ae66bb92a102c606a46b051ab9af635acb3391ab1aca5ae4b4c51ab846609f40c896b91aba06a46b080ef23555ae60ab96b91ac15aee22e836cad7306ac6b681ad2d7d435e0088d6706de154c97150859af6226668180ef2d7235f484288990472358c96f96bd0aa635c4b5d8d790366357c86b86a31fa61c2c33890d500121dec6ba4899ad7235f468180ef03225b046b1803f21ee01ec6af866b0cda06cc34c86f71af2334409f845508ba116400a8d711aee15ac1c090211ade35cc44c8d74ad835ae46be8d0301de5af46b896bb010235e433581b30d32435c6af5085ad7235f468180ef1ada064406f80dd1ad209c411d90850dba0a842eb85d0ad73340c0778d6d2d72357c0d996bf8c9a35e2b5ec0dd0ad64b4ab5dc0ef08ba0f9c3c48d74ac6758cc6b956b9ad72340cb33810f0116064483d56b984fe0c0c6b6517b80e6579c071928d051e0a146b38d6522f635a2b5bc27d04660f5c1f983ed1af235d46b980f32cbe138420756b5a4f2041a231c1f11ace07ac6b18455006a00b401382791afa118c7e38d7908ba35c42b5859187ea0dfa231c2791afa09b46b4859108c5086e119855904355a5e1f78d789937040c141822719363ef2b41c0f7220a32fc39386a2993735746bd802300720144029921f1ade35ec6ba858f0206326c1c28d7107b60c5cb4b87030dee0cf41d583a722b9326e6ba8d611af635dc1c4856b1afa0f7c2ec8c9aacff041489a567980e2183c88c81191f1a10a2a79c3d906320e72411c31b06d1163ea7988230b1e35c2a79c8231ae235ec8958d632d0635d2411c76b1af6208c6b5912b1ac60e1411b8d6906160b4480a82e4904735ec3b5806d020253cc6bc81ad2bce0fcc07182911afa441c6b485db104644ac13085f1147153ceb3c94f2acfb19346be56798ed65a14b0a54f39afa1dacb3791cb8c9a35b2850c5df0c4d1dae6b28d7b020242846be91cb1ad2449c7de8d6300a608b490f963d0ed5)) (q (ReplayFast.packedGroup 6 0x5a346ae819b0f3a022c033868d0e161a2c82c93591aca156c10f517d8d161a3482c870b043f45f410f535980624d64b649177279a35a2b64c1672d925b34147918f1ad95b369ac9302ad93051c6b8968d004a00ac04283d707d20f9c6be8d790522038cb00c11d084e415a8c7d68d1aba022c0cd81090f3a019c34286a9231d4d660a38d712c9e5a340a381672c025adc6ae819b011635c4033879d021202140628fd30f864d646bc84552d5f0fdc27c5601ac0215bc306811cad0f046c2b650e786f65aba3d7c2e71acd06c60ab8d60828f5a346ae80670f3a04240a383d707e60fb41fa8d791ae635d46be81a3011e193434686d90e4e11646bb83811ade35ec2ec8626828f5a340a38fd30ce206c468190e71aca1ebc6b4916125420e048fad6c91add45868bb958f1af51ebe01887af05065b32873c1b11a06051c7e986710d4241643ce8c6522c235a405d87ae8363051c35187270b1e0e0c1c28d611aea35bc6bb850321ce06c46b487af0f3e5a1a8b0c79d2396335e10e807e98cb08bc921821d800e085a0a3d68d1aba00cc0428c5b22c235b40a380b90182068c0ca819b0f5e35e46b08d5f1ad2163c08d8d0319ae35941178c6506fe08748e2929b22f745ec6be4c65ad1a3574084845508ce4a840a1421d8f5e35a43ce8033010a316c1bf8553238a08746be86cb0bba1c9c6324cd7851e47d20a3d1611ada5a346ae879d021200cc0128147027e115466b837f1a06154c0ab8d611ad635d46bd864d041e41f41648d64a2c35a346ae879d021200cc01281a1269204fc22a837f0aa6335c68192a102ae0e046b08d6f1aea35ec10780410c9a1ebc83e8d691aca177c11d856b114a17c4409507d84660ef483e4cd78b1e0e1466b8d608f5f5a346ae80670f3a042401987af05060a141408d651ada359c0d0808d22c25adc34347afad1a35743ce8109004a00ac04280e323c203940828d031ac2055c0ca813f21023f4c00187aea3eb00ac012808501c65a346ae803118b6068c0ca819b1af235846af91f50ada089ab66d6671afa15ac113534d820a35846bd81572d721b228b0c69d0d8a051c8b0934cad97340cb64d1e91af55b1e11d8d7aad8b595c6ba517ba2f635ea40fc58f103e340ab61cd652d835ae46bd568dad1a5732b5fc3e1075235cab5cc085046208cc6b491e11a054ede9db8d72ad6f19346ba56b388f25afab56c5571af55a3608b924e8adb15942b6860ea60700c4113479da6061e746be827f11315a16b4681468f3b04243ce83f507ee0fc46b88d791ae65a146ae845d0f865a367ea87ccad0b4c0c08b82d505d51e7613593030062316c3ce9669844e57de2b195f68f3b00cc981826b0212021408c811b084e35741d48d5f1ae617542a9856b1ae21e74b56530384d600940158031010a359413e826f04ea35f46b48d672606093488685d0a607359413e8d7d07e235cc1fa8d7106360fdc6bc82751ace09ec6b680c302120b9c6af93030d561c14b465633834606946ae95cda35e35b2a77c085029d50160a78d5c98c30f7c6b9915d21ce165c18c8c60a1db066487654018aae09f411982190d961c9cb5b53778b2e359a841c1a10cde019c326969f1ace19ac3808139001a0054386827b04e235946b490831a064b8c2a9856b0ef635c2841c1f1193533460d080670c9a055c9a193770cd619bc380869919a204fc22a800d002a4a2c6be8c931ae20f6c3bd969f0aa6420a9bbc64d21a94d0e0d080670c9a000c0048005007e04fc6b186a30d3a4b7c38585530ef635c42b58d7d25170f7c13f8686a48708bc03c51d39ae2474c2aa8d7aa3a735c418b83db06d21c1439087a50bb235ea8b6cd6f1ae20c5c1ed806b012e193404283ef22da35f48e98d61071a01b408191e1220e443c1428d651ace35b42ad81972c1a5a7a8e9c0850b1e04141c585112486077a8b6c3ef010a0a1c8f0838c83631c2c6b7864d010a316c0d88d7107b632fc4239185230e17746ae8455075635f49a1814f1ad604649bb5113acf635ea0d8c5030c9a35ec2ef81b0a1cf19346b9915d07b210223cfc3f5010a0a1caf391e08ed703bc341c16321a913ce13c95cc817b0214135827323c235a2042cd750c9a02146b280bd07ba35e42798d0323965012279c79f1ae25acc6ba80bd07ba35e40db8d5d035a35840d9928b0c9a140c0ac911283630efc20840bd9aea19343b58d610d06340c05e8d6d036a06c40dc8d5d251635e427990e722da35da873c6831a061e7c1c28d7089e71e7c6b881592d6502f66ba864d21ce1a0c68180bd0ed635843cf8d71010a3594034819104f6031435c91d31aba06dc6bc8501038e0e140db84f31af1474e0428d6500d235d432680bd032209ec34386c50f3e35c410f8013070a420466bc1591aed02f66ba864d0f3e35c40428d65011602f46af81af036206cc6ae8d6d1af25a4c22c96b28d071dac6b08d750c9a1a0c0458003001a357c0d781b11aba35b40ab940123a51a0e3b58d611aea193487380851aca06446bd8233280a1a0c6bc827b1ada06d40d894ef1aba357c945808119ae19c23b5cd750c9a439c0428d6503221dac0d381ab1a06357c6b6808b04f6472c341464d81e603dc32650e78aa602146b280df01ba35ec2ab90e6a35707b4127824ca1cf17546be479f9aea02146b280690322037c06e83db0f3e) (q (ReplayFast.packedGroup 6 0x21414f8d690206441c2ec864d0b1e358484891d30e0a35e439083ef0b7f189c6b94245848a0de41228d7b1aea17642c78d6107e635e428085bf18420e1428d45bf8b5a09146ba858f1ac20fcc6bc85010b7e535c2d28aee8b7f53d428c42459af6579c0368147048a16fc6b48231046e35946b1805103d600dc18e8329246916fe12295e7010a040c88396451ac90916af38085048a35942df8d690206441a2dfc2451aca163c6b0966f1ada065c6ba83df1af6176c14a85ad1aea17c4409880f209909166bd95e7017a163c6b082450182065c0c98d6d1abe58f437842459af6579c05e858f1ac209146b491770bb616fc3d08d6d2cce59722dfc0692bce01b40a386db0dae1b14904821926d635cc0f18d63064a014401b4245abce02f403680850206443c6b3908b0d8642340f482450b7e5adc9d341c787b6071cad3967aa23b163c6b087a12b99445613783db0ab259ec39087050d8a45fa881c3f1050e4782874c14729dd1f266b080850332064c6bc8d5f07de1f2427850d78b1e35840a385010a065a446bc509187b6455a66bc58f1ac20f6c1fb8d790a02444a34fcd711aca09bc32683d72cae35f41f883f71ae635e434f968b1fed1a7e0cc81a31ac235742c7869f1a061f34384870b20b219d466b46d19ad2177c8bb83f507da35f46b9822703d607c46b18d67046e1b42840c1a3034a424283fd07b1af20f7432692df1ac600fc83f83f507da35f46b98d7b0472176403f90d10cea35bc393840f09fa45a283fcc9b010a4cda83dc08507e641ec1418c9b266d41ee83d83f318b635a483f837f08aa11e4ae18d5d254245843358699044e0a3c0a281a11ad941fe3268035062a0c741928d6f1ae60f6497195c51ace35f42ee8c66a0f70fcc1c084671ade0dfc8108041005e35cc6bd90771ad208ec2ef90d0a0ef021464d910699a3055cb4d4c9b820a3584461cd75103f35ac16782c91aba33446b6479d807e03943b5807f1ac208d40828d688f0709bc33786c518c91d2611791770f051b666ae81a12cb11a7e0a38085230517160a380852d66053a1b7c1992591087e35b866f0ed5051e01981471ae2087c1eb96be843f35d41b7821f1ac10dbe0a38d710db23594015802506de35f434f8d791df635a42e2858f1a065a2c46145c586de35f436c8d650d3e35e4012802b043e35842c78efb1a0608bc6b4421f86de35f48c796b7043e1b646b281471ae25a346ae80670f3a04240ca878920fe1a1c68181590e0a45621b7d6b7043e051c6b8968d1aba007c83b8d691aea0dbc6b087891fd6340a1b7c36f19361a7c6bc802520ee35a410f968d1aba1b646b296b70f3a051c6b8855b2d2635b4015858f25760c240828d0307de575c15c92cd045635cc2eb87091ac61d2412793770b890dbe0a38d710db235942ad96b7043e5a346ae879d06de065440f8d60a0ef051c6b886d91aca156cb5b821f2d1a35743ce966d06de06546b0858f1a0659ac6ba4c9b843e1b646b281471ae25a346ae879d2d6e326c6be855b2d2635b414296c49937087cb468d5d0f3a0424149828d1ada359c0d0911c843f5adc0a38d712d1a357422d8d7708aa1b646b2869f1af20094015821f032a06846b08d6d0b1e14449ac8d031afa326c6ba966b1ad24aec18493649937038493c421f828e35c436c8d65193635f48c7968b2d1a35743ce80670d0e1b1438286d91aca051c10f8d7099371b646b281471ae25a346ae80670f3a156c8be869f1af200cc0478fcd1ae51b6634f8d7919360a246b3808d0f3a0a0c6b491772d1a35741478d6d034203840848085222a1b6264dcc9b028e35c4b468d5d02124c0c2a9836d0e0e3f4c9a48898993735d434f8d79028e35c4b468d5d0f3a00c422a845b1aee41ec09e90811afa326c68181571ac214449058d7321ae41da840d0e91abe046c0188c5b2cd141ee6ba96b72d1a35743ce810920f6340c2c78d61032a326c6be918f2101326e0a38d712d1a00c46bd8c9b053e35a283dd68d1aba11546ba96b70f3a0424881907b034222629acc3f724f1482e1f78fc2a2071a7c6bc8033010a023c0018d7321aa0fbc1d1867509e20eac39391028d3f1a7cb468d5d0346051c6b8845d21d2357c3ce81092d6e1b6404687aea1af154c113469f9ada051c6b881092d1a35743e186a30e161a7434f8d6503461174033879d2d6e1b64b4f90d68d3f051c6b8920b1afa156cb468d5d034611743ce81092d6e1a7c36c520bad1a35740d181471ae211743ce81092d6e1b648c7c033011e4eda8acd1591aed1bae37591ec9fe35a2c1b7d20b1fe20dba874c1471ae25a346ae80670f3a022c0cd93591ad25b248bb8553231e43a46bc518f80564d646b4918f004a02148bb96cd01c65a340b39600a6b34d646be968d1aba066c04581471ae21e7408480250056021414396b72d9a038c8f081051a0635846ba815707b64202b66d3591afa5a346ae819b0116051c6b880670f3a0f5c1f883f70d1a35cc6bc870b2d9d5b269ac8d7d2d1a35740cd808b028e35c4033879d1ad245dcb66868d0e165b241f883f71ae635e4b67c31b08ba0d9ab64c08526b235f46b4918f00560094b6456cd9ad2463c9ac8d7d004a00ac04283d72d934d8c071518fa2ee4d646be81471ae200cc07082931ada5afc8c75359ad6e4d62b62d6c51ad14d660a38d7107d2) (ReplayFast.packedGroup 6 0x1b446b8829f1afa0fdc1f88d791ae64204b4d845d2d0a1f3400286d6854335ec15083791ae10a862a980bd1a0606c42ef823b22ee0a7c6be83f11ae643d438486dd054506c66b481b11af509f602090d083ff207c6b041e98456079401f968103fe1afc33941b1817a340caf381b10aa60a840f48d6520ee4b7cb5b8d63007e09f46b885551afa01fc1f883f70cd635cc6bc87010f9a35ac22e969884fb0a0c05e869f1a0507a60d895e7010a155c2ac8d7d1ae20a1c8a941b1817a340c0f480711aca08cc40480bd1a0607a40388d65046601bc31681b105bd086e01f905e836301bc6ae80d9017a340c0428c5b03621ee20f4d5e7017a340c0a3808518b607a41198239054235946b18d6b220e0a0c0f582d107ae5adc9428d6f06f235c47878cd127fe35820f4c21b1afa579c05e8d03010a118c2c78d650ae609f40f480e32d6e0a146b685c51aba0684b33907c8b1f118caf38085220e0de46b88d75017a340caf3814718b619342c78d6303d618b49428d6f2122010436bc70b0cea5a02231d5e7017a340c2318d6520ee0a0c96f8d632d6e163c6b8869fa0fe35d22dfd039044d163e05e8d03007e0f5c8fd807f1ae619ac1f787011af25aecb4d4463843635f4af380bd1a06021413e81e9221e038c6b396b7050a422c6b690710cd6118c6b883e90cb1118e05e8d03010201fc02085c51ade0e0495041e984fa02f468183d72d6e19646b883f307da35d46bc8d730bb2597ca00819f034a07a46af87af1ad9086eaf380bd1a0602141438d7501c619341eb83f507e20fdc6b88d731af243d404787090e0a416410d82a123f600fc6b192df1aca4b148458d6d1ace0b9c9f542a1817a340c11982391aca4b7c6b1421b810a579c6ba80bd1a060fc46b983f51ae243d438586750e1241641eb864d050e316c10d8d650ad20a84b3990d51aba35ac0d8d3ff03610a8605e8d03028e316c020803f1ade358c122c1eb2509086e05e821b1a0502f62df8553054202f436f8d68817b35d415085bf0aa609146b880bd1afa35ecaf3806d010a0f6c2ef869f0522038c1f88cd71ae61c8418d960c854316fc2a982451ae202f46be8d7b2bce01b40a38c5b020635a46ba83db0f3e35942b482a1046e358c02881eb006e57dc9428315065635bc1b48d730e0a5a52150c79f1aca35ec0818d691aea177c1228d7107b6163c6b082a11aba435cb3d87250dba1e8488042a18f3e35946bd81031ad235d42ef82451ae20f6c07285bf0aa601ac2c78d6100da051c0ca82a12cf61c84392871d0e0a1b741b4909106da1e84008831b1ade35b43868d7300a6118cae942a18b7e02f46be8d75020635a40728553048a35c46bd858f1ac213ec2808d79054209c49fd8d6c854306541ed806b05421c04386801106d10a862ef86d705411e7e1228d711af635d41ed81031ad2039406780cd0b7e154caf3858f1ac25ae41378813222916fe1228d711af6579c2c78d610b7e35942ac879f019a033c07281032d7235a46ba911504de0f6c409d0d727363fda3cfc2451ae235ec2df8d650ab202f46be95e70b1e358403680850f3e1a7c6b48287220635d40718d7307b60fdc18d8d7906d23ec43d2469f9aca09146bd95e700da0214118881301c61a7c6ba48139af608c41228d710ab202f46be858f1ac20a341498d671ada422c7ef87a08f3f09146b88d7b0b7e35942ac86df1fc235a236fc2451ae202f46be95e70b1e35840368085050e440c6ba80e31ae619341ed83f7063635e41b485010e0a1c8420492a90d87014c7de45bf817a35f42c78d6105224b8cae292d327a2359c0108d631f7a02341228d7100d635ec07281031ad235d4136823707b628c2122c0bd1afa091436f86c31ac616fc6b296772b8916fe6bd80bd1afa1e7c6b48d750bbe1b0c6b182370b7e1c9436e917704de59d2361c6df1af602f46be879f1ad209146ba85df019a163c6b092d31aca08c42df87250dba1b0a2dfc6df1af602f46be879f1ad209146ba85df22ee163c6b085bf0b225a843d286f1ad4e357236fcd7b017a35f43cf8d691aea177c8bb95e700da051c2a9856b1aca09bc11886f10db61b7c36287270432078c0f28d6300a21f2601b85bf863a0c942df8d6e8de302f46be879f1ad235ec2b58d65046209146ba85df0b1e35843d096a91ad91b0e3d0911d1ada5a946ae4245817a35f41fa95e700da0214071858f1ac202f46be82931ada0a346b3879f1ad235ec1488d65046235d42ef87a10db61b1482840bd9af6579c0368147017a154c2ab85551aca35c49718d671aea19341ef85d9048a358c02881eb006e0c5418e83251ade319c6b942459af602f42aa8d710aae35942a98245019a59dc11342459af602f42a985551ae235d42ec83df0c9a155c6b292e31ace09e4af3858f1ac202141c183851ade35dc281840f18c21c941f686dd220e35a411b829c817b35d405e8d77048a35c46bd829f1ad21764326858f1ac20e1c6b7909123a61c146bc872122da16fa05ec6c30f9e09146b88d7b0bb219341f4806b2bce163c6b08cbf0e421c9c382836906da0c6c22a845708b635cc6bc8d5d0f920fbc05e868c8d8709146b88d7b053e35a408185d90c9a0fa42d695e70b1e35840428573220e1b0c6b783871aee32fc390870506d20db418d84572d2e35ca361c2451ae216b42b98d7b2bce)))) (q (q (ReplayFast.packedGroup 6 0x54c7194659855a0c32326c39724aa13022e2c0710489163e2d4854e8aef106ca7e44638d26049a1dec2f31f310b461978d0c8547449c2f942a1837213da14fc5ab03e90a362d595bc843b51dc327420f8c120b6a0ffc3dd034a1c320f8c293257906c607f8057016a3eac847414787825442083c113115102f61ee80ed075e12ec0b586b10d5a1c4c33e839b00120272042c4bb16dd01ee07b91a4801f0a0c0f592df056e081cab594d4800f06c46ae80bd1a06003c6b08157000e0214072807b1ad209b41388d671ada35ecac782e70cd644ec6af407b828e359444c80851aea051c6b281070362357405e8d03001e35840ab8007018602fc072827f268635f403d866b21064e5a0a3c1b11aba02f4681800f1ac2055c04280e5028e358c01f800704f635b413a8d67020e43dcb304147800e09bc6b482751ace021406691aa820f021406780cd018e5b0c0078d61000e02f4681966f1ada09c44618d68801f02140828d69000e09c46b6826f2d45001e00380c10362357404280e5019e033406380bd1a06003c6b2934d000e003c6b28d7507ba35e4b278d71018206c46ae808501ca032405e8d031ad2041c117820f0d92119c950400f9aea593c6b880bd1a060f741ef8d791afa15ac83d4007801e5a8c0038d6303ca07c48d480071ac602f4681803f03e20a8a003c1f10362357404280c9017a340c0a381ff02ae358494d821d0cd60bc46b780070d961b14385828d011a023c6b396411ae50a3605e8d03010a06c46ae81571ac24a6c1788d6f25420394032868705420e046b891712d01001e0f880850362357405e8d0303fe055c6b0929b043a19ac10b80bd1a06001cb40421d801e02f468181b11aba07c404280e500ca41c4b32870d03364144b3141ff83e2021407281ff1ad2436c0f8808501ca02f40408d0283ff07c400796650362357404281051ac2065407280bd1a06019486c41f1810a033c06680c72d81003e6b6800f1aca08741468d6f1aea051c0468d6703e2023c6b98085019234546b1800d000606c46ae81a101ca02f468181ff1ad2041c14f92a105a219ac34c934908aa0e046b887c31af20dae288920a85a302f4681823505470214072807e853f04fc83093bc851b08740068003036235740d0808501ca02f4681828d1ad204146b0815725c24352146c21d001a06c46ae81a1010a02f4681828d253635840ab86eb027d0a7637791ec851b021407280bd1a060a3433986dd1af608ec2ef829c851b02f4b65421d836235740d0808501ca02f468180650e1a19ac6ba81ff043a47d46b4421d836235740d080bd1a06021407280c9018e051c62d81ff1ad235ac16882451ac600fc11a88a483ff021405e8d03020a07fa007c1b11aba35b40d0808501ca02f4681800f239615da007c1b11aba35b40d0808501ca02f468181571ac204146b4822f043a000c00791a92485090e25782e48363021407280bd1a0601948748455048604146b0828d0e020a7c0d8816319a235ac6bb8d65059611b46b68d71032e09eca05429f9aea43a41ed83dd2d4e35c20d8d6731aca02f468191cb2ce635941469071010a090c0828d611aea039405e8d0300ca06c43dd866f235e35b40cb95ab2516154c9b18d7c851b021405e8d0304860a3464d8d64851b19ac05e8d03239606c60428243020a35846ba90e908aa039405e8d03051a35dc23684691ae235e41ed8199036209ecae6428d82c60202121d0e9048635c423c8d7908da35dc05e8d031ad259cc6b287830e4235d41ee84fd2225090e6b496731aca09bc05e8d03045e43a422a82430cd61c04838968b0432005c1b54243817a340c6b496731aca08bc8748455010a039406480c7028e316c31782431af211cc2348d770f3a01fc6b180411f9e4a146b7424384de02f4681822f010a0f9c0d881991ac24a6cb408c65001246cc36541b1810a03947f84085853e35c4146808507e658cc6bc4085851a35d414f8d7100e6090c6b281b1017a340c04282a31aba06840cd81a31ada357c6bc928d01263f1c6b38d7d0bba418a151d0e9077a35b4146829f1ae201cc04282a31aba066c0d18d5f1af2024c7e3917a854735d4151829f1ae2090c6b281b1017a340c23684791aee35e427e87830e42444a1dec28d053e35c40d081a50de10a362c78d67012a0a8c14f8d7100e606c41218d6504de02f4681822f22ee019404284630d0e023c6b983ed01c60a346be85c50aa60ef22e2c2431aca5ab43e7458f854606c41218d6504de02f4681917700ca02343438463817a340c0d882430f063592178c0412d010a8e6ba82f11af206c41218d6504de45dc05e8d03045e118c15186d91ada0a7c6b8807307be0f646be8d73012e3f1a151c2a3053e35c42338d75017a340c060829f1ae206c41218d6507b235cc3a4902088c70a7c6b88147010a053c23c82a385e235e2150c147010a115409e9404853f35d40d882431aca09bc05e8d03045e45dc1ed968b0cb108760328687114a1b1410e4243853e0a446be81b11aea17741ef82891ace02341478d6d04d6034c0389177017a340c1218d6303d60a84b2b8d71054635e4873907a854702f46818065028e0694b3e870d00721c743e442a1817a340cb6381b0848700fc11a81e700fe19ac3678242853f35d403881b1052a02f468180851af6579c11d80e30542) (q (ReplayFast.packedGroup 6 0x644b578e889b7701440f591311b753dce73d8f729d770c7c75d4f73863e07ac0289131044e03841058ebb869a0e8a73dd17b069a4902414ce7b059e3d1a33fc3df0bba103a0a1d269070e0e0c02881eb0286389c7bd8f6702aa116c33f820b0d460d0c1a6870b0f9a3dcc8bd93ef1052089a0a1c1eb00a2050c6ddd16b044d050e6dd838700da154c1128ebb07b6050c351870b24f642141b6845b1d923e1408086de828736ec934838722563784764810b02aa116c0a14ebb9b760e0c8958eba9ed7024c98b811b250136ee9348387070601449c581951b76425c97185532262158c882878b0d461a7438586b7241634a47b5520b8aa60f6c93d908506da116c94096711f0944167168e1b07b6441483ac45b20e9425e893909700a249042a3920b1f7949ee1ed927aa41703ec13251318c5a49a41c3838300a24fbc905856f226219242d5860d0a6211341af4dbba4d2389c89691f11b7549a6934811503d601447de80cd24f24b4a934c05124d23ef293dc36d1046116c7ba526980a207ac03680c724d149e6aa1820aa14f0444853814ea4d34c5c105520ba416490292cc45b2d0949060289132a4174fbc1c19320a3fb14740d68514a3eb550428e47c38e561f0a8f6c61b254d478602b820a9d1f3e3c6148bfb091a2f4a724c15b27fa050271ece3d033606540d08e8e9c7b38f40c9819d1c9138f671e8e36a3a701fc831803d000d472e247955aa3670fc41d150a181f242828d8d08123fa4742418c095106143e604590f8a1c311647ef436f87b203dc1b790e0a35f0eb42cc51a9a35226bc2be89a8a35315fc2c58a209d8b46a476284fd2a6946ae036804f2c6146a627f9534a34b014c1af519b9ec2236478547138e2623f27bec3df28c13cbe7be85db1e5d463e0da81a9061e419a8c1c08d04da1a1a89dc5a9227657bc98b517f866a534c40f517d88ae1164737517b87e24d7a8bbd2410c1a23528b8c61f09b2194a8b6c4010bcd45a624c901ea2c3129c0984d0582b234128acc09104c144ee89d8548826b00cc0118134a2af18348a9c14b023944ee91f82030aa14476af794cea22b01cc1c85113811612ec1f184e8a0e718bc839903c813f0ebc04f510f883e1f9a04fc3d9013d440ea2a88fea20316cc57750f79f2a4b0272acde1104e3952877cc2909362f4a874cb250b762c9a873c27b04ee3bd286cc2e5051d117e30e841b09ae18ccabb845e9fc3064c7f04d6d8c3e35b2358c49f0d61435e1189114997f03dc65f50d18c4253b2849c195212503c6078958ea11f08bc9635083875a53ca840c3db230941fe128952886fb18ac1be502784aa409a51bc4cd146d41f62d191b0a0f7039c93d5077855a3dba831c03b267941861f893d6912b055444a488d88ae223282fc4a724b141762d295ce96df06045b74c5b82ea316a828c41f2c4541360369612879f03d41e7502b81fa480a7fbc0fd27813fc602d902a9fc303a40e14fdf83364f1a0d8c25b03613ec61f183ad0a02367499f8fca9f57132428e4f1980ce0684345420d80b600dc0969293041a0d2472e4f17807e08e4b404f0f8b8e0de49f74ef1825604a49ee4eef8b4e0d341e54eed866a126493444bd897a0e548cd4ed989ba43ba76ac5a523713a9e97681f49d174cbc305863a9c67089c96f852f0a9537be158926c9b8f11542774d998a564dbc2b782911a6d35f611181f69af716cc3f894809af34c4c3194d77a4ae0baa6bac4c7117135ce1bd862b083e11fa28bc4cb0a2d35c624586689adf35bc61d85bb187935be2d885b31871121631584849adb14a42dd855e9ad706640cb92b29ad30d349c4487990f217ca6b3c4cd0895359629594d09ac704140ef428f85ba0b7c14785be9ac33a8c72d81571a650b8e1cb82e30b31357e1ed840a9abb011c19d92890139198603586609ab3083c2b84d5789264eaa6a8cdef1d42366472c8eed1dde0ebc10a4d3b88d2455269bc3f70ba134d69a5838c8f130f6c3c445e98bd2192a694c15f22e9348e0af91669a431c9429a9009269d346e1a6961a8f3b0fbc3ce4d1981da00ec9bf90f48f9703f405b47398b62506a060c4a10e6e1ce438086b706ce030405d81c2843f087c3e54d1382be45d482e91669a070f8c94a4cd7831601540c44cd180b6015c0c64c9b8d1251641744c61822605ca62dc1131743069c0b94b6f81fa276e02a80b28cc3276c1f4866095eb1884a7694f124221eb40a8938e95df10042f0432d865a0e9a518c7570dc64cb429e495792ae3c64779822b1ab5255e6918d3b04723b62461c8c312ae346451885011a5128c676a82331a55255e68d8239045a34dc2808d349187230c7508ef10a023bba461c8c312ae08ac75385011e2d255e69085011aad230e6a88f10915351ec91182f7022e4b8c17048998b4a516a40fc3350a75204e295954e86fb14c41be47c98446570494247c38bee10da3d7c37b26dd1e7e2d582688f3b0c7c1d44783a0064ea23a4c37b09561202392c033004604b2389c12513dd1c265848af508022b0236cd3c90db2127424f8ba08de3025c038829129bd1baeb1a96388dbf025c1f792b88db34f245f393c909362eaa36bcbdb18051b4626c8c208d7f1afc4c28961091a25ba365c1b32b011b2699286c91b8e058468946c982b6055468446bf8d6256144ab46b1893250ba34fce8b1ab2) (ReplayFast.packedGroup 6 0xe8c039806f0f6620ac6e18de71bca37ac6f48dd1000e37b41d9808490b73704039806d0052009400d8027040a216c09691df071a12c43d9948f1056589c63b93b4993331dc325485b848601c403780250036074c6ba81331b76180c64c82e1060a216a6e0cdc91b8201c403680270036081406c80c9056e1f7a6e4c24301ae00946e44dc184863704038806f00da372c6e6864b0c060b8418287de9bb3055c0a88c409b9b090c6e68dd384a6488a6e6cdcb00e201b43ef4dcb8036009c8f5937a993301c40378c989b935894a3d4dc180e2090c03782f705b136ee12180c9003657d42e693b50169216e0368073071a477c014801b244249b4b1348538b76505a421d0710cd6490a41ec3db06cd1fd62d491b88f3f02bc3cf4733817243521b1c4a7096201da168c4472b75090e168824301b20324038806d0fea0ae469242d186c6214c42d87330036009c10596192726535441e82d11085216e121807100da349c3fa43638aa61ccc31895a504860d8c039807123350d8e037824300e20d8c42d4d538a42502242dc5ad10b6354a6d7c4c70a29354e7cd873290b7154ca98873390b6090c32187330c79090e6dd8d531b5e090c4214d539aa601da6ddc2e51b6301b425b91149b5f115403b4da180ba52c21abc5a706ae13349d94d9f8236552a6c9c4cf08a5363e8d785e09b1b182430584b51fe90d2629690450692153a6c5c52f03d6152a6c4c3af0ef1280650084e313e9361e32285ea9b0717642ef8f349b03024ca214d7f898e10a2694cecd0a063dfa206c2a308192b4e1d98047062e4244b23833c942b02240478d8c9413022c569436f8a020dba4ffca0b09c627fa1f4c3e906d9208e69c82448f9330c46048bc52a922e3a35fc39724251ac652e8b9d0b122e42350c3d9075e1024151d0af01390a7625884c708a50916a939120838f1b6435f41c5983e30d46199327181505567ae85dd1e49050e24c8a6a821f0dd4b438036813f01447de80cd25a6027c0f5810f0ac648d2087c10f00a23ef406686b125a5043e0288fbd019a4b4c04f81eb0aca48d205ec5ab03c1027e028938b03d601b4af38fbd019a4b4c3168245053a027c0288fbd019a4b4c31695e7271601b40f58383048a0424896912b021e362c0a191330a8a4fbc7b595c11cf6415c7238e3b1cce360473581930179050e0a195e700a23ef406692d31b16043c04f862d271601b41c19127048a039406780cb225a44ac1c387c91ee613e416481551cea37247378e731ce2360c8be80432c850556164810927161ac4afb811b1c7a208c0aa81c7038a39046c48e7d017a3a120e3cd7f1cc6398405e8e38838b140c0e28dcd1cf2057c0e341c58f4a1c8c35c81c482ab39147258e511c9a394c71b827100d6370422b9112813f01447de80cd25a607ac0aa80511f7a03349698383028601b4af3862d24d2043c04f938b048a0424895856f0c1e570473d842302364904350838700a23ef482b851b0c8244b40c38553224e0e0c15189fd1e563cb48f98f3093fb1b64aef42a3870e190489681870b5a146c1518a1513ce23d424e8f9885470e1c28d85df0c82151c8968187054627f45048e8f09ae3d62350c0511f7a033403695e725a618b49c582450c1e046c16482ea853b56d40aac52b0415027e03680512bce3ef406692d30c5a4e2c122809f2b6a14ac8ff409f80da01449c583830286579c7de80cd019e4b4c31682f322320ea41228109070e039489691272256043c694809f02360baa04fc0670aa64e2cafb809f053a02240aa91f1079e37fc6fe85d902b25a0a0aac1a100ce1a8422d81552d0a376a350c0891d963ab4760827f075e3df214ec1a1000e0a746c9815582aa361a14ec1a102a21e2c6c386a1053a368204fc067013e363c6cf8daf011e0f3a04fc1a100ce36c47558dd91d6e09c4021809e9b63022403383cf23e237ea694c0511f7a0334969810f271618b488c81a1225a44ac1c3838307be0f6c6948e7b074e3af46d896371c3934a61ec83db1c2e3d9475b8d2921661e2a6c3d075027d20a6247849914dd208e2ef8e390bbe398c6bf80bd1cc11ac60f593ef0415043e41495e7070e0e0c028912b1f7a44b4072810f1b16208c3588e3d1b0e1e2c0a8869d0d6e07023e4c62d1a721f226c3ce911d863ae40aa845b250d1ac61c183871052043c028912b225a579c6c588230216061c7de80e50c5a4e2c03682c90c82091408e860d0846109c2b78e7b0d623a447618eb91d7e066c92c46b1832a1e2c0a8869d0d6e3d4c47f86b10385208e71f8e811b0e393c0c9815f1045362e028862d271607ac0368245023249e2087d12b225a061c0f5805100da374c6ee810f1b960b3c702410f832638647128139021e116c0ac968511e2387c24284272ba520a61c18051271607ac0368fbd019a4b4c41485631ed6082a414d3ef248115a65aa941316c5050e0a185691d060b3c7ab4823808646022b4c05103d6082c6dd81eb2b8a158c2a98569224e3dcc1c19269028620a41ed8051271601b41a68e43012a4c5cae096791b9e39fc732882301f21c0c33c8e891b160954aff4e8980864a5a721ce4300a2397e0638fbc9c8736ec0f595c50ac6449c7b98383028620a4028938b00da4c5cb2d93172b8a158c2a983db00d639fc7328e5f2b823dac047882301f209b472187050d0e))) (q (ReplayFast.packedGroup 6 0xef425c82e5038e336c3168e4f1e0e3d643168531041e0b7c8aa81b51d320ea40a78f4d281a044425d944b1dca381c092822d14c139ee1808e7a9d130c0c1754e7b8606038a6f4c0e1019e171c9e943bd877a145a6b8d5f718bb19142f943bd86f60ef42e38c5c877b35c4245837b0c620b946f48e7b0b5a0ef4316903d08ca57dc32285f300322a8a73dc37b0c5a579ca44860d1d12497c16a85f1102a2a8a6f4c63105ca18b42b982db0b5a0ef26b8c37b2bce539c24094490c0e39cc111927f048922e61ba91c5023235fa43cc51710f222e42d68e7b192637a426a8d7110f20e4493f90571f793ade6e5851a9bd3145caf388b90b8e17246f48e7b0ac6088c31882e50b5a21e431685f51d6e0c0c324864701c617cc30782af1f2253ea75bc2f31b96145273dc63105ca145c45c85c90b8e16b443c862d2bce0b6c16f91a320ae0bcc73d8dcb89163e6245cc5170bd619246c385a50be2419c45c8225279e146443c95d720ce13e245cc5170bd6169431882e50be2575c6c388790c5a579c2b8820f05be22e40369155234603fc97889b090f3579c1bd84ab07220e246e5927f10f2469489c8de49d63579c07190ff0be137ae267860d1bd61132756c2e505ba06dc27c4eab84c647841324e918032419a747c303102a07d2744c60d0aca1222742c46d05bd39f620f8e8505ca39f2742c56b090a053484c4e7da7f639f2741c14b02590df6111837d083e579c0a5803729ea39fa740d3e90ae539feb10844c9cfb18b416d4e7ba7e239e690f851490f3579c2d1947310f23eaa73ac6192a2539ce30684752be139c66fe84509cd73a948a08d749ccf171c1bc85728a2f18c428b86bc8ad340dc60745178a2e161c2c589ad1cd6399c25581cb0ad139ae73385170b16161c7388a6b1cd626b2738c5170b16161c737c91529862a02733c5170b0e162c53a8915092e40b42bb8a809c2f385c0714e6587ee0a1c0714e4785ee522ca3d45698a2e161c3188568951f04a46fe45179c8e2a3c7328b552252145a411c14b1045399631886bd0a2e0dec54784ab0b1a579c723890f099639945328ffd2b2e41441a08deb1cc636c2732c6190b1a399a28bc5171c8d394e17b830e9aef125c24789589ab335dc17048b98c5a0a141438d588a2f145c5f6861d151e132c5aa81d31316399445c8bc48a2f1634538861d151e394c4878e6f1f2629943c884b11f2a145c26a92a3152139be4878e67a06e29ea2fac5f505d5392e73382ea951f2a3c7254e67a2aa0b82731c2232be1397626c8c08951f39747238a8f1cc639ac5e28e67131539ae1bd862d2bce133c20f84a72b2e1214a738deb029a548a733c6191cc9398e72e8e6317d9399681b8c089cc7398c17582f31d8d398e0b392171811398626795969cbb163453d890f093e186426c86690bb23fe2729c58d148d394631685712be20de42e84e4fa92a5722726c4dd092619a2725cc1d0b1a2a12723ca190b1a269a722c649089537962128de482ab05547a94e43823e57e2720cdbb05d138f62638e3c9c7f12948874e3d894a1452712c1f91c4902162d8808481af134406b4e3b9daa0ba417592e31c73495c1704e379daa07d23b6c7550eda506a712c32f255d369e20f8de49b4b03347da4da39b4e36941d783ad1b45369679e83b31b49369e6d38f4b07623cfa70fc26304ce387607f82b89c333f3ca334667a6da199c6ab4e1783aa14726ffc0ff016d20c60fa89b08037006c4184d8180363602411c01b1045043e00d810e848b006c1224dfd80363fc26fdc01b227537b600d911c9bd7006c7784879803621e2106c01b04191b7e00d86de9bd3006c9a04de780364f726f2c01b2b51377600d900c9a2b006c68a41f1803607c26edc01b1e29374600d923e9b9b006c72e4dcb803646ea152c01b0549372600d8efa9b87006caab4dc18036574a6ddc01b231536c600d95be9acf006c98b489d80364ca242dc01b2575212e00d928c9057006c95f481580364432408c01b240d202600d92368fff006c7e347ef8036402a3ecc01b1f91038e00d80e2806f006c01b47b980363e323d9c5cd014917d68aa82dc89873ee451443638bf6207a1a2c2c10f0d090e19a8eed0bea17dc986853a81b3527ca1c40d7815e56cc0c68395098503262d580af04cd0216332884b0bc501de12484d1015e01dc190832b23b101de00d9557006e0b9caf640738036024463880371f1a01c61a28d6680df2dbc0c0812d0262045481d406d86124f62031c223282900a6088814e804f42d40a7401b80c636c400d4025862e0cea00dc02900ee00a40138025003622740994029810a00a43ff84b123bd00a60138025003610ac0994027810a1ee41218063004e3ac40e98028804f009c121807100de0c14170802700c6021430187d90486036406484cb2bea36ec06b864a805302143ec40278f660214121807300da00a400d80270fde0e441c6889906c620443ff880904160d7c3cf87d89013122c40a87310f3618dc999861726e2202240ac48b065e10f409287b88f672054042c08500c7018c121807100de0bdc170450d89263fea06dc229189501f67e9807c81af097415b40858486370444c8dc10036009c42d8649010a081406d8ab721990216012885b0992131c8ef84ab0a1a132c8da80d72c4a006c014835f004e0824012812f01b6) (q (ReplayFast.packedGroup 6 0x16b431893210c5a2adc7878e730a2e22e417280b705e607c40dc8eb69c0f1684255842702964fe427590cc917312ac41a400f842a168417e85eb218217cc00782b3202e4d8c2d093210c5a2adc1aa8343240a08146c5936f2a860dec1c08d7f0a39003e00782150b4243049139222801f085417e85a1001e152c74c84f78c1222a2007cdef0b4217ac2f986130c5a2adc78784f705fe003c9b793a906f622e43254dcb82260baa5e0c61327692a3e2538e7d0905113e126828128690dc6af38d671ba2152217ec2150b42184caf382fd089e0dc41a888bb2bfa18343048a8f2bf12eb60b78dfa974b39acad7444f978218c410a85a10c2615442a583510c1a182474c844f174a13bc6e590d905ca12e40888e071eb2512c0928bac9b9716842a883511bde12e46b8d0cd0bd611961fa95ae889f3a642d08eb117710bf65e082150b4218c41b883511176284c30686090a5e1194733844f0916209417e82e5041e0bcca6b8f9885fb0dc410a8351117618342d086311782284c30484651cce113c82f848b1bde0bf47348fc1246248140a780df219911963098dcb21b10dc65e08631042a168474780cf1d72119425c95af06e239aa232d5e70b4218bc23282e51ae2052c6fd95d70be5119606783772b5e18bc44c9205208a372c2328eae9d73033c10a85a10c62154474c835506863ef475884b91cd60e42758c0df019e579c1bb87d928d5209611395c510493abe30995e71f9e4134756cd6707193a662d095e70aa2557c6b34e8f842a2f045dc4dcb8b42372c6b8830524d92ee62d090cc974b3a3c5d2849317713a3e24c848f17c216145374e7d837255c26f4c52f044e083a6a3c28304c52ee65dc858514c52e965d2858514bd0bf644c8def2bce1684309854914261834304852f1b5254546f482fd234617ac1fa838c978308542d093210c5a2adc739852b2c32579c30986311a8e39f417295431782393c25c81c70b8a56d408c8e8189de1b247474e7d8b424c841aa8f0f156e37bc27b82ff039248c473e4d47842a1684990862d156e39ccb0c863102623a0417281db178212e40e38d4709de3a3ea258f589d03085444c85a126420d5455b8e7da18a488a739c383013e4dba735c5910bd5399e088812d00b6399a6eed4db04c9372e6e5938900be37741704dcb8b42372a734c2f3060a532c7cc4e67abce15442a5835d86ba37426a3cd471c0e05747574de985b6089c154830c9bbb16846c595c5245a08126e5c52f05c2571496f85ec9b5318246b8c2df1ae20b726bbc283280535c66c595c69927033c06f81dc978314ac31686132bce550cae085c51ce652b25d1cd7717822e8a4adcc93174a125c4ad4c93893a123c4b44a7192fa12644ac4689868236c228bd5e714e1085610a85170d12085428b857d0b162922538c5a5102a17ca464c49914cd1a265a88585148d082601a80230411145e17b947b2446085428b95e70d122324538942302da074c1fb8ddc94e3085428b88991925232644c92e3294617ac2f8864905520ac41268a71004200d48aa8fbd05b20c2c6ba851906be469c1c646898a2e22640fa8da91ae251ec10a85ad0d120fdc1fa88c928d605ca344c689244536a66b885ad042a488c97182f728f606bc170862f119135c628b922d03ea085428b922d192735c44dd4a718bd61924255851523fa13ac75848c99192562c7268c92919329c472688c9150935c631891a894e329c42c28be89a7753745fe4c938c6215f4b1f48c98b0a3062443c6eb0b0a15f4235890e861f072418744f7abce1fbc44380e2842b085428b889911920bdca3d922320064ea46498d3b039613da649d4230ac1232628b821511321e2a43cc0cb019e13d23c5c2f703ea13da3c1d0072445172680192228acb032ca8d456185ee13dea3d922324ae1e0a05bc62d05b60b7411281492671018605b8060889b3fbc1bec1f51f210c0e0fa94b4842b085418185ad0c2a579c2b282f309ee0df411195f70f72372c93f437d89ee579c28b82150c620df418185c70b92159417985ad05ca57c4a03860d036a468c0a781111b960e442268103243d13de28b862d042a18c41be830305ca324c2b0962e8607145c18180e1019e4f4a181c6310a2e08541be85651cd60c0c28b85f12bce13da2b2c2150c5a18c428b837d05ca17d2242c6150f724a021bed5e706f6107c25382e5090a539c0a6837d0b8e17240718835020235d473e437d883e129ca73837b090a0df47404563813e0e32298d2330f4d13de40a8e8f13610ef652f849314c5085628b8de910f218c41de8215054218b475643bd86f613dc10a88790c5a145c1de856f0a6218b431882e527f60b72298c2252bce0534239846901c635c40818834877b085427b85170ac6122c1de84d50c5a18c417288c905b913de10a88790c6214c415084f7036e54aa298c62d0c620decaf894ad077b0decaf3814b08d249fc6f3421590f218b428b8631077a12e410a85c706f2399c2b1856e842b0ef443c8631038e12e417285310a2e158c1118cdb0c5a579c2b28c9307220e2493f912d1f7a44641af96791b5204048d583ab1cd23abc10a8e068acb18b466d85170ac6088c7a98f590bae579c2b785f106ea3ce416a882b1cd23abc3d287210d3a1e2c70395b5235656ec1c945638aca158c1c8927f1fd617c2298c8790c62) (ReplayFast.packedGroup 6 0xef6990805f0a5618b430982051b16018c28b936f06f60ef2087d5e7042a4c840aa805f0c5a39cc295800f0c26043c6b384f709164a0436895b502321b24483848f05f913de3168155042a4c8402f95e7001e043c6b38e73042a4c8427b832f0a5618b4030800f0c264a0436895b5023247343648391120e242c17e83610c32138c80844f7865e0854295862d001e184c94086d12b6a046416e8d1d05e6241c48582fd216e138c3d18728821f14ac0874155842a14ac3168061001e184c318962909ee0b9440986d102aa0c1c0e680270b924ea2368c52b0c5a184caf3837b048a088c9b74667822a56ea27bc2152a1214acb14800f0c26579c940810f06af359c181c11b29f505569ce86492a1214745d28518821f18b411180631ca20a4c16d406186061634087800f0b0a308410a815506a201843188357013e13dc1728ec728f6417c0b38bf3242e303a27bc09f00a23084893912b1cce3ef45f9856509ba3aa41188f0886af15442d48b008607003c0878a490606127ca9c430386ae18c410a800f021e01840aa82e50606027c0288eb105e613dc7638eca89ef579c253841f20be39f47fa435780c20c0c04f8155001e043c10a8a491cce0d5c24f849714dd0c0e007810f042a05541a880610c6223242a685510916129c306864908a242c46f48eb105ca3fa49ed4155801e043c33381550b1a16145e5902d0606303a226c2f705c90c0e36895a282ab01840aa8051001e043c33382151f7a449c06680cf0ba613dc1a68387089a0c0c2c08f2f150e100452b444dabce01840aa8051001e043c10a84f70706151c2a28fbd019e032c27a844d28d637b227bc06102aa027c007810f0cce3ac41798d0a82ab003c08782151a3639a40aa8215001e043c53e83550c620b9427b844c82ab0184007810f14fa0e1c10a83550cce3ef408181551dca08dc79241558b963d740aa910894fb08542a885a9001e043c73882150aa216a4007810f1a3607d44d6858114f939c62c6858516010186007810f042a0184245866706a20e4a722c0351ce123262a685510c1a3912333c667028616044648a868287050c54546678b1a16146108499179517463338a4c80c3003c087821500c218c475b8eb905ca3afc30c86370ba23b1c765858d0b0a303c2bb8bf29d970854007810f06a23ac41798ecb0a921924228860b1c953b2e007810f1d620bcc3048e4a9d8f0854af3805b244651ec17b90c5022639f4760c5a91bd939f63048e7d1ba1174608785d11d713afe1a884a707253ae675b8215001e043c03083511cce3ae41ab858d0b0a349450f8b5b03ea093c9114357842a043c00783511cce0d5c7608ebf2b3a083c22886490a913b06007810f042a016c6f485490b5248140968ebf05b242f48aa91e701964c8a75cc1eb1ce23ae41134357a2de37a41ab4e6786a2184c3178ffd083e417c32484cf1cce0a3a75bc215001e043c03083510c6215342a8860d0c1219242d48451288e37a41728ec11d6e0b8408891e7029e0c44761c0dd01960ada760c54d0a5a18343098eb9280537a6304860d0c260a3c088814f01ba06d46f44a499222160448a46678b022922181ca8b122a199c5354061821e003c030858d0b0a26445e586190ad101860308303021e085430995e71d863b0468585a92bde0bac1a68d6702de3af2761c00f1d7d342e10a95e71d8216a4af782030a9239c4685860905c13b06007810f0899199e3338a749d7f0bcc7584e999d322a7275ec4d30c953ae607091b69cfb044417040618606043c00786311cfa0b940308eb785e60c143ef8eb080c339f431882e5042a003c0878d1b0606488c030835509ee07d4226858d0b0a287a27bc5a92bde58a427b8370889b07d42264061abce15342a886090a5a14bc2d482e103ea09346858131019a0182758cf991d5f44242d88e998b022a5a73ec00f021e08542e58d1b060618c46938e7d06aa3a3c17b88310b5257bcb1483711b52052c25c8f5d1e0e155c53e4e8f85b63a0616c862f22aa0baa73ec2150a9a154410785a903ea0bdc4d84a7d952e295c53e8a872a7e299a738c033004641142d483708ba34b8c2e84d479a8e089a734c58d0b0a30dc5ca8bcb184254fc6074303842a043c9718e692b8e00c4af794bd060539a608789a9a5c60ba22e8c63124460b92226c9ad0b0226a2087c00f042a18b4295810f06a215347038215001e043c29583511b3218b4309838d06f239c410a810f06a20e341ba852b0a9a585c2d4862d2bce088c8018485003e1744a5e844c85fb25b42c68908821f003c10a8e6906aa043c7de838305f9043e10a8613001e14ac6cc863109720e441bc810f0c5a39c62b883bd8c5a5814a2280272751043e10a86131cd20d54af3852b0686003c6cc83bd0c6212e494083910c5a088c01b810f2b6a04647408829a8f60b921decf8f0b1a20a41de4e69842a003c6cc852b0c5a18c42a684b90726381e0288fbd013e475c2b84d998a5618b4af3837b26de088c2b18d671b3251aa2b1c5630a992e961c08d988ba3184caf385490c9239c2112c2250ba1145e295862d1b16018c1fa936e85fb475c9f7400f85fa08542d0800f2bce37ec00f85f3055e18c444c82e50bd600cc28b8e07174a122c8608e332bde16b47cc82f31a160b6228bc2150b420bf42f9800f055e2264af38dfb0bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488c8018f14a017495c16c4e2d82624f9c71644a5898e146428e84a520ad3cbe17b83111de23f647974da99b52152a803c2f706213ff61aa83431b853fee267858f1d624ec27fac3512a113fc624581ca9fdf0e5c5304fd19bde480c5094d7189162adc2d08def1ae13f3681b88fa9f9316a49ce4e1f91d612744d9440d81da1032110d2e30442387a7e3cc9b102a17c27e0c6390f261cac21e8f231f3539061258e409f6b4b8caa94faba56e0c141744fa397de302c619961f172135e630e8d7883e707cc6e880d3044d00be8588390805b00b401785349baf162451349239246375a7c9d12d224e09927c7c0531f7e14727c6c97b072e25427c4cf9124ae120a7c3c4b92b5d3e16129909e94df29bc48b8a77092a2a327bfc915080224127becb9118160e5c619476d8eda4bfa7b9cfcf23853dae668954a9ecb308c2c18c289ebb29742c48b9c9d7f2a7c2c48c3c9d43565460b4e5994da2f1c2c48bd28577015c15d4ad5977610045b44a5194be29a4528961f14c128f65238a3d148a090c51f49e395aa278c20d89e493eb3afc24f89f495ab105c20a89f293eb125c4fa4923a8a2248c24b8ad494df29bc24f8493121129be5378497121934b67508e5902ae34b27accef106213d4e5f1849713013d365df833517153d2e9a883d29d6b3ad45ce4ec9866a54ca743cbc70936307a6aacec91aaa3a1c6de815721553d2688c93be9e2b3c541754323864614d2334d5672941137e1f584df0cd13cfe2d18c529e73037412694bc9e6b06d41754f3389160292798cba925b1373e4cb85b11331209e6e788271a1d3cbe2ea85ee9e5b0c9c7e895729e4751e47914f2b819a033c2e94f258b622f4a568cad104c53c862bd89989e3f43bc4cc4eb5866a2f4a73bcd4b1d66055c7364e559ade51dc7c44e1388ea0b7a2cbcf750b2e3c7a6e7ce5502ba055c6e74de5a8de379401b4e11a2ba384c7084d4d889619242a74d179d6a35340ab8e76904f209c68b4f15a2aa0b62787c96f09c625ea0adcf0702b6396a2abcf0f0aae15647a44f0f9e0215547864efb9eae3d0c1d98dac9df30aa4182824d05d1165e2cb8f869de3033406e81d8958f093c5634eed9f123c842cb8f769b072fbc2718c0a97b7360c7c38f330bba3dea36bcbdb0dad2f9652e839715051b5e5f284e30dad3b967a48f0d0ab23d8276fd5c705bd1d863b086349bd7131c22987e71d4a47d48fe9040917f379c940479f9bd64b422f3c79f263222bc14681ed012a017c18f8dc28a1717ec21d436386c622fa247c40115de142c3f285e707d609cc0cc906a81b3123c06c40d7a03e42dc08f80d69daf025404882669ccf148c9568e6725fd197690e8747241e09e432e4ecd81e64352765c5230a764cd432f4c6184920bbca5e8c609d8f359c2c748f191de123c4784ebf91ea124c47848558b52215210ac61304293ae61a588ae9d6f51a44e34eb1825604a46e84eafa7d649b25d2c22f174937064578dc105193aa6a5c92fe9d3316c495290472546377e6ef85e09cfb407c6034e7196160e5c58f4e6992522d6a733c1f9065e37a2538c02b14e1090e24c824289871344261467f81f219fa22fc49308bd35ee30f8d7a9bdb03dc6f6478981de1e22333c4430ccd018e2998062942b022c50a4a37884228da0c1c183088a04c2633c3d918cd201603288049ca309cc7be4ddb8122376a629c4cd18a51fc62c487f09af716246bd4e33850638ca68cc3af1a3131961378c6480f7066403d495b92b65772703c0fd1dad37b61ed91869b8b16146e24de9819254b4ad94ddd8b4e152a6d3c5a523791e7685280850f3112267f2879d0911367e245851d038d366625c8f5a9b07360c7974d7f8c92183cada8d9e9ae712c40e540d7865e035a6a3d01f105e452c97348db9652236c59b43599dbe0d6269dc49f121d34e62d890d09a1b237c90e88d08577096c15d4d0b894e35ca0fbc24903ed2ea68e58ba9093a25b2607c4a724552f561a88a12974b09bc77c4b019f9a1dba543cbd51a7529f640a824f297929c617482eb048e05c40714a6789060e042444a578b425842524c41725ed260e7f2838c92bf11ac538462b8c560dec69c85748f5f18ac3d747198e320ee2464cddd04c51e8e07e82648c6f16ac8df45d18c2a369a2b4c131000d145e0e981f489ef0444b474439a5c6351a1dec2a52c110bf601b8dd12a4d08562d49012821f07d44de406193062ef424f895e801f0854030800f098e49741a884b1072642c428e400f801e043c2c6858505fa2f2c30c85850b1a15a44c842fd821e085427b85a90b1a003c5678215001e366417e81f9077a1864368812512550bf600782151b320ef429586132a120cbc17e9281024a104ca63843889ef08542958549001e043c2c680610c260d0c6cc84f725022ca4325947b023635fa27bc6190a920cbc1de82fd024a145a17ecd0d05f905563959260821f003c08781551492127427b851f1d323abc30c86370f2641542e894930b351b4631b87930e561b8c7d182c689ef003c08781551492049424e82150c32145c2d484f68a2f18dc3c9872b0a920cbc21e44f7a06e28ba0aaca670b0229aa087c061042a05540878547001e18b42958e07290616a490290450852550a1dec48f093a0bf2087c155042a184caf3852b001e18c408782e5077a37b4940811b28f5) (ReplayFast.packedGroup 6 0xff685287911f2a1e64332879320aa1cac30c89271042256440585b12aba551c951923b0bc209c445a897d034a0ff42029037284213a24accc1d2a7e3022410cc1b10422622493cbb7178a551c5e147c99cba307227cc4371ae610f485287930eae1f2427c891b8ff607f497f8a31129a04945b444f9886e246c2c787c9087a42943cc879306c6374c27c82512bea047c51881fd14d2021453547c9823a10f42c784371236488c0e990a50f261cfc395825128f657d40b3811f0f92072c6a7848b1cfa2f0a48dc2f7213d13e6265864b04ce0bbc174817b060a3a74651443d887a163c83b8241086e169427c82ad214a1e447ca87930eae186471b891b124e266c5c092f914a5249e85287911f2a1e4c82a861906c6249c291920f226e3fba493c99b1761246e3ab886506c6251c81b8b7a90cb2eec97c8a62887b10dc2c785a509f241dc15690a50f223e5408e8e3712be10f44cd8b7d214a1e447ca899b175e1e4c82a872b10ca208412093550bf656242f64821980e20845e1486592e62624a9f8958887b18645db8bfd206e25f221bcaa3086e42943c987571236219421e89df28fa1fea21ed0a50f32199421e90a50f261d5ca3e88fb1422127c2008e75140d246e5518437214a1e64332811d1236277221ec9a52a8e26aa21bc58f087a10da3fdd0a50f223e543cc86650c32296c52c87fb0ff2202caae89270b62377a432c619135a517c511443d8c2a283c4324437954642943c98757086e10f44cf81fd25fe42a4518443d954610dc85287930eae0d8c4f789a128fa27b21b1c75706c510de08e89dd023a4cec85287990cca1e4c82a872b11ee27a450c849d087a10dc2fd895b142d2a8e2c7905d05ee51ec9188ff7034e007c0b94a57a372290e17b8f852445283e91182530962283a515cf530926127c4b549b5984a2e641218bce9337532c9c844f9855a13e484f495b8b62363a48dca0d1432551c50b458f8b1e246c4cd895b03e9266e4cd81fd001e429430c8fa70a3e4b444da8577136d256e0078d73133642943c9875703fa28c42a1811f0f05246e2c7800f023a42943c9875712b607f497f8a310a862b3419a891a8b1f04745158a431592163c3c54a438c32290c5714a2b823a2bdc52b858f15da26ec71b8a2b292e2bea52bc00f214a1e4c3958ac914ae2bb4492882115c5295e564800f214a1e4c39589bb22522494a108ad6945b28b42c38ac2945b28cc2c68afa94571364571495ba14a1e4c5198757145628b41b1c33506c5204e19a8542901307d44cd4783865e0a722c7cd73137513e6179878286030a4c188420f83fa2a5a08ec11d1f9204747fa811d273a204ca84820f0c622adc0078301091640ec56f43018c620b94324862d0a563d6c1c095f10446295c4d8411d9ae2083c180858f023a0d448728ffa823b2024107811d0602003c31885cb00c21bac17284f8823b163c2d4811d0aa107de7348b5e823b0c042c78d71041e18c440495e7001e0cbc0fb803102de3ff417996290c1a3f0408f9157023a12e41658f5a9013163c180820f0c2618c4af2918d1bf618244048d7f038d2026180858f231a37ecaf2820f001e184c318860912b60b940a58d988b1f0c041078830851f052c14743019ae2083c318830106a212c492e8edb05ca182c306962f0b1e400c26592fb05dd0c066b882151c2e122c6b8820f0c62579c498862f09960b9455183010a3a145427588088443088421c4e179ae2132c107800f0c264de470b41f78b520d546b38dd1044207da350c0ed0d41385e31c87911f2a1e4c82a8ab112522aba6b8c20f001e35c26bfc14b12b70b944ad4d71a14a35363c9879120aa3e544e9892913a1295e98586131afe359a4d9c60d1d6257e2107c2f7136616a410795e7244609247fe855093670bdc4d947838f06508a4d9c9b3041e353452b81f5283a4044a114d4da496083a52bc61314ad26ce107909f03e9256e306828e841f0bdc107835112b64dcc806495b841e0d449b9820f17aa256c761947b1f5600c40b9495b841e0d44a8489b306a25424a3d8fb512b6129c8aa82e10c1618242a786490622316c228495ba4ae0b8430586091a992096911947b25c6402a27cc5b31ec1083e10784f912b6387a107cd71041e20924d9d22325c63a3a412c00f09f220944adc5a90c263af2412c6390f26415491189c1137e0904a97810e841f13e42d08fd12abe083c82e8ef91e5d083e2d095e52abe209410744f985ee13e23c1c4d5274913e63c1848b12b60d442638bd5288e3b6c305860d0b1e26cca0e8ec325ca385c27c82832c1e0c2cb1749b39366256e4ad8d718a5658a42b0495b8f0635c4318922304824b8c6ac862f174e2ea48f6895a8f07184c3c18351098e12c4a23925d1db65424305860d084638b409680212b8e14741838e4e9c5b1e0c1a88edb0c1a163c25884c7288e2f54716941d1d864b9470b84f90506583c185959c9c5b1e0c4d9c3511db6182ca8490168f070bdc3c185a9273a488c9718d590c1258a23c1c783136638b23c1c5a12bca1e0c2f549b38956003c2b089c1136626fc475863924461e4c12091ed0e5627ac97a89f89c5b003c716503ba4ee20d440991d71f79405ea3d88a9062207340b94a0f898e0bdca3d8311039a3e449f98e7f141d4046a3d816d09f1403617b8aa3201a1824968500d85ee)) (q (ReplayFast.packedGroup 6 0xe241d08f6b0262036414a93f1055a0e4c03a91db1f7a008401196150f1e440c1728e111bf2382c700822d1be1149e28a851b08ca3dac32485f3050e0e4c9f882b3039a149c7de4f6b87ea0e22232cf6b019e11927b5c5150c9217cca3985150a36132c6d781311cf20364b28828727e256bc18e83830f1e440c7b593cf01c6226441c4f6b839a06a417286c91bc6382c6848239122d39e628d96511cf24fc48938391050e0fd46c0806d05d53d4e7ab92b51ea21a846d64d4189ba35048684d538c36354ca644f39811a464a2dec5bd07393cbe2ec840a9e2b37448b74dc78d6e1a746e38fde9db32bec8818713001e5482762c3f70a313af61038ea519613a3ea1f8e8e9d030bdc74089269d6304ac3dc4ea5aa0a2bf217ec61305f93a76852879320aa1cfc26c8397274a4c7492482f30bf6059ca9b82ec9d1f169c6e8953b1b8539f6124943f1b811d9620d84e30ec939ae0fc81209cd33ed47254ddd9bba047272ec00f2875391e007955c9c5b080c100803687fb18241fe95fa9c2f0e841c64deb875a189c18c92449bbf01ac04783e10d0d08a61378229275d376e08891191bf908b61168539152a586c52e4dd7845a26ba6e9c18f0316044c8714dcda8ae2ab26d8c8790901364e00784439daa110a410c1fd1495110e22194e10c2a14dc103812110622ac43d9848b1b261864a6c4443825204ac30a8821088622fa410d4e10a6e18c46e68821099e112c210841f0256185417289df0446579c6d84dcd8c2a04ac094843f117f579c45f4d999cd60e3257ac48d09ba105457a4b8d8c262e32531cd99093e12745314d99920e12644864d8f88e611ec7e74d8d88ee11c47e74d7f9ae24cfc6ce4d7d87663ecc8484d7187b20eb47e54d63811a4c42698c6990e0211741f38d312771341e12f8f6a9a0b03746b14ca7994e34146834d6381960ae2633c0e121f5311606980c72bc2463415c4c259ac6037460cc10505712f6e79c817329f52e362d38f9e970b177436b49df8c16277a5bdcf0107ce3c225afc00f1f352bee38985b313d52b4604a93f711c907167be81c4959b2b445668eda95ef09242924ad595aa359a437c86f133126ce1a889b30a912bb625a902e95bf20441344ad78c261834296828e8f9313643e4428f8c5e0a3c01b4ad582962b0c839822695a316a429782010a9d2b363068c450f711e8e3d188c895931364812901e958718bcb01420d8c262f5420f905f094e48147e7820c897b0cbc25e48a789ba1414453948086bb0d744d94aa38a92152c02f824492bf18b44af4a8f9bae26ba543d2d72171209617b88250c5a391a542c8af051a0cbc1ca947092bb257491182f70c5a4b8c78a4a238b621db2508c893166d283e4498a40941307f448043378b760cdc93a876c8e4b1c9451b49f3894e0c3c34449e9899e04ac6d095f8861f04ac1a995f885ff0bfc18749df8c1a393a4eed5010b1d14c629890d08c0310543118600938b4d7422549b5a5b62b424afd407022257221a7c42722a502f612482e8815b02b41a780bc92bb0bdc2fa495981ba037c2ea492785ee0b6a48dc09522b11a263448dcc81571344055942a922b05bc17748d186960f322cbcbdb0b2e54d461248cfab760f52440c5010a110e7e05785ab073e508a433c57716e9219601a945c9043185426793a3101f081c09047fb89920d2c75284b11db60a7428e967120920f323e4c4dd13e519762588dea866f416c87b875481b3048408e89cf02422714090800f0cba272430e80d913a61f244e684931f4a18cc19b87911f2a1e4c82a849309ba15dc84e947526ce0bcc939920e8f93003c06c89c70c2a26c426393a313aa274c29185b113961e7e27191ee81b3187406c465d8242197400789cd0486271c968851f0c3252e47d3465d8242003c4e98619255a0cbc19a8e3f138d163e19a843a8a4f007407145258a6635f2038c42100e113e66c6863a89d3107c54743bd818e0ef2039c05500e5137e07b90ec887b0c646334077812a01da036c28500d901be02a806e886f066c504441d8c423b621ddc4d51d8906c61dd81b0880b03fc6ed43fd9aee0b82198c5232689048600784f9087a10dc85287930eae18642c7811d07fa10ac20283310ff607f489b92ff0a8628c42928527129a21a4433804902423ffa198d0a50f3219943c990550eae186426f8523255a4bfc89b832f0662256c19b89151516203c160849f210e1e1c53a84dd083a3fe41d6865c89bf42943cd87510f32199426f84e915de45b420085b3052a4c143cf87e51cea13548888d0b18191e7e2458a2b093e1e7c4c744e9899e42943c98a8903fa28c408f959717c615dc60044dfa14a1e4c3ab8619153a07f489b85430bf60cbc84386d7296e304a202d0a50f223e542028b85171e2e342d8939116f9101685287911f2a1e64332840509be551c9518a8509aa371460c8d0b150d137e852879b0ea2307446888cf13161f2424f93a52402137c283827f1ad606fc8f244059862306c4c48401093e39d460343fd887a13e485287930eae0ff448d90a50f3219943c987570c320d8c4328405214a1e4c3ab836310ca1e447ca87990cca1864534895d136a220c4408ad503fa44dc24f916d1e8a2bbc7fc85431462149429382730532138419b812120d9101629195472aa10ff630c811d07fa25245b3903716f9) (q (ReplayFast.packedGroup 6 0x366c77b800301073c140728f0b1822177c94840038002000c78080cb019a033c7828f090a023a8c4088d9b09fa3c1c1d983811dfd000e06580cd019e3c1478485011d4620446cd80031e06028406580cd019e3c142808ea31022366c0808d33020a3bdc3bc867b002319bc60840039e0a140475180cb019a033c4088d9b020234cc1ee831b075e362433d86770e0a1bcc3e684d70735000678480011e02000c6cd80111d4604041b780831e050dbe0808d331e0a0f74072836f08121c7c33c877886df3c1406780a187560ecc9af8efe802302240358f0507ba03940cc801109be1a1c0ff8d330206223c77b401180223c141ee85bd1a66040c77b827104da3bf477a847d0e3e1c3c33c80a11e060c6c1d78d031845028678280e501420eac1d9836e8b7b004478283dd01ca07fc390840907560ebc1d98f0306df45ec77f41ff807601d40dd8f0501961c14337907b0ed635840ae8f071be20444014845521020b4477f401180d63c141ee80e51e1a004477b810502063a8c69981ff1e060c6c1d7840906de1c8438f88c70e1e16f20ffcf0d00223bdc0818d33020a3a8c0358f0503fe30bc3d287210b86231a617c0111dee041475181031a663c141ee80e5019e16d46be8eff118e1c845aec40907564d7a463c0cb0e0a19bc1f4908520f6115472d815d16b907fe7518f0d01123c1426f85d91e150046044806b1e0a0f7407280cf196e0a5413985dd0cfe137c390871f0e3a3a8c33786790e1a07fc87c81010ef6068c77e8e931a66020c72d803b1e06045c04e83ab07663bfc16b95cb1f9e3452001c0011e0201ac7848f0501fe03f477b8ea300063c0c04780111e1a09cc2ee84de80233c24781808f01fa3a8c07f8ef700d63c140088ef504da137c447c5df1e15004678180ff01f634cc78280cd00221dec12a92268ef734cc5cf96891da1004678283dd01ca033c066866b0cea1c0439390f5081e154c2eb85ce800703fc77b8f0507ba0394001866b0cea1c043938011081219fc18a83ab014f46cc786400381fe3bdc78283dd0006223a008cf0501fe3bdc33f8f0d07ba039420785d701f634cc3bd85531e55000e07e8ea301f634cc0358f0507ba0394390871d0e0a029c03d800321f200446b08e9306ce11548aa40a781fe3bdc07d8d331e0a033c1398f0d014e0e8c18a877b0aa6326a053c0ff1dee09b477a82731e1a03ec6998f05014e0f049148eff173e0bc2000cf090002231c7f28f0297eb3a8c01d8075019630bc83d48c79e0a0f7406588c70e421c7c337870f0cf22fd477b80ff020a040c6cd8ea31a660ebc462803b20f637c4617c76b1ac23c1c236802897eb3c14138826d1dfa3bd45fa8d9b185e3bfc6088c39870634ca617cd9d0976308e1738e929823423c8314bf59dea3c1407d8d331e163c5c76882551fd9231e78280e508120ebc6cd80ff111e3bda000cf051e120f740008d9b01f603fc07e8ef708fa34cc0328ea31e0a0f74072871d000643e40b18d611d2620b4783400380ca1c8438e866f00f6000c86a447d911e3c12000cf051e120f7407280890002396c03381a308f91a861c08f0680033c1478483dd01ca033c06680c700023a8c080967f1a663bdc01d86a100fe19d4393888facf63c2a350cd33211e3bda341c1611be1020e699803b0d423c12000c0891e0a3c241ee81bb01061154341807b0002223c3508f02911f01946999021070a146c7858641001e231a341cf0501ca19ac38e840907663bfc1c08f07070634cc01d868281073c240cc80891e0a0f74072808308fb1c3438e840907560ebc5e640838376031c65b80651a66040c1c283830106146c401888f1dba56441b9847d08ea3f3c1474bcd87423c0a5d2c0291cb52e5e6b0815d08d213dc6f84b5d805237c2581c8c51be12a6e642864a944302bc69f49eb8c223a9a4c9c5710aea0fd49eb492782ba437246ec713220627ac8f690a88a170924514432386462d72271c24704c902ae2d580ab1b810d762a087310a150c8e51082f728f6488c19186030c5e0d7446e8c3b17ea059c61c9013213e304412984e30c9a36bc5cb48dd944217346fc435d85ee0c8c301947b06ba30ec510888b83ea48c4370c17927450d76191862f17ea308c61c947b02ce34e43d3873f21723042191d2231606092412382f70646089c16d432395360c8c0fc81fd185e288458185a90c26488c124888b187622a461c82f711ba404c6088e8f184640045cb432386ba22a49118b0304920bdc7348993064651ec54d888b187609040b38c39058e17f42ff8a212c3a1dc43ba8c110ea61d147ce947d172e39f4617435d95360bdc7349223160609244458c3b11520904a3d81671872237437286e10eb61dcc39e947d2c3a30bc28f82fd25a20d6c5e68c112a922e5a191c8dd023e04945108bcd099e107c968845106ba0c8a445d22305ee175c97189271cd2222c9188b0291172c0c17b922318764b8c740830b28f618bc4548a9b1c0209242d28e3b179a222c64c929322564d6ca4793a3041631ec6208c7900722e9264cc269233e4d6c64c4e0183fa2c0c617923126b622da6fcd61103ea19242d081d3185e3ccc28e4dafa00a28a46174a87892a2a1a3c7c6210b62545a293cf811e4d11966d68f571a963d7c77d803b07ba1032116c5150c9217cc293851528e636bc2658e7908ca) (ReplayFast.packedGroup 6 0x3c0c20783f10b6a3c3216cd12d002102de008912d002202847518cb71a660b6405b8df116de41242d583d100aa43221e8c15b295e0f42239d0e72d390f46824805503022dbc89f9146816f34cc16c8eff01e60284751815302c2396c783846d110a45540198e931e1602dc8d390210b223c247818f0d09760eb46ce933f08f902de0508ea31a66054c72d81611e0e11b44428f0b001e32dc4ef8011012200041bc80b7238a20ac78685f11a4a176409b8aa085b300440508ea3196e0b646f881610d410b669cc8b6e808b0004361401180220f440508ea3196e01b416c401188ee01140088d32808b028475181a9029e007c208401180223c040508ea308ee479c6f88d9b07a206a40a7802b01f6010c0008f0b001e011478184730aae15cc1918643239e56e2022c3af1a3201142c1818280230284751847723ce37c40088eff07023c1c0b08c3888ef0f440508ea3196e01b456180a11d4606a485e4473850e0fc489a43d19b3600040088eff0d8634cc01d8ef701da4a3c60842d182220b42030c0611f6e3c7a0e4c0611e3d060e07683d0808b00ecb40866d0cf203b404e40119b3602847518cb7008a00440c1806d2a49060e0508ea301f634cc03283b301da022465b806d1dfa11cc8e886810cf21c9c7e5840b09f6175c61281c9221606440d486851cb6056c873815304a637c40c1864a8393028475191d10cee3bf407d8cb703920a9423b90e704fe094c786864b244a37241f881791be23c24781913d1d2511de77e80ed01121c340d0819d1cb63a4c08b90bc88e702847518cb700da03ec1d980ed0002474434087270816175c15b828185020ba2008c0451a66366c00883b30cf61de2008cef7002234ca022cd9b0766011c208801d003e01440278ed11be23c2c29c84731dee3b7499880450cf6005c35744738766011c23984771e021be41c2833f08663c1a23bc67b23a111ce1d9804701423a8c1b0831715a60cf42ab86f51b921c04784908108ba1154238c8851cb503ee1ef83dd1e1a372478440a18002028469980fb1cb605448798df0882300047de41bb8766357207dc0a11a66000407d8df102be06ec783439b800206ee8cb83871dfe432c78483851e0a2dec07b850101ca041e8968d9a81f7028469980010eed02860dd807502ba058c6b08df11e0e04440508f0901f611b40a7915512be037c749916320423bfc78184bb1f623c1207dc075037635840838f3501f50dbe1d98f0481f701d40dd81631e0e02840ae8df11ac204440a780fb1b36129cab640fb96f63c04088814f08aa03ea083c0750376058c78380a116f605746f88d61035e041c6cd8f0122aa115408880fb85a23bfc8c280fb0e050a86128824c83ff42ec8e840e5876656348e84009870a3c02001c6710d724532000cf05000207fc6cd82a11dfe0dbc0018cb707be0f6c1ec8f0d1e023c0c238847707824d1a001c1ff1b36000c78380091a6603f475181631e0a140c07f8ef701ca223cb2940e586de11541508eff03fe366c07e8ea3001234cc0008f05018e32dc002803d007e37c476880e51e021e2472d847b08e6376a072c36f08aa07fc6cd80fd1d4603fc0048d3300063c1c00080e508f2396c69281951c910dbe82b80008543000c004832f072507fe0048d3300063c1c0008f05019607fc77f82a102b605849e58df11e0211e401442a1854200248558d3283ff0a840048d3303fe42aa151c3d91e0507fe15080c7019e000406681ff1d46216c0048d3300063c1c78280cb196e056c0b08df10052044423d8473223237f438742a180023c141d5836e84fb32dc32541ff801234cc01d80031e0e0004782876b0cda19e40ff8eff0b7a0a820ffc0091a66000c783803b0ed619b407dc67923a23c12004c0fb1b363c140048eff0766000c78381011d46140c0818ef701ca47443408727111e1042004c00901070e0c780400981f6366c0018f0700023c140418eff0b7a3c141ed81011d4603ec6cd80031e0e032c6f687210e3e1c1433c88c51be207fc004836708aa116c5d241ff81f60a846cd408382023a8c07d8d9b1e0a03941d98047054637b2001cf0501ca000c780827d1b36020c0818ef703fe3bfc1d980471e16177c6af871f0cf20a820ffc387010709f46cd8f0500063c041ed8001019e03340638d3303fe3a8c42d8ef70736020a3b4c45521011c3e77b8ed10ef642ec998439b8756000413e8d9b1e0a0dbe1d78f0307663e2c77f41ff9b3634cc78283db01ca06ec0ff839b01421c848d08eff06de10242dec3ab075e164e7c58f028543039404e427d800203ec07f80fd1a663bdc050827d01e23c2a13ecf050002000c78080fb1a6603f4751839b01fe3bdc1ed80e5019e19cc33a86dd0e4e09f420784fb1a4a1e841508efc8737115423487891cb509f607f8ef7111e3c12050cea3172e34ca001c0011e0a0e042338eff1e16000c6cd80fb01fe34cc6928ef723d2177c339827d0ed23c0c8108553001e164a001c0cf00023c2c1c08eff08ce3c1407283b300063bdc08281031a66028423e8f0d0736408478196bd0c4d11f61ef8f2e87373bfc78283b30002039465b91c52ce23c0c1ec840906df13ec2b240a19d461c8438f866f0cf22fd45814003800202640678467052a0e14b5a40019e0a033c06580cd1e120f7400085011d46040440881051a66)))) (q (q (ReplayFast.packedGroup 6 0x3c041ed80e4808f004469991a11e0901160228e5b06de011c0088001005e1ddc6994045808e001427d8011008a116c78080bb02ea3a8c9cf86b50cf201f404e40bb9d26011c1b7809d0cee01d63538168808b011c03a87070cfa011404e8f0100fb0eac1d88bcc80eb001427d80111fa61ae47ef939f1d2605d47514045908e3c12017d07b01ce4672012c26b01c5001601280751dfe0174a8695e71cb601f478380051e0a0114281802f1d4502e61fb80e2800b3c1403a8eff008a01f478385031d4602e40028f0907e60b6422a8fc28173004406180bb07b60ffc07d8f011dee0e0c7858d251a663b4c078404580ea3bfc03e8f05004a02e4abd8e5b008a0f6c1ec8f011e060e0c04b8f0b01f634947db800f151901160028f09017201f4783821f08aa116c0228f00843f02e403a8eff00ba009416c8f01043e066c749817528610b660028f09035a01d477f805d1e0a0044000831d07060fcc69995e701e6038c13592cb1d26044c0ba942d1c8200da10fc07d1e0e3c140088fd7027219ac10f8ecd1a65087e85880b980ea3bfc03e8f071e0a00440008ea301ee02e40a0c3830eee3c0472d845b07b6065409c86b3274104e6380869906ce00540a040b985b234cc7828ea3000a3c2403a8eff00fa3c1c00881391b3605ec749819322ea02e46e38e5a827303dc008803b20f619b433c809d25320eac2c940b9800a3c2403e8fdd0721001601280051cb6044403a80b8800b3c1403e8f070022068c22c81391a660cfc34c836502823a8c002821e827301f4783845902723c1427e84d500ea3bfc00883830902259219fc45900220cfc785436580221a648708c5b1d250cfe07983dd09fa19ac38e87370102103c2c684a285b3004447a407580ea075c699407580fa0cbc03a839284bb0fcc0d984f0816b34cc00880010cde0b6203ecf05000201f40c880b504b904be00083ab0766276c6cd40b5802204bc77f80751d4646846cd817b1d26064c05a412f9d4604bc1688e5a825f0e047808387025e34ca16cd07b0102366c69281d99a4e43f40d8412f8f12115422e84ef1e1101f67828025002200040ec8eff00ba0e1c1c08d331e020b648a1812f1f763c240848e5b08ba01f49dc42d99e0a34cc0798f01002206046cd803b20f619ac3368679013a4a641d58f0305a2396c6988f8b1e1107660ec90b11a6507660128131002206040ec425d804a04c20ecd1a11b3502d60088d3300820d92022c3f31f85009605f80250c7e02d40ec83511e163c1c7828011008a0e4441a81db07423c0c1d78d9b16de3a8c281897d12fe15f44c24045804a02d402281d883b725244a8857d129507667838f0500223bfc1c9838907423c0c1d689470a0613f47518f09035a0fcc27890872c1502d68c480be804b3c142158001088e10fc77f84a7016a0eac0128191a1e634ca0c2c15b2c7626320adc57d1e4100960088cb701e60104869866d0cea1bdc393802506760cfc780831506323c0c7858097204211f429c8f0d1da2471c2b38dfc816b056c2238eff1e0a004400084a7128625941d984011b3625b45b78055016a4e04499415b888e3bfc782842b0022061478083170322075c699804102b6434a0ebc00121e506462238eff00020ecc6cd8b6f00aa276c751817b1d2606447de8d328323064c07b84550022434c33586710d4e1ae40e185011e1213dc0b48e5a830b12d42238eff1e1606141d68bcc830b0044007895082c3434c1d6831902b73db433640bf802213bca258f08817356ec77f40b7a1623a8a050c131025a045422540119e0a0044050912d1a65028605b81610022028475180010172076428984c91e0e276c34140b982c200440508ea3035606a40ad8e5b03b6054c18691c11be102de0b080b71e020f6c00880a11d46000465b818509f6056c0eb819105b234cc05c83c9000205840508ea3030a056c0eb82d9017202fc65b80110322192c12f825d1dee2e7c86d877a82b7004489680a11d4606a472d81611a66056c0a98df107a312c409842d9830a13ec0b080b71e020f6c00880a11d4632dc0e681911a6603cc16c83c9a0921f2ca7c8df10756007c02c815308123bfc72d8721062e053c382845506cd0b6665b801102c2064469980f3016e3c041ed806b04be192c12c825d08ed06468ed8fb90d810616008912d016e3c040508ea3000205840ec81a91cb606b4784845d034e3a4c04581ab1dfa06447ec81db1de20f6c03580111a6603cc0a98df116de41248e083ab0cb23bdc72882711e1a1a1c2e987052d55058605b8f0107b601ac00880a11d4606040bb81851be23a4c16c8d3302a6058472d8f0707a211ec1e4838c88f7067c784846909dd0f2669980f3196e192c02c800121fa0f2496e923904b211de77b8b9f253a3bd21e8c01101423a8c0c08df105b234cc0b08f0701e605dc7498185016e3c041ed806b000232dc2888f090c96067c1e88eff00b243f41e49239016a1dec77b82590cde460c77a43d18022028475181771d2606046f882d91a66058478385111e12067c27d81531cb606a401e80b7021a022c78083d108ee3c0c25d8d7e88ef02847518011030a32dc32582d91a6603cc0c08df102ee3a4c08680b71e020f6c03583c50fb6341c77a8b9f20de01b477e43d1862e03cc1ed807f114a4da4402867504d60eb48fc87271022) (q (ReplayFast.packedGroup 6 0x29c00880931dfe026c69990d30cd61a6433780f300ca00049dc8f090a221b2c36f8e9304d6022c0cd8686814f00146f88109021611c204ec0931dfe004404e866b21a6026c699409d88aa024c77f800d0e021a648408f0108ce0394784409b802a041a049c147010300546cd407b86d63c22021c117110900360218081001a01861c18efe801b010c0068e9300c23c240cf80051be2043400a8d9b1e0e00448b3868f0d32225472d8f051a2601ea040c0611e123c1c78080051be20034749810d002a366c0088081028e3bfa021c0611e120e540218f0480f7410c7514061aac200546cd8025878a0f0c13e400d9e0a3c1c00a8d9b001a3c241f793611dfe00146f88011004a396c08591670d1e1c0442380539fca3c02012c00d1e1206cc1f780970002045c73d90bc801b3c1400a8d9b1e0e0e540028df1002213f404981771d46066402980f703861adc35986bb0d3a1c9c44a8e5b035e003477f83c10f4a01841d1400d81ee13f4008819903861aec39386b70d261acc04b8395000a37c40008d230f4a002c0068061004a01ea049c0151b360e5478280431e0e13f426a80051be2476c1e083c31dfe2a4c219851513cd010e69980f30085014e27f80051be2004418a831f064a3bfc780843308ae0302021cf071e0600146f88d33007a004478284fd07ba4354b29866b0cea1c04393840907560184029804280c31c0478183ed07e23c0478684570b660fa2029cf071e0a13f469983dd002200146f8803d21aa19d43938b5c80873bfc44683a11e01005678280ed000a37c4021809b0cf61c1478580f50176014c030810d1d26024c00a801100023efc1c383831d463c1c780850323aa0f6c1b481970332155c77e87ff1e11018607d8061072200146f88043002204e4030812f1a65018607a83831e0a03d407d8f07027200146f8804300223c0404e83ab00c2049c34b873b1f163c2422b84fd0941018678280e901f604e407a831f013a0eac0308f0b0282176405341419e0a3c041ed80ed000a37c4021840f22f21c7a030c42b1e0e13ec2008060813b3c1478083db01f63c1c09c80ed000a37c40218011000202740c1867b0d021c143498727024e10246f684fd091a3a8c784836d0dbe3c2c2ef8557050e3bda09cc0fb1e0a03b40028df10086004478183af013a19ec349812701ea00440028df100863c147838f03075e00bc69980ed013a1a0439383d908121234b21808281f702ec1c380f59e0a3bfc8e8867b0e0a00448d08d33000a37c402180fb1e0e04e421881410012474433d86f90e0a19dc1d9808900d603d418b908121220cf432b862303f615ec15e88cc828300146f8810b021a396c749882d22aa1da47804139a3a219ec34980ed008606ec00a812681f7474433d869301da10cc8b38015037503a678280ed000a37c4021801101d23c1c07d8eff086647440dd867b002a118a07dc5d71e0a00146f8804301f614fc78140fb81f630e40028df100860044097c3bf005d03ee07485d71e0a00146f880431e020f6c0c183ab075e3c0c18f951f1e0a3c041ed8f070bae00440008f0909fa594c3618d3281eb0f6c07a40e9817600242eb8f05000a37c402183db01d23bfc07ac3b3030503a61c380bb9e0a00146f88043002234cc05d802e81cb00146f8801108aa11b44008e5a81770ecc77f801100021b0c3cb8d32816f03d40e04081911a55648b34073802206dc0d68e5b273e3a8a022d0d321d635c2002c005008a03940408eff00e6396c0888f05025e02ec9f18d33016e04e205dc4c71c7e479c28e40739e0a075c699807302263a4c0748f0101023bfc0088cb70176434c1ef866b1e1a1a648e384551fbd01ce02280fb1d2601cc0a08d33009e04b20a0cea301023bfc0728f07008a001427d801101e219c435c8fe1228a366a039c0811dfe03940228005000232dc0a08f09035a143c782812f216234cc05b80bb1b360f7c05889db1e1a097c00d919f138a01ca0a0c0fb1d260394783800509f60044000845921c21a8c7e9873b0ce212842158191008a004483d813998e2366a07dcc5b01f6039428d800481f702040728045000a1fa43f3813081e301043b540e980020394040836121e60e2a040c08101ca075c1c840b7802242aa040c045000a13ec00080b71b36276c782801100020e0c6998f0b01e6011c390866f01020764a3640b7800a13ec1c180b71a650396002804507a102ee022800509f6004409790d321d63f2a022c00509f600440228d9b00aa06040bd8ea31d26064c05d8eff1e0a03dc0e186b70cde434c2088d32817701146cd81811d4605ec74981930116001427d80111e0a03dc0e186b70d7619bc39380e51e0201ac1ed9069017634cc86f9485008e103c14b8ed105763bda05dcf0501ca3c041ed80451b360604751800509f6004407b8001070e02ec78340e5987201146cd81811d4605ec7498193000a13ec0088f0501ee070c35b866f000232dca428ed121fa404a023c3ab07820a8c2044045808e011477f80051a6613ec05bcf051e1600ec0738011005e41ec1d583af0cea3c0c393935f22f60f5c78685d9081d011e05b8f05000a011477f804700020e1c78384fb0022050205dc07d0eee396a03ec195273e116c09c86b2808f03b47824045808a039c07480b71a65011600284fb008a3c1c02383851e0a) (ReplayFast.packedGroup 6 0x16c454b400d813e2b0c04f901d0c5e052c22682e08017146c2cb4009801e0c8c51d8583161100162a8854b06aa1b0c0638dd08007033414387b48003000c75180010756003477f800b1e0a002478183af1b3640ac18e80590022026c69980051be200f407990d50cda1a447fb8e93021a049c2158e0706bd0006008809b1a6600146f8803d1e0a03cc86a86750e4e002478183d91e16000478380031d46102420584fd1e1206b4049400d80023c1c0028df1013634cc01e80091e06004421981611e0900060028df1013634cc01e800b00063a8c0048f03011e004400083811e0a3c2c77f80f321a601141d695e706324e1c33586750a721bcc3938ed11b3a189c850847d0b123bdc7868ac71fce0fd40f88f091dfa136c239400b80063a8c00a8d9b1e0a002c00680f3002500360048f03001a3c043e6870b0cea000c75180151b36002c0028df100224dd4009d0431a65003622a80031d46002c0048f03000a37c4008800d1a6600f400980a700863a4c05f85111e123c140cf84bb01e6226a009c391001b11540018ea32246002e04d8e5b1e02002478180051be20044699803d001600343e6400b9a66002c72d8f0108aa117422d8f091e0e000c7518511035a00146f8803d00123c0c780831b07c2004478280f321aa19ac33a87010de61c9c98d839d081616bcab48f0c8017396c0058f04801b1c1c3858fd30cea1cccae8400b875600146f8810b00123c0c780831b00d6000c751808f002200041d783ad1b363bfc02c92dd1fee3a4c0cd800b01e603e46998ef7070e094412d8f071dea3b4422d8fd703ce45ca005c19b000a37c40858f0100063a8c0048f0300161a6c34e86a91bbe05ac13584bb1e1206b440883f71e1a09cc13c8ef704a23bd2005c19b000a37c478080112ba2116c78383871a6600f486a80750cd5000e0058f050a0203dc0048f0307c600146f88011001a3c040018eff00920c641d68045081234cc39083850df211847834003801a3c040058f050a0206640028df107020e0c78380031a6500360058f050332002478180110636003477f80131e0e115c41e87070d7245d2006c0091e060c6c0058f050a0203dc1f18011075a01142048d330e420034382883c8027002c782850101ee06640088387016a1adc0e1400d8016115c22e807b1e0d000e01e80030ed5002e0048f0300160f64782400b80263c340128efd032e00347838f0900123c0c04780051be200040058d33007a03bc3b580530ce2439c35c801b010201ca005c0051be23c240098f0d0002009477e804700160184873801b03663a4c08681b71cb6065c0068f0700223c142818d1300fa020c77f400b801a3c1c0048f03000a37c4005806b1e023c141c18eff08660eb40264061804a3bf400680611e0d02062818f0480c3065c0048f03011e1c34359801122ea3c12029c06500a5004e0128efd04fe065c0068f0700123c0c04780051be2004c6998065007a03bc029d04b0ed5004e0098eff004a3bf413f800d1e0e0e0c780806b1e0a065c0048f03011e004407b850320d1004e0068f0700123c0c0028df10866004c005804d075a3c12026c0091e060c640028df10092004419d86fb0d2a049a009c00d1e0e009477e8013008f03dc782401380123c0c047819704fe011c6998319000a37c4219804900221a1c34292090d261be484686b306760eac1d88d9b009a02dc8b38ef700264b0c2798ef4808f0194077904b01e100960068f071e12002478180051be200440008f05002a03dc2818d9b01221ffc78680251a6600f4022876b2ca63bfc33586750bba016436787271dee011c96182bb1dea3b440f384f2804b00347838f0500023c2400a8d9b01221ffc78680f7004a3c040048f0306363c2c2ec927d0e0a1c8465f4025800202443ff8f0d0372002478183f301c6212c1428ef51dee177421e8060801b3c240298f0100123c0c0028df1004a025c040845508d21f340068e5a812f00146f880251dfe01240048f0300a63c0418d83e1002213ec25b8f0501ee0eb420487210e0a1be47859091067a154c29b815b20fa076a012c0091e06014c780831b07c201ac0028df1002200041c38f051a663c2c07b803d21aa579c05a866b0d561c041b485570ffe3bf40cb969f1dea006c0d980248103014c77f80091e063c141d680f71e023c2c0408e930366024c6af87210e0a4244ab485568127579c00085df0bb23bdc7328f0c8103579c0048f031e0a0eb407b80051be2012418d83e100d6023c0088001021a00546cd8093214211f40408ef71e1a3b4414387ff2d623bf437a906f0cae3bd40f182a08127064c39186b920a502060048f03075a00046af90a108fa175c77b8f0d050e096c15b405380123c0c0028df100220e042338eff1e0a0e14699804521a613ec33586a704ba00968a58e928013020401280531d46004478280f7074a0fbc7848009033214040e1400d9faa4772004c0931dfe003400886b70cde434c69980090d6600440498eff0d6e19bc8698d331e12014c751800d1a6201ee1cd8e5a80a73c14029801101263bfc04d8d3321a619d4393866b0e0219bc0798065013a00546cd800d212202ec72d8885008606a400f8e930116025c0cf807a812f0f6c04b80010d0e09ac07183f11e1a3ce42da82731dea357c77b83ab258502ee1ed800d013a))) (q (ReplayFast.packedGroup 6 0x2cc7de83a701023424701803b075e1032069c0bf0b42033425b80d301af226417240d3817e03042d080cd096e40c49368d75178237fc2eb813105ca0c1406980070112270c08e800f158e449c6f08d0f1c62389c6fb8e0d00ca09dc26f40d3a20604745639222817f034c05f85a101ae03942d080df036606e493690cd156e093c17640e5a936034c82b80bf0b425abc3ff81b312b22adc04e82ec81af415c3ec40d389d602fc5dc84ed0b421f642f98103117102fe88b85a10bd6001445c80be8027352c6d68f1b00260002066c22d0bd5031e296854e818316842f580bb24cd02fe06980d50ba902ee289850f045902de12594be816b184c6b2409d83da0272054cea51945029e5048924813b093495b94328137142c055409789a216ac5104093899e511a041d31528410206881856880fb003c956407b8b622aea03ac055022605ec096407383ea23aa036d26d224e16849c4957506523662030c14f2775015e20b80d680a7186c3b0855e809b0c9c23f401180224422024c0a904c9011e590937d00872c845df8bbb00860bdca3d89e71116184c0e78bb7008b148c72e40439776003c4398877177a429472385b10f3248045af8665034a09c42f083dd01f2479200bc0171b9a081c1728ee8805f132426580d8802f28b455a4015951e286a006c02f002a0034000901d0f5e003c19185592bce001431780090c2608cc6a2801715aa3a141c9402f801a2b0c00495e7002a3914716800f203a28ea00bc62f1c263f3a00ac02f001a00040028d4b002a005c6d680131e3500be002800d0012579c561862f0c26015c6e88ec1040a3f3c02282de802f00540028d4b001a1ebc00495e7000214dc0f690c715aa36b47a1803b20c62b1c9c2866b0cda3ca47a890710dee09bc10b8017067a0eac70b4015801a00240028d25158e010c0a6800d000a34946a587af0012579c0008069158618bc3098f1b011a09d400a85d70b4237ec85e820d00da4a4c0d88eb31c163d5c6d692b502ba137c0178f5f1df6363c56a40158086001431780090c2600540f78fcf008b11bc23a8390802b579c0068ac30f5e002400a820315ae3b0200ac00d0f5e579c56a8f43008600040028d4b045e3494004901d040a0ad4a0e805700b6121c82f8e0b1ec23b6479195f508663d6c2368015021d010e006862f05bd004e8af9062801b579c309800d0a5600240f580052b820dec756400d80121e044d44009800a002450995e5156e16841aa800d0026349c6d4814b03e5004e00680092bca14bc55b800500261f7cae285f08027003480e8d1b023a002455b83232bca183400286131aee004c06980d511ca17542dd895680270024af28a1306aa374480e8009156e579430686131aee18240a590cf05c1003668d811d203a28ec0048899149d002680e8d1b023a00340048a3a801b0034309852b0f5e49dc940800920060014b0288b906fa0bba006cd1b023a40746b780050026172c00640138012001415a941d090e17244ab400d801a004c6ad82351de5004e11d82371a5d003679b8d4304723b8a004d01d1a36047400295ef26e658a42d4832f06aa0d0c28f852b064610e40048099001a2a7c5508a5d17ca16bc9268598801316a4af796290a5610e408e83230c12147c004962b04ce0a54120800d153e2a8452e80432a5e16bc3b990550f561dfc2f294810c3e194420084d505e6004c1758dc30956146c0d38f8880872a8454f83230b5e503c2cd400d9ade172c4ab4009812a024441c85a904cd0016006804306aa3efc1c383830012407430986c302060b9402380050c923e3c18882cb1b61010e006901d05ca00242a88649288e346c9b995ff203a04742a6852f008a3ef48798049003e010a024c18f13850116296811d019e04041d195ff1ba604c48818e111581010e28b8bda801b002468d811d203a0034021854d2a124dcc29793cd2b8e0c3455a4043a25a002468d811d203a1b0c08181012c560c4c55a400da25a002c0048d1b023a40743d7809b001a3ef4361855126e61924a23804f0086374c0228edd1475011628b82b48087440c6f18dd71c15003619180cd019e040c2e78edd008a29741c183a11b45002e0048a1306aa00347de400980a2397c0048051001637bc7de4025877634a4a9a400b8012002c006c10324d9002e004800d00a23744760800b232a49b2005d49b001300340288fbd018e374402485490c92511c76080cd244e3c5404f87af019e173c8959127225a40743098025071214741b983a1006e36346e98009001e387c00540099ade1c240048f82804b013400680511f7a031c6e880490a921924a238ec1019a3c5404f87af019e173c895912d203a0e142559293008635bc38480251f05010e22a800f0086014c00785490c92063c57d8e1b0ab637ca029cf631ee246c46df404d801a01447de80c71ba201242a48649288e3b0406692271e2a027c3d780cf0b9e44ac893901d0c260c8c02684ab021d013600783890a3a0dcc1d086eb006e36340054049801a01447de80c71ace07b4911901d00a23ef4063800d05ca0d44add8d6703da078c1c180cf2256449c896809f0f5e3cac75d80450646003c7598e0b1b5a4fdc78d90ad1e51011e01580311045011600a809a80873c447c1855b1ecd009678985591ed1005646c8ee480273d9454640118b66) (q (ReplayFast.packedGroup 6 0x1cc19a894480e702140789055001e01ec85287911f2a24a4039897508862552069c07b01e241543ab8619001e026c0428e67214a1e54039889129760e5c076844312810216039809b001e021203dc4fb00f607d4475807b80f6003c852879500e6226449a9593125d01ee039800f00f65304042d0a50f223e542d288ed055a266c479407b8b4a42943c889731f2a24e4156899a80e7186400784fb022642943cc87910cca3e540a185b11c8e551c328829505e601cc03d89490bce23da03dc1130286003c85287990cca1e447ca85b12546178427e807b09f601cc04285ab01a5050e08986191316148c89b800a80f7003c49c87c100f5044e00784fb214a1e643c886651f2a055408985b12a8e4e44039814311d90556078800f214a1e4439f815528f6059c4bc8a9921721364a5b899512da104c05a4155801e42943c88f950f32199427d85b12a8e4e4403988f3028753044a2411392f2003c26c90a50f223e54951892b1d3a253ca6088fc81e31864007948c813713ec039406da2ee0472005c90311d22404036890d26fa002c48787bd122e003ca3d922302ce05bc485809b0492485c4828909048604ec483406d920223a448181d3073e2af448b96070241002e00588e9042a2402005c00b200a23a2005c0f1120e044c484800b120a175c4868f7f0286122c03685050e9a1cfc4898a49121501b648684d71215002e486800b028601b480e8908828703c4483800b121a050c03a85a129d6242480a8415091a18240aa9262828723a4802800b229e175c4868f7f01e2241c0898909091a229c4884113a03a002a078c4f90017002c0788a6f06a2421c47440f1922e002c48687bd11d203c408994c11201044e7bf8e751215002e0058907121a245c48289132a7e242a005c917121a002c03a8f8102862442005c18102260d34484800b0725060648b8a63205a1e643b38619121a12e47c0834d1222003c0a180751ad2002c1c6851f12260d842dd855c8287525c26c890a8227245c486845514de1eec3db811307563e04488800f0c3a18cc3cd87510f223e54a278f972a7a13746b585c30b8243c42824113921a245c0a1861d08aa29bc0c0832f206a044a0c0c917120a1154486814309721874537800f0c661e4c3958113072644b46de83b31ef5050e0668351001e242c22f83610711044e4868907082a5042036c07500da586403694d5065e13742d084550916498c395873f1fe60434528406da6fa168424584b524c61cac036832f1fe628fa036c5a108aa01b42a84075935a015e54e8a4d00ae296c0c08a8b26fa2a04550800f1d39015e268805703020a7c8df8a4d28f6044c03a88ce80af0604545814314b6015c53a8a8109ae2a74b0f87410f2a355c0dd8aa080af015c73089ac828706044d680570c2a3a9a02bca4d03762a840c08a6b135a050c00786390f261cac39f818128f607d45408167153a015caa48a5a83774df452641b986a22b320d4c5331cc5067e1568ef8833338fc274419388d63a1a0c8c0cb077906060c08a4c831f074c17b922314ae427c95b824b094a0ada0c0c18f030212c4535418f839626b20c0ce6f26fa2a820bac52b0c2616a4af780bf1bc905ae00790a482d350340b94161849e17ca0add2552c3d043680e810d1a35051e1a19320828339ac72e413b883e27ca09cc2a709c504be3f4860e824f04948bf410d869a3e04036410b8b661604a90410785ca3b7a073c0e7251e474a07dc5b11a8103960fe8a82819b12d406688ff096238dc24584b1096a03344cc80fb01ca2544253898512de265c3f2874b1f2a34e2072c4b501ca033475c892c81f7033425a84b1130a129c4b784d712f5039606684b511fd033607280cd0916129c4b6861d001e18cc2bb897881eb235408e40e5801e0392074c57712e5039607480e5094e23dc5ea961906a201b2078c5a113650396072958701e21c9458040f181ca0d2c25888af03e903b63c88f950f264154494894a81cb122c07280e9896238da072c6390f261d5c06c81f925fe23ea066c4b1019a260424584a712ca4eac3c88f952b4225c2066c48b0c32039400786330f223e5406680e91a7254f44a68f81131d03a61a884a70916250c4b584cd0b4e3e043348968819b122c00784a701d203343e3896b00f7186431987911f2a3d143c990550eae4bfc03d873925464a9420381e709c21b52066c48b0c32003c31987911f2a3e5c2dc8d390f261cfc066897681d3122c30c800f0c661e447ca84a712ce34e44c440e589161004253800f28ea01ec26e896a81a7003c31c87930eae39ac97f40cd8926143485c84d708360ffc20384371af102861a884c724ba12c402d80a081833e344cb40bfabb6152a059c0bf0b4249b406680b3224e0e1c50940b38bae03045e080bf24da16842f580d3206213ec6ba80cd096e02cc6ff80e50956184c07480ed1a9226bc47f8239046604ec7738001231e053c08c95f725bd03b62eb80c1178202fc93685a101a640c427d8d75019a12dc0598dff01ca12ac4ff40e99a963acc47f815d0262382a072c11d001e2b1c8938f571a963c6c7598dad1ebe03dc3d28065011a0f740cc87210e3a1c343378d6304ee41ec0008f3b05aa39da059c5d7055e04c4059811d001e0aec8938f532a221192059c1310bae440c7048e0507ba579c6fd801f0066) (ReplayFast.packedGroup 6 0xde9118ac7006e489a05bc15f0f261cfc0b680b7118105b639f886282bf001c047808d243605aa043c08710b2023c046815f0f264154929885682bf05ac0034087810e02cc428800710ae48743b8879502d5021e043815f02da21420afc1f90fba001c08e94c11031021e426800710ae003c0bd885102be1e4c39f85a10fba021c045808f136620fc906884882bf057c3e2417ba5fe49bc90e416d83fa1fda0afc007093e40b205bc08b011e22ac90684c50982220c44b84d51c79001e00380b70fb901be2588688800f02dc42e80b7030220644f58007065a0e9c195944c800f01bc044817b000e023c0b693651b2205f46db84ef02be1f120bec08f011236cc280884c82db01bc044808f142a05b427a8db710921364426415f811e02240a8815f1b0a11a46da417b82fe01bc50a817d02f505fe037817f074e4d4c0dd818b099e52aa0ddc17d1f5e21340e781c282ff4d941d2406f82fe01bc2d280af0116023c04695ad1d2a09442f9406f90b202bc426808f0376022c0478089076e01bc38a95d51155073e42c808f01120edc03787150e7a227a0e1c08f10d606ee434932710bd05fe0bf817b8c221f4432540b7816e05ec0ccc4b7205d06063e895b682f71fb417b80b70996074c0468837246222dc473881711a616240fe8a2311c502de9be87d5016e4df4458808b011e02340bd88890fda49243a187731c6e239c92988e282f7049424d9246829b4c843e7413b8fa246e205bd37d119501be0478089011a40fc1db404d990231ec2ee8c86806f0be47ac402d9ec239b46d68f291d663d0c77d8f5700ce065413993e080573dd46de83af1ef50096b1680368027004c30a80b5004a18bc20f8e18804b303c843805b25a23484253841f1d0644ba00ec013016a18bc20f861510ca3dca009c0b50c5e107c30a813b002600b43074013809a421c1a0841f061e00ac094862f0c2a00dc81c841f009a0c3c8438341005604a401b813b003a129c8c480b5095218bc30a80b7263e50dc1bb838307424b6c17295b11a4e51640128815080a1af4009402584c2098c7b7806f28521af401293f7151102de00e84a90c5e52b48c4804d210e107c1878341005604a401b801d016a18bc30a847925b60bbc05b817b04ce09842d293ed269504ee02690870682107c187802b025204ec0dd803682770074622891a809b00ac253841f009a112c73f81d6809b00ac25380b50c5e107c30a84c708924b44630813b0a6a008c194804d10f251fa09dc4a7083e44bc1bd8fe3071500ae2539189016a18bc20f86152b2e060460792d10f7e19241a9802b1dae17440e7401d894e462405a862f083e185400e92d10276565c0c087bf0c92073a09dc6150c5e107c00e80b525a200b4690813b25b6488a00ec4a7083e44bc0a586152506541c0cc801d0276495ca3d401d894e107c897814d0296342c00e80d5025a44a427a4199ab2e303c32483531dae00da068c62f02960d3c17382e0816b4b4420f80b5095218bc30a905f06a2129c76d908703b64664ab8819927f203440d683fd0622070a0edc351210e0034968852f083e02d42d484a90c5e10e42268d5883af075c09641cf8a6a3dcc01089b483030d04607402b805618bc213814b14ce12bc245818109aa0b9481e82f3039d00ae0a58181084e44bc015861103b100ae0a5842703ae18bc0c08a670056007c2138033029644bc018828f03b612b417241db8296109c1a781b30c5e55c20c0c1e70012076c89c862f084e052c53381ef070e079c25584af0702122c0eb834f036613540b38031065e0bdc91188a905c20a2412684890b56226469b84f529ee3f640f9800b272a07ec0c08d5083f7003c72c957912f507ce41381f1801e00520f3c01f0062082c00f802b0062184c0f341ef8c5e109c0a5912f1151079e2a2824483b7075c213814b20be129c968912f201107660a580310c5e041c97741d7a2c204c41a88615029618bc213912f201d073ea2989d6838714ac297820305ca2b5a05ec0bd03e907061aa861306f614ac0d48de483770dec0d4419f98fa192a05cc1ad017106160f591e0830307f447b4155826244b48588dd282870e5c3b24113903e17ec2c740e98166134a05dc1fd066a0b1c37286e70eb60d72050d12d22b609a203ed40d252501b605d85ee8037006c03e80a106b2122c0368631124627d410082032bce1a22050c01b001e03a442a848b00da028408984970285044e48f8181124103a603e811302d62cc424b80e88227006c03e8d7503a623dc24b89f680fb01f40898a2b0036003c0aa81818c3a15dc31a4155966a2b6c52b89fa8287072c553407d8a46006c245800f00fa133c30c90a51cba1e4c3c8875705823b2a03ec9f50036050c30c807c82870cbc32e401b8c62071c245891d1262488c17b824912ba050c798819f246216942f781d5039a006c116414382aa2e8c31881c7174e003c2918181005e050a0c0c1f91cb905560aa8631038e23c410a891c82ab127424b887110da297c5d38631038e02cc5d48963001e16c4aae920116be09c414c84e509ce47920a1d0a50f223e5431881c70916507c951411397b2125c4bb40f18f922802076c513116d034e0c28991130e161c191409b824a2772042c6491f5901ee246853080e703c482a807b0eae1864007809b010a399c291853b01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x122c58e80fb164d022610f8b2904862a9410f8b2904964b043d387a920aa1d645938089052a04ec59185a9043e154c594952f0b9609041318a3f0b0635b411785a91f26356a125cb2704b609c4125425b843e2ca4044c089147d092e10f8b2905e62c9c29482e90482166c3b987ab2902069417a86ef20aa1dfc41d80ed0bc2160c51f40ed81f20f7407642438b5e2c9a09dc21f165214dc2a9824b048604ec51f424b843e2ca430f85b325821fc451f4243843e2ca42d9857b0486092c2f04243843e2ca42d9857b0486178c125c77f0eae022c51f424387ba069441d827101f208a68f180ec80a716cc2bd852102d6014ca4b810b21362d7c3cc82290ece199436293ad294e0f6c07c815e844b53044e3421f844a011c10f84d9163d087e1218b2b043e2c9451f858521d24802121ca3f04962c8c0fe824284970894023824b09ba407458e424b964e087c5928aa5138e518ca608e7084872c9c10f8b25147e15fc19b4225947e089459580b31646087ca0c8b24844b2a942d286112026271a10fc2251656087c0598b2304472c9c007816b0f261d5c11192fe844b4a7c10fcb27154a08945918523043e088c72e8b2a844b21040ba821f03de2caa111c1fd147d087e55285a5008e210480e8b1d09ba498c10f85c70be60abc40a89c71cf62f7a10fc73f203a2c74a518b0b2c3e2c7a10bc5712c0a009a106c20115ed07eea3d864b023658940e68c4c83df18b400681f3217e0bdc0f741f3abce14ac006861325023b0408d8631105107beaaa8e4a83cf0b9400641db84060d6c08e41d79132400a0e7c5a72bd1001e00388748387001c74c41c1800e123a0ddc0071e3106d600386608353001c26f419b800e39420c4c0071b29057e00392c4827f001c1e74119800e196a084c0070d19031600380c481e7001c34340ed800e1a2a031c007209d01060af8cda801b14ac020862d243253a4006930f001e2ad2020c62d0c7a018c1aa81a90082081400695e706aa18b4309852b00c606a400780411ce60704aa1854706e20464ada80f306a2021c25c80ed1a39018e1bc800d2bce18b4309852b001e0e0432080411ce60d0caa180f31ace018c2e282db0526501c0da80e31c5a51146f78ab48083003400795e70a56184c31695e5261e5424940804107020e0c0798d670446264c2924041abce5424309852b250258a40d48356801b14ac3098041027e06a4006930f2a1258a441c8d6706064a02006c52b027e57c404f8f47021200341c6413f821215ac1bd852b0c2618b47274109808218b49f780631eae14ac2b88f81074204fc1c08383021104fe7a88f810a5648647a19003075a4fdc9878b9a821314ac309864107262b449408d6701e70464ada86c9010d0106020927703110106020852b1bba57c47a38563001b027c6a58547001a3d441f88526801b00342a9931b0e0e3f4c1a8852b0c2618b4aa18f490212046408d95b51cda3a6c705819b02a604fa020c00d031216b47c0837906ea15ac0008f57003614dc7ad8381070a3d0c6a583a3008203cc7a88deb06320eb431c833d0f321bf437f866520b219d463285e2831314ac6ee8f810a6e18b47b0857127de027c1bc83751a963d5c1ef801b1eb60e0490c8f4320060e8c02093f70e223d420c0c62d2be208942b740bb866a07f405d85fd0bfe1504a32858e82ff0cbc03d417d896640ba0bdc1250da105a60b4947a82db09043d1415f81d631f20add56f0261034e06981c9110e064c2bd8322829b003c881413b964635ec5924045975e07f409d8bb5008a2ec209dcbaf0c22053402389e5098604ea0a6c4b7205e2c7a09dcbb114c213ec2eb813b0b1207f4746413b808e2d942008bb281830bec5ef40b7944e16c45124099880203ea043c8ff125a021c1ca828d0182021e0438999011b24b444c893e810f023449688ff132e09040058099131a53040434099a41e49bca3e40878016265c2eb8241010e26144a8886f01320c8c6e7859d016e1dd42c4871b131a0ed42d49018816f1674a598aee813314a42d785831a3d0236911893e810f23fc4bd808712c2023406080990166266449f8951132e508c26a809da4aa2922043c09906a202640598999011a38fc0434099927e074c6ba809d023e263449f81d3099602344a8899712c20cd405b80990316059c4bd95f32036552205bc09d011a26344a88961066a047c4a8897b01821c64af9409d932e263449f81d3099602344a895f5031202640b3809d027625844bd80c1016d04ee49f84cb03a606240b395f501320234009878312de265c4a8897b0182106c1dc922f1f3902de19a926b2a91027649f898d011f3fc4052408d927e23fc1cf892c811715fca6640898b065592043c96f132e25444bd80c11e1e056a003c007010e022430c8006811318d40078006810f021c3c99055016e023468687930116023c044922328f60bdc8138ac7040e503443283111602069c63486e102e5022e82a873f000e022c047809d243a22ac090920d29c2220a04ec0070116023c451920d10f6538409d80d8811b1e4c82a8717029a226400385a102be02340b6809d023905b630985a10c96001c0af808d001e023c0448db90b420f1ca2082a928650236003800f011e023478e415fa5aa2c020a6c8330b52023c044808d0fd6530443588df0772167c19785290299) (ReplayFast.packedGroup 6 0x29e308808d0c8e184c30a80cb019e040c08280ff1b3e051415882ab0246029c0438ea5192a312403e815d005231da053c6470c26191409083d50496029c51686470c8a316464e8cf902ba055c54d82d11921092e0078cb0828b041408180cb0c22023430982e519be0514043800b0b1624e20a2c61105ca325c767815d028a00a4b2a40158c26184400a40038c26181430186111d86507415b81e700061af2121c6130c221ac20d4c70b0211048e30992e9054a081a046c123043a023203ec6130c2a05740ab8c7300fa322a0a2c1a91919048e108812308aa0a543088243060a0c2c167824b19c63274648819704a2021c005814502d61a743cc86b70d9a424c11f42518c8e19140ab815118b23fa454d424b84860b3c091830b0c2618440078087049600641038ea5192a322c0ab815118923fa463b424b8c22048c121800f059e0c2c04684550c2618141bd8acb27860fdc125820710363a9464a8c49191632ac3c48ca88497579c0918ee10549090e04681230c8e184c30286110c2a191466f800f015200641558e5906f62b2c0438125033e04c4a5582ff0de20a340aa8d348153184c308820701510896620815718e90876302881c841f4a4c092819e840b3a44682414b8c221854648814d18e5048e301861102460a1414195b08247048c60c808d1c3a4fb42a984550c2218541bd82e51d9e339464b8cd919aa0f6c8d8878906da334c6468703029619e4add92652ca903261428280811b023430986110d7a032404681dc83cf184c3088ebc83bb18442e58d6f1a0106a66288157192d058e30886bc81930234309800f0b9634040648ac71962058c0d481fd002106a62dd81dc82c7003c2e58d010c26058c1028c2a82c7003c5638cb1048218542e58d011e460a54323864502d61e4c3ab9055041e4cac43e920f065e079c1ca907f07a503260468615001e172c6808f23052a184c6608163035230ac61b8619214a2bfc3c98363172628740648e25115d06a630981a9040b16c461641a98c2a3c8c007816b0f261d5c43e81e70352003c2ca816b0f261d5c29e81f926560cbc82a8de91451079e7238b94835316c450f41638b76184c0ee8163082e06a20eec5b3186106a630d800f0a4205ac3c8865f05823e9a0b1c5b3182502360468103003219147f590c100420acc227922282a73a9463b408d811a048e00c8613040e3734975408d8c22184c00c82070552054c2eb860302460c8c0468ea51892327c6518065259e0c1464a82e1194a058c13d8cad08d211b46578ca90352156467941238032184c103800f19620064091800f18b2003c0a98cbb0032184c053849d045607749008f99034a09ec9f290890d8d07762d68d8682a700640ee92df0506184c30a8227004200c409981531892314405382cf259e310c6ec8c4682a700640a9800f03cd054e00c86130c223a9404692eb194631dc0ae815306160b3c64441e78506184c66f8cb1059e4b3c41380a683bb41e49e641db89362a120eccd2b1d3e055c72b416daaba16c46a78fa9052a05b2086c5b10219058620b84d9097a42da086c7710f524542083d5f71c9503a61438300817f44647a5402ba6fa49b400685a1005638cc6c59321156e0d54102402b8b4200ac990852b01d100ae936800d2bb2526a006c00d2bce00ac0ba8ee11f8e0fdca4d402b81660034af385a90aca3b843ec400dabde22642d48613001a579c551852d0a5600ac716901d03b100ae004800dabde00ac006952505d60ba46fd811b2a864b8a006d5c705920032015c107243200ac05f80e98c4a453c1c08574817f22640f3402b820e16a42a5802b2bce37ec0b7816105dd00ae08388bb1ad203a4af38107021a37ec2d4854b0c2600ac307811b1d5d00ae2d481070a9622ec05988991ad2022410e84d32bce486419780bf0ede184c16b81db044a0abc53e89530bd2275c0ee83f9001e0e041c1802b1aa90896af188c883b7185c12785f10b5a076a086c5a90a960ba4127926c820f1824083810d0c2614ac30682e9048e16fc6ac410d820e0bacaf38bac820f579c083801f1bf5041e44c82250166041c71b94c10a56022406f80cf03be0bccaf3851f0b5237440b782ef02c217ac2f985ad1c663fac1288187023e04344618b2f16962cec3cf8b10821b02cc5078a44820f226411280cf0c264e8c070852b0c121834af785a90b7e043417281072b92495c00f82ef1f7a0584693899c821b02cc27c810d09a508962958c9b2bce16a42f682af1cf5088e6cb876e83bb36946498d811d12077210ec0b313f9076e4f184350e521cc47ca879b02d6087209dcb330276043c5f08bf103b62dcc5eb900111322fca09dc1990275076e09d86111d4e27e209dc22317d204ec191822317d205ac3c98757001e076a111cad904462f8430985a9202627e2111c32304462fa456c816b001e1e644fc866529822dcc44c8bf32a8e2fc2111c32302d61e4c3ab800f14e607f40edd2ff17e104ee0fe8a7281d303a47d74089908202245928aa501f62cac09d821f0c2614ac0f7811d03b608046f2421f964603ec1118b2a82772a9409d8225164504ee07d8b2b02d61e4c3ab800f138e04ec197932b164d04ee4578aa481f7271c5528a3f01122c9410f8b2901f63e045918589012e2c9a07dcb0b043e2ca40448b25253e011c200914f203a)) (q (ReplayFast.packedGroup 6 0x40400186470c26184432280a1225a1b0c17283d5101d00662d6801909aa00e60079200803300e430a80150c8e006201ed12d002900e601e80390c8e191401f86110c2a0534a12943d008d00fe0078a9a8073191c28c4001802a000c661800119be00e41c28c5d19b2177c66f80031986005430986050c06184435e80750aea08dc04f8ca28073336c66f80150006184c30886150c0e071c22a804121c604448978c5d01a5000666f80031986336401c84fb002a184c30885df007e0e141c38cd519a6435c000809f194614e40078c34807f000c6618cd90bbe579c01c80150c8e147428a810101720a44000823100e900f630a8130802b005401cc00318b9005600a800300ca154c01f805900f2313c65e8cb50fa6422c838866b0006184c30a91c900fe328401c803d281a04cc63d407980b200fc0328553002a000c30986450192081c75581e300f21f4c0468cb904de592436286db0535023600187d30c8a184c1038eab03c60084a0680750aa6191c30a85df011a01fc01e813315350236335867320e21b74b24829b04da32ca03cc05901b601d202cc01500f2023402c407980060054054403f802a000c01f8079015332d40548ccc80f300fc00a8079011b08ec1178cba80f300fc00a8059989602a462c403f807e431c0f691eb00be016c01c807500b2036c03c80e718d501e62ef8ce705e219b433c91d118dd01660018cc9189e318c66281ff05e100fe0328553002a000c30986050c06184430a8645011a01d40648cc9189e328465a803f03ca15d403c8ccd04d2087478b81e906ea19ac2c3853920e2396453b8cc5043201641c080c306be332c1d5848d26d1032600a808d00ea032406dcc570bbe3162064c015011a01d40648cb90bbe32ea064c065002a023403a80c9007e154c421964a819332ac2ef8cb0811b02340648c49045e327a064c23501b502360018c4f194208ac65a407980ca154c00a80030c0a180c2b885750fbe01d403c808d0bbe315c65c8cab0fa6086cb25408d8c22184c03a80170006191c3228ca11d4a203c2c39061079603241c08cca80f31814301801500ca15c42d680030fbe154c62c8ccd19e632ec65881e70fa6592c3628f9b24020f740af4065802a184c30886bd18b232ec30886130d7a33cc0018ccd045e01d42ee85cb1a01005600186130c22191410880150d7a4b8c62c8ccd19e601946588263046a3a9451c8a35146617746a940658006184c32281eb0119005600a8c59002a019403c80dd0c22184c00b82070aa653dc2d68cf319d6079c65883db024208d401f83ab23ee39349b4406581ba0054309856b18b233cc68080650bba01d411a8cdf1962040c0c282c9059e339c6378ce301de324203cc01518b2005403c8cea81df0ecc0d0819a80f3037400a855300061914679838d020609a46588c6d007e01e4677911b21e9037600a80031999032e0d080f2802b000c32386130c8a037466480150206061466283d50196318a00ac015000603746278ca1047201d200ac00301ba313c66485530bb2333c2b58cc7071a0e4407780030206328478b861107b6000c30a866b0e020db422a82e50972003c164909f002903be0018cc301bb154c06e80ef0bb6177c67a856b19d20e3407f810380be4e2a07fc23b00061f4c30986110c8a32ac01f91fb19da31b41348a2d1d4903be06e823b00e9037662b85df0c8e184c3228075046e31249c5818500be0f5461f8c5501970ecc00782428193184c30886150d7a2a54532837b2c99030630986050c0618442b786bc80f308d403c40ad9e4a2f42054c003046608c462740a78c26058a046ceab040d01f6536833514b9000eaf38002803344b46e940038c220064861807d00050066001807d0032000c0538611011a180c1728305001e327405482e1220e03fc73440a98c220b941828ce3011a191c3098645059e053c0148cbb003e503454d827b1fd632c462c80ef124d006630a8003011a191c3228205003201f4182800f02d632743cc86cd015204c454d80ad036e33f428c80f0815b0a543018c9105c2094469e8211047e002a054c0c1040901f60078cde8033037c06e86030031000e30180a901ba037c102800300330c2c184967f05b9000e0548611010e191c3098615000600641038ea500fa312489281551ba6440c63b407d992a191c30a815d00fa31dc0d7814902b5000e05480c9040a029c0018e530c2a08140468305019602b40608130815b184c30886151cb2021c092808d0c8e31d463981591bb2320c8928fbd0d86374c25c8081015a31fc64083b30485032e30182cf1c95032630880870c8e18543228c9d04a232440d781492ade04c48818a9a81531844053861301523a9400c80c901c60ae406580ff0d7a077207fc0a7011a191c308861506f253dc7628f86819700643088087011a191c30986030c2a1914185830919be3964092819f23ce0b72054c611010e029c32386130c2a1914054801901920ae4065830b19be328c72c940d041d032e0648611010e023432386150196122c28e86d8819702a400c8611010e029c04686470c26185432280e3019606c4a06915b252657ac0a7814b22060892065c08d0c8e184c3088615196232b435e84b906f23b14a7b40a9814e184404686470c261854103800301524bac18587ef1b3e361c76284b91959) (q (ReplayFast.packedGroup 6 0x1d3413f850707d6015e17a81bf0dde06ea022d37d00050106acf8cfe8007019c037800d008205ac3c88f950f26415402c8929008a2cfc02b8059008205ac3c990550eae003c30c8067008a000c6c98e6700e621f45874073808a087a037c00100b201040b587911f2a1e4c82a8757001e019c001961103ea4ed42d08ab912522b8c43e8ae51b262b12033c045168201145a18041008a05ac3c88f950f32199400786192aba4a8c405954504e20694422806585ea1bbc0764059808a2d0202bc0451679014e187806e808b0104001805902d6003c3c98757008a014c032805703fa4bfc60940658002000c9c68059008a14840a08040808b0114020805902d61e4c3ab800f0006019409081f925fe304c6068b811b260d8c5d8406580020194022804100b205ac3c990550eae003c30c80031cce4e3460940658082019402c4045808a28bc0208059000629fc0b587930eae003c97f80971cd501160208059008a01960b587930eae003ca4c92ff15cd0116020805902d61e6c3a8879320aa003c29b800324460bdca3d8241049205bc39c80ab02422e040fe85f9049e0d8c08f909f008a300426780132b3244443f2405980ce0194001805903ea02cc574405980b2019600194c10b5201e40328a5300e629e2032c5a90006019403cc00120250196020800f214a1e447ca80650006530408e8203040216a430c807f10c22e046e2880b00f22dfa03fc041001e42943c88f9500ca000ca60811d040608042d4861900e622846008dc510162ffc03cc2f3028e370a039c041001e42943cc866500ca1004aa380732222006ca3a407380ca010400790a50f321994aa38401294e3034456817480cb000402088990006530408e81f90b521864609901318061fd45d9849900c9019e00080410006019c26581d315c6003c6038d4f27463022033cae317fa29ec020861900ce302497e858d0f321e443328f95008218640018c072a8e55744058b7d052a0bcc2f3406780022ff4020861900064e3471b8121175e07e424c8c0700cb1b44092807280b3010400780030a2e353c573404180b2302c0728b45010e000c0328c052252305402c8c0b00822e0c0338bb515e2026a033c065180a35cc0014065982a01045c18065182e100402c8c0b1d423a32032c00115d6000c5a282ad27460bdca3d8179062101660008aeb0006003460b8c1500822e0c2d49013180a100445980592a8a1df47ca8d3917ba01940ba832280cb00045758003001a305c0208b830b52404c6028401182a0164ab1954480b300045418aeb0006003460b8c150b6216a48098c051166160c19181752c2e4c845ee817f1769014617b81f524a2427c28b922328f63eac83f816f031e2aa2026c48d08390106000800309864014605403f80024ed201ec1ed240a2f6a00cc0011f4100562dd83228007272c9be8a071416000c5018a070c32148c89b89a2800726dc0b587911f2a1e4c82a892903e62812000c0190916000400a80030c8e184c30886150c8a181c01f81550bde00f422a912f01d61af454d403d8c8a00548968647007a18540aa83d50002000c2f780190c2618446cf8f31038e040402680a1002e203c0e99102807f191c00a861502aa000400186450bda00643098611007e1af46808ccd19e6337c54d85dd05ca1c4c0e491291e6100fe32380150c2a05548968001000619142f680190c0a180c3088acb0ae24554798809f031a013413493e6807b00642458001002a000c32386130c22185432283830bda53dc35e8d01199a33cc2ee8f8f0391006600080030c8a17b401e80010006006467d8ccb19f2176c01f803d003233e400080150c2618143018611013e4d5a00cc0150c2618143228387008248d400c8206808300541c3800100a201046804051800200541c280c0808300540018ccd19e617748328ce719e6000c323864507aa09a463783b3157d00f600080030c8a17b401e861119f2184c35e800119f6000c6658cf90bb6005430286030ae2027c01fccad046e01d201ec03d0002000c30986110c8a00fc2f694f7008213ec28886bd0002000c6808c91199a33cc6758c9d00ce0654139867f01f20f6c3938108808300fc00094f7002a00f400186450bda0e1c3088615097211540208101035a077c0538d01192233346798ceb19ce337c033827301f20f6c84083070e0a032c6714041800253dc00186450bda184c30886bd0002000c6808c91199a33cc6758ce7193a09cc1ef806701f242040ca81a8807f0e1400a403d807a00fc00080030c8a17bc00a86130c220e1467594f70d7900fe00080030c8a17bc30186470c0e33ec66584830a2a33dc5c28cf0807b00041b093c329ee00f467d8c8f19ee33e422e8555027500f61b093c30c22185425c801506c20e1c00094f7000619142f786470c26184430a8519020200f485886bd008202849f38a9a807b00040018ce1191a337466c8cdf19a6330c13981a301f206d2000c0150c2619140008051040e47ac00cc1ed1f25000600c80150006191c30986110c8a00041c385f3225a09a41ea81e71d4a317c1214001807a00fc0758455023e006400086110c2a440c0e38041802a184489695f505c900fe00c80150006184c3088645195a3a948968268807b0054323861502aa1914001803d04d20064309861102a5006600080150032) (ReplayFast.packedGroup 6 0x10c39f801703f24bfc29e905b0a3e2e4ca3d92230c5a00b40b38255158e034c5c38109a5ce000a074c1030241010e0218103020a2dac30c816b0f2a04345b44043820a05ac3c9905500862f3c291800325e609049118b288087000c021816b0f3219943c9800f01d25312021c109002e05ac3c98757001e18c429e85fb296e136402180f901110426007810302d61e4c3ab80d903f24bfc4f64105801e05ac3c98757021207e40828103021e204c007816b0f261d5c97f8b16821f0414007816b0f261d5c08481f925fe2c9a084c017020603640588103020a18640078537011228f408391370a462c5a083c16b0f26003c1b141059132005a081c0170122008408181050032005a082c00f002e16ac08287130f3a42a2082c16b0f26003c51881fd134a05ac3c9800f146207f44d0816b0f261cac8b480028207005c44c816b0f261d5c0078ea913a5005e08180170a6e203c06089be8207005c007816b0f261d5c97f81f902421e447ca9055125203042b094e4802f26c400780170c322a940b587930eae0294558852326564bfc2168344802f000c00790a51362003c29b86310f261d5c081832f27062abc2218016820720c471f8577154d032630680c8820306ac4158ade81ff0994173818681e754745fc40ef97a22db4056833080fb396475f86bf1eb900fe0fc8121002a07f403e40159436005457e8c1f010e000c01f801301de2f1c0c981251efa40a201fcafd1866000c01f8c1f01e6286c0468c35264e03ee1ca828c81e7360c5f7803f183e2d5c0e28fa30e8a1eb46ea90d0807f286c00acb5701f22d5c00180fb186a00fc6198b9101e651ec17b92231b0645540b3824103ae2b849d4801481f7175c02840f98996290c03340f3a2522d5a077cbc703b6286a076c50f0a2608b491640b589b2000a022c045016a2f140098bed00422e3c0768c3502d61e4c39f950f000503b69be8b54816b011405a8b29016a4df45e9816b03e61e4c3c886d3179502d605a87f513a902d6af381b909f200843d880b5244651ec120816700061b5c0768b9d1ade2b82076c6d7000605ac3c887951f2a03b49838397172903b600186d729764c1c61040bd8b5202f2022cc31008a2f3a05ec201049252449118220808b13e405a8bf7187a01140b540ab803202f405540eb8992019a072cf411e7a12ec74b40dd82321c0a05fcb35017e03740158b31154e16940758b0d139201e476a8003165e02241cb833509b251c4a31848b229e04ea06ecb35148203b459880eb161a2cdc072858901ba1dfcaa38b2e81db272459a8b3701d62c340768b2f2002000a076caa70b5256dc05f40eb954e02444e440dd817e4a7c06e40bf817e2ce2072c75701ca022c09d40e9a0aa1d5c291895b265502fe07480bf166103a60f7813b02d61e447ca879320aa24a459a40bf8c622cd459c816b0f261d5c00780bf25fd039e24d81251591039639586e303fa039459c8625202a18ec245808912664d5409285ff058d03960fe87570b164bfc59a40dd966207f409d94ff21362ce205fc1fd1481000600080be81b7000408340d3800207ea066c001025d032e000888a819300041fe40c3800222fa013c001004d030600084c2817300043d940b180021732054c0010489029e00091aa814300042b6409f800257da04dc00127fd024600092ec811b00049c6407f80024e8a039c001279d01c6000832680ab000488c404b80023f6a016c0010c1d00a625f8af90a0d008e0008ea6804318dc00084cd23220004266914900420d2c4c1807f0ff6008c3c5801680470d2c26683cb11a2008c010807f0ff6462435e8393071a03341bf80cf01be00a4016843f284e209a016d3c5053e02c2011d4e10046169c1a4402380420d2c266802313060f2a011c209146e00b48248071019a122c2108315004600cc01a802100fe01543fd834b23120eac1e280610d7a0e3404684ef00963ba47af8eb311023d5a025c42b05a60b3468b8d2d00960cec37a86f3002e34b42778003062201cc28492b709b239d47bb8eed210502360008f2c80c30004941402d80420d2c4c183cc804301fc02a87fb099a44b479f81cf004246241a5912d079a0ea40118fbd0aca28dc85390b1099a3faca528fe5039e3cfc0c086bd005a018472a402181c2033c7de8021049a488c00b407f95da1fec41840559d160152039c4ef040e51dc75281d880ab01541a584cd00e60e347f28eef2b0e005a039c4cd225a3cfc0e7801680ab01cc02a804f225a3ef479f91d680ab0004039834b23120e4c1c6843f1fca0fd4ac388d10122015482491c701d2173c6f39507090901ce000834b099a46242288a370c161834abf958711a244b41c6859106f215aca228217277500a6014814f08461142030d0bf00e60484046834b225a13347df8f3f231201fc0309006811b0004896807302424624266834b0042007c011804f08a611441c2860b0c1a2344abf83a90ade038406f822715e501867f583051fd2206c761801f00c2114203fd12d0b56314a039d12b224e401a037c7c30da1019e000864a80b326fc494810e808b15dc001c003203a0114a7f8002808b000c022937d1269011602c8067008a137459d406780ce000a02cc00300b2019e9be8b2c80b3000c0228b3b00b2496c07d4059892a188457a936d01060494395813d1126)))) (q (q (ReplayFast.packedGroup 6 0x90446e813102d61e447ca879320aa07e40f680590406006c06882fc8037006c0374039800a00bc016802903ea488ca3d95e7298207cc001824902de047410182fd006f05ac3c88f950f3219943c99055001e15dc09d892917ee2dd48808be2805f00b40028039005200b444c816b0f223e540028037156e00bc0014039913207d2017c9bf1372542c4de402d805a0014014800d106100b60028029002200b4017803903e6274c6e289d080731fd40b58089000607cc4488b4b0f223e543c99055112224a45a4402f805200b40b587911f2a1e4c82a81f303ed00b64188005805e00b400289b0805f00a40598005005a270400889bf1b8a15844de402d800a186401480b30b5200b45c68003237a00bc7e6802d005216a40598005171a000c8de802f0c3240dc47e8029016600142d4802d171a000c8de802f0c3240dc0088dc503e623e2017c00f13da42943c9905513de05b44ec402d8052001400790a503e63532002c029042a00bc0168029023a07e400790a50f223e540088005156200e414a909f05e64f7c8194039801e42943cc86cd047a042c1088aff0f5e07ba002c02f005a00a400790a50f223e5430c80111c8e3714405829505e6427c55781ef000a22e2017c0290b4e01e2016c0290166132c01684b103962aca016c003001e00a408e90a50f261cfc5678abf160a55240b380d8805300b40148017137500b6014802d002e285a016c029002e00b450c800f214a1e447ca87990cca186401480112546391caa2880b05320a5c1ee81a505ea005c37687e3018900b60168029002e01fc01789cf00fe03b4b03402d8052005c5068029005a005c05a80390b5a48b44e7402d805200b400790a50f223e5400193910b62005c50c402d8052005c5064029801e004400b8029005a186485287930f321e4439f86651f2a03a4021947b02ce000c031808d116a30749518e472a8a202c273829700c9023654c92e70b620112031c00f214a1e4c39f80171836485c9738beb00262f0a021c02900a200b630c802902d61e447ca87990cca005c007801116a6213c5aa8e472a8a202c9518297034a0192014c029099601fc0468017101e2ab2014c1f5005202340b580030f2a005c26c85772976568c016801316e20e5c5f5402d97860e5c5b3402983ea226400b8b46802300a4016804300c6003c00690a500ea1e643c886651f2a00440788aef0206551427e81c30ff200843fe410394d2008452c40f1808600a4006807500c616a408140118052010c00790a50f223e54006807500c616a401c92a301e20042081c0110b6203c6b0b8a6880c700a4078811d03f200b424c902d0f361d443cc866500861864007800d00ea018c4068a5902f60702031c619005a126481687911f2a010c014800d00ea3d14078800f0f321994aa392a32a8a202c72387f909c2101c138806281e300a402194c1005a1264816879b0ea21e447ca87930e7e1cac3eb800309b252746a392e71cea4e44417903307ca1ab40ce827f01ee0312021c02d09f62022014c043000603c4816879b0ea21e447ca87930e7e1cac00b802914aa201c01684fb09b239d49c8882f28a61f941fd8403032e09fc03a80c50d5a351c71b8a6481e300b400b8d3a805300b427d801701e240b43c9872b0e7e269c14f800302c200a2078c02d002e1264014402d81e200b408180b31349040e081802d1339040e911824100ea03c4016816b0f2641544d289ab171a494c0018397133d03c60168043802e269a016c017005a291c00b802d0086003c0e980f9101e2a446a7808d00e900b602180b3005a03a607c8050805b010c059807502d61e447ca87990cca003c3f98a4b0c3200b206cccd122c9010e522880302d61e447ca87990cca003c30c8a8903ea226403a802da546202c7239545034a09c40c440298042299200bc00f02d61e4c3ab8103002e03640fc8543065e00b40218003083e104c518811f053a03c4a5b401782d61e6c3a887930e7e1d5c007802d0086000c20f8413002e133c08680e925fe150c1978a31023e0a74082810f005103a60fc80e9008600b40b58003083e15dc05f410da37200b2014c01b00510416021802d083e006c267816b0f361d443c9873f0eae003c001841325fe150c1978a31023e0a740748029817e2d2c26b8028808700b400b80130206044c06c8119021a0444094812b0c32010c0018105058202fc291814282330444016810302260364086816b0f261d5c00795f9065e4cac410411383f20446007816b0f261d5c2a1832f005a4bfc0868a311c86274a086c16b0f261d5c007802d020604840fc8543065e0434afc811f146104360818121002e14dc083d47b2c0e069c0b4410582d61e4416081050c36148459a865f0836000a082c0c316b1010e0168003002e04140b587930eae004c0218587020604840fc92ff10cd0416021816b0f2a04340818b168087040c02180d9001e05ac0fc87930eae4bfc58b802d002e040c021800f01b207e40b587930eae4bfc5cc8da7002651ec0018b752b362e1a021c02d0206005c009804316322ddc52b947b1712566c0014043805a3b5400b402d820604140b58043005a041c3ca8b171632043630c810c805b010c0b587930e561d5c007802d02260b14409402d8206005c090802d021f095c911402d8206003c0b587930eae) (q (ReplayFast.packedGroup 6 0x44011800f084a0c840388421006e00e42d680cb015a15e419a806c8073005400d85230482166c3b887730ea61eac01c810b0f1e02d407680bd10f900e607282c9132500de00d8015023a03d430f9416801f0034af382ef0492132c007825900cd003e306860b0996062c0c681d1113a3ac408a80a70cce003c214402386560e9a008c2ef099616ac05780771b420782006c003001a004401d82ea80230044006947b018d0046011800d0012005400d85b1002201a41cb95190e8e03643b880130ea61cb4086804727ea0b14af94011803616c4004801509b20bbc120924f15b900360068043004600240b38011001a025401c801500d200dc00980f30c9a006a01bc069008e017c00d400d8012005401b800d0e861dcc02280110091011602292228093031c800801a801b00dc0b3800d003500de26c801102ce00dc0098023016a01248519022806f00440b38009002a008c26c80c525621d0c3a287730f5a006c03780cb0e7249d432a401182ce2264048808d0076002400a801b0a4600343a1877324e64bca006c397249248f4aa480d90026011a004d4c1001a0024af38003006e1fd400d8055023a03d4008808c80ab023400d8113072e05d4079809d018d00de001800d0012579c00d94c100aa00da02cc5b100b1015604680592a3205d405f403780060034004801b2982047407a808d0a521e7c02a803680130024032800d010a018a032c6092431018e17b95e71ff9002645b80630aa651ec17b817900fe581c0044011872e0154008946280c704742d4947b02f2581c9ce40378112004c05f402d821e0054043803703e20494031810f002a008c09080bb0059018e00a947b05ee07d40b3816f000602ac03e4037810e072424d80a2804f009c17b8082804f009c03285a9006e3b5c03180b3297a01942d480371dae009c03180b31b7629c418882491d8e0bac0d780c880c707540e68dbb01c6091c1744037804e581c911947b03aa091c6c0402780ca009c05c80cf22b603540dc80f90262000c5c694db01020384969801b07ae13ec07a85cb1c5237d468880d71c2a0d0c03183a70466388c1cb803681af0ecc8e890af1f9502e606a80650b5258a4304852f0aa222a46b3406380ca2e342d480f9004e03d42e591bd000638d400d8135074e3de41cb806280cb02e403280f90d7a009c07a85cb1c6a02543c68ef2805302ec014406581f2019205cc05102210116022801a8167038c17c954d05d1009e0cc80b3004e040a059c0e90396122c05980b9096e0052065c5b100dd009e26384b10a3a032c08f93d50c1a182c0be829d09620d4c9808d7503aa073401380871f7a1b22065c1d3023e073418393d51f220baa05ec589024254640174059818e03e402c40a38b12010a04ac1fd0029021610680bc8107033c0c8407f9cd217d2039c4910105016ea8c800280ab14a41cb957d290e52a2024c06f1a72006a01dc03b00aa226471b80f080772264078803b05de0124042807e8093226402481f90036003400a800300b6059c089808d00bf105c764405b80760bba024c091009100ee006801500360904179803b023a187c02d403b8076169404a82af00be39ea036c2c901c9016e429811c80772264078801b001a005412480950482015401d82f31132169402d8269014639ec2f885ad0b8e506c08e87730196000c3d5917080b70954105805b01fd017e2e385ea80ab169403c8048807706ac01d82a7113201ca01dc0d70076012644c80f08077169401d828b02723dbc024800d024500ee938806d035622642d2812b03be4d9407e81011132003471b8129011a21e400d85d70ede000c01d81050c5e368c02f805506bd00ee7a78f551a9236ac1cc83970076060a095c06d0356226484a412984460a32091c177235901b62d2806d00fd00fe00a876d007e2f22022c52304824bca00dc01b00890016002842e81df001407740ad800a02b203ec00500f904860028f5c802b001400a40b7800a02da043c005010d02060028080823b00141914119800a2a3a089c0051655044600289c2821f001472c410d800a3d32085c0051d69041600294768207001488140f5800a35ba079c0052a0503c600289d681db00145d540e7800a2fea06cc00517cd032e0028b4e818f00145b140c5800a2db205ac00516f102360028b1a80df00145ce4069800a2e2a032c005135d018e00289e080b300145134045800a2d82021c005151900f60028ab4807300146144037800a2972017c00514ed00b60028a4e805300144f8401d800a2f4a00dc005144a0014043947b02ce0bdc001801b01f2032c6138c3d003a004c5e880e703b610045cd401d800a000c61e88e117f203cc5439215037e06f42db85b90451006e0028b06802f169c1a380c680231364023400f86ee0e3a002c0050052003c021802c801f00a40078011099e001445b81f48023000c007802d000a004400e8899004200da008c00f005a00a4911947b05ee2094aaa925705c2182401e80f4801f00140168029001e004400b863102d61e4c3cc87910f3619947ca86a5005e00e491182f70482010c2e592e3003604c446e80471e46383c6fa806900b2011447785e30bc2127c11783ff027e059202cd05500b1010e0f9878a803700b491195e705ee51ec01c802f000a00a4971801b1bba182471c401b8c62) (ReplayFast.packedGroup 6 0x16c400e848d00f602641978039115e00f2009c06901d6013c0098002803300240114013aa3200f2008c0090046004c04880108027003c004801300be002c00e803b007a16241b1877f0032005401a4019aa8e00ca009c009006d004601c8009801e0024092801c801b122c03040098026003c00f801d0056003400c82f300ee004400187e110fe45c400480288033000cac18018801b003c00e800d009a01ba015c00f003e007400b804f00ea188426e88930b7216dc3a78073032e015a00fc065001e0074013801f00c600ac01f80bb0b12012c04b80308057007c03194c1009600c402d801b802e013a003c5bb005e16ec2e085b30b8616b402f80150056018400f80370916006c02c804f003a5084003804d8e520bcc39e801880570054000800f002e528c030801d009e122c03e802b26da1cbc3ad808b00a500ae000801d0c3e00ec01e85210afe45fc161802a800f013439a88bd112603dc0ca8151000d01f601f8035009614842bf812680230b2400840778596004203ac04f24220072015c521009e00d400e84150c021e1c19a92630b4600f2000c02b000100360068a1080e3003475b406f801a236a036c00d106101a6256800080cf4a7c0004065801a2aaa031c00d1399018680a800080bf18a4000405d8c4a000202cc4b5000101560068b4880a700345a94051801a2742027c00d017d012e0068b108093003458a4047801a2c4a022c00d139d010e0068b54807f00345a3403d801a24ba01dc00d127100e600688ec806f003449e4035801a24da019c00d127500c60068b4a805f0034525402d801a2d42014c00d16b5009e0068a44804b00345564023801a2462010c00d155d007e0068b4c803b0034044401b895e000200cc2eb02ce042200bd01d00010056a718000802753fc0004011826e0002007d25b000100369be800080130004257862a800b453c000c005000200440884005801203c2000d37d00260034000800d00264df4007801b24460904a3d8899010e040c00f8173036606bc0028019002a1d240114015abce007c0099223049214ac7634005a6fa003c00995e724460084129801f00ce003412482411132134c002852b2a86005c00e8428800b00540028024804351ec9be800f003e2e84803401fa6fa003c00680130c5a000c0988103010e006c9118247048251ec0b382f71132007c08b811b02e20b8416e9543013e028400a80270622008400c911f0045008601980211fb213d4a354027802a021c44c809b1fd6329c413802d003201f2006d37d001e0034009862d05ee488ca3d91551c96009c6e5812d02e62e8402e804f01be06cc188825300ce1114220804b0715009e17b80130c5a00342fa947b22aa4df40078027000622643d880152446091c0b380291f2205cc03080db003e00bc9ea8021803613bc079802104d216ac01a83a7072e04647bb4021810e44b4010402f810e226404d8feb0232209a014c00d1132006c0b380df0366069c188825300ce46f426680f3006a0e941cb8e211dd5009e9be80130f62003c0834021816e1a7a009d37d11320bdc91180f50b96003c00d824128f6059c001802725c6004c00680208027040c09880130c5e034417081af02e500860798ae1004200d2009c1c7097238ba000c01324462b1c12a825704920004a3d95e70c5a040c0988029041614acaa180a9019a034c0e384b9020a38aa014c013000251ec00f8ba12c0d009600a801b005a02dc3b64023802a008c2d880cb005201d2011c0150a46506c01f8771021e1d4c39692f501ce00bc05a8589103d00761ad80a880270004078400d80260074254800c803b12a4009809302210036088800d00020054052848b039600f2008c001007a003e0008051001a01e400085a1011e0052006c00103e9002601e80018036003c008800d05ce000c0588023002618bc0008009003a105c0184001899603e405885ab015e4c640008fc518ce0ea2004c00d01f2008c0098009002a148c007800302ce16c401283972afa044a012c00d01f20232011c02300220bcc007800302ce5472011c00d01f202fa008c00d01f20094009800300460094174800d0026003c00181670162002400a82410036148c00c80110eea1dcc3a287ab1f3a02d43c7806e806b02d40659214804b000c00680f900360094018c009002a148c007800302ce003407c80b102260164171957d01f60232012c4170111003e00782ea8047106c05f400f801a0064006800f004a002400a80f90036148c05884d50006579c011841305de090412480110f721dd4077874514920232011c00d001e0094004801501f2006c29180b109aa0bcc00195e70046245401882410022021c3b887730e5a1eac01a85f70ca500d607781250b1e0232012d5e70996335c3318da103a2144473d83f30715008e00680b10012003c26a82f3002a006c06182ef01ea090456e400f801a579c007802313d200c4012803500a500c601880528047000c00684cb0162002400a80230b5602bc0c681e12612047c19795bb072a2454120801b241e1dc43a9872d265657cc0874023801a03e40118113001a002407c8015066a0232011c00d01f2002400180b1002a0bbc120801b0a4600443b887530e5a4aac16295f3011100462cd92f30195003e00d82ef0482183430582f3000600340588009002a))) (q (ReplayFast.packedGroup 3 0x940078007005a014c00e805d001a0494022800f0b4a00740018397205201e401f4007801e001c005801d0002017c01d81250022010c2d28003001a407c3958015002e00fc931804e801700040128007801e0074003800b0a420b0c04580030eb6187c20b8784800f002c2bf81fd1462148404587550eba1d7c39886e9058e17fc21d833306721e9c3b1861f000e193c2ae801b0032105446b401b857e106432f40198f4e1d8c003864f0aba157c1f3806b042603741b3400b8016049402f8007002e00540078075004d004e01280910089000600080088023175c004c0190012004401b85a90066004c01a801b001e) (q (ReplayFast.packedGroup 2 0x304001c0110012003c00b804f0016003400e8007002616940018015000a01240208054800b003c00b804f003a00142458ff30e521cac39e92630096543c0184015801e005c027800b001a007419a804b24c61caca10803c802701b4006c00700ce00a400680b1004100360038050801700ec0048013008e) (ReplayFast.packedGroup 1 0x10006001c0048005001e528c00b80670b5a01c403a8062800f001c02880058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38039 : (runProg 6 (evenMask 217) (s38039,get4 s38039 0) p38039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4152 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,(R (R Z5029 u14 14) u109 109),Z897,Z897⟩,⟨Z2044,(R (R Z5819 u109 109) u117 117),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7129 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4573 u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u71 Z1158 71),(R (R Z5169 u84 84) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2237,(R Z6150 u104 104),Z2237,Z2237⟩,⟨Z3380,(R Z7283 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5304 u22 22),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2463,(R Z6710 u116 116),Z2463,Z2463⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z689,(R (R Z4885 u76 76) u117 117),Z689,Z689⟩,⟨(R u100 Z1846 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2671,(R Z6907 u28 28),Z2671,Z2671⟩,⟨Z3829,(R Z7847 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4216 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),(R Z5049 u14 14),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2117 121),Z5844,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7160,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4624 u109 109),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1207 u32 32),(R Z5190 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u36 36),Z6358,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3428,(R Z7409 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4776 u22 22) u76 76) u109 109),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1694 65),(R Z5610 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z6791 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R Z7685 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4911 u14 14) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1919 u109 109),Z5754,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2809 126),Z6988,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4432 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5118 u32 32) u84 84),Z1023,Z1023⟩,⟨Z2169,Z5958,Z2169,Z2169⟩,⟨(R Z3121 u116 116),Z7184,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4659 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5266 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6486 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z7475,Z3498,Z3498⟩⟩,⟨⟨Z515,(R Z4849 u76 76),Z515,Z515⟩,⟨(R u100 Z1740 100),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6837 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3737,(R Z7745 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4934 u14 14) u22 22),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨(R u63 Z2842 63),Z7038,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z3997 u32 32) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4524 u109 109),Z87,Z87⟩,⟨(R Z1123 u94 94),(R (R Z5149 u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨Z3326,Z7242,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R Z4713 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5285 u22 22) u109 109),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u63 Z2411 63),(R Z6566 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3563,(R Z7520 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z561,(R Z4866 u76 76),Z561,Z561⟩,⟨Z1765,(R (R Z5648 u32 32) u117 117),Z1765,Z1765⟩,⟨Z2651,Z6886,Z2651,Z2651⟩,⟨Z3784,(R (R Z7768 u28 28) u116 116),Z3784,Z3784⟩⟩,⟨⟨(R Z810 u76 76),(R Z5010 u14 14),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1990 7),Z5797,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7080 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4170 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z5033 u14 14) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2052 u36 36),(R Z5825 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2955 121),(R Z7134 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4583,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,Z6174,Z2241,Z2241⟩,⟨Z3386,(R Z7290 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R Z4759 u76 76) u84 84),Z387,Z387⟩,⟨Z1640,(R Z5310 u22 22),Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,(R Z7594 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4890 u76 76) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5735,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2679,Z6913,Z2679,Z2679⟩,⟨Z3837,(R Z7852 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4227 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R (R (R Z5060 u22 22) u32 32) u84 84),Z971,Z971⟩,⟨(R Z2131 u109 109),Z5850,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7166 u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z290,(R (R Z4634 u109 109) u117 117),Z290,Z290⟩,⟨Z1217,(R (R (R Z5239 u22 22) u32 32) u109 109),Z1217,Z1217⟩,⟨Z2271,Z6374,Z2271,Z2271⟩,⟨Z3443,(R Z7434 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z473,(R (R (R Z4780 u22 22) u76 76) u117 117),Z473,Z473⟩,⟨(R u65 Z1701 65),(R Z5614 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6801 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R (R Z7695 u28 28) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4916 u14 14) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5758,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),(R Z6997 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4439 u32 32) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),(R (R Z5122 u32 32) u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z7193,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1372 91),(R Z5271 u22 22),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2388 126),(R Z6514 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,(R Z7484 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z531 91),(R Z4853 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1746,(R Z5633 u32 32),Z1746,Z1746⟩,⟨(R Z2607 u116 116),(R Z6845 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,(R Z7753 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z787,(R (R Z4982 u14 14) u32 32),Z787,Z787⟩,⟨Z1969,(R Z5779 u117 117),Z1969,Z1969⟩,⟨Z2858,Z7044,Z2858,Z2858⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5153 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨Z3341,(R Z7253 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5289 u22 22) u109 109),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2423,(R Z6634 u104 104),Z2423,Z2423⟩,⟨Z3570,(R (R Z7529 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4871 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1788 u36 36),(R Z5713 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2657,Z6890,Z2657,Z2657⟩,⟨Z3799,(R Z7826 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u1 Z823 1),(R Z5015 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z5802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2908,Z7089,Z2908,Z2908⟩,(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4178 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5038 u14 14) u117 117),Z917,Z917⟩,⟨(R Z2056 u36 36),(R Z5830 u109 109),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7146,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4594,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R Z6226 u116 116),Z2246,Z2246⟩,⟨Z3413,(R Z7302 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4763 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5601 u32 32),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z6747,Z2487,Z2487⟩,⟨Z3665,(R (R Z7625 u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z705,(R Z4895 u76 76),Z705,Z705⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5741,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2689 u36 36),Z6940,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4239 u22 22) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,(R (R Z5066 u22 22) u84 84),Z977,Z977⟩,⟨Z2145,(R Z5857 u117 117),Z2145,Z2145⟩,⟨Z3071,(R Z7170 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z294,(R Z4643 u109 109),Z294,Z294⟩,⟨Z1228,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1228,Z1228⟩,⟨(R u100 Z2279 100),(R Z6394 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3449,(R Z7450 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4828 u32 32) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1718,(R Z5619 u32 32),Z1718,Z1718⟩,⟨(R u121 Z2547 121),Z6807,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7727,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R (R Z5764 u109 109) u117 117),Z1931,Z1931⟩,⟨(R u63 Z2827 63),Z7021,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4447 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5138 u84 84),Z1105,Z1105⟩,⟨Z2187,(R Z5990 u28 28),Z2187,Z2187⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7198,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4683,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1376 91),(R Z5275 u22 22),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2394 126),(R Z6534 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z547,(R Z4857 u76 76),Z547,Z547⟩,⟨(R u100 Z1752 100),(R Z5638 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2612 u116 116),(R (R Z6876 u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3762,(R (R Z7757 u28 28) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z799,(R (R Z4986 u14 14) u32 32),Z799,Z799⟩,⟨(R Z1974 u104 104),(R Z5784 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7054,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4555,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5159 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2226,Z6098,Z2226,Z2226⟩,⟨Z3355,Z7259,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4742 u14 14) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5294 u22 22) u117 117),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2449 u109 109),(R Z6674 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,(R Z7564 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4876 u76 76) u109 109),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u100 Z1792 100),Z5719,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2661 u116 116),Z6894,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,(R Z7832 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z849 65),(R Z5019 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R Z5807 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7097 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4203 u22 22) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5044 u14 14),Z940,Z940⟩,⟨(R u57 Z2093 57),Z5838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7153 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z247,Z4610,Z247,Z247⟩,⟨Z1201,(R Z5184 u84 84),Z1201,Z1201⟩,⟨Z2254,Z6318,Z2254,Z2254⟩,⟨Z3422,(R Z7358 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),(R Z5605 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6779,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3675,(R Z7632 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),(R Z4901 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1885,(R Z5747 u117 117),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6957 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨Z35,(R Z4248 u22 22),Z35,Z35⟩,⟨Z986,(R (R Z5070 u22 22) u84 84),Z986,Z986⟩,⟨(R Z2160 u58 58),(R Z5864 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7177,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4651,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1233 u84 84),(R (R Z5260 u22 22) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2291 u76 76),(R Z6430 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3472,(R Z7469 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z493,(R (R Z4832 u32 32) u76 76),Z493,Z493⟩,⟨Z1732,(R Z5623 u32 32),Z1732,Z1732⟩,⟨Z2576,(R Z6816 u116 116),Z2576,Z2576⟩,⟨Z3727,(R Z7737 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4930 u14 14) u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5769,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2834 63),(R Z7025 u116 116),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4459 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R (R Z5144 u84 84) u117 117),Z1112,Z1112⟩,⟨Z2196,(R Z6022 u116 116),Z2196,Z2196⟩,⟨Z3318,(R Z7213 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5280 u22 22),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u63 Z2404 63),(R (R Z6550 u28 28) u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3546,Z7500,Z3546,Z3546⟩⟩,⟨⟨Z553,(R Z4862 u76 76),Z553,Z553⟩,⟨Z1756,(R (R Z5643 u32 32) u117 117),Z1756,Z1756⟩,⟨Z2623,Z6882,Z2623,Z2623⟩,⟨Z3778,(R Z7763 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z806 u76 76),(R Z5002 u14 14),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1981 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7075,Z2884,Z2884⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨Z158,Z4566,Z158,Z158⟩,⟨(R u7 Z1145 7),(R (R Z5165 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,Z6118,Z2233,Z2233⟩,⟨Z3373,Z7275,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4746 u14 14) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1581 93),(R (R Z5299 u22 22) u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6694 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3635,Z7585,Z3635,Z3635⟩⟩,⟨⟨Z682,(R (R Z4880 u76 76) u109 109),Z682,Z682⟩,⟨(R u100 Z1797 100),Z5723,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,⟨Z3824,(R Z7842 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z864,(R Z5024 u14 14),Z864,Z864⟩,⟨(R Z2024 u104 104),(R Z5812 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7118 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4145 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4161 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5030 u14 14) u109 109),Z909,Z909⟩,⟨Z2045,(R Z5820 u109 109),Z2045,Z2045⟩,⟨(R u121 Z2949 121),(R Z7131 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4575 u117 117),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1161 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨Z3382,(R (R Z7285 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5305 u22 22),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z691,(R Z4886 u76 76),Z691,Z691⟩,⟨(R u100 Z1848 100),(R Z5730 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2673,Z6908,Z2673,Z2673⟩,⟨Z3830,(R (R Z7848 u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4218 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R (R Z5051 u14 14) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7162,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R Z4627 u109 109),Z287,Z287⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5236 u22 22) u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2267 u36 36),(R Z6362 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4777 u22 22) u76 76),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1695 65),(R Z5611 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6793,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3692,(R (R Z7692 u28 28) u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),Z5755,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2812 126),(R Z6993 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4434 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5119 u32 32) u84 84) u109 109),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7186 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4662,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5268 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6494 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,(R Z7479 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z517 u27 27),(R Z4850 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u100 Z1741 100),(R (R Z5629 u32 32) u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6838,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3738,(R (R Z7746 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4935 u14 14) u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1959,(R Z5775 u117 117),Z1959,Z1959⟩,⟨(R u63 Z2843 63),Z7039,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨⟨Z88,Z4531,Z88,Z88⟩,⟨(R Z1124 u94 94),(R Z5150 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2217,Z6058,Z2217,Z2217⟩,⟨Z3328,Z7245,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z333 71),(R Z4715 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1427 91),(R (R Z5286 u22 22) u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u63 Z2413 63),(R Z6594 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3564,Z7521,Z3564,Z3564⟩⟩,⟨⟨Z564,(R (R Z4868 u76 76) u109 109),Z564,Z564⟩,⟨Z1779,(R Z5650 u32 32),Z1779,Z1779⟩,⟨Z2652,Z6887,Z2652,Z2652⟩,⟨Z3786,(R Z7817 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z811,(R Z5012 u14 14),Z811,Z811⟩,⟨(R u7 Z1992 7),(R Z5798 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7085 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4097 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4171 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5034 u14 14) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2053 u36 36),(R Z5826 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2956 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4584,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5175 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨Z3388,Z7291,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1649,(R Z5598 u32 32),Z1649,Z1649⟩,⟨(R (R Z2480 u46 46) u64 64),Z6741,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R (R Z7595 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z702 u94 94),(R Z4891 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5736,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2681,(R Z6915 u116 116),Z2681,Z2681⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4230 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5062 u22 22) u84 84),Z973,Z973⟩,⟨Z2136,(R Z5853 u117 117),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z7167,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z291,(R (R Z4635 u109 109) u117 117),Z291,Z291⟩,⟨Z1222,(R (R Z5240 u22 22) u32 32),Z1222,Z1222⟩,⟨(R u100 Z2273 100),(R Z6382 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩,⟨⟨Z484,(R (R Z4781 u22 22) u76 76),Z484,Z484⟩,⟨(R u65 Z1703 65),(R Z5615 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6803,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7714,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z6998 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4442 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2183,Z5978,Z2183,Z2183⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7195,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1373 91),(R Z5272 u22 22),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2390 126),Z6518,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,Z7485,Z3506,Z3506⟩⟩,⟨⟨(R u91 Z535 91),(R Z4854 u76 76),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u100 Z1749 100),(R (R Z5634 u32 32) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2608 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3758,(R (R Z7754 u28 28) u104 104),Z3758,Z3758⟩⟩,⟨⟨Z788,(R (R (R Z4983 u14 14) u32 32) u109 109),Z788,Z788⟩,⟨(R Z1971 u104 104),Z5780,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7048 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4543,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z5154 u84 84),Z1129,Z1129⟩,⟨Z2223,(R Z6082 u104 104),Z2223,Z2223⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5290 u22 22) u109 109),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2432,(R Z6646 u116 116),Z2432,Z2432⟩,⟨Z3609,Z7554,Z3609,Z3609⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4872 u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1789 u36 36),Z5714,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩,⟨Z3800,(R Z7828 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z840 65),(R Z5016 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z5803 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7090 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4111 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4179 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R Z5039 u14 14),Z921,Z921⟩,⟨Z2083,(R (R Z5832 u109 109) u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4603,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5180 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z6254 u28 28),Z2248,Z2248⟩,⟨Z3415,(R Z7322 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5602 u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2493,(R Z6754 u28 28),Z2493,Z2493⟩,⟨Z3670,(R Z7626 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z707 7),(R Z4896 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5743 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2691 u36 36),Z6942,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4243 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z5067 u22 22) u84 84),Z980,Z980⟩,⟨Z2151,(R Z5858 u117 117),Z2151,Z2151⟩,⟨(R (R Z3092 u58 58) u64 64),Z7171,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z295,(R Z4644 u109 109),Z295,Z295⟩,⟨(R Z1229 u84 84),(R (R Z5244 u22 22) u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2280,Z6402,Z2280,Z2280⟩,⟨Z3469,(R (R Z7451 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4829 u32 32) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1720,(R Z5620 u32 32),Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z6808 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z7728 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4927 u14 14) u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1937,(R Z5765 u109 109),Z1937,Z1937⟩,⟨(R u63 Z2830 63),(R Z7022 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4450 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R (R Z5140 u84 84) u109 109),Z1106,Z1106⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7199,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1377 91),(R (R Z5277 u22 22) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2396 u109 109),(R Z6538 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3521,(R Z7496 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z548,(R Z4859 u76 76),Z548,Z548⟩,⟨(R u100 Z1753 100),(R (R Z5639 u32 32) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2613,Z6878,Z2613,Z2613⟩,⟨Z3763,(R (R Z7759 u28 28) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z800,(R (R (R Z4987 u14 14) u32 32) u117 117),Z800,Z800⟩,⟨Z1975,Z5786,Z1975,Z1975⟩,⟨(R Z2876 u127 127),(R Z7063 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4561,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5160 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2228,Z6102,Z2228,Z2228⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4743 u14 14) u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z5295 u22 22),Z1553,Z1553⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z6682 u104 104) u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3620,(R Z7566 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4877 u76 76) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1793 100),Z5720,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2662 u116 116),Z6895,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,(R (R Z7835 u104 104) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5021 u14 14) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),Z5808,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7105 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4137 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4211 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u27 27),(R Z5045 u14 14),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u57 Z2095 57),(R Z5839 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7156 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4614,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5185 u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2255,(R Z6330 u104 104),Z2255,Z2255⟩,⟨Z3424,(R (R Z7360 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4773 u22 22) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z5606 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6780,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3677,(R (R Z7650 u28 28) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R Z5748 u117 117),Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4429 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5071 u22 22) u84 84),Z989,Z989⟩,⟨(R (R Z2161 u46 46) u58 58),Z5866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7178 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1234 u84 84),(R Z5261 u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2310,(R Z6442 u116 116),Z2310,Z2310⟩,⟨Z3475,(R Z7472 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z497,(R (R (R Z4834 u32 32) u76 76) u117 117),Z497,Z497⟩,⟨(R Z1734 u36 36),(R (R Z5625 u32 32) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6817,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3732,(R (R Z7739 u28 28) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z758,(R (R Z4931 u14 14) u22 22),Z758,Z758⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5770 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 Z2836 63),(R (R Z7029 u104 104) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4462 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5145 u84 84),Z1114,Z1114⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),Z4703,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5281 u22 22) u117 117),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2405,(R Z6554 u28 28),Z2405,Z2405⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩,⟨⟨Z555,(R Z4863 u76 76),Z555,Z555⟩,⟨Z1757,(R Z5644 u32 32),Z1757,Z1757⟩,⟨Z2632,(R Z6883 u116 116),Z2632,Z2632⟩,⟨Z3780,(R (R Z7764 u28 28) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z807 u76 76),(R Z5005 u14 14),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1984 7),(R Z5793 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,Z7076,Z2885,Z2885⟩,(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨⟨Z162,Z4567,Z162,Z162⟩,⟨(R u7 Z1146 7),(R (R Z5166 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,Z6126,Z2234,Z2234⟩,⟨Z3375,(R Z7276 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1582 93),(R Z5300 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2454,Z6698,Z2454,Z2454⟩,⟨Z3637,(R Z7586 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z683,(R (R Z4881 u76 76) u109 109),Z683,Z683⟩,⟨(R u100 Z1799 100),(R Z5725 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2667,(R Z6899 u116 116),Z2667,Z2667⟩,⟨Z3825,(R (R Z7844 u104 104) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5025 u14 14) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2032,Z5814,Z2032,Z2032⟩,⟨(R u57 Z2945 57),Z7121,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4162 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5031 u14 14) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2046,(R Z5821 u109 109),Z2046,Z2046⟩,⟨(R u121 Z2951 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4579,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z5172 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2239,(R Z6162 u116 116),Z2239,Z2239⟩,⟨Z3384,Z7287,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4757 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1637,(R (R Z5307 u22 22) u117 117),Z1637,Z1637⟩,⟨(R (R Z2475 u46 46) u64 64),Z6731,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R (R Z7592 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z693,(R Z4887 u76 76),Z693,Z693⟩,⟨(R u100 Z1853 100),Z5732,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2675,Z6911,Z2675,Z2675⟩,⟨Z3833,(R Z7849 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4223 u22 22) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R (R Z5052 u14 14) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 Z2123 121),(R Z5847 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),(R Z7163 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z288,(R Z4630 u109 109),Z288,Z288⟩,⟨Z1210,(R (R Z5237 u22 22) u32 32),Z1210,Z1210⟩,⟨Z2269,Z6366,Z2269,Z2269⟩,⟨Z3437,Z7420,Z3437,Z3437⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4778 u22 22) u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1698 65),(R Z5612 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z6795,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3694,(R Z7693 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4914 u14 14) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5756,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),(R Z6995 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4437 u32 32) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u29 29),(R (R Z5120 u32 32) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2175,Z5966,Z2175,Z2175⟩,⟨(R u126 Z3204 126),Z7191,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5269 u22 22) u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2321 u61 61),Z6502,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,(R (R Z7481 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4851 u76 76) u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1743,(R (R Z5630 u32 32) u109 109),Z1743,Z1743⟩,⟨Z2596,(R Z6841 u28 28),Z2596,Z2596⟩,⟨Z3739,(R Z7751 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4980 u14 14) u32 32),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1960,Z5776,Z1960,Z1960⟩,⟨Z2848,Z7040,Z2848,Z2848⟩,(R (R Z3999 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4535,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5151 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,(R Z6062 u28 28),Z2219,Z2219⟩,⟨Z3335,(R Z7246 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5287 u22 22) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2415 63),(R Z6610 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3568,(R Z7527 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z572 u28 28),(R Z4869 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1782,(R Z5709 u109 109),Z1782,Z1782⟩,⟨Z2655,Z6888,Z2655,Z2655⟩,⟨Z3787,Z7819,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5013 u14 14) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7087,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4173 u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R Z5036 u14 14),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2054,(R (R Z5828 u109 109) u117 117),Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z7143 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4590 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5176 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,(R Z6194 u28 28),Z2243,Z2243⟩,⟨Z3390,(R Z7292 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4761 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5599 u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2481,Z6745,Z2481,Z2481⟩,⟨Z3661,(R Z7596 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),(R Z4892 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5739 u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2684,Z6926,Z2684,Z2684⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4231 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R (R Z5063 u22 22) u84 84),Z974,Z974⟩,⟨Z2138,Z5854,Z2138,Z2138⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7168 u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z292,(R (R Z4636 u109 109) u117 117),Z292,Z292⟩,⟨Z1223,(R (R Z5241 u22 22) u32 32),Z1223,Z1223⟩,⟨Z2274,Z6386,Z2274,Z2274⟩,⟨Z3446,Z7440,Z3446,Z3446⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4782 u22 22) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5617 u32 32) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6804 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7719,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4918 u14 14) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1925,(R Z5761 u109 109),Z1925,Z1925⟩,⟨Z2825,(R (R Z6999 u28 28) u116 116),Z2825,Z2825⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4443 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R (R Z5124 u32 32) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2185,Z5982,Z2185,Z2185⟩,⟨(R u63 Z3231 63),Z7196,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4675,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1374 91),(R (R Z5273 u22 22) u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2391 126),(R Z6526 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3512,(R Z7486 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4855 u76 76) u117 117),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u100 Z1750 100),(R Z5635 u32 32),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2610 u116 116),(R Z6861 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3759,(R Z7755 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z794,(R (R Z4984 u14 14) u32 32),Z794,Z794⟩,⟨(R Z1972 u104 104),Z5781,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7050,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4553,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z6090,Z2224,Z2224⟩,⟨Z3352,(R (R Z7255 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5292 u22 22),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2434,(R Z6654 u104 104),Z2434,Z2434⟩,⟨Z3610,(R Z7555 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u93 Z628 93),(R Z4873 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1790 u36 36),Z5715,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2659,Z6892,Z2659,Z2659⟩,⟨Z3801,(R Z7830 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5017 u14 14) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z5804,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7092,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4182 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R Z5040 u14 14),Z924,Z924⟩,⟨(R u57 Z2086 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7151,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4606 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨Z2249,Z6294,Z2249,Z2249⟩,⟨Z3417,Z7337,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4765 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z5603 u32 32),Z1659,Z1659⟩,⟨(R (R Z2501 u104 104) u128 128),Z6761,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3671,Z7627,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4898 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨Z2732,Z6947,Z2732,Z2732⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4246 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R (R Z5068 u22 22) u84 84),Z982,Z982⟩,⟨(R (R Z2157 u46 46) u58 58),Z5860,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7172 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z296,Z4649,Z296,Z296⟩,⟨(R Z1230 u84 84),(R (R Z5245 u22 22) u32 32),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u100 Z2282 100),Z6406,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3470,(R Z7466 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4830 u32 32) u76 76) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1729,(R (R Z5621 u32 32) u117 117),Z1729,Z1729⟩,⟨(R Z2556 u117 117),(R Z6813 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,Z7729,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4928 u14 14) u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5766 u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2832,Z7023,Z2832,Z2832⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4451 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5142 u84 84),Z1108,Z1108⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7200 u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4695 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1384 91),(R Z5278 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z6542 u28 28),Z2401,Z2401⟩,⟨Z3524,Z7498,Z3524,Z3524⟩⟩,⟨⟨Z550,(R (R Z4860 u76 76) u109 109),Z550,Z550⟩,⟨(R u100 Z1754 100),(R Z5640 u32 32),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2619,(R Z6879 u116 116),Z2619,Z2619⟩,⟨Z3775,(R (R Z7760 u28 28) u104 104),Z3775,Z3775⟩⟩,⟨⟨Z804,(R (R Z4988 u14 14) u32 32),Z804,Z804⟩,⟨(R Z1976 u104 104),(R Z5790 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7069,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨Z141,Z4562,Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5162 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,Z6110,Z2230,Z2230⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4744 u14 14) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u32 32),(R Z5296 u22 22),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6686 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3632,(R Z7568 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z679,(R (R Z4878 u76 76) u109 109),Z679,Z679⟩,⟨(R u100 Z1794 100),(R Z5721 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2663 u116 116),(R Z6896 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,(R Z7838 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z856 65),(R Z5022 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),Z5809,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7106,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4214 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R (R Z5047 u14 14) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u57 Z2099 57),Z5840,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z7157,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4622 u109 109),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1205 u22 22),(R (R Z5187 u84 84) u117 117),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2258,(R Z6342 u116 116),Z2258,Z2258⟩,⟨Z3425,Z7398,Z3425,Z3425⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4774 u22 22) u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1689 65),(R Z5608 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6783 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3689,(R Z7676 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,Z5750,Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),Z6976,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4430 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R (R Z5116 u32 32) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5869 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7179,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4655,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5264 u22 22) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6450,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,Z7473,Z3491,Z3491⟩⟩,⟨⟨Z500,(R (R Z4835 u32 32) u76 76),Z500,Z500⟩,⟨(R Z1735 u36 36),(R (R Z5626 u32 32) u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6829 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3733,(R Z7742 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z765,(R (R Z4932 u14 14) u22 22),Z765,Z765⟩,⟨Z1955,Z5771,Z1955,Z1955⟩,⟨Z2838,(R Z7032 u116 116),Z2838,Z2838⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4463 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5146 u84 84),Z1118,Z1118⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),Z4704,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5282 u22 22),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u63 Z2407 63),(R Z6558 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3550,(R Z7512 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z557,(R (R Z4864 u76 76) u117 117),Z557,Z557⟩,⟨Z1758,(R Z5645 u32 32),Z1758,Z1758⟩,⟨Z2634,Z6884,Z2634,Z2634⟩,⟨Z3782,(R Z7765 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z808,(R Z5006 u14 14),Z808,Z808⟩,⟨(R u7 Z1986 7),(R Z5794 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R Z7077 u104 104),Z2888,Z2888⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4568,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1148 7),(R (R Z5167 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2235,(R Z6130 u28 28),Z2235,Z2235⟩,⟨Z3376,Z7279,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4748 u14 14) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1584 91),(R Z5301 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2459,(R Z6702 u116 116),Z2459,Z2459⟩,⟨Z3639,(R Z7588 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z685,(R Z4883 u76 76),Z685,Z685⟩,⟨Z1805,(R Z5726 u109 109),Z1805,Z1805⟩,⟨Z2668,Z6900,Z2668,Z2668⟩,⟨Z3826,(R Z7845 u104 104),Z3826,Z3826⟩⟩,⟨⟨(R u26 Z879 26),(R Z5026 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2033,(R Z5817 u109 109),Z2033,Z2033⟩,⟨(R u57 Z2946 57),Z7124,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4149 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4165 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5032 u14 14) u109 109) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2050,(R (R Z5824 u109 109) u117 117),Z2050,Z2050⟩,⟨(R u121 Z2952 121),(R Z7133 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z194,Z4582,Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5173 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2240,Z6166,Z2240,Z2240⟩,⟨Z3385,(R Z7288 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4758 u76 76) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1638,(R (R Z5308 u22 22) u117 117),Z1638,Z1638⟩,⟨(R (R Z2477 u46 46) u64 64),Z6733,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R Z7593 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z699 u94 94),(R Z4889 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1859 100),(R Z5734 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2677,(R Z6912 u104 104),Z2677,Z2677⟩,⟨Z3835,(R Z7851 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4226 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5054 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5848 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),(R (R Z7165 u104 104) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z289,(R Z4631 u109 109),Z289,Z289⟩,⟨Z1212,(R (R Z5238 u22 22) u32 32),Z1212,Z1212⟩,⟨(R u100 Z2270 100),Z6370,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3441,(R Z7421 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4779 u22 22) u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5613 u32 32) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2516 57),(R Z6796 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3696,(R Z7694 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4915 u14 14) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5757 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4438 u32 32) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1051 93),(R (R Z5121 u32 32) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2177,Z5970,Z2177,Z2177⟩,⟨(R u126 Z3205 126),(R Z7192 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4665,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5270 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z6506,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7483,Z3503,Z3503⟩⟩,⟨⟨(R Z519 u27 27),(R Z4852 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1744,(R Z5632 u32 32),Z1744,Z1744⟩,⟨Z2605,(R Z6844 u28 28),Z2605,Z2605⟩,⟨Z3754,(R (R Z7752 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4981 u14 14) u32 32),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨Z2857,(R Z7043 u28 28),Z2857,Z2857⟩,(R Z4013 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4537 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5152 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,Z6070,Z2220,Z2220⟩,⟨Z3337,(R Z7251 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z335 7),Z4723,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1487 93),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2417 63),(R Z6622 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3569,(R Z7528 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z599,(R Z4870 u76 76),Z599,Z599⟩,⟨(R Z1787 u36 36),Z5711,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z6889,Z2656,Z2656⟩,⟨Z3789,(R (R Z7825 u104 104) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),(R Z5014 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z5800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7088,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4177 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5037 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),(R Z5829 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7144,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4593,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z6218,Z2245,Z2245⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4762 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5600 u32 32) u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2484,(R Z6746 u116 116),Z2484,Z2484⟩,⟨Z3663,Z7615,Z3663,Z3663⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4894 u76 76) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5740,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2687 u36 36),Z6939,(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4235 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R (R (R Z5065 u22 22) u84 84) u109 109),Z976,Z976⟩,⟨Z2140,Z5855,Z2140,Z2140⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7169,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z293,(R Z4639 u109 109),Z293,Z293⟩,⟨Z1224,(R (R Z5242 u22 22) u32 32),Z1224,Z1224⟩,⟨(R u100 Z2276 100),Z6390,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3447,(R Z7449 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4827 u32 32) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1712,(R Z5618 u32 32),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6805,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z7723 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4919 u14 14) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,(R Z5762 u109 109),Z1928,Z1928⟩,⟨Z2826,Z7016,Z2826,Z2826⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4445 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5125 u32 32) u84 84),Z1103,Z1103⟩,⟨Z2186,Z5986,Z2186,Z2186⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7197 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4681,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1375 91),(R Z5274 u22 22),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2393 126),Z6530,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,Z7490,Z3517,Z3517⟩⟩,⟨⟨(R Z541 u76 76),(R Z4856 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1751 100),(R Z5636 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2611,Z6866,Z2611,Z2611⟩,⟨Z3760,(R Z7756 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z798,(R (R Z4985 u14 14) u32 32),Z798,Z798⟩,⟨(R Z1973 u104 104),(R Z5783 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2874 u117 117),(R Z7051 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4554,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5158 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2225,(R Z6094 u116 116),Z2225,Z2225⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4741 u14 14) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5293 u22 22),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6666 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3611,(R (R Z7559 u104 104) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u93 Z631 93),(R Z4874 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1791,(R Z5717 u109 109),Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6893,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,Z7831,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z847 65),(R Z5018 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z5805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7093 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4122 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4183 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R (R Z5043 u14 14) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2089 57),(R Z5835 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7152,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4607 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1189,(R (R Z5183 u84 84) u117 117),Z1189,Z1189⟩,⟨Z2252,(R Z6310 u28 28),Z2252,Z2252⟩,⟨Z3420,(R Z7354 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4766 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R (R Z5604 u32 32) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R Z6762 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3672,(R Z7630 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4899 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨Z2735,Z6953,Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4247 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R (R (R Z5069 u22 22) u84 84) u117 117),Z983,Z983⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5863 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7173,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z297,Z4650,Z297,Z297⟩,⟨(R Z1231 u84 84),(R Z5258 u22 22),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2285 100),(R Z6410 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3471,Z7468,Z3471,Z3471⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4831 u32 32) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1731,(R Z5622 u32 32),Z1731,Z1731⟩,⟨Z2560,Z6815,Z2560,Z2560⟩,⟨Z3725,(R Z7732 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5768,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2833 63),Z7024,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z3977 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4455 u32 32) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R Z5143 u84 84),Z1109,Z1109⟩,⟨Z2194,(R Z6010 u104 104),Z2194,Z2194⟩,⟨Z3317,Z7212,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),Z4699,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1386 91),(R Z5279 u22 22),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2402,(R Z6546 u28 28),Z2402,Z2402⟩,⟨Z3545,(R Z7499 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z551,(R Z4861 u76 76),Z551,Z551⟩,⟨Z1755,(R Z5641 u32 32),Z1755,Z1755⟩,⟨Z2620,(R Z6881 u116 116),Z2620,Z2620⟩,⟨Z3776,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4989 u14 14) u32 32),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1977,(R Z5791 u109 109),Z1977,Z1977⟩,⟨Z2878,(R Z7072 u28 28),Z2878,Z2878⟩,(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨⟨Z155,Z4563,Z155,Z155⟩,⟨(R u7 Z1143 7),(R Z5163 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,Z6114,Z2232,Z2232⟩,⟨Z3372,(R Z7270 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4745 u14 14) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5298 u22 22),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2452 u127 127),Z6690,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3633,(R Z7578 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z680,(R (R (R Z4879 u76 76) u109 109) u117 117),Z680,Z680⟩,⟨(R u100 Z1796 100),Z5722,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2664 u116 116),Z6897,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,(R Z7840 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R Z859 u89 89),(R Z5023 u14 14),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2023 71),(R Z5811 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z7116 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4215 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R Z5048 u14 14),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2112 121),Z5841,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7158 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4623 u109 109),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5188 u84 84) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2261,Z6350,Z2261,Z2261⟩,⟨Z3427,Z7408,Z3427,Z3427⟩⟩,⟨⟨Z440,(R (R Z4775 u22 22) u76 76),Z440,Z440⟩,⟨(R u65 Z1692 65),(R (R Z5609 u32 32) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6790,Z2507,Z2507⟩,⟨Z3690,(R Z7683 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4910 u14 14) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1898,(R Z5753 u109 109),Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),Z6985,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4431 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z995 u28 28),(R (R Z5117 u32 32) u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2166,Z5954,Z2166,Z2166⟩,⟨(R Z3120 u128 128),(R Z7183 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4658 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5265 u22 22),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3495,(R Z7474 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4836 u32 32) u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1738 u36 36),(R (R Z5627 u32 32) u109 109),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2584 u58 58),Z6836,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3735,(R (R Z7743 u28 28) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z776,(R (R (R Z4933 u14 14) u22 22) u117 117),Z776,Z776⟩,⟨Z1956,Z5772,Z1956,Z1956⟩,⟨(R u63 Z2839 63),(R Z7036 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4523 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5148 u84 84),Z1121,Z1121⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨Z3323,(R Z7236 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z331 71),(R Z4711 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5283 u22 22),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u63 Z2409 63),(R (R Z6562 u28 28) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3551,Z7519,Z3551,Z3551⟩⟩,⟨⟨Z559,(R Z4865 u76 76),Z559,Z559⟩,⟨Z1763,(R (R Z5647 u32 32) u117 117),Z1763,Z1763⟩,⟨Z2635,Z6885,Z2635,Z2635⟩,⟨Z3783,(R (R Z7766 u28 28) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5008 u14 14) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1987 7),Z5796,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,Z7079,Z2897,Z2897⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4571,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1149 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,⟨Z3378,(R Z7281 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4749 u14 14) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1585 91),(R (R Z5303 u22 22) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2461,Z6706,Z2461,Z2461⟩,⟨Z3641,(R Z7589 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z687,(R Z4884 u76 76),Z687,Z687⟩,⟨Z1817,(R Z5727 u109 109),Z1817,Z1817⟩,⟨Z2670,Z6906,Z2670,Z2670⟩,⟨Z3827,(R (R Z7846 u104 104) u116 116),Z3827,Z3827⟩⟩,⟨⟨(R Z887 u22 22),(R Z5027 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2038,(R Z5818 u109 109),Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z7127,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4150 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38039 ok38039)
