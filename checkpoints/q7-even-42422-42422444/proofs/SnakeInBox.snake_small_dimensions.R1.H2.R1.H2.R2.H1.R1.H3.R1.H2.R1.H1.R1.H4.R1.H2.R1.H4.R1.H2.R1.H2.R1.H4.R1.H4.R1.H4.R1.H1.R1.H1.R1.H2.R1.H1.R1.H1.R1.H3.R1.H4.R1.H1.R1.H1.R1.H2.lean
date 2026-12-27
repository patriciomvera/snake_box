import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37284 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 101166478606356) (lf 155653)) (node (lf 90068884532267570048622602) (lf 954848890023739420) (lf 8560199085085080240196) (lf 90068884532267570048622602)) (node (lf 981897982156300426) (lf 8043735291414593568844) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136905372803301) (lf 1130534361642156102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293082253) (lf 864785695783780396) (lf 1044931877552914454) (lf 95118293082253)) (node (lf 132504104607889) (lf 8412634126500250615852) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134419) (lf 1117010363385987158) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 999883785980035080) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972860937) (lf 963882479503720524) (lf 7969849211738563002400) (lf 5972860937)) (node (lf 96111964126363120197550110) (lf 8855401025763917086774) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961290) (lf 1130500272888872972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 999906875724562440) (lf 1007707) (lf 1007707))) (node (node (lf 106113677910173) (lf 6715389547731715719196) (lf 8781695105466144456742) (lf 106113677910173)) (node (lf 117111747289221) (lf 109964048269376) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 1130500274499485732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211553) (lf 7453250294686092181516) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3441009) (lf 972885277557686292) (lf 1204363)) (node (lf 130304007577771) (lf 1080949679992946716) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906480325) (lf 8486529206778466173004) (lf 15906480325) (lf 15906480325)) (node (lf 109412288176133265261609002) (lf 765688905285599240) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433745) (lf 900819990360948790) (lf 972888576092618774) (lf 1433745)) (node (lf 1507506) (lf 8486484153190006341676) (lf 1507506) (lf 1507506)) (node (lf 118761551708356) (lf 1080989262411546724) (lf 118761551708356) (lf 118761551708356)) (node (lf 679987) (lf 855774093314916360) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 14228217940) (lf 7969741127546529169444) (lf 120407060603027)) (node (lf 1441187619047702576) (lf 900825483422728250) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853197) (lf 138001997414420) (lf 14832853197) (lf 14832853197)) (node (lf 17249018097) (lf 76967290503180) (lf 17249018097) (lf 17249018097))) (node (node (lf 15235063971) (lf 7822239228152575868956) (lf 8560181056392919564330) (lf 15235063971)) (node (lf 127007083520195) (lf 117660629778496) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062977070777794724) (lf 1130534359494672422) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408183) (lf 84664140349460) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 738675003700232214) (lf 13221601413)) (node (lf 3154468903) (lf 864785690750566444) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 963886875604074580) (lf 1827023) (lf 1827023)) (node (lf 15906676941) (lf 96760244633608) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 112159514787898) (lf 828752501724708890) (lf 2214731785)) (node (lf 101717107957927) (lf 136350985551916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101266) (lf 138000521404464) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023543) (lf 792726996127137800) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 119856096428122) (lf 8560181053094384680996) (lf 33537050976269)) (node (lf 1153027619828400288) (lf 981896874993221690) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14967038111) (lf 138004279394326) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 792710503452557324) (lf 3482023) (lf 3482023))) (node (node (lf 1026915284114751620) (lf 10469457948) (lf 8560181059691454447664) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 8855355999663247949896) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 1130514568956166192) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522881) (lf 765696601867108372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 954848892238331932) (lf 765702099425329174) (lf 221195)) (node (lf 8781505959783715651750) (lf 8486367059599694495788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174915729) (lf 1080980466318524500) (lf 16174915729) (lf 16174915729)) (node (lf 131957436039342) (lf 12348211208) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5704425491) (lf 12886007872) (lf 8560262112390119358490) (lf 5704425491)) (node (lf 34638710399003) (lf 8412616117599299239990) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043093) (lf 138001460477960) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264583272) (lf 104465953177608) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596059) (lf 15436144742) (lf 855785095410728998) (lf 6375596059)) (node (lf 46734412161093) (lf 125351439925306) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1130534358689366042) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 7231844329804901122060) (lf 3211543) (lf 3211543))) (node (node (lf 7046832167) (lf 8855337961075482624028) (lf 1044953873154637912) (lf 7046832167)) (node (lf 15638012101) (lf 119860189937736) (lf 15638012101) (lf 15638012101)) (node (lf 7047274569) (lf 1130512370872401982) (lf 7047274569) (lf 7047274569)) (node (lf 3490125) (lf 909815090625380372) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 882802288551657492) (lf 548883)) (node (lf 94569476931722) (lf 8855401011470265925660) (lf 7969903275824812474438) (lf 94569476931722)) (node (lf 51132458688581) (lf 8855392030659290234956) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621465828) (lf 1130534361910591562) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 6346382602072256233604) (lf 981879286095626284) (lf 108863999754262) (lf 6346382602072256233604)) (node (lf 8855301943827497320592) (lf 112161729380396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 136353804124246) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 792721498568917000) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261056276323024904) (lf 1117004866834595916) (lf 8560172043696106668064) (lf 1261056276323024904)) (node (lf 106115691372719) (lf 119858981978166) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029675162) (lf 1130525561656688652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007709) (lf 972886377069330440) (lf 1007709) (lf 1007709))) (node (node (lf 10805813393) (lf 7527046286976412385308) (lf 7453277332776530870314) (lf 10805813393)) (node (lf 7822338331541218279556) (lf 918839884214009920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425509) (lf 1130525563267301412) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408169) (lf 7969786150348663422988) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3359091) (lf 972886377069330452) (lf 1597587)) (node (lf 130304007577741) (lf 136349911810076) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 125358016593996) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742821) (lf 891789696731021320) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 981884783653765174) (lf 6125039693076896153626) (lf 1695883)) (node (lf 34638307680295) (lf 1026915280154820652) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 131956697071716) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 1044925280483049480) (lf 2023635) (lf 2023635))) (node (node (lf 981870491076804746) (lf 1026938372113596502) (lf 7969759141945038684196) (lf 981870491076804746)) (node (lf 106115691389105) (lf 1026926274868150330) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810589) (lf 137999446966294) (lf 1810589) (lf 1810589)) (node (lf 17248952513) (lf 747674506507747340) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013887651) (lf 819740901202378780) (lf 882806693846089776) (lf 12013887651)) (node (lf 127008023044291) (lf 125357211287616) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 1130511270018580522) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 93461307113492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3473789) (lf 999883785980035094) (lf 73735)) (node (lf 7449468967) (lf 1026915279751823404) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8412697198885266473044) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 108856348934152) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 9329000506) (lf 7010510430214329516058) (lf 11879456909)) (node (lf 105015642841255) (lf 981884780365168694) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 8254554120) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 891806189405683720) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971467575436) (lf 1035953267949748324) (lf 828755801064947750) (lf 87971467575436)) (node (lf 5033746499) (lf 13690830906) (lf 5033746499) (lf 5033746499)) (node (lf 1827033) (lf 1130494776270176282) (lf 1827033) (lf 1827033)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952352403462) (lf 8412580074508629049372) (lf 8781695110963702595632) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 8412670170690432434248) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076843046387410583718) (lf 1130531061630828592) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 891797393312530452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1269899) (lf 1026906486276390940) (lf 765703198936973334) (lf 1269899)) (node (lf 3288702993) (lf 105564659515436) (lf 3288702993) (lf 3288702993)) (node (lf 1080977173958426768) (lf 131955623329876) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 62129856913457) (lf 111055640641544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175955) (lf 963880280748900424) (lf 6494001599448057430048) (lf 3691175955)) (node (lf 94905178115550791936065562) (lf 7822338321638029361206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 138003205521416) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 127555697704968) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829787) (lf 131950724382826) (lf 999900283486847014) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 15435874362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1130500274231050272) (lf 7181492323) (lf 7181492323)) (node (lf 3490073) (lf 7010501415318493364236) (lf 3490073) (lf 3490073))) (node (node (lf 7046733833) (lf 7896125283639350624284) (lf 7969876249829001691198) (lf 7046733833)) (node (lf 58829174317131) (lf 9150611991234194735176) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032805) (lf 1044939575409836094) (lf 8121032805) (lf 8121032805)) (node (lf 3473749) (lf 792723697592205332) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 104465953177620) (lf 1138821)) (node (lf 26941055131661) (lf 8855419025868775440412) (lf 8781623065464292442182) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 8486466156383682871372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621449416) (lf 1130531064717836382) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7527046286980775231620) (lf 1080958477629521964) (lf 130854232637462) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 8855392013067104190508) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 126458467762266) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107210014896) (lf 891800691847462920) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 32437539397651) (lf 1026937272601968724) (lf 7969903254934091546656) (lf 32437539397651)) (node (lf 105565935550622) (lf 125356540198966) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869909) (lf 16844505108) (lf 6241869909) (lf 6241869909)) (node (lf 14020074998952721350716) (lf 999910174259494920) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1335331) (lf 8486276978811053899804) (lf 972878685991010346) (lf 1335331)) (node (lf 8412670172896167501956) (lf 8412670166292385923136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 138001058676774) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195179) (lf 1044936278015803404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1044946171204288532) (lf 1409359877)) (node (lf 1062946280693907596) (lf 7527091331768779194412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 1080976068272013388) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 1044912086343319560) (lf 7584194637) (lf 7584194637))) (node (node (lf 1433759) (lf 1080963975187660854) (lf 7231844337501482516506) (lf 1433759)) (node (lf 65425170161703) (lf 1035922479409578028) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 101166210138120) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 1080981567373705302) (lf 7305703376888051138596) (lf 18143888236557)) (node (lf 141300197744817) (lf 1116998268757737530) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 138000520839190) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 891789696731086860) (lf 3219847) (lf 3219847))) (node (node (lf 6778363941) (lf 864776894657544220) (lf 7231979457584931782704) (lf 6778363941)) (node (lf 8486466154191170060422) (lf 9150666030031676768320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608643271) (lf 1130525563669954602) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277119) (lf 108856348950548) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 136348770959367) (lf 101165807435798) (lf 1368199)) (node (lf 12819243183) (lf 1116987273641410604) (lf 12819243183) (lf 12819243183)) (node (lf 1695949) (lf 8486529211176512684116) (lf 1695949) (lf 1695949)) (node (lf 110620845065368920025317422) (lf 127550328307720) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1450129) (lf 1105978) (lf 8191102050933888303130) (lf 1450129)) (node (lf 1107989974287311014) (lf 12214288438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 137999044263944) (lf 5973401673) (lf 5973401673)) (node (lf 16712130775) (lf 1044928579017981960) (lf 16712130775) (lf 16712130775))) (node (node (lf 120957017759884) (lf 1117018060974129252) (lf 8191120071929467584550) (lf 120957017759884)) (node (lf 14161584323) (lf 1080980466318344250) (lf 14161584323) (lf 14161584323)) (node (lf 1810649) (lf 138001058578458) (lf 1810649) (lf 1810649)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 972885284000301124) (lf 1035923583015338118)) (node (lf 12101532535098123517960) (lf 116561655005256) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454243941) (lf 138001461477438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408201) (lf 738678302235164692) (lf 3408201) (lf 3408201)))) (node (node (node (lf 24740957921293) (lf 1080949681804935196) (lf 891803990382395414) (lf 24740957921293)) (node (lf 7583834161) (lf 8412616112101741101100) (lf 7583834161) (lf 7583834161)) (node (lf 5704933443) (lf 8855419057754612645974) (lf 5704933443) (lf 5704933443)) (node (lf 1657386792527921200) (lf 130849265860616) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 2214780949) (lf 1035937874518523976) (lf 7453250305681208459296) (lf 2214780949)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 1117012018962530504) (lf 137998104690700) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 141303956054201) (lf 909831583300042760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966579355) (lf 1138794) (lf 7453340380972290916390) (lf 14966579355)) (node (lf 125907840311491) (lf 16643981370) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1130512368859136032) (lf 15369789603) (lf 15369789603)) (node (lf 3244315) (lf 6494001588452941152268) (lf 3244315) (lf 3244315))) (node (node (lf 1333122667527847944) (lf 918820093004709916) (lf 8560181067388035842110) (lf 1333122667527847944)) (node (lf 58829979607107) (lf 126457259802696) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161865) (lf 1130522266879852612) (lf 7584161865) (lf 7584161865)) (node (lf 3359067) (lf 792724797103849492) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 972881979022753812) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 9150611967044938924060) (lf 8560262138778398425162) (lf 90673421238059478307651596)) (node (lf 13758980237) (lf 981896876067078220) (lf 13758980237) (lf 13758980237)) (node (lf 61030076801099) (lf 693631310173929480) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 1071961172301299734) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 963864885371519020) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 1035953265735155812) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 747687700647411720) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 1080980468130512980) (lf 6494001601647080685604) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 12214681654) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 138000118136852) (lf 6241820701) (lf 6241820701)) (node (lf 2105581) (lf 1071975465952673800) (lf 2105581) (lf 2105581))) (node (node (lf 6644097059) (lf 94568469331996) (lf 7453340383171314171946) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 1130514568285077542) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391789) (lf 7969885229540465754124) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 1044957166320730132) (lf 2483134469)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 131955086458956) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 87963077869576) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 12214919222) (lf 8560009910810986151962) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1116987273641803820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 16107044970) (lf 135804250415303) (lf 135804250415303)) (node (lf 1126035161941164210) (lf 909818389160312840) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 33537319477269) (lf 14362402902) (lf 855785095276511268) (lf 33537319477269)) (node (lf 869299194036617376) (lf 1026930672914726970) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913148743045081579550) (lf 138001997414422) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293443) (lf 720652908340887564) (lf 3293443) (lf 3293443))) (node (node (lf 11611185285) (lf 1035913683047759900) (lf 7305793455477668479024) (lf 11611185285)) (node (lf 48933166964805) (lf 8043699260418551283784) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 138001058758704) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 127550328324116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899086345) (lf 864776899690758172) (lf 909815090625380374) (lf 4899086345)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 16174915785) (lf 125358553464916) (lf 16174915785) (lf 16174915785)) (node (lf 132507192058031) (lf 90162369576968) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422773267) (lf 981890281211904064) (lf 828755800259641370) (lf 3422773267)) (node (lf 136902151184567) (lf 105565330604086) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 137999849668616) (lf 8120901717) (lf 8120901717)) (node (lf 16577650871) (lf 891809487940616200) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 1080990363466727526) (lf 7010555472807673069606) (lf 4228128799)) (node (lf 15235342531) (lf 14362001466) (lf 15235342531) (lf 15235342531)) (node (lf 1777825) (lf 1130514567479771162) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 6125039685380314759180) (lf 3244303) (lf 3244303))) (node (node (lf 3288653861) (lf 7896107269240841109532) (lf 972886383511928902) (lf 3288653861)) (node (lf 14564270279) (lf 8412697192288196706376) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 138003608961118) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260747) (lf 101165807435796) (lf 3260747) (lf 3260747)))) (node (node (node (lf 80999653353768227677749252) (lf 819749693805658123) (lf 101166478606358) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 9150485875051465343020) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 8855464093750886432854) (lf 14295916739) (lf 14295916739)) (node (lf 141303419363561) (lf 101165404733448) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5972959255) (lf 1117002668079775816) (lf 972878685319921696) (lf 5972959255)) (node (lf 35738356244535) (lf 116560447045686) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 1130493675819008012) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315055288) (lf 1071961172301299720) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4362346527) (lf 16107266160) (lf 8781505954281794551846) (lf 4362346527)) (node (lf 125908377215173) (lf 8043681241621995257920) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1130531060557086752) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7453232280287582666764) (lf 3440925) (lf 3440925))) (node (node (lf 58827831894059) (lf 7896161312436369653788) (lf 8781623061066245931070) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 9150666034429723279432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 1130514570432561222) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277151) (lf 972868784883023892) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 909820588183601172) (lf 286725)) (node (lf 90068884532267569981440010) (lf 8855392004271011168284) (lf 8560262135479863541828) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 8412670172889455689804) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506789388489) (lf 1130522267282505802) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049477) (lf 900814492534374444) (lf 1071953475719790614) (lf 95118293049477)) (node (lf 864788446912544912) (lf 918828889097732140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 14362165334) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 1071941381091704840) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972959241) (lf 981896878281670732) (lf 8560145022098342395936) (lf 5972959241)) (node (lf 11732417495893935505438) (lf 117659958689846) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584816600607743361050) (lf 1130507969470382092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 1044942872669356040) (lf 1007675) (lf 1007675))) (node (node (lf 10805829789) (lf 774704901707366428) (lf 828759099868315690) (lf 10805829789)) (node (lf 125907840311429) (lf 7822338327135587500096) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 138001058660388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 7969759128750899150860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3457393) (lf 999906875724562452) (lf 1335435)) (node (lf 95119232770189) (lf 10469851164) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 1026932872340865100) (lf 13758931085) (lf 13758931085)) (node (lf 109412288167125515646877738) (lf 792710503452475400) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1044953867785797654) (lf 1695889)) (node (lf 1458340) (lf 981879283881033772) (lf 1458340) (lf 1458340)) (node (lf 120960574963908) (lf 1117018059967381604) (lf 120960574963908) (lf 120960574963908)) (node (lf 111830139851395718072385586) (lf 891802890870751240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 711654513434574986) (lf 981902375571374166) (lf 8560036937906308562980) (lf 711654513434574986)) (node (lf 1441187619047702560) (lf 918839882200645690) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853149) (lf 138002265882644) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 693631310173995020) (lf 2105593) (lf 2105593))) (node (node (lf 11476983971) (lf 7896026204447548293148) (lf 8781541985277836836906) (lf 11476983971)) (node (lf 127007486189767) (lf 981890278997311552) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1130500274902138922) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 87963077885972) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 747682203089190934) (lf 13221798021)) (node (lf 4228243499) (lf 900814488306401324) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 8855401042256591503444) (lf 1958095) (lf 1958095)) (node (lf 15906676909) (lf 12348194824) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 116557561364538) (lf 6272640667264605274138) (lf 3288473609)) (node (lf 105015777091751) (lf 864791188308705334) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270019068102) (lf 138002266234954) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 101166478606344) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 1117012563684425818) (lf 8560262117887677497380) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 1026932871938015290) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 138004682096662) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 7379562406379015110684) (lf 8781541988576371720240) (lf 1368103)) (node (lf 57729259986953) (lf 9150503904843137646664) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 1130522265537675312) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 101165404733460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 963856091224653852) (lf 792723697592205334) (lf 352267)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 1974473) (lf 1117009263874359380) (lf 1974473) (lf 1974473)) (node (lf 1080995317645164718) (lf 104457765568520) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5704491029) (lf 12886040640) (lf 6125057710773940551712) (lf 5704491029)) (node (lf 34638576050203) (lf 8855337975369133785142) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 138001863180296) (lf 14564384969) (lf 14564384969)) (node (lf 1693419988264583256) (lf 107764488110088) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228112407) (lf 15435874315) (lf 891813892429758502) (lf 4228112407)) (node (lf 55530505183301) (lf 1117018059967332410) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1130493677161185312) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 7046750217) (lf 9150485866255372320796) (lf 1071975470918910040) (lf 7046750217)) (node (lf 15638143177) (lf 8486529204579442917448) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 1130514569895690302) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375445) (lf 972865486348091412) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 891809487940616212) (lf 548899)) (node (lf 95668988559498) (lf 117658213859356) (lf 8560199086184591867974) (lf 95668988559498)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1130525566756962392) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7526974222789667537028) (lf 1026915282100977708) (lf 118759604551702) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 7896161321232462676012) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 51132995625029) (lf 9150612001129799385178) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952553) (lf 101165807435784) (lf 17248952553) (lf 17248952553))) (node (node (lf 1261056276323008520) (lf 1117004867103031372) (lf 7453376406470775062560) (lf 1261056276323008520)) (node (lf 106115691372703) (lf 8486529194683838267446) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029609626) (lf 1130531059214909452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 893021) (lf 1044943972181000200) (lf 893021) (lf 893021))) (node (node (lf 12953329821) (lf 7822194192156302082076) (lf 7969786166841337839658) (lf 12953329821)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497681093) (lf 1130534359360454692) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424553) (lf 8560081960708442816524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597603) (lf 3391859) (lf 999907975236206612) (lf 1597603)) (node (lf 130303739076749) (lf 819749694074175532) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1035940071595622476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742797) (lf 909804095508938760) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 6272613645666841002010) (lf 1302663)) (node (lf 34638307680279) (lf 8855464070661142249516) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775720983) (lf 136354743648356) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 1071946878649925640) (lf 2023603) (lf 2023603))) (node (node (lf 981871590588432522) (lf 1035945571099918422) (lf 8560054952304818077732) (lf 981871590588432522)) (node (lf 106115691389089) (lf 1035933474257109050) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 137999715434518) (lf 14832804045) (lf 14832804045)) (node (lf 2105537) (lf 765688905285664780) (lf 2105537) (lf 2105537))) (node (node (lf 15235113123) (lf 8855256896282189807644) (lf 891813893100847152) (lf 15235113123)) (node (lf 127008023109831) (lf 8855473088855513284672) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 1130512369530224682) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 96760244650004) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3506557) (lf 738678302235164694) (lf 188423)) (node (lf 7449600047) (lf 1035922479140782124) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8855419056655101018196) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 111055640625160) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187981) (lf 131950724382778) (lf 7231871359099246788634) (lf 1187981)) (node (lf 855785096552530086) (lf 1026920777309962294) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48934106603593) (lf 16844488712) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 909820588183601160) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017759898) (lf 125353654567012) (lf 7010528451209908797478) (lf 120957017759898)) (node (lf 6644359235) (lf 963886874261880890) (lf 6644359235) (lf 6644359235)) (node (lf 14967054497) (lf 765696606900404250) (lf 14967054497) (lf 14967054497)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 127005875298467) (lf 8486367050803601473564) (lf 891817192172601406) (lf 127005875298467)) (node (lf 57730333745161) (lf 8486457146985404858440) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1071953476190060592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 909811792090447892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1400971) (lf 1035913685531148316) (lf 792724797103849494) (lf 1400971)) (node (lf 7583703085) (lf 7527172396562072010796) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 118753161560072) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3691241495) (lf 981894679258415176) (lf 828753601639006240) (lf 3691241495)) (node (lf 4362575931) (lf 7896125297933001785398) (lf 4362575931) (lf 4362575931)) (node (lf 16711885013) (lf 138003608223752) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 130854232637448) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819112095) (lf 136348502524010) (lf 1044936279760633894) (lf 12819112095)) (node (lf 117111478853827) (lf 131948912394298) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181459491) (lf 138001058627616) (lf 7181459491) (lf 7181459491)) (node (lf 3522841) (lf 7969732107153134878732) (lf 3522841) (lf 3522841))) (node (node (lf 7046832137) (lf 8043699236229295472668) (lf 8560172060188781084734) (lf 7046832137)) (node (lf 50032947060803) (lf 125357748158536) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047258185) (lf 1130531062570352702) (lf 7047258185) (lf 7047258185)) (node (lf 3490133) (lf 972867685371379732) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 118759604551700) (lf 1204357)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 8560289158177139441734) (lf 24741897609229)) (node (lf 12249124504285601103884) (lf 9150548943038434689100) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 61030211084363) (lf 1130534363252768862) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 385041) (lf 1080958477897957420) (lf 891817184522125334) (lf 385041)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 102762974708232082422267924) (lf 14630600794) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007735) (lf 909815090625380360) (lf 1007735) (lf 1007735))) (node (node (lf 50029725442067) (lf 1035944471856726100) (lf 8560199065293870940192) (lf 50029725442067)) (node (lf 105565935485086) (lf 8855473083357955145782) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869901) (lf 137999044263956) (lf 6241869901) (lf 6241869901)) (node (lf 2105595) (lf 1044946171204288520) (lf 2105595) (lf 2105595))) (node (node (lf 2617548835) (lf 774704904928591900) (lf 1044936280029069354) (lf 2617548835)) (node (lf 1630279) (lf 8486457142587358347328) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 1130507971215212582) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260715) (lf 7231979437793722482700) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 1071967769371164692) (lf 2483101701)) (node (lf 1062944631225090188) (lf 7822239236948668891180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1117004865827848268) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 1071933684510195720) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695903) (lf 1080963975456096310) (lf 7305631313796454940698) (lf 1695903)) (node (lf 65425170161687) (lf 8855473077860397006892) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511405016791359471638) (lf 131956831289446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 855775192826560520) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521691) (lf 1080981567642140758) (lf 7969786163542802956324) (lf 51129505521691)) (node (lf 106115288670369) (lf 12885426234) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913148743045081579550) (lf 16845832214) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227907) (lf 909804095509004300) (lf 3227907) (lf 3227907))) (node (node (lf 11611185315) (lf 900805692213379100) (lf 7969849220534656024624) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 131954281152576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608643239) (lf 1130531061228175402) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309887) (lf 111055640641556) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 774704907143184412) (lf 855771894291628054) (lf 1630343)) (node (lf 16040468655) (lf 11543199788) (lf 16040468655) (lf 16040468655)) (node (lf 1695945) (lf 1026937270387376212) (lf 1695945) (lf 1695945)) (node (lf 13503521126143666798638) (lf 130849265844232) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1204243) (lf 1138746) (lf 8560036932408750424090) (lf 1204243)) (node (lf 1107989974220161190) (lf 7379562420672666271798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901719) (lf 87968782221320) (lf 8120901719) (lf 8120901719)) (node (lf 16712130743) (lf 101166881308680) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 8560054953404329705510) (lf 1302559)) (node (lf 15235326147) (lf 14227767354) (lf 15235326147) (lf 15235326147)) (node (lf 14832836769) (lf 1130507970409906202) (lf 14832836769) (lf 14832836769)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 1035927981061849222) (lf 105563585773596) (lf 1044942878038360132) (lf 1035927981061849222)) (node (lf 13490512069) (lf 963880278534307912) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 138001998348358) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457353) (lf 747685501624123412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42333143965709) (lf 1116978478555529244) (lf 972868784883023894) (lf 42333143965709)) (node (lf 7583703057) (lf 8486403088396713525292) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107241) (lf 720660604922314760) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675913) (lf 1035937874786959432) (lf 8560081971703559094304) (lf 1543675913)) (node (lf 4362575901) (lf 8412670160794827784246) (lf 4362575901) (lf 4362575901)) (node (lf 1794139) (lf 137998104707084) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 972881979022753800) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966841503) (lf 1117024658043895920) (lf 7969849215037097885734) (lf 14966841503)) (node (lf 125908377182403) (lf 7527172407557188288576) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1130514567882424352) (lf 15504007363) (lf 15504007363)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 1333122667527831560) (lf 8855355975473992138780) (lf 8560199081786545356862) (lf 1333122667527831560)) (node (lf 99739700883462732043010058) (lf 1080973869248757832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032777) (lf 1130525565414785092) (lf 8121032777) (lf 8121032777)) (node (lf 3391835) (lf 101166210138132) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1044939574134423572) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 125354795368476) (lf 8781623067663315697738) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 8855419052257054507084) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076801067) (lf 720652908340805640) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 100064886734902) (lf 972885277557686294) (lf 1187979)) (node (lf 12282388627) (lf 8855401020266358947884) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 8855473108646722584676) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007715) (lf 765702099425329160) (lf 1007715) (lf 1007715))) (node (node (lf 85232590831888008332066826) (lf 1117009264881107028) (lf 828753601907441700) (lf 85232590831888008332066826)) (node (lf 35738356260913) (lf 9150666024534118629430) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241755165) (lf 138000520839188) (lf 6241755165) (lf 6241755165)) (node (lf 2105565) (lf 1044957166320730120) (lf 2105565) (lf 2105565))) (node (node (lf 11208532131) (lf 819740897981153308) (lf 8560145027595900534826) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 116561118134336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070778040484) (lf 1130522264866586662) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457325) (lf 7969903243938975268876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1071978764487606292) (lf 4630618117)) (node (lf 3288719399) (lf 819749697295401004) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 136353133035596) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 90162369560584) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 12214951990) (lf 6125057707475405668378) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 11543593004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 16643981418) (lf 122609976631495) (lf 122609976631495)) (node (lf 991349) (lf 972868784883023880) (lf 991349) (lf 991349))) (node (node (lf 51129505521685) (lf 14362435670) (lf 7231979450987862016036) (lf 51129505521685)) (node (lf 1153027620231119024) (lf 1035937872303685690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967070935) (lf 138002265882646) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 738667307118805004) (lf 3318163) (lf 3318163))) (node (node (lf 15369347237) (lf 85769020981276) (lf 7969876242132420296752) (lf 15369347237)) (node (lf 57729259987013) (lf 8412634141893413404744) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608413863) (lf 1130507971886301232) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 720660604922314772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 598025) (lf 900805696441352220) (lf 972865486348091414) (lf 598025)) (node (lf 12819226791) (lf 7896071249239915102252) (lf 12819226791) (lf 12819226791)) (node (lf 13758963857) (lf 1035944469642133588) (lf 13758963857) (lf 13758963857)) (node (lf 131957436235982) (lf 91262015422472) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 1026926277485690944) (lf 828759098794573850) (lf 12013756563)) (node (lf 16711688377) (lf 7822320307239519846454) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 138000118136840) (lf 8120901705) (lf 8120901705)) (node (lf 1117028512710705334) (lf 972874282441244680) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612447) (lf 1080990363735162982) (lf 7305703377987562766374) (lf 6375612447)) (node (lf 15235375299) (lf 1035947767908483130) (lf 15235375299) (lf 15235375299)) (node (lf 17248755873) (lf 1130522264061280282) (lf 17248755873) (lf 17248755873)) (node (lf 3260687) (lf 6272613637970259607564) (lf 3260687) (lf 3260687))) (node (node (lf 2617548809) (lf 8043681221830785957916) (lf 1044943977549987910) (lf 2617548809)) (node (lf 15638012103) (lf 8486484168583169130568) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 138004280049768) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293515) (lf 855771894291628052) (lf 3293515) (lf 3293515)))) (node (node (node (lf 81000833945388945089052676) (lf 94567328596012) (lf 909820588183601174) (lf 81000833945388945089052676)) (node (lf 132504104607919) (lf 109962706092076) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 125358687682646) (lf 14295916691) (lf 14295916691)) (node (lf 16175194345) (lf 855768595756695560) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972877321) (lf 13422878792) (lf 1044936279357980704) (lf 5972877321)) (node (lf 35738356244527) (lf 8043744286519220420662) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905947) (lf 747674511809495052) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058409375531192) (lf 891820483057057800) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 4362346525) (lf 16643981319) (lf 8560172046994641551398) (lf 4362346525)) (node (lf 117111478853765) (lf 8412616123096857378880) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 1130534359092019232) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 8560036924712169029644) (lf 3490077) (lf 3490077))) (node (node (lf 58827831861283) (lf 8043735265026314502172) (lf 8781695118660283990078) (lf 58827831861283)) (node (lf 113813212455107) (lf 131954818023496) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803303) (lf 1130522267014070342) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 999890383049900052) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 101166881308692) (lf 548871)) (node (lf 783720904639398026) (lf 9150539909450900865052) (lf 8560289157077627813956) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 8486457149184428113996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899593) (lf 1130525565817438282) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479093893) (lf 954857688062918700) (lf 104465953177622) (lf 112710479093893)) (node (lf 1080969475564880044) (lf 8855355984270085161004) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569875) (lf 9150666042126304673878) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 738678302235164680) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261056276323024916) (lf 1026932874555457612) (lf 7305793446681575456800) (lf 1261056276323024916)) (node (lf 11732417495893667069982) (lf 8412697182392592056374) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 1130512367516958732) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 1071964470836232200) (lf 2056411) (lf 2056411))) (node (node (lf 12953329823) (lf 7084324429206577840156) (lf 7010555475006696325162) (lf 12953329823)) (node (lf 125908377182341) (lf 8412634137495366893632) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 1130512369127571492) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260711) (lf 8560054939110678544396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1044942872669356052) (lf 1597579)) (node (lf 97318390243469) (lf 9150666010240467468316) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 8855464088253328293964) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 101164465094664) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 954863185889493046) (lf 1071984262045827094) (lf 1302667)) (node (lf 1507492) (lf 9150566939844758159404) (lf 1507492) (lf 1507492)) (node (lf 120960776315076) (lf 15301689444) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056439) (lf 909817289648668680) (lf 2056439) (lf 2056439))) (node (node (lf 8043492070650799079562) (lf 981902375839809622) (lf 8781397866791225835556) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 954868679756480570) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810645) (lf 138004682096660) (lf 1810645) (lf 1810645)) (node (lf 17249018049) (lf 720652908340871180) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013854883) (lf 8043600157037493141532) (lf 8560262121186212380714) (lf 12013854883)) (node (lf 127008023060679) (lf 119859653066816) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 138001058709546) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 90162369576980) (lf 3522871) (lf 3522871)))) (node (node (node (lf 107763146522757) (lf 3416479) (lf 101165404733462) (lf 107763146522757)) (node (lf 7449468971) (lf 918828887084318764) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 104457765552136) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 119856096297018) (lf 6494001596149522546714) (lf 3288604689)) (node (lf 135802505339063) (lf 900819985864540214) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568621101254) (lf 137998104625160) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8121147479) (lf 855777391849848840) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663780156267462668) (lf 14630838362) (lf 8781695104366632828964) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 112157300195386) (lf 4765294659) (lf 4765294659)) (node (lf 1827037) (lf 1130491477735243802) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 3691372583) (lf 7527136358968959959068) (lf 8560262124484747264048) (lf 3691372583)) (node (lf 57730333745221) (lf 112163608428616) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394278) (lf 1130525564072607792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 855768595756695572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 614411) (lf 981870489734168604) (lf 972867685371379734) (lf 614411)) (node (lf 4362477615) (lf 8855301941074556616748) (lf 4362477615) (lf 4362477615)) (node (lf 1646737) (lf 14227947604) (lf 1646737) (lf 1646737)) (node (lf 131407076245678) (lf 107756703105032) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704425477) (lf 954873081494143048) (lf 6493992592248802672672) (lf 5704425477)) (node (lf 94905178124558541550665770) (lf 9150485880549023481910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 138001997414408) (lf 16711885015) (lf 16711885015)) (node (lf 1693419988130267224) (lf 108863999754248) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375596055) (lf 15436177510) (lf 909828290939273254) (lf 6375596055)) (node (lf 55531042054213) (lf 15301640250) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 1130494776672829472) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 7453205258689818394636) (lf 3277079) (lf 3277079))) (node (node (lf 3288637449) (lf 109961632350236) (lf 1071984267011932264) (lf 3288637449)) (node (lf 1044953874296258756) (lf 1026930673317609544) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454227529) (lf 1130522266477199422) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391829) (lf 999887084514967572) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 972874282441244692) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8412697168098940895260) (lf 8191327255104513048646) (lf 1417261)) (node (lf 51132458688525) (lf 116561923440716) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020816129425608) (lf 1130531064315183192) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046280383705464964) (lf 1026915282369413164) (lf 122058139484182) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 8412670155297269645356) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 125358956118106) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145137) (lf 855771894291628040) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269787) (lf 13691347020) (lf 7969885240535582031904) (lf 1269787)) (node (lf 864796144030826654) (lf 1026920777712959542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224362949183415074970) (lf 1130534357749841932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 892989) (lf 1071965570347876360) (lf 892989) (lf 892989))) (node (node (lf 12953329809) (lf 8043555121041219354652) (lf 8560081977201117233194) (lf 12953329809)) (node (lf 8412670170696942895236) (lf 112163071557696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681061) (lf 1130496976098770982) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457321) (lf 855785093665898508) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 972888576092618772) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 7084369473998944649260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 8855473095452583051340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742765) (lf 972854491231649800) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 1035927979182309430) (lf 828750302701420570) (lf 1433735)) (node (lf 30239992635415) (lf 9150611975841031946284) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1080990361923174502) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 765703198936973320) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 1035945571368353878) (lf 828759099465662500) (lf 1286173)) (node (lf 141300197744825) (lf 105560230330426) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832803997) (lf 137999849668630) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 101164465160204) (lf 3187075) (lf 3187075))) (node (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 972878686393663536) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 126456722931776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 1130514568553513002) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 12348211220) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3539325) (lf 747685501624123414) (lf 319495)) (node (lf 11879702699) (lf 94565114003500) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 9150566961834990714964) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929871) (lf 118753161543688) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 136348502523962) (lf 7305658335394219212826) (lf 11879587985)) (node (lf 1107989974287311026) (lf 100062672142390) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526426882133) (lf 8254570504) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 972870983906312200) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084556) (lf 1080989263955099748) (lf 7305676356389798494246) (lf 990879889489084556)) (node (lf 13356277955) (lf 1026937269984591930) (lf 13356277955) (lf 13356277955)) (node (lf 2105567) (lf 1130496975293464602) (lf 2105567) (lf 2105567)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 864776897476165660) (lf 1044939579503476798) (lf 127005875364007)) (node (lf 12101532535098123534404) (lf 954873079279550536) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870067985174806694) (lf 1130534360165761072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 972862187813158932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1663115) (lf 85771235967004) (lf 101166210138134) (lf 1663115)) (node (lf 62126769446957) (lf 7822320301741961707564) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8412697199984778100822) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 122052099096584) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838921751) (lf 1026930675263766600) (lf 7969741125347505913888) (lf 5838921751)) (node (lf 4094124077) (lf 8412634131997808754742) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026697) (lf 138004279394312) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775325369) (lf 882809985133166600) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966595743) (lf 136348770959466) (lf 7231979452087373643814) (lf 14966595743)) (node (lf 125907571876035) (lf 868410) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1130507970812559392) (lf 15504023779) (lf 15504023779)) (node (lf 3162395) (lf 8560027917512914272268) (lf 3162395) (lf 3162395))) (node (node (lf 1333122667527847972) (lf 8412634117704157593628) (lf 8781532989073698357310) (lf 1333122667527847972)) (node (lf 58829979623499) (lf 8855473093253559795784) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642313) (lf 1130534361105285182) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539285) (lf 999889283538255892) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 122058139484180) (lf 1335429)) (node (lf 26941055082509) (lf 119857237147676) (lf 8781695123058330501190) (lf 26941055082509)) (node (lf 13758980293) (lf 117661435084876) (lf 13758980293) (lf 13758980293)) (node (lf 61030211084331) (lf 76967156219912) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647185) (lf 1116987274648551468) (lf 972881979022753814) (lf 647185)) (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 131956025983066) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 972865486348091400) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 116557561544788) (lf 8560289137286418513952) (lf 50031738724379)) (node (lf 864796144030826654) (lf 126456051843126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869853) (lf 137999446966292) (lf 6241869853) (lf 6241869853)) (node (lf 2056429) (lf 999917870841004040) (lf 2056429) (lf 2056429))) (node (node (lf 2885984291) (lf 8855211860285916020764) (lf 1071957877793341482) (lf 2885984291)) (node (lf 56630687899719) (lf 954868681233039424) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1130511269750145062) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309867) (lf 8560145011103226118156) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 999917870841004052) (lf 4630585349)) (node (lf 1062946280693858444) (lf 8043600165833586163756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 13691076684) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 1476558856) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 7453205266386399789082) (lf 1695919)) (node (lf 11437260579116744491030) (lf 126455380754476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 136354877866086) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 882796790993436680) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 1117010364392734806) (lf 8560081973902582349860) (lf 15944730714125)) (node (lf 141300197695665) (lf 963880277192015930) (lf 141300197695665) (lf 141300197695665)) (node (lf 1576312102422429726) (lf 138001460477974) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3252619) (lf 972854491231715340) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565667) (lf 954848888547131420) (lf 8560145030894435418160) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 136352327729216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1130534359763107882) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 118753161560084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73733) (lf 819740903416971292) (lf 882793492458504214) (lf 73733)) (node (lf 11745452199) (lf 7379562415175108132908) (lf 11745452199) (lf 11745452199)) (node (lf 1974479) (lf 8855464092651374805076) (lf 1974479) (lf 1974479)) (node (lf 13503521126143398363182) (lf 84664140349448) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812111379) (lf 954868683179196480) (lf 8781397861293667696666) (lf 1812111379)) (node (lf 12953526455) (lf 7896071254737473241142) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 137999446966280) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 855780690384781320) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 15301959780) (lf 8781415882289246978086) (lf 2214846491)) (node (lf 13624729795) (lf 981902372551442490) (lf 13624729795) (lf 13624729795)) (node (lf 1810593) (lf 1130511268944838682) (lf 1810593) (lf 1810593)) (node (lf 3162383) (lf 7969687071156861091852) (lf 3162383) (lf 3162383))) (node (node (lf 1035927981531652230) (lf 7527172387765978988572) (lf 1071964475802632260) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 9150548940839411433544) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 138002266783818) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490121) (lf 765699900402040852) (lf 3490121) (lf 3490121)))) (node (node (node (lf 42333143932933) (lf 1116978478823964700) (lf 1044926379994693654) (lf 42333143932933)) (node (lf 62126769446929) (lf 900814490588217388) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 119861129461846) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 765696601867108360) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877333) (lf 1080973870792310856) (lf 882806692772347936) (lf 5972877333)) (node (lf 4094009373) (lf 8486457137089800208438) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189259) (lf 1130488178260787212) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153058410315186392) (lf 999903577189629960) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 999903581619609754) (lf 1117024658312331376) (lf 8191210143922015158310) (lf 999903581619609754)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1130522264463933472) (lf 15504007331) (lf 15504007331)) (node (lf 3293467) (lf 7010510422517748121612) (lf 3293467) (lf 3293467))) (node (node (lf 1400875) (lf 9150503880653881835548) (lf 8781560010671462629438) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1117002666804592712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404901) (lf 1130531062973005892) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162463) (lf 891803990382395412) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1071961172301299732) (lf 1335431)) (node (lf 97318390292645) (lf 8855473069064303984668) (lf 8560289168072744091736) (lf 97318390292645)) (node (lf 112713566560397) (lf 9150566957436944203852) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 738667307118723080) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 864791188308672523) (lf 1044942872669356054) (lf 1187975)) (node (lf 12416606373) (lf 9150548925446248644652) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573217476) (lf 9150621013826612281444) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007699) (lf 792723697592205320) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897477251082) (lf 1117009265149542484) (lf 7010510435711887654948) (lf 85232590957989897477251082)) (node (lf 35738356260897) (lf 131953610063926) (lf 35738356260897) (lf 35738356260897)) (node (lf 1810651) (lf 16845832212) (lf 1810651) (lf 1810651)) (node (lf 1941725) (lf 1071978764487606280) (lf 1941725) (lf 1941725))) (node (node (lf 11476967587) (lf 7379517370382741323804) (lf 8560172049193664806954) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8486466149786613104704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044961022799544484) (lf 1130525563401519142) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522861) (lf 8560199054298754662412) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1071984262045827092) (lf 4630814725)) (node (lf 4228259887) (lf 8855256905078282829868) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 8043744303011894837332) (lf 1695947) (lf 1695947)) (node (lf 16175177933) (lf 91262015406088) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 105557411708935) (lf 6272631660065350516762) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 9150666019036560490540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 136355548954736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 1044926379994693640) (lf 958565) (lf 958565))) (node (node (lf 33537319477261) (lf 1026940571136852058) (lf 8560145024297365651492) (lf 33537319477261)) (node (lf 1153027620231119008) (lf 1117002666804314170) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14967070927) (lf 138003205521430) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 747674506507763724) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 1080949679992553500) (lf 8560172052492199690288) (lf 125905692565637)) (node (lf 40136939708425) (lf 8486421118188385828936) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 1130511270421233712) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473729) (lf 738675003700232212) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 900805696709787676) (lf 1044923081459761174) (lf 1138699)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 1974477) (lf 8855473099850629562452) (lf 1974477) (lf 1974477)) (node (lf 131957436235950) (lf 93461307113480) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 105562445267008) (lf 8191210137324945391642) (lf 14161240211)) (node (lf 136352328261814) (lf 7896107283534492270646) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564384981) (lf 138000520839176) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 1044931877552914440) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 7969786164642314584102) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 119853881704506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2105505) (lf 1130525562596212762) (lf 2105505) (lf 2105505)) (node (lf 3293455) (lf 828750301761896460) (lf 3293455) (lf 3293455))) (node (node (lf 7046750245) (lf 8412616103305648078876) (lf 1071965575314260038) (lf 7046750245)) (node (lf 128107668906183) (lf 981894677043822664) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161895) (lf 138004682702958) (lf 7584161895) (lf 7584161895)) (node (lf 3342667) (lf 882793492458504212) (lf 3342667) (lf 3342667)))) (node (node (node (lf 81000834017446539126980612) (lf 864785690750451719) (lf 101166881308694) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 7896125292435443646508) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 126458199326806) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 891797393312530440) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214764553) (lf 13422911560) (lf 1071957877122252832) (lf 2214764553)) (node (lf 35738356244511) (lf 8412679167994082541622) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056315) (lf 909834881834975240) (lf 2056315) (lf 2056315))) (node (node (lf 4362346513) (lf 16644104312) (lf 7969885243834116915238) (lf 4362346513)) (node (lf 125907571875973) (lf 8855337980866691924032) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 1130494776941264932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522845) (lf 6494019602851450667020) (lf 3522845) (lf 3522845))) (node (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 7969885260326791331908) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 136352864600136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 1130525565549002822) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342687) (lf 1044926379994693652) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286739) (lf 3457381) (lf 855780690384781332) (lf 286739)) (node (lf 95669055742090) (lf 116558702215196) (lf 8781695121958818873412) (lf 95669055742090)) (node (lf 1679437) (lf 954875278302806092) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1130531063375659082) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552966797) (lf 963864887317676076) (lf 107764488110102) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 9150503889449974857772) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8043744303020015894674) (lf 131955757547606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 747685501624123400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056275651919880) (lf 112159515033676) (lf 7969876233336327274528) (lf 1261056275651919880)) (node (lf 11732412989545260630046) (lf 981884781439172662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029675210) (lf 1130514566540247052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007725) (lf 909835981346619400) (lf 1007725) (lf 1007725))) (node (node (lf 106113677893777) (lf 7379472334386467536924) (lf 7305703380186586021930) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 8486421113790339317824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132963) (lf 1130514568150859812) (lf 130307766132963) (lf 130307766132963)) (node (lf 3309863) (lf 7010555458514021908492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3539313) (lf 909835981346619412) (lf 1335443)) (node (lf 130304007577765) (lf 131951865233436) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 9150611993433217990732) (lf 15906480269) (lf 15906480269)) (node (lf 7584194667) (lf 855760899175186440) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433739) (lf 963870384875814966) (lf 6051252716781923729434) (lf 1433739)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 972867685371379720) (lf 2023651) (lf 2023651))) (node (node (lf 981871590655615114) (lf 1026938371845161046) (lf 6494019616045590200356) (lf 981871590655615114)) (node (lf 1441187618913386528) (lf 981890277923356730) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810637) (lf 137999044263958) (lf 1810637) (lf 1810637)) (node (lf 2105585) (lf 738667307118788620) (lf 2105585) (lf 2105585))) (node (node (lf 15235080355) (lf 8412535038512355262492) (lf 855785096081817648) (lf 15235080355)) (node (lf 127007486173379) (lf 8486529200181396406336) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616103) (lf 1130507971483648042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 91262015422484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3441021) (lf 855768595756695574) (lf 1105927)) (node (lf 4228243495) (lf 954857684640153644) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 117661971955796) (lf 14966972619) (lf 14966972619)) (node (lf 1080994217999302828) (lf 107756703088648) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10805715085) (lf 125353654517818) (lf 828753601236353050) (lf 10805715085)) (node (lf 135802102669479) (lf 954863182198292534) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 7851900936) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 882798990016725000) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397517) (lf 14630871130) (lf 6494019617145101828134) (lf 88521223397517)) (node (lf 5033730115) (lf 1080976068271767610) (lf 5033730115) (lf 5033730115)) (node (lf 14967087265) (lf 1130493676758532122) (lf 14967087265) (lf 14967087265)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 6912663591) (lf 7822284264148849655836) (lf 8781623053369664536624) (lf 6912663591)) (node (lf 48933166948361) (lf 8043735289215570313288) (lf 48933166948361) (lf 48933166948361)) (node (lf 8781695141208057757862) (lf 1044931878828441648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 882790193923571732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155211) (lf 981870490002604060) (lf 1044925280483049494) (lf 1155211)) (node (lf 4362477613) (lf 9150449846254446313516) (lf 4362477613) (lf 4362477613)) (node (lf 1974417) (lf 9150666041026793046100) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 108856348950536) (lf 1974385) (lf 1974385))) (node (node (lf 2080563219) (lf 963880280480464968) (lf 7010501426313609642016) (lf 2080563219)) (node (lf 94905178124558541550665754) (lf 109963377180726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 138002265882632) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956299961) (lf 118759604551688) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375858207) (lf 131950455947370) (lf 972878685722574886) (lf 6375858207)) (node (lf 55531042086981) (lf 126450951569466) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 1130496975696117792) (lf 6778806307) (lf 6778806307)) (node (lf 3293463) (lf 7969714092754625363980) (lf 3293463) (lf 3293463))) (node (node (lf 7046832165) (lf 7822338307344378200092) (lf 7305793463174249873470) (lf 7046832165)) (node (lf 1663051) (lf 8855464086054305038408) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 1130525565012131902) (lf 7584161893) (lf 7584161893)) (node (lf 3424597) (lf 1044923081459761172) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1044931877552914452) (lf 1106053)) (node (lf 26941055131685) (lf 981870487788011548) (lf 8560262136579375169606) (lf 26941055131685)) (node (lf 51132458639373) (lf 8412679180088710447180) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621465800) (lf 1130534362850115672) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7527046286980976582794) (lf 94567328989228) (lf 127555697704982) (lf 7527046286980976582794)) (node (lf 1466419) (lf 954857686116761644) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1035947768177016922) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952497) (lf 882793492458504200) (lf 17248952497) (lf 17248952497))) (node (node (lf 32437673631771) (lf 963886877550231636) (lf 8560181050895361425440) (lf 32437673631771)) (node (lf 105565935550638) (lf 8855464076158700388406) (lf 105565935550638) (lf 105565935550638)) (node (lf 1810525) (lf 8254570516) (lf 1810525) (lf 1810525)) (node (lf 761917) (lf 972888576092618760) (lf 761917) (lf 761917))) (node (node (lf 864779649745649808) (lf 8412490002516081475612) (lf 891813892698193962) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 7896161332227578953792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1130500274633703462) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522857) (lf 891813890684928012) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3375481) (lf 999910174259494932) (lf 872488965)) (node (lf 1062946280693907620) (lf 7379517379178834346028) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 126457528238156) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 999876089398525960) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695879) (lf 100064887128118) (lf 7010483408616565243930) (lf 1695879)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 15435907174) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 792724797103849480) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 117657073172566) (lf 7010555471708161441828) (lf 18143888236565)) (node (lf 106115691323553) (lf 1080969471201902650) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832738461) (lf 138000118136854) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 855760899175251980) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 100066027552796) (lf 1044936280431722544) (lf 1351717)) (node (lf 8486430125394151096454) (lf 12885770304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 1130522265135022122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 104457765568532) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3383707) (lf 792721498568917014) (lf 581639)) (node (lf 11879702695) (lf 1080958476085575724) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 119860995244116) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 122052099080200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1319057) (lf 136348770959418) (lf 7453232287984164061210) (lf 1319057)) (node (lf 1107986675685277862) (lf 1116992771199549494) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973401685) (lf 16844505096) (lf 5973401685) (lf 5973401685)) (node (lf 16712130791) (lf 999892582073188360) (lf 16712130791) (lf 16712130791))) (node (node (lf 120956816408716) (lf 1080989264223535204) (lf 7453250308979743342630) (lf 120956816408716)) (node (lf 13624713411) (lf 116555346772026) (lf 13624713411) (lf 13624713411)) (node (lf 1826977) (lf 1130500273828397082) (lf 1826977) (lf 1826977)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685))) (node (node (lf 819750800901554310) (lf 8855301932278463594524) (lf 891820490707484740) (lf 819750800901554310)) (node (lf 99135754527523827993837576) (lf 9150539933640156676168) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 104465953628222) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1071941381091704852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 1080949681536499740) (lf 855775192826560534) (lf 1155085)) (node (lf 4362477585) (lf 7896107278036934131756) (lf 4362477585) (lf 4362477585)) (node (lf 6107603027) (lf 981902373625217110) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662138928) (lf 127550328324104) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84023517546408279781031942) (lf 1026930675532202056) (lf 8560036935707285307424) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 8486421108292781178934) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 138004682096648) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185273) (lf 891817184522125320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819095707) (lf 1106026) (lf 7305766428382346068006) (lf 12819095707)) (node (lf 117111747289283) (lf 16107044922) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1130511269347491872) (lf 15369789635) (lf 15369789635)) (node (lf 3195163) (lf 6272640659568023879692) (lf 3195163) (lf 3195163))) (node (node (lf 1333122666856742920) (lf 8486421093999130017820) (lf 7969885257028256448574) (lf 1333122666856742920)) (node (lf 58829979639883) (lf 9150620998433449492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 1130512371275055172) (lf 8121098345) (lf 8121098345)) (node (lf 3359063) (lf 765703198936973332) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 882809985133166612) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 1026906484061798428) (lf 8191327257303536304202) (lf 90673421238059478307651620)) (node (lf 15906480331) (lf 8412697194487219961932) (lf 15906480331) (lf 15906480331)) (node (lf 59930564976683) (lf 76967290437640) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647179) (lf 1116987274916986924) (lf 999903577189629974) (lf 647179)) (node (lf 1466515) (lf 8043744281021662281772) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 136354072559706) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 1044923081459761160) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 1080980467862077524) (lf 6272640672762163413028) (lf 50031738740763)) (node (lf 105015575691422) (lf 1080963973644107830) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820749) (lf 137999849668628) (lf 6241820749) (lf 6241820749)) (node (lf 2056413) (lf 1044953867785797640) (lf 2056413) (lf 2056413))) (node (node (lf 2886000675) (lf 9150359765465805717532) (lf 7231979454286396899370) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 8855392024062220468288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1130512369261789222) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326251) (lf 8781505939988143390732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1044953867785797652) (lf 1409392645)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9150666036628746534988) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 84664140333064) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 1116992772475125814) (lf 7969714100451206758426) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1080958476085968940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881991) (lf 1117024657037197418) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 891803990382395400) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 1117010364661170262) (lf 8781442902787499622436) (lf 18143888187405)) (node (lf 141300197695649) (lf 981894675969933370) (lf 141300197695649) (lf 141300197695649)) (node (lf 1576312102153994270) (lf 138001863180310) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3285391) (lf 693631310174011404) (lf 3285391) (lf 3285391))) (node (node (lf 15369281699) (lf 1026906483658801180) (lf 8781505959779352690736) (lf 15369281699)) (node (lf 1646665) (lf 7822338331533634011208) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 101166881923120) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 122052099096596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 139273) (lf 85771235573788) (lf 891800691847462934) (lf 139273)) (node (lf 12819226795) (lf 7527136367765052981292) (lf 12819226795) (lf 12819226795)) (node (lf 1679561) (lf 9150611997831264501844) (lf 1679561) (lf 1679561)) (node (lf 132507192058063) (lf 87963077885960) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 6494019610548032061466) (lf 1812127763)) (node (lf 16711622839) (lf 8855301946572114755638) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 137999715434504) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 882802288551657480) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 126453166194790) (lf 828759099599880230) (lf 2214846487)) (node (lf 14161600707) (lf 1080981565829988410) (lf 14161600707) (lf 14161600707)) (node (lf 2105561) (lf 1130512368456482842) (lf 2105561) (lf 2105561)) (node (lf 3211535) (lf 6051252709085342334988) (lf 3211535) (lf 3211535))) (node (node (lf 8486322024707295297670) (lf 7822320292945868685340) (lf 909835988728627270) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 117661166649416) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274597) (lf 138003206307928) (lf 7047274597) (lf 7047274597)) (node (lf 3195211) (lf 792721498568917012) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 10470121500) (lf 792726996127137814) (lf 42334217805837)) (node (lf 106114751783085) (lf 8855337969871575646252) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1026938369899003990) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 792718200033984520) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214780937) (lf 1117002667811340360) (lf 891813892027105312) (lf 2214780937)) (node (lf 1564735) (lf 954863183674900534) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 1130491476795719692) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058410315186360) (lf 1044939574134423560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1318945) (lf 16107233392) (lf 8560145025396877279270) (lf 1318945)) (node (lf 125907840344261) (lf 7896107289032050409536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1130525562998865952) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389))) (node (node (lf 58827831877675) (lf 112160655638556) (lf 8560262132181328658494) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 13422641224) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 1130534361507938372) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244383) (lf 909818389160312852) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 891820483057057812) (lf 1597575)) (node (lf 97318390292621) (lf 126454307012636) (lf 8781695132953935151192) (lf 97318390292621)) (node (lf 14832738501) (lf 119860458373196) (lf 14832738501) (lf 14832738501)) (node (lf 109412288176133265261609034) (lf 747674506507681800) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 900819990092513334) (lf 972886377069330454) (lf 1302673)) (node (lf 12349489316) (lf 117659287601196) (lf 12349489316) (lf 12349489316)) (node (lf 120960776315090) (lf 126459138850916) (lf 120960776315090) (lf 120960776315090)) (node (lf 811091) (lf 101166075904008) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897410068490) (lf 14228185172) (lf 7305658340891777351716) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 136351656640566) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 138001460477972) (lf 14832853205) (lf 14832853205)) (node (lf 140754267504860) (lf 1071984262045827080) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12013838499) (lf 7527091322972686172188) (lf 7969885246033140170794) (lf 12013838499)) (node (lf 118210990497987) (lf 8855401031261475225664) (lf 118210990497987) (lf 118210990497987)) (node (lf 1062975421309026468) (lf 1130531060959739942) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359031) (lf 8560262104693537964044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 720660604922314774) (lf 11074117765)) (node (lf 7449485359) (lf 100067101294636) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 8412679184486756958292) (lf 1695943) (lf 1695943)) (node (lf 16175177901) (lf 93461307097096) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 105562444922938) (lf 6493992588950267789338) (lf 3288473613)) (node (lf 105015777091763) (lf 131952938975276) (lf 105015777091763) (lf 105015777091763)) (node (lf 999917878962176198) (lf 137999850315814) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 958549) (lf 1071947978161569800) (lf 958549) (lf 958549))) (node (node (lf 51129505521677) (lf 1035947770391609434) (lf 8781505953182282924068) (lf 51129505521677)) (node (lf 1153027620231053472) (lf 13422362682) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14967038159) (lf 138003608223766) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 765688905285681164) (lf 3449251) (lf 3449251))) (node (node (lf 15369281669) (lf 1116978477548388380) (lf 7969885249331675054128) (lf 15369281669)) (node (lf 57730333745223) (lf 918844282260521032) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 1130512369932877872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506497) (lf 747682203089190932) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 918820095219302428) (lf 747687700647411734) (lf 106507)) (node (lf 16040583343) (lf 8412580083304722071596) (lf 16040583343) (lf 16040583343)) (node (lf 1679505) (lf 126458065109076) (lf 1679505) (lf 1679505)) (node (lf 1080995317645164718) (lf 96760244649992) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 115460667555987) (lf 1116998270033264704) (lf 8560172040397571784730) (lf 115460667555987)) (node (lf 34638710399019) (lf 8043681236124437119030) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311441764553) (lf 16845832200) (lf 119311441764553) (lf 119311441764553)) (node (lf 13872496543863466164312) (lf 1071953475719790600) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 8560081975002093977638) (lf 4228112411)) (node (lf 1613893) (lf 14630469690) (lf 1613893) (lf 1613893)) (node (lf 1153043565163249824) (lf 1130531060154433562) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3326223) (lf 7010483400919983849484) (lf 3326223) (lf 3326223))) (node (node (lf 3288653833) (lf 8486403079600620503068) (lf 1044946176573243466) (lf 3288653833)) (node (lf 14564270277) (lf 9150566955237920948296) (lf 14564270277) (lf 14564270277)) (node (lf 8121032807) (lf 1130511271360757822) (lf 8121032807) (lf 8121032807)) (node (lf 3457357) (lf 891800691847462932) (lf 3457357) (lf 3457357)))) (node (node (node (lf 81000834017453136398098442) (lf 864785690750451723) (lf 972874282441244694) (lf 81000834017453136398098442)) (node (lf 132503030833297) (lf 8043699245025388494892) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 1080981565830152278) (lf 14430134467) (lf 14430134467)) (node (lf 17248952559) (lf 909811792090447880) (lf 17248952559) (lf 17248952559))) (node (node (lf 5972959253) (lf 954875280517398604) (lf 7231979448788838760480) (lf 5972959253)) (node (lf 34638576148527) (lf 8486466144289054965814) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007723) (lf 972885277557686280) (lf 1007723) (lf 1007723))) (node (node (lf 10625612834976808796176) (lf 16644137080) (lf 8560262118987189125158) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 9150485886046581620800) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1130496975964553252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 828755799320117260) (lf 3178785) (lf 3178785))) (node (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 8560181070686570725444) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 7896161338824648720460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 1130531063107223622) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 792726996127137812) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a941678341061d4c261a484af07394c1e9508257260b009c1055303a5be35a2980c705086a10e497fcdc124e236fa97bd2711bf94bbe21d854f1b612a5e06980d70f0a3532002c311000a2a5c96252ed895e374a962c6b105414a8e21e80b6952f4b5c95f825b00a21c5c38282c325920c5c0e780a50166054c0b9816f005606440cd814d080a2a5c9518d691a9e34046c08da31b8a370409884fd04262632951c04b25464b14976820f042233e2962c04b25de361a951c717029a1c1467f8d7f1a9a359c6d68db1042a04c427e898c952f029495f92c51a5d001612d8051000a066c54b92a302d64bda97dc82d0ec54be63b1882d0eb14bde6998cdf01ee35aa973d2fb19bd4a8e12d92a3000a066c03392e700a20c443898313062e02dc1a082a725be4bac0e892f71aa236e435686a525f24bf621f85c2a5f707ac6ed52f9847e10bc2dd8d330096035c97c80c30132374c3ac87350ec603bc25784411bb14be638286af0d4a339466d843d0882495c67384c719d618742578c6ea5ef34cc0ae8d50a5eb4bd46ae81651a4d4bd60ae81611a7d4bce30e8d3aa5d701840318d4ca57735340ae8d2e800b001412d80510d624aec0e752e9895e03ba968c25b00a22a5e16181ce800b1c5412d806725ce08bc1888705002a009c015878525d6027c059815302e605ac0468089080a101c0968a97004e1e140c8871504b64b9c1178063048a4ba4025800525de353c6e28dc101ae10ec27e861d07ee4b4408d52f1902e1dca977c1e5041e339c976c24500c61c1421a861d154607fc3c887310eae02640628d4509fa35da002cd811a8e358c6c48d8701ae031400252eb84b60c5c1618d831b72079466f52e98e2a096c973822f258a4b6e18b82c31a654b16013878500561c140598173080a34c46958d271a7634fc107861d09fa2a8a54bca971a5d4aee161829ea5471c4c04f80c725452a5e6b38da31a9a36c46d680c5047e018406b8005887613f400243118e2a2a5c96d806706224aec12d92c5045e4b9e0d1820aa5cb168c1ce52e386524b86161830ea5770c446c58da103b633ba188d2db152e08946e6831125763682188c05104b6066c18881cea5bf051c96752dd83be373296dca9725ae4b166ee92c4a5b320fc3b752d78e2a08c411a806b04ae4b4a96ac23525a706741054737907e1d5a002c11b0ede1dcc39887370eae1f6404c800507e537760b58251065e0c4a54bca971bb94b463b988170fb14b3e38292cd80d2049a959c6b10d4a014416792b2a597027c14152c982d60cac18952c783be36823c2c16f25411d963b288170f092a5e96392c905aa2a5c95f8db50e2e0c4c04f80a502de05ac1418dcd041e08446c58d0d007e052c04452c7a5920b0c96352c9861e0cac962cd7b1a4a03f46774a97952e4b146ee82d525920c5a962ca9725920c4a54bd2c5152d4b2612d92c784a236846e692bb83be33ba54bc7050d5e1a940b9816f02d6384c6a192bb1c1249c470084c7095e2a5a962c7050d5e1a940b9816f1c26350c6b084fd1c1249c470084c7095e2a7a95fc06b257d4b0e20c8400a5831cec3c34813908a204a95fc257040d4af6195830ea57735846bd92b90e2e1c1427e814b13194ae60978d24a56f1c1421b8433256b38049388e08a56702ac0568316a5634aa46c552af813e4ab60508316a557014412d92a98336073a953c2d70ded4a96028825b03360742411c66d0e831d0441152a386820c4a950c705253f01a4095431185863772187c31101620c3a94ec25f0cca1e96059831286eb0dd4295849c8e8b1d143d241a7834a069c35c529b8bfe1bd2371c4910fd61b8c3a1c7431071050e08a8142a50f4a1c3d3529985260a8294bc6d305ae1be2942c6d30e4a0b6437c47bf8f7e0c8a3dbc72125091d1e3a387b6a52b11d4949c52d093d4a4619182b9251f1edc3cfc84f0f3d1cfe39f87baa51b1aec37145218a421c7a945c0ed05711de63bc87e7906a1f9a944c0db0d711da63a18768a50f213c41752858bf61bd2941c0cd05054a0630386f4a4ff1f8c3f7c84f0fdd0a06140827b016d19ce339871ea4fb03b4258427584ea05f4193527b89d649e639186f4a4ef1afc265846d091d49d60098029071149ce035819d04ae0812938c06d088a0d54202526f8e461bea936c7230e4e1842935c7cd102e1d92934c3af24cf16c42dc86b8a4cb02a4057802ca4c71af42c292618e22201441a8846833f067c0d086b8a4bf014c22283aca4bb113c05b525b8d4e1acc26052598e4a1bea92bc54f24951fd641e87f4a4ab13bc37d52538c8a1c7a928c6110c161b3c37c87130d71493e0668333051513161298662897f131435484bea49b15742aa871e8a9b15342a2871ea497339c27e8ceaa48f01b41a79246a49310fc02983d3069a0eba923c415087a0ff2922c7110642210c42287b8a48706fc0db802c8fe314bc38f45018a261c041f6862b0a021c443f89241909e210291fc6bb0dc215fc91ec83110072114401523b842e1e6e388879b104a212291cc645246f149c38f52358d6e0a82232c45308ca02da919c6bb0d8a134c371523181ba0492917c6b30d5217242e1825d039d48b635d86c70dc548ae17982f514c948a64e782f11329489e23c847b00594896319826d0ce1488e381829105f20bac1725221838e07b236fc6bb0dbd) (ReplayFast.packedGroup 6 0x4dee37093458e2220c4422884299e30abc9a2871326b64d6417b8177067e25bc3588cf08f1b20943c64cdf812a25bc9ad935905ee1ac43898b1919be0cfc69482af1aca33c69ba82a299bf02544b7935b26b21c5466f8d1302d24a8496f8d11004e33c41578d1d1a2e0ccc0e782551a364df468c4cdf812a25bc9ad935926f605a495092df004e004c9bf833319be03cc699537f8e2a4dfc6678d3103be07940f5805b1a5a34ac6a08bf7039e09540e985f9046207029bfc71501e60abc6628cdd19b2073c12a8cdb26fb08c41088abaa6f71c5c357937f18ca127c9be937aa6ff02549ad935901c6062c511537d89be2fdc02d8cd0a6f7320c0768d26a6f3205c3ad4d759aea34a40818cce9aeb03ec07c8cd49a7b34f46ba80f719d14dde34186608dc71aec23784d90a221b8a3a1c7430fd54dd612792a8a6e707946a3537186520c3a9b6c6b10545025604a8b18a60f4c1c6c747f3908a1fca9b4c3db08d102569b48baf12e24b149b693650e2e1c14195832902de049c18b815104be01bc9b880eb2616025466e53719a524dbe68880fd199d4db66a98d130656351407e8cd0a6d709c4190536986324d9e18793659a6a347c0798ce0a6c720d441953618eba02629afcddd25ad4d7642287e4a6b70c643d3c7a716d94d6659687a796320be45d7474786421d1c3d3535783160cfa9aacde3086a37b29a4c06926914d360b78316a6930824103802701624a829a3c16925bd174e2e9923ea61703dc0798d1525be33c2976c1c105454ba612f84430cf6198267ccd4d0c3a356239dc26319f2001439d92e899f31cec67c92e99b22077c66f524ba496334267cc25f19f20c4c39d92e908861992974c71304c60d0435286af0b7e153c2638d331bb24bb454f4cf984be1cec95f82630e2602cc0a9816f02e605ac33292eb06824c2c2df830f054e29a46e98dd9086e09941378d331aa212bc06b92f8952f012c6d88dab152e0594974473b84c633e4983873b268d4d0621b843326814d1e12f92c90e2e052c9a3805105864abc18b81cf014a0054044933113314d1e69693451ac91cee131930704be05bc39d533f83ca35f2998d331267e33c40978cf4a67f04dc0988d12a66334546a2813519ed33e667c825f2592077c92bccd5199e03c46654cf995762e8c0a98311257e495c998932f00d233e405a873b8e760c5a997d32f1a4e055469453319ace055c697525797460c4495f92c9014e02d49a48cf98c3a077c0a98705199e339c0ae840519a200a49504ba384c60252551d34d19f233fa39dc2d506251cd621e84048e63150c396c54909850256188930703be025421a8439267102561889307012a077c062804d047e00143968cdb00c602643ab875d0e621cec3c887d710321cd45518211198a019c5d14aa3809a0c4411f806301321d5c3988791032e2a8a5d1c1e119da4d3c031823f007e2e8c13592c319ce187432885a30b56339402980cb087e0f6c04683af080e0d0c1fa4ba3832e018c551c7050d5a1a940ff861d19ce4ce493885ab0b9a2ad239ac19700c608fc10692d703fe18749618ce68e5b01ac12b820725ae088c9a740978e0a36b49388daa812b4c1c1889347047e1c140b592c90656028405380b504ae0c3c0c782a7025a025439a92d7010e4b7c20080970e5a030c66d8cd124ae18741378ba28e5b4bac9ab4097a5d6356469d8ce701ae030c9984095812a025c21a843b08724ce499f872d0e922a8c2a78e0495471c142009335080e00bc03d473586560c3c15392c904ae02d4053804d047e1c1455183e7080a4cec014878525d602643ac87350f06077c66d9339032e16ac0e44aa39546077c67352bb905a1e0a551c12d06560c3c15392c904ae02d40b5804d047e01949aa92df25761874551935783be333c66880d726612a8e38280c319a2495c1348aa2a6630134382809925f21d5c0ef84a70e6233442a1876f2496046a95dcd2f152e4cc495d535580ca013411f935101321d5c398879126a6019411f81970c3a077c0ff821119894d4e6978d1901e6336a9a8c0c3017e33129a7c1d903be335a9a6c215042235fa9a5c1d91ac54d260ef8cdaa68f077c66a533f809a08fc3aa8099086a10e40ef93398e0a339c9388ce4a60f001498393471a5a4ce40ab8165267e3592983c05d00c2018c6a48d8d02de4c1a9a3c0c319b14ce60028d2d26720c449a1823f0e0a4d146b2816b25920cac05a830f054e4be425385431b3a12ac2ac8d9aa68b03c468b53438e0a10d421c93419b3249c46cb533f8a9e367297cc04b01324be4077533981a6035c99c533d909e1e9a99dc0c3017e4b0c66253398f0a352299bc0b3062d4cd6382806d24e2100420c8d04a66703140618cd4a577019438292bb1a9a02643ab87590e621cd43b78763023603bc27e84a70a8636c2998d2bf0186336a997c15702ba3512996c4ab18dd33e61078cf8a6571ac4352816b25920b3c18b53299b3216ac6fc5327907e1d2a992d2c319f94c8e3828d491ab216ac9388d56a4831a8c38892411051495e92b8cd4a64300fc044531f907e1e4298ec18b06814c6e0aa8131013201ec98cc755107a1d22961c43d25854c5e21a84391bf11cf63e780990e7a1d7a98ac73526271d6404c531181320e643ac930f905a1f2a986c04d009e365a961c0670e0a4b0a985c7130d62)) (q (ReplayFast.packedGroup 6 0x34d298bd3171c0210c470453f98eaa02629fbd2c31bc54fd60f58db2a7e707ac70353f183d637aa9f7c31f05c629029f6d3d5047a369a9f5c0c30d0635a29dfcdc90b6a36fa9dac0b301624dda9d9c705086610dc6f192711bc14eb69d682490496364a9d6cda1048e37b29d0d2c31a194bde97b8e049be74efc6f9538f863e2e929a6c4fd1b81360e6a481df1a9d351e9c981db1a8d35f627e853496cf01846ca8cfd006a04c403d42b18b564efa154c2b1055249023d7c61d16b91e1e3c380b1014a34b43d78d2f041606740ed8d2a8f5f1e1c69687af16ce350a6adc0c30d0634c25b3c1df03c634c46ad8d408f5f1e1c6968b671a7e4eb468a8d270e0a1ebc69d8d4589fa344630e8c928f5f1ebc68a8d2700c202cc05280490e0a49c42028d3906860d3c2d58d37006a0ef41cc87c9107e1cbc00680d51a212d9e3c38d150d621a940b982d31a6a349c69681df03b634c469593931a5e0b8c5b381c715a12d9e3c38d2d03be34c40f18d411ab6345469381731a6a076c69593931a5e0b8c3d78061048e05b469480c102a601245b38d4516d12d9e6a187050d5a1a941018b670f22173441f92710eae34ec21a80989ab702cc05893a09a8b1c1435686a51a86173430e92711a751ebe05880a50322065c1058d2e8f0f1ac435280f71afa1e1c6ad82f705a61eba44ec705086a10e49da47af855e091c68a8153016601240ef81db03c6360c6a293b71aa2353c6a38d5f06664e4c9a6889d0f5e35326c1c1db03be0abc6c18d6927660b8c5684d8383b6077c15780b115a20b8c6c08d8306662b626c1cda52726360a6adcd7d01ee4e3c6b681df03c637446dd83331ab54fa630e8da6a71f02c407b938ea75f05b40b98d6c8f0f1e1c18c8d7d01ee02c40ef81e31ab64e3e995938e9ab74ebc6dd482b908a20ac3514787863235f407b86b10d4a0bdc1698d5b27d24faa3a8c7510f0d4fae04f80b103be078c6e293891c214fa60b6809f0162077c0f18d69271235e29dbcd5d02da35126adc2af05ee34542988175276e34549f484ab1ab54fa629886a50d5e2c0c2ac84c0a76f0bdc68a853102ea4edc5688115030626ba6bec0f71a2a02cc05880a50e0a1ac435286af1a923594995816d05a6364c6ce8d7d27ce13f46cc9271080a365c263802b095e082c6c682e316b14f9e38293b705f22d7a9f2c705174935f607b8d6502da3674058932b1b261ac435282d31a2a352438286af1afa36341718ad116be13f46cc80ed279b49c42638b589afb03dc6b2816d1b3a02c468a8d4901660294382820b005606742028d7d1b3213f45d28d9106664f329f1d2e903d6367a9f0c2e306014f7e0978d16a7bb04bc68f53db99262db408a8a22a7b336d49c98d8aa7af4b0c6d65395a6ee368a68ad39502d234529eac243047236ea9e9c0f71aed4f4605980b1086210d46fe8e13279f16fc33253cd83ca363a9e5c0311a2d4d063829340a793092c6da4d7fa7364aa46bf52e5816602c405580a50e0a378c93884051bc200ac1a184af25ca075a9e3c0f71ae54f162578b58a55302c405592a8a5630a9c05880ab25614f0e2df92d11b0a07a46ff53c1816602c405580a500921c1493884051a7200ac1a1834f03ae34dc2d193bf877a0e629dec5a303a14eee18c828aa5a302cc05885b70cc9345696880f71a294ee621d92b6a75f4ebc6f553b78e0a2c229dacd7324e235c29d9cd672726358a9d8c68d050d4ebe04f80b127114e560b49394a75b1c1421984371a7649c469c53ab81ee35b29d4cdbb055e34c29a6c0b9018202ec6a28cf5066608949d452fb84a24d323b8d2fb0ee14b4e9ad8b2c8e6f003404c87370e5d1e563fd87949b0336046d1806b25a51ebe0cb87af06091ece12986608f5f1ebc3d9882d0ff61e0c3ae81c90132168c21d92b704a619929d3d3a71ac14e4e0ce9392a7531a3414653a785c636d23e3c82d0f8d4e961268d8ca7471d7c1cd87cf8f6a1f3a10fc067043e081a9d0c67d0cc14c6698c8098a73f1d5c04c539d9b460b8c6dd539b80d64dba9c9c06b043a0822968c0f3272535d60cd92d09a7b35d469e539985c6046268ec0f31a394e5e06080bb1ad2358c9908cf6a7230b8c0fe47e5819a1f929bac05126e94e060b7935f84a20c4a3f2c1692542006c01380690d621a946ee82d3049e074405b87e505154bf603181fc99bf07b4419c78d106d1f9632b86ad0d4a4bf23c5c2f104ce0c9a39fd3811a2601a404a87170d621ab438a86af16da4e440bb816925424b7c01380130542337c15182d7175e32ec175805b0d762fdc39f8abb0382099c19387b90f76211441a87e510661e2c251859918ca173c26c86e48f171aec3828c9306be0de4632846f0a221364247473f96da0bac0bb86b10d4a1c540dd8ca50bd24d7c16981c326de08c413181ed064e1cfc3c5530b849a082a3d4c8450f511e4e40b8792824f01a438281270e2e0544037930b272b34449c9c0fd1a514e469c6938f9a5203cc68a538d81fa4e0e07b8d109a274e0c689538b8f2a1d463fd8750a7131a34145538781920894141532180ce03241129320a7074e0c6685385a6c61eea9c1c0fd020235146adc5591ab54e06358937f835e0a8a9b7c1a304aa082a678c3bd1aa9337e35882d50541025604a8cdf19e22c6239cc795001a1fec39c4cf199e24dba9bec24f039d) (q (ReplayFast.packedGroup 6 0x54c0249401060a0264a0583930e0a1a9435784c702ea4f74188430586020acc68a878727364bac0a98757107e1dbc08d80d7060a34d2a00c3011c0e37ac68a878727364bac0a9804928020264a02940b82e6501e6d382451bd950163c3939b1a2a05d4188824525dd50061808d3727ff05cc9fd93ae9a6f0acc3c38d1502ea4b8c6b580f71c0e1e1c05980b1015602943828d3f09fa34ec2029241069e34da9e0cd150f0e4e6c9758e0702a601241808deb1bda369c1228099016602c405580a50e0a1014920834f1bbd4b961808deb072634543c3939b25d6012438286a50d5e045408893c102ee05ac0b68d451a6a131c6d38ded095e0914637861d25c94f7612293cd9a5e36c49e4c4af18e94f069e082b30f0e34ce9718d6b01ee34ca9e0c301277b4f746b652d18e0a2d7c1718d2f1b6212bc29c52b79c0e37ac3c38d15016602c405580a50e0a4ed42029241069e35526f9c40708010c0668a878727364bac7038153009237ac95480990eb6205c3fc8df3276a0c046d692b725a2359a9ddcd7d1b610c066f58df3276a34543c3939b25d6381c0a98049255202643ab883f0f220b8c18081fd041a4ef2180cdeb1be64ed41718d150f0e4e6c9758e0702a6012495480990eb6205c3d883930566027c05880ab03224e6c95486ad0d4a07440e785c3054e1a349dd8300a77b37ac6f993b505c634543c3939b25d6381c0a98049255202643ad88170f620e4c159809f016202ac35686a5050e4ef434685c2a77b075414182a706320c029dbc6af0a621a941c984c70e0a2d7c5ac84fd095e34ea9dac787273634549d1c73f19f235829c6c61d07f14b463c3939b25a14dce3c3939b25df359c968c0f71a5d4ade0a9816d1a5e36c425792b189fa14e2954c243279137ce7038deb1a2a1e1c9cd92eb02a602cc05880ab014a012438283e70802101420a92c3080e37cc6da8da90496490404c4df38056381c68a878727364bac0a980b10156012412180991be649046aa82e30a620e4c35286af098e4f1469b52418eb220b43e58343005601241de93bd073137ce68a878727364bac70381530092090c04c8759105a1f2c05880ab248205b49de8df2a48334543c3939b25d6381c0a98049048602643aa883d0e9249046b78cf7006a4cc403d52418486381c68a878727364bac02480f71a6e33cc69380352635381e6f58439086e384c0b68df7a7fe35ea6f5d3b5056535e62028dac9a8b4ebc6f3816b1aed33c69718dd8860b4b8c69942b385660c146dd816b19e10c163c3939b0566368c68a8d4f05c602cc0588705060a36fc9388dc1279e37346a0c61d16d90fc612182e30012002c08f83f104050c1668a82b31a9e1e1c9cd8da305c60c14678cd6901ee34c2521c02b039d0c161c986a50d5e05b469884c7278a3712159cd150f0e4e6c9758153016602c405280490e0a4e3415986650cc24b442d185bf060a08f46a2816d148602643ac882d0f9633c40f58e111a824c242578e07073a0d0c2024cf183d637fa521c7150f0e4e6c68a80b3014a1c146788d571bfa36ac6ff843305c637e420093352586491c22c8211046237bc1e48a4299e31c543c3939b1a2a02cc0528705086e10c49db8db11c22381417183c308024b0c22c8d09046233c26a2c2b30f0e4b449c681eb1af133c61088a42860b0acc3c380b3016219942df85a325a24e3468a939b25d6054c02493af060a359c6bc8d711aee08e41e184371a52026425793a2860b4e349d782b30f0e02cc05886650b7e168c9688d1527364bac0a9804902d634d49f68deb1bc2379c1e184af086e1cf41cd42b3a71a34543c3939b25d60124382800527da35141598787273600149f6938d19e2358c1824d7f85c62cca6b1c4351ac50c1668a878727364bac00293ed02a6012404c875b102e1ec41598305054e0c0c6fb81e51afd37de68a878705c64aa49b94cf19a2a1e1c9cd92eb02a601246bd93a702da384c95b80990eb6205c3d8830103ca4ac2159c787273600149f6938d1a2a4bac0a980b3014a01243829401056635846bd93a702da350c70980d7256e02643ab8759107e20b43b787cb023e13f47049271080a38041a1834f095e0e5c1de8df68567012468a8787271a00149cd93ed28020c6c975815301660294382940725de185430e861b1ac602643ac882d0f960acc9db8d5924e210146938d5706860d3c2578cf1072d37ce05980a500921c147029271080a37f41a1834f1be5358e382889d08765012159c2e30e0a2d7c9c68d150f0e4e6c975815300921a9437e86af01321d5c3ac875b107e20b440b876f0f961ec418382a72816358c0b682b301ae046428a82ab09f611cc9e68e049ac74e6c38a92a91ac608bc1078a5285671e1c9e08d3a85570acc1559240a81702cc05287050d5a1c5435e8cc316ca4aa4200840528130dc42cf52efa5d6054c38286a50d5e359c6a692ef02da02646978db10eb21d6c06b882d102e1d8c3fc8d7d1b5a025c93884af098e03bc17c8b58a80f4bac0a987051a264d6c15394071ace4bbc0b68d2f1b62035c97c84af192613f404b540785c62db2a02c43902da4bdaa01d2711c0950069cd92eb0e0a35169d78d531bda369c6f38d3501ae3514972c153276602643ac882d0f961c146f192e524e20a9c6f084af25f14ffe07b8d42a7fb099c5d953fb81ee) (ReplayFast.packedGroup 6 0xfc46fc843f1a2b198405b86830f0f032c11a43f180d60964105802b0e0a1124202430585c613f408a811700c2024c0248705072610dc18280cf088608046d6873900da100405d802f016e101c03d823726310c1621b839309fa01840248705088608046d68d670e7201b420080c1005e101c98d8237047a4e52100c4430d5a1a94035936f04b2054e33086650cf61722049c0b1016634540a980c30176024c6a78cf525864ddc9da409382a602ec0618787016602c4382820102d605b40499335060a290c69c83f11bce381470982e30f5d0fc6182870516be34e405880b30f0e054c061809314860c1405d9335040205b40b587050d4a1abc1718d351bda378c30e83f109824cb46f24d3981661e1c0498305040205b49cd80ab0e0a36ac6978db11a7231d42558daf07b22f841d683b3069a16ec6d483c91b6534e63c3815301264e6c100816d1b560c1438286a50d5e13041ec805917c1290e33093cf0d0636fa182c153017602cc0499335040205b40b5878727361a943578d451a6e290c17183051c0a0fc42608e0309562d621f8c55904010c16100816d02a602ec52184fd0ab203ec7054093840205b40b5815301761e1c9cd870507e2024c67b92b90609341670984af1a850c1635786a50726131c3828de71a6a37b468184af25860c146374cf78d5e1a941c984c70e0a4f32049c6af040205b43528393098e05ac0a980bb01861e1c9cd8739148633cc1718cf7030213f40498dc499ef4f14159d2c31a1106069db8e0481271e1c9cd8153017608040b6873902d633cc1718a4301ae0fc40498d1525d602c41a484fd1c26342430e82b31b124c840c0938699e7379c68184fd27ed290e70392c319e51ce66d88cff09fa4f5a1f8c6af040205b43528393098e05ac0a980c30f0e4e6c05980b10e0a19846ad83f10d064e746e284af16a90fc60a980c3016602c4330820102da02ec3418d011b8a4b0c9a643018d06368a100c153018603043c38d6904024b8c6b5420182a6030405d8cf7258635cc3c3939b1ace08046bd861d0e0a35b418082e3068e2d746b783eb08462d12180c153018202ec67b92c31ae61e1c9cd8d67040235ec30e80c30126345497587171ada0b8c69480d70566052c9cb42b3809200cc0ca8739040508060a980c1016602c49f5866082a71e1c68a80b301621c1418081531aae49c49e793b482a70c041598d150f0e4e6c9758153016602c40248201148605ac0b68d05256a02643ab875b107e205c3b787910fae1fe469c93cf0e0a34e49388d711ac60fc406b811f05c634446f14d639a86358c6f64d71a776025a69ccd391b5637846b1c0d71a430b8c08f4a4384020c0468a878727364bac0a980b3016201243828a4302e634146f58d21278249c49b98d710ede20fc3ab8d63013135c608d811d01ae0b8c69a4d219bd6290c0b98201060202cc38293731a4234cc9388d63a5724d52699cd71256e4c5a690d3731bd602c405987870602290c0b98d05040234549cd92eb02a6012438280990eae20fc3b787910fae358c690927107e2035c08f82e327550fc669a8d3b07e24e32521c7872736290c6f580b101660c046828311048a0acc9718da4948737ac3c382b306024ad41008d1527364bac0a98049013234cc3ad88170ff21d5c41f87d70ede4bac0a987052732047408d800914860b8c6f08ded24e24e346f14a438eb6205c3fc8a42a733054c52193bd27071c1495cc2e316bd358e95c8d7a948714d46d8475f8ebe0262100c301056634543c3939b25d6054c05980b1015602940248705040205ac0b68d451a0a34dc95a82e301321d5c3ad883f102e1dbc3d88deb148649c46b18e072706035c08c538385c61bf428a8d411c0a330c27d8b6d06060c1c30a861b05e60aaa6a0c2e31a81381e69f84fd1a75358e70984fd1c0d290e9cd8d3705c61c146fe84fd1bf20c1c20282a7148508061808787016602c438293d302e6341410093c124e24f3c97980f71ac54bce6a184351a7534166828243048a37849e78dec9a0b4e6c6d38dab279e4aa2100c20127a605cc1808d150f0e4e6c9758153016602c4024870501321d5c41f876f0f22341493893cf26e64e0c08c800701ae080c9798d42a7074f4c9b9817305c64fec6b64d059a7236ac6f080d7273108061008deb1a0a358e6b18d7a9a0b0c04059812f02624ae421a93351a4508069e981730f0e4e6c682820107eb4aa4a034201a7a6341408a812d060234543c3939b25d6054c04f80a500921c1404c8757107e1dbc3c887d726e6348493893831af64ebc6b983f10c3a0fd4100840700ee08340478cf6a70704bc9c14d219ae204bc6904d05825a0c041598787016602c433293cf1ae204c4682932127854f4e9ee93d31a7d4f7638284fd278249c49e8cd7301ee34ea9e0c30125cb35c407b8d38a56f04c499a52b5816602c43829377277237f49e894029c0f1c1495a4d458e0a37846f3927109fa378a69bc09709fa36c2180cd150f0e4e6c9758153009237ac70383011ac2353495b824501310c1630e8de286031c146a2830516be0c049ff8d451c0e37ac68a878727364bac0a980491a6e501404c4d379a6e35161808deb07261e1c9cd87050d4a1abc0bb816b02da35146d38ded278234d426384af1bc6187427e8c6e860b4b941808e071bd634543c3939b25d6)))) (q (q (ReplayFast.packedGroup 6 0xb8c22d824f0c3601b4382845b016a10141a783430056093c12181f524e24ee4024871501322d9c3ac875b0eba20b440b87fb0f961ec440c830706064b0c1188a530f8a19543b1826d1b7d1f1615380510b46074a3b1c0490caa0e6413683bd1b79116e02b824300a207d4382927100da4ee404980490e2a02643ad88170f621f1418192c3248e10f43b18231080202dc5b78a5308b609b46de8b3f077a36fa5b3d3b90486012404c8755107a1d246e6806d0e0a4e8454bc211087a1ce66f984f68563028c14540b98066060408b873901720ac405d8cf304a2186a158c117030200cc39c80b9055201b438280b5080a0d3c1a1823724e24ee40b08061009202643ac882d0f960ac4128932d256e16ac55142b1822e0aa40248d451b260ac46ef40b98e0a02d411b86a524e21ab42e681f527720584030804905ee0b8c13080b9013202ec99a93a116d216ac99240b9846e1a9435685cd02c21d6c40b87b101720c1c5b48b6d0c962dbc0e38d970b4a1a346cf40b98eb6205c3d886a50d5a173405c8da08e73060404987390c2a186a39cc033022e1ce415482450e0a0604938806d277205840308093009202643aa8759107a20b43a48a97265a4b0c923843d08021014203801f068602dc6ca80cf0b562d9c6b24aa3a60e364254bc1810f8b024c30ac06d0e0a185239cc1170d4a1c140c092710d5a1734019816100c2024c171873916d22db43258b6f0ec710f46b747398e7202ec9d047399b42090c352870524e21ab42e693b9009202643ad88170f6202e230ac43d01a213ee6b5840481732da40e383068067045c01980b92736369c0028ddd25dd02e601980b909f6095c1268d9303be36ea27dc0b903021c1403684fa85530c446f640b980661c140c09271022e4ee40b08061009236d46c68da70492185405c9315055118560198da704a2382a154c76301260c5c1538a971a5d00ce0c0806d022e4ee40b0806100921c1438a8033016a08dc2008405080e00ac00b8343069e0aa49cd824f1a6e36a46d18035077a030c39c809900de1d54118883d0e921f1403e8369154615e40e042a9830201b43828033016a101401582370552093410486150c374b0c95a4615841a045c3528705030249c435685cd00da10049dc81610c2a4b0c30d8b6d16d2192c22e8b6e8c37018402480990eaa20f43a4806d0e0a1004203811500fe33f40ef8d008c2b4b746d042a9822e36d415480bb0e7100ce0c0806d022e4ee40b0806100921c1405c803300a24e6c69b92a90132491c21e8da92482101205cc06d012602e405d8739041600749514033822e0bdc9d68705030201b49dc816100c2012404c8755107a1d2401982a909f7082c015873489ef00bc03e431b8c96287a154c117277201840b082f7275a012404c8755107a1d243528705030249c435685cd00da34dc6c685ab16d2045439c843d005e37cc03d403380da01843828db5040e082c106802b033a100c6c58407083200cc03e8d0c830313f40c082a91bc6096c1288d88855313f468a8dad030208dc08b8e09198613dc27d93b902c2018402486fd05c62db430a861b0552093c6e080c301321d6c40b87b1060e0c0c18d82ab1c0d0aa608b84fd1c1234546d68181046e4ee40b0806100920aa402b8098855313f46cc819705c62db430d8615198613dc27d816100c21bf43ab875b107e205c3c887b103fa0c1c18182f1055134560c084fd049a3704053936f1af1060608b84fd1c1213dc27d93b902c2018404980491b0e36b412281811a2a378c6b880990eae1d6c41f88170f221ec46ff8df49ae303040618d711ae534566d682e311a6234405b80d11a29060608b84fd1b0e36b404981811bc60c4c6ec8d991bff37fc0024181887e37e417181809b0f13f46c34dff9bba4f1c7034df5812636646fa8de31bb20c4a6facd99032e0914661816100c21bf417181fd04060c0c183862d05e2186c1544d8780d6361a6ecc1df1baa0ca46e04d87a6de082c6cc819d03b6361a1f8c06d08921c14202801f07e2198208bc1171bb2094c12e8dc51bcb077c6ce4dd98886045c33086830cf637140f58e109ac70ca46ec41179ac609741298237016a029c27e8161022e01843828de524e210049618415080a0d0c95a934d0cf6116459f8df51bde0f246ff4df587860ef46fa534d8cb6168c95b932d9b2e077c6df52b7809210dc98a8d94a56b030c05d8d009b2b01243e58399077a36540ef8dbc9c17368c6f5c1df1b19379612e82531b1337046bcc1df1b3135be3828d6e9ae337746e04d6f80da101400f83f09ab7110c33086830cf6356a182c06b041600741824d159b8236b417b87130e2a033c0658d73067e341c118878784224fba1f8c70500da0fc420043058e2a01ac103820b016e06743c34117822e0c14056825f1a2a379a182cd3f060a379c07b8d7725923762182c2e31a2a36c400e80190415045e08a811700c201241828d63046e094c12f825919e6369c9d98dbb017600bc108931900f1358e22180930e0a19846b1806d080210142308d6b803e02da6b1c4430cc219ec34184fd1ab74fcc6e04d39841e1cea182c4fd0e0a0b8c182801d0032007c05680af041635e268ac0930e2a0b8c6d8806b04b2081c105819d088634521f8c461016d0c1627e80930e2a0b8c1828d3700d60964103820b033a) (q (ReplayFast.packedGroup 6 0x34ec04c893f1c1e1d5a22dc70527910c1e08b824f273600cc03080930092348408983f501321d5c3ac883f105a1f5c3e58d851a2a34440c0830708b635141a4893f1a1134560308049022e4e6c690811307ea3452690c117273601840248d2108860fd404c8d910882379a6c8c757107e1f5c2218117273611040c04d21822e4e6c22183f51a4136166d382a90c2a24fc6f14d2180c2012468ac0990eb6205c3fc8d9e99e736ac25b8cf31a5d1ebe3828dfd1b62384c93882e30f5e3812688c759105a1f2c3ab883f0fae1dbc08b939b0066018404980490e0a06042a184a7060e0e5c22d80091a41060601980611c2636c40c0893f1c092cde4a380b6927f0d249c6445b8eb220b43e5939b08b636b23e2c15f02c2379a1f5c0332705045e08b825101260c4c19492b300661c141f587c501a2185408980b71b320c4403589410c3a36323e2c11700660fac089831104a2024c189832925661c143e28dd324e203446ea80b700d6250430e8da48f8b0fac08b825101260c4c19492b300661c1435686a50726345418885cd0b5624fc3e243eb822e0944049831306520fac21f8dd287d7045c128809306260ca46c886a508861ab41c985cd022e0c4401987051be9045e08b80d10066024c38283eb02260aa459b8de100a649c46f18d63016e09346884d638e0a01ac9f48940966f0aa46ff8d9287d7045c6c980330e0a1ab4352843f0886380c6f041178066024c38286b10d4a0fac6c28117166e100493882d325e6358c9a18d33855e2c22200c705085e00cc0868717262e01b420092c3248e153c2a48457029a37bc6998dfb078e276a59bc705085e024c019810d072610e498b806d08021854923854908ae09346ca93a7166d361621787051b0a4ee47098439086a500c6cb4d85885e044a1f5cd3d0066024c3828d8507d603445af8945128e02dc17193a487d7057c03080491b0a044c9d680990eb6205c3fc80330e0a0fac95c8053012649046d880d11c1149060af8d9f806614d21f5c03301261c1435686a50b9a0fac6cb4d8588864eb46cf843f1b09367e0af8061009202643ad88170ff200cc38286ad0d4a0e4c2e692411b3a36846cdc539192212a41ca85a51b362f841f18d9ea48300cc38283eb9bea00cc38292b907d537fe38286ad0d4a0e4c6ff4e118f92383e41f87d69c1301ac12680b69c0f01b42004d978e0a1ab43528e010b9a32445af8c93128a192c1718c951b560934035820704ff09fc05b4d119a22369a6c2c0330e0a365c5af82e31b564e4c0ed8d849c070aa46ffc5cd1beb16ac6484df381261ac4352825106260c5c6f8c329059d00ce0198d3d8a9e152469e41538726054a6b6c54f1ad9054e35686a502a537b6086932e9bb31c142a1872d8d4a1abc3964b6788720e4c38280930a86129c0248b6706860d246e193291a8a0e6a6e1c7051b7b01b42024b6788721c140498543094e01241cb839d078216ac5b34daf855e2b3630e8acc9a2b1ab43528d149b5309741f84d9587820ef46f84d8784ba4f3a6bbc2af15a135c618f8b2c9ac71c140498d630a8638046a184b701f6383a6b7c1e3277d02e60af8061017135ae157889a9ac7112c2278e009a8b0f042a48e029a6f19ec7064d1584a61984332867d0b91342604980490e0a11042a184a7072e0e741e085a30cca15247074d0180da1c142238405069e024c20083e705ee043438b8713012e36a421c83bd1b6a4b0c1f8854f08ae33fc0a682531ace0cfc0988da3063e270a679c0fb1b5d116e9cd83490882024c02487050a86129c1cb83c108b533c604987051b2e112c6968543096e03ec6cd4cc39b8603ec6984b678a92366a54bc06b0416067499f47c581a202da3c1c4410a851d8e25392f887d736d4035936f1b42076c9ec430182be0184024844f0f064e6c12e93cf0cc236ac3b183eb0f9620b43ac8099047a0c023c1c093089e045c27b8e0a8ec70c0c1008daa86070e4c21883028c3708f41238d8e89ef096418243eb8e0a024c2278543094e01241f58349073a0e5c2d183c10cca096422dc5491b5d0fae1c98303840236b208bc44f0227094c9bb40b981ae0abc97c4033822e00cc05c81130302379c159c30309ed0606159806102be0602159c0bb0565060670982450e0a49c46fe843900da012404c8755107a1d240c08dc5258610f439c8d0883031c149388e131bfa10e4122804901321d64416878308b6384c1228dfd009236740cb85ab03920abc69f4113806602e46d8806d26de36740898093049a185205cc1170066384c70280b90182030c05d8d771b8a34246ee8de70302087e126821e8173045c0198e050172379c1f584f79b3a33c400243eb80660c0e089809304a2358c18940b9822e00cc70980b9273606066a08db08173045c0198e13086a01840af8049049602643ab883f0f22367405c8db10c3a0b8c0cb8202817300cc6ce81171c2610d4030815f0092092c04c80b90227077c6e240b980d61d5c41f872f0eaa20f43a4803300c20124126821f040e082c684820d032200bc27b807907d6044c0064033822e024c0c0803301720c0c30d80bb19e6096c30a80048c3700cc08b818101720c0c154824500da4ee40b0806100921c1404c8755107a1d2430d80051b762a5c679473984221ce230dc1810172116e0498307849e1852181c16100c2) (ReplayFast.packedGroup 6 0x93c1818762860f0acc00480930e0a0c1c1f8806d24e210146ab802902550fc608982b3012613dc181824d08c10fa6004873f0c3a34640798d2e860f0acc3828093060e150c1c9872c860f1a9408986ad072617349d682b30012024c0248705012e0c1c1f3806d080a00a41a1834f254235546b09323077a10e41cc89630f9620b43ac809901764b0c67a43078d4a044c35683930b9a4eb415980090e7e024c35886af262e0c1c18182d3098e09341f4806307e218749948e050e7234ea1f8c70500d2024c09580d3012e350c6828da1055e4be406080bb07e10c1e35286ad0726173400480931ac2352418380d10b5601ac1268961016d0c0e38b870506050c1e00493a28567002439f8093016a14e49cd861505660c1a30ac0b5015e044c9cd87630e0a02a4049812b004e074435886ad0d4a0e4c2e1937d059a185405a80090e7e1a3492792ef1bee18749e8476380121cfc0498d610c2a33e2159c2b30c3a185421f8df88a7302d404986150a711ce62578c7c8a73044c05a80a901261c1427b812b004e0fae105846087d31a9435683930b9a0fac1f444f780121cfc6b08d491a8e33e2230c0090e7e4d4c217861d08b734ec0798d22885f350c200c0f31a490fde30e8d2e87e335ec96f8d0c87d736d42d58d8c87d3363469782af16290c0e03492cf0256006c05b80c9019a0542089c4430225045e00480930e0a354c6d38069260a04aa04bc16302ce34fa019c8270f861f04193400980ae045c0048033012e0c44002818103be4d0a04bc0330012045c049871304be0c4c18b92e907e20c0c16183410a9e4b9c04b43039a7a025c0ef93411b39025e6e084331b8900ce0198705012e4ae41814305863e2c9a181c00906064ee438293550552379c938843908010c0e04b8009085e024c18180511b0e09741f883051bc210c46f14305885e198404983f100661c141718d5b16ba23141f480b708c22d02181cb371542045c01986b10d4a1c4c181854f067e0b4c18043038606379459b430380122cdc0ef934086034f9c9f240978012045c01987050e26025c9dc818103fa10e421a83010a9e100419f889d24e2378c18f93e486031c1497b41fd9b6a01ac9b792c683034c046e640978012045c04981811b4e07f404b83e708660c046d841fd886e0c0c6808db0830310bc27b4009822e0c140048181000a2a8a0c0c009060a024c12f831725d2060416192e6830300241828bdd27c5002e221866080130c1408b803300c2012438287c514864e6c9f680990eae20fc3b787910fae07f40c083eb27060aa46f092711bc6358c30e938d07ee00240058407023607fc096820d0422340c065808e87d706040fe87c500c20124182811714864e6c9f680990eae20fc3eb8755107a1d24019870507d60aa449f8de300da4b0c21e87391a050fae1f5818183fa1f140308049060a045c521939b27da02643ad88170ff200cc38287130e2a36d46d3818108b636ac29c87630d2236cc3348c948ec701441ed85bb076514e601984a719e614e43d741818302290c9cd8da70f8a01840248305022e4fb404c875b102e1fe401980930e261d8c9f393e5067e153c9684763a736018438282a719ee34bc2a180d70ec50606521939b1b4e07f43e2806100920c1408b93ed01321d6c40b87f90eae20fc3eb8033088214d40c041fd8f8a01840248305022e290c9cd93ed01321d5c41f87910ede097454b81fd088619942db93f083fb0974028803300c2024c38282e3118a047c00381fd0422110c33280b70b6e032c0f58d0a952f09749cd84430cca16dc9fa4a43952e1f14030804914864eb404c875b102e1fe40198bdd19e214d46ce4a97860a2d6c0198a430d4a1ab41c985cd0f8a018402493ad01321d6c40b87f90eb220b43e583050e0a2f746d08d8d152e2d9c6cd8d9c952f02d454b4bdd83be0c12521c30514862d6e1f58aa183be364a521c443060a045c6908dea8f8b057c0aa8d6d0f890c1608b803301261c146618a431b9a00146c78aa11b7e351421f83051b4618740f18dc907b6016c5ee430584ae0c12550c0051b1e373438286ad0d4a1c541c985ab0b9a323c5ad81db1a2207d430e81f71b822a8496182309a23368c12b8d809487330c08b844325d2097c6e48d111486078c6c74d118126097c2218665062e4ba435686a5072617241618db89987045c03080491b76057c59b8dcd049602643ad88170ff234446df843f1b76057c0198cc30a6a3712688c117166e00cc68a939b1a212cde08b84430066024c3828b3695930b8c1578ac89a8b1c1497f4aa383be2a8a661c0930e0a150c25b8cc29a43024c27b4b3789ee2cda68ac3930d4a1ab42e687051b1e37d46e64d118e0a2cde9ce8b5e848b37142578d30822f00cc0498705022e01441278245085e2cda122c2451bda3774684c54f0f89091608b824f273601441318033021a024c38b8705048a34246ee8d1114860c4497780d10c2a02dc0338941029a18744338d730262341a688c43f25c934261228117049e4e6c02880330126116c3828b3781a22cda22dc2b3270610fc6f04307888610fc70042b3887e36aa122c03301260e4c1838d0902260c44122845b1bb20aca684c3070066110c188824508b61104159445b87261a943578531098e116a122c1170126093c9cd803300c201246978615048a))) (q (ReplayFast.packedGroup 6 0x3354667804d048e01940ac82af022633bc21a861d19b64d249c9821f041a335c66280bd00720acc1f68b088127344c9b2809701264e6c2a783f0812f0024670871302da0cfc049939b012e37046b98dad063e35fa04bc09302da1c4c19f809682a7066c0e04097a73600243828cdb19ba3354182840105c6025c18f825d089e054c5968b270cc233941f6867b164633b422c842316420eec671416d801233840048ce7022605b40494181874a130a0b6d39b001233bc6a08cda82a711346c340939a26024c9b241178cd2169c65940938126153c1fb4093822e1ac43528713067e024c6cc8dc11ae60c7c16984611a75024e29a80b1014a1c4c08b833f012605b42988153040e116c11181811aca4d2c6b441818d621a94169830109f213fc37e8181063e4d6412286190c260c0c65f8d2d15b20aac1708b328607076456c82af1a5509166d081d91b15060635886a505a60c0427f8d8f19824ea456c831d26b614045688301022a26bc0438af082a71ac435282d30e260cfc30d8153030235946b38d7b1a520abc18141818602057c030831f018a4d641f78245009602643ad88170f62060430e8d8d08c30abc56c418182be36846da82af27c1054e0a9939d25a505b63898117067e024c2308d8f1ad206046e2804d02d914d60048ce7022e024c21784610a6a14e60048cd48a6b186c0048cd907d2031421a80090e0a11042a184a70a7111863898117067e00243828cd524964e3a22dc06b0e2a4b54103416d8c36057c030870509fa2e940be853501324de43fc4097801233bc66d8cd50c3a0b8c6b84093822e024c0358259041606742178009269e3362049c09308b605b404b935288b7045c35886a50e260cfc169935305c6002466c8cdd19aa333c18f82af1585100638a82310012336c22d8cdc81270024673840126a6153c004809319d5100608b861b02be01843828713067e10046c68d8f1aca0b8c18f80c5117a2cb459383ef01321d5441e877f27be05fa200c713022e0cfc221861b0e0a10042a184a726a60b8c23080090e0a3354999831f165a2c9c1f785398172333a230c117085d116e0048cd50f0e3312217c00919b910163ad809888031c4c08b833f060b00243828cdb19ba335492582e30609045e0048cd126ca045c093c00919cd045e08993ad024e1c5c35886a505a60fdc0b681172726087c0a6806100121c1466c8ccf19de335466b8cc5009a0abc21a8039026202f44d4931b07da269208bc6b10d4a0b4c089811687ef1ac435282d300121c1466c8ccf249634ca1f8c00924964e0c66d43eb80120abc66743e9801233ba181c2e31599045e004811719b5049e093806b049a082c00e830301a210fc05b4303824e01ac126820b003a044c181830781a2110405b43038d4a1ab42e680090e0a33646778ce5249637d2159d31900f9049e00481131a264d4c67086b10d4a0b4c17181271b3235dc69d41278d621a94169811785c6002466c8ccf1b5e33ba069c2e311a5025e35886a505a600243828cd9199e33849258ac8812713f4004870525723382018c2c3258900260188093012e034c0048da900090026093809300620024069c09700da024c38280d3025600a420280b5022d025e04b80310126096c18b82c31a3a00c4049825b25b5049e04980311bba049a004c25b062e0b0c0048d5083fb4e046f892fa812f002439f80970062034c08b825704be054c1888e0b0c3a35e208bc09300624cac09340d38566025e6f98031806234d40798d1e8063045c0498705006249c40fe939b055236a40698097088e14e2069c70524e201b400480930606034c6ab43038e0a01b404980d30012024c02487051a9e349c9758d61018610e404c8759105a1f2c21e8dc306860d3c6aa83bd072e129c25785431ab907f608b80310e0a01b404982b301a704ac01487348063116c01880d300121cfc9cd830281a7185408b80d303fa35e46a241fd80624eb408b82b3060e07d41f48181086a07f21f4d349041a019404992cf025a0fc402480990eaa20f43a483e903be4f2c03c8cfd04464cfa1f4cd3101e6346a183c3e9085d034e01880d327361182181c24506061874200430381e63462122c3f71a85054e6e08da30c3a3732069c39301a6025c220853881a7045c01882b30e0a01a4049812b004e1a941c986af02a61cc41838031022e4eb4159870500d2024c09580d307e20e4c98b81df1b824ea4698824500ca4be20a9c0b507d500c60048093088600c4181805104ba361c6ab806902a64b3a30ac16302b2025c2a78d2886070c1c22187050126045c01882b300d204ac00d80290606196c0ef8dbf08c60eba181c03103be045c6b74153816e1c5c0a940318886024c38b8705060601a4967812b003600c412e80b702a7033c06581508063110c1c983030a72045c1f8815304b200c46c4453981261c1435286af02c6056404b8d290a8613de2a584c287e3024c06080c326064ad2018c3490862019430d804901321d5c41f872f1c1600c4183cd2d01e6345a018c70500d2024c09580d30092065c006803103be346a181c443022e00246a7830304ba19942db81eb1abd0c0e08b82b38012360a154d3d527da368a08bc0090e7e024c38281130566354c1548069025600a408b861d0e6a378a08bc2b3022e09346d342b38226024c15983072736) (q (ReplayFast.packedGroup 6 0x1eaa671c72b03160cf2670c571005933763b688392519336e3f3849099b3095c1894cd78e521c7a66ac37f094533462b8856f005909fe23b850684f309e413f4323a70a0c8a667c189030602da665c6250e3d1dde99e8776998b4d1436f4cc3833a0812660c177067d32fe9b1928c97bb110423380b696cf15943114b5d8e561c7a1eac34d07aa0eb25adc04101152d065ad815d16812d6e5ad904702ca43725adc16302be059c8244b4182c2057c84b4b37809612bc3d7926b01dd2c9e294815096472c8c8df83c723712c8e1de83c123752b3612986830886197a564c64508591416282853486630944141828706622102551c0db02452a8623e851d0a76141a54bc1c1052a0a82521c123259a037428349a9850e201605a84688ff3155c38f47eb8ff220143f542d187c60b42402c80520b203f47d9480581e603dc7f047f98ff21fae3f58e93100a392a4d2c35906ae1ae24b1c353071124fe21f83ae8fcb08a43f248bd866a1c7a44ec32904a22132427c293053d2136068938890974a3c190484984a619f414348478162063a422c68f0d121c7a421c0cd08d21a2492648418c7a1c7a41fc52b0e3d0c1e1288173060d20f631e87f0904b05cc4124835868a0e5a416c043071120a61a9838c904f145c388482584be497240dd21b0876485a40cc1730a85205e295849e902b10fc1d64811853a1ae2345c68b0d0a1c7a406c0a1013e0c4a403c22b0e3d20160788e688fff4cf437e47fd80560e2a0cfc19f03811fae3f58e4a8ff70a9c97c47f98ff203cc080855921411fe67d980fb0ab240b23f5c5591e1e03d473447e5884e02323f0c7870e211f7e0b5818e8fbb0234297814a8faf097c18943d7869a0f5c1c647d5a4c2160a3e9c59507191f2e065842301191f0e388878706450d4e1a983510d711f0601f822b0856023237dc7210df505b609a816c85a31bcc307416d81aa05b2165c2cb0d560b42159c05f05651ede029926882db090c0b647b580c64e423d8c065127d02e612380b88f5f10cc98447ad8012492a3d1c005260d188e37f86228c431bfc310461f8dfe187a2c0c6bd0b01160e35e85828233018408c407d80be01f20ffc06303fd046e030811a823f018408f4399809e0e6203cc05f00f10e5e0278396873b013c1ce439b809e0e6a08ec0610239072602681c881df012c07743f380ca0fca03dc05f00f501fe02f807e89271afc24944978d7e125a24ac6bf0929124635f849087f301941fc46e18d761b82172c70305c9140e380850285d31c0c17442e78e060b9a372c6bb0dc9123e35f848e8f3b48ac91445858d7a16122bec6bd0af915fe35e857e8f3320d43d14793906a2012396c8450e591e464228798801b20b4006478f907a4fe23c3c7c30f811df63e187ac8ef71f0c3ce47738f861e3a3b7c7c30ef91dae3e1876a8edb1ffc3f547638ffe1f823aec7ff0fa91d6e3ff877a8eb3209440a4757904a20423aac8250fbd1d2e41287d28e932094403461b909e186a39fc84f10191ce63da881a8e6b1ed43fe47338ff62062398c8170ff1186641f86188e232134388472f90961c42396c8430e211bf642087108d4721243884653908e1c4230dc8290d450036399800c8c331cbc006461580a24df2309c72125010ff603683fc8123019c048408d80ce02320e7c051039d0ffe03683fe880701b420141d780a2075a0e9c05103a5074602881d083ab01440ea420b80d6082a102c06b0409082603582088a131c14284450b8e0a142a286c7050a19141e3828506875f014c1d7408b80ce022a044c0670111023e033808e8a6b01a4918412580d20492091c069024504a603481288763014c1d843b380a60eca1d6c053075900e61f380388a0301ac98544ff80124ce227cc6cf0f6d11861aa925e88b700246754401801233a21fbc00919c90fc60048ce287df002466c43b58012335a18fc00919950c760048cc4860b002467643039c9604d471542e1884e4932155c3370e3e19040e042458e5648da10fc4e70da21bd2103c207026204bc799416d80c6057c171816d0231081e7b281351fc1080e09a8ff683fb154c2ad871e82fb014c1da416d84061e4c3b94159819e11a201cc0930d621a940fe8039258904ae38293da81331ed43ee40398072024c1288329062605cc04f8ddd00123364925809900120a2c9c38cd703ba1a3467640998012335468987170e0a05346628131141d00e604b809304a20ca418981731bba4cbc03280992726087c95f820d0012334466a924b19ae331406b8039026202f403c811b0e9220f43b64099801205b204bc009199d024e04b8093001204ac6738ce100ca05a4967812d25be002466e8ccf26a23314665823d0096058c01b815900f21d2c41f8757013210cc2a78cea82b3002410682112692336a095c00924ad025e04b824f00a2024c03487050d621a940ac8169019a04ac013937d059a0ccc9c487e482b34d94049810d0d621a940ac82cd02f90566049810d02b205f604a80972736081a0acc097049e4e6c0048ce719aa333c66d806502b2012c121811319de10d430e80d105aa0a2c5d786670ca620643fd875d02fa026204bc09300d21c1404b81690256009c98580930d621a94169810d012a081e0048ce702db336c30e811319dd025e9b280930d621a94169810d012a00243828cd919ce) (ReplayFast.packedGroup 6 0x8c0e783330652098c6d88de10302189448c8db49bc7146c28a89029b6b1b1c43485e31a290606363806700d608cc0d781811062200c48c88690c5e36d44364db180ce01ac3218db09a97029c01181cf06660ca46df88b300ce01a40a48871123336e46ca82e31a9523be6df870300ce01ac118822d0c4a1c74322864311de22cc4b486c7052224626d5c4e9093924664a78565035e1aec6da85e910021d2430d883708d61b7c26484d9093e2462477c1af0e061aec6e088ef0d2a1b1c45188ab10aa36ac177851b24c123be38181811062200c6f18db5120a23bc4344de38e0621b448388ef85de380a0c0d28d0dc213242f185d90bda2524477923309b224a40c08910913736bc16d897f113621ec3638dbf1196378c4188dec9bc736bc43d8dbf11960b6c4bf889b1bc2215c36380a700ce01ac01180691006073c2f78ded106e1e343a08df9035e37ec118826306520ccc0f68d951a960abc6f1812f026a3ce26dfc06700d609f46df4dfb8c4a190c4648db5118d37e66f0885700da019c035822d0466098c194833304fa18946dc8d4b1196232410385ef0c3a19b26f0c06700d601a40a4814f06661c741184daf9b5e234a6e9c06700d214b40a7418188ea1b540c04d6f8a4a35ba32ac6550e671ccc9b04dcd9fa204c47934daf9bd637346f0806b014e008c0e780671c020ccc1958df90a3a149c6d78dfd1ba601dc7098e2103be3dba6e9c06d00d621546e988669beb3e54109913c9a97019c0348d4b1b2937866e68deb1bc132fe65f86529bc307dc6f08daf8a3a36ba6f0c06700d221b42928527122a241c07180771e45373616d897f1bd60bb4381820d1be237d41998de11bf207dc6fd8e051b9937e60538023039e01ac03490c321ae077c73a4de1866637ac0538023039e01ac6fc8de11c12382c75681e5228d382e0ed81d91d8138260538023039e01ac88b912703be3a6a6f0cdf9066e1c7c008832b0666029c01181cf041a019c03581c10556164c31d8e091c1637847958e2101e63cfa6f0c06700d601a409a80771bc23fbc15788a29c27019c0358f7d026a3ffa705c06b10e217bc135918c9c1301ac8c2914b03be3b126fcc32b06660bb4381820d00ce07dc1718e091bf23816457886d0d8e3812704c213041e3e1a702c3370e3e1894008802303820aac31d890712d2380e28d8dee9c0336e443b4dff84d634566f68d15106d37f642f8115120537ee03380690426083c7a44df99ed208448974def8d7637ba6fbc5650afd37d66f588771b7237ce0fb89709b7301ac6dc8df3026204d47ea4df39b72019c0358f2b025e3d6a6f8c0a7014a01b418b80929bdf4d146f6c5ef0dc136be6d7886c9bd7019c0348529031605326f3c62d120d379623784909b8b01b4034851f1b8937866f08de306563eba6f1cfa11e4204c47d14de19f520b8c7d04dd98d9a4a2a6eac46d099e1242258c5190d9a03b426780e3096249fc2484dd383ee0fb48cc907b055e453a6e6c06700d601a47a190bd042242fa6e2c4770a1937060338069029d352e6a582af1f4240fc09b8f369a97019c03490a91f7e04dc7a247ff8e0601ac03482e91a961ffa6dfc63f0461208e41186a29b771a8c3a4857c9b73019c03580691e8e42ac09b8fc091c7238c45d4db38462029c6d94db58aca36aa6d9c09b051536c60dd823283571c0c17681aa9b5f04544a04dad8d6a0a8a6d5c5e90afd365603380691b27364c6ca4da58d8e36926c9cd931fb604d47af4da98f521e82471c2f911c536566ca90ae9b4f089c1434da585724a343a2c7451075368e036806908fa14326d0c2eb0d8e0a4417c92909b3f1d0c2484d9d8da21be26cdc7410d45336e66d86529b33340c2474d9790061cb434d857e9b2b3f1409b8f4c9b2704bc0988f2e9b2304d47b34d8f84aa068c0e842e583364a6430a41ab8c5a07dc37e933d05c906a60d481ab0d7136360cd81d09b1710c41a4839d1c220fe26c4d0cf0816432a6c3c16f024536160b580b69b07491c2a885089b031a3419982849aff09341024d7b8d1a10fc2344d798c5e34b26bbc5e30b0a35ce91e86e09ae314a46b7c4dd19c9160e2b285829adb010c4144d6985e209b49224d678cda35963a088369ac73cd407d8f208d33077c83942bd80a612fa15ac2b50d320af26b0c21100f24e2c97e4d5f82ba035c08c4d5d84a20a0a6adc06b04ae02da6abc25b039d3556291814e9aa7036c94f4d519ce218747344d4f808600b26a4c5731a8f1b5c35c4d45814602843304d438b3e190432180909a83112c1d94d19888a346269fc4dd09c60e2269ec229051b03240464285851a02841424d3b84560a8a69ac52f010e0542699c251062d34c618383409a5f26d41798b249a5b158c2bf4d2b8e4634a6292871e9a4f14945ae4d258a4a1272691c6d30c02348639086f69a3f11f42844d1d8d4a1c7a1bac47706e9346e2758cf89a330d541d743918e421c7a1c3c387002e0e4268bc6a31a2b1d043384d118196023220ec041083a34361a783889a171bd4353859a9a0b1ad42cf4d038eda1cba680c7230e3d33f635386f499f3147c23b849e8d3f4d74401857d0d3e123a67bc477094533d60dd82a299e7180c2cc4cf18db2131a677c6d9059933b61bc8ceb88ea1282674c3790949339e35187590c45339623a849e8fcf1c9c38f47ab8fce))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec84450b3876e0ef41e091d12156493485942898fa60a2419a90dd015a0274422828aa3ab24c42f68934a39f473c8fe83cb23fd473e1e383c9241d210e1de83c30782480a144c531076e157c86e871f015e02b404e8333108621143228288a15702bc04e8421215611a246ac8d504da245a8dcc0090e3d46662938388a2f3014c8b9cf0b07723c0a8adc3b91db1454e0078d11224f18fc38f511f80a63b7476c83bf1db5445e86e842ea1f3084410a8e9a91af24c446b826d110d43b601d8211056534e669c9352a1bb02bc028801f1b8640d601c81269bcb14446f25023815e0274342841708d13fee2348fed8c8218427b4cee907763b8a3e9c0530fa639248158fb10a9203ec81447d3a1ba0f0c1e087d3206e152481c47d3876e43741de83c11fda3da405780ab0a9240843e98feb99f2150a3e9c0510fa63faa7b4d0351f6e15647b44fed80a235bc8768ffb20461f4c0ed8feca1db15242a78fb501ee3f8a86ece4f1c6a153c71c80f90a92393286dc5650c5215fa86cc56d0b35434e35986a709853d9e7b38ebca1971d7441c50c18c22183c2b6859e9f53158c2be467f8daa3ea22e5c67f0e3d171e2e586a70b8d42fe1e091daa17b421c07b90f4a167422c07b90f8a15f42bc1e483bd23b542be8e783c323a51f4e00f800f0fa53d8e28381249ea33d4485981351ec53d4609b812f1ea1415e029905701e63f7a66ac4750a563352855c01f001e18f431d838a9c2338441f950a18a5a128a84bc0af003e41e283dc51f0e3d39ce70d8e391c2a04c471b4e1ba0f6386c09a8e72a0f704dc0978e18a0f318f41ff5059849208ec775867d1da541460e3906ca09318ec2cc4dfd8c6e37f2823c27d068103a607580e90e6d411607e905c85b31b4c16c8e08a07f190c38f4feb9ff2076c7f5502d88da123a3cbc6d305ae1e5a800c271064d22c645881c712b13ffe46b827112613fde88f81e522b53f960ec81db1db53f860298f190b563c227edce3b01ea39627e2ce5f01ea39027e1c0511d7641cc07b90ec9f8301447e08e5b02023e9a7e0c05101f603d471e4fa980a611d42614f958cc2172a7c3c92b038e229a7bfcf7f1f0e390c0788e609f0f3a2c7bfcf7f01ee03f47d64f7f9fb203cc8284f6981e603dc7f24f6783b23b727afce8703c23a227adc1e303d643a27a6d00f1c82078c7f84f4980a6422477280f721ed35860ef81db2259341632181bb1a0a0a7a3cbc05105260b3a3bac56d0b911d3e0298ee503be46aa39cd0f303be43ba1fec34f07f91cce06a8135023504660d381ce80070b8c108800302320004003865080071dd497887950e9e1ed40018078823f13f408f465184723582077c15d01ae03ba139c241039109a602785ab03ff019430e819704d207fc3cb931f0e724e7c139865084d309ac13487330ca13ce619186e49e6f1b0c36f4f3388ea3cbe36c86b89e5b0d94701c5650af935e6188825f0cb934361b2869e88270bd420949798e3a052a497c56d1c051d562cd859900863432209c63900ee1a8c3aa841291671b6425e48af852e0a8a456c64b0ad2187a452c36d06fa00b2451c63705e206c4133821a9143010404846e983021df474988b312f21c9437488ad125e22ac45785630c5e019c0358d790afa06bc1198645053e228c355836306ce1be445084ed114922be3be8e93116625e4374892f115618bc45688af0e4a200c40f8181014e029418b833b04c619b2497cdb10ef924b68ea8eeb077a4772374c77d1b6222cc392877d1b7e060437486d11bf6182c70446e983021ba405388d3014a01ac034892d01da41e482282e3062e4212374c77d1b62071c0c0877d11663cb43be8dbf0152029c32f818111a63a4c45989790046073c052802500d61b440be83171e5e1ba449789711e66192c8aa492fa0de45e48b791730c9612b44974f3380d20b8c8b3893b208612b48664f2f80d601a48a990d305c645da796cdbf0e4a382437c83e30c153c9e405877303d925e66df897891671df46df88b31b621822459ce93014e008c0e7877d1b7e060479688b31e4e256a796ce930efa36fc0c080a9014e01b40358f2d2326477c32f89570c3a4792796ce93014e1df46df81810152197c0538023039e3c9c45791e49e571e4c41048af8c9622ba793c1c722d53c3e2ee895e9d271df46df89791d2617744b24e938efa36fc74986cf12f217bc4bf4e938b9e1df46df81811c123a4c4ba85e91b62253a749c5ef0302173c704877d0bce36c44a94e0b8d9e382639286f69be705049314de7a0fa455c15791a68efb234c45d877d113237ac43b81811bce04546f9806b00d243626f3c1810e56379c4a3851d0ffe01b4034850b0a1a24ec490853108d612c2702c51901c63752701c5f90b311df63be897e9c03166c35a829e9bfb06c42c24dfb89ce36726fcc6cf0ded37c60538de18046073a3ffc4e51b391df645d8df11bc2349c44c81811bd621dc14882ed0d761c0c03380690c4a37e428a81150e221ffc7a590450efa084410982e721b6430415782e5218d37e66f08de79b8a251a6f0c899030237ac43b8971124207dc316829105da019c03585190ffe3dfc09a90009b6b1ad40e0829e9b5f1db42474d4b8c761c7a48cc6391bcd226e7ec8fc302623cb20c0c2db12fe36bc44d8181113123be315888e830322ec4778d4b014e) (ReplayFast.packedGroup 6 0x3f482d4eb5876e1cd41e083bd213642ac04b924c8e6b025c1db8e6b0772399485587351d6a0af473684a91eaa340449a4f5589b639aa75ac0970a991f3e29781508aaf15742558047076e1f3c1de85510aae156404b871f215603f482a47cf8aba025c3e784ab1d6a1d4a78ac4fd1cd13ad61db90ab1d693a2e14982a28abb011c0798f550aba011c3e784ab076e03c478a8ffb0ab2155c2a88e8f07763e3c7454ffb8de6156474583bb1d1d3d5602380f10aba3d543e74f698a2211bc2474f55876e42ac3a98f15a1ba14e2745c5591d2d38962c8861091af121c35c455d808e03cc2ae488b826e04bc7aa455d808e03d420087cf0956011c1db80ab013a03c474a888b1dfe0eec78b88d7031e15742aa854f094a0af478a84af121e0d841b28901124e248e32087f091af3a2c926488b808e03c474a83b71115235635486b705a5222e20090ab24991f3e02387cf111603cc07a8ee691171f3c2558e610782422a3e7c5591efd1d4e2ab85510e3d12ae255804700a61d4c07990888ea71d4c3e783b7215638923a9c7cf0956014c3a98559239d1d4e25587530f9d221613682f1064d1d4e3a9805307ee0edc05780ad013a00742ac8b230aaa153c25282bd1c4a248c34284690c8219141028e8b11ae2354445888506ca132c8fe48d580a62354265919f1f313a2e16d8ffa8ea7389405687530ab20edc02990ab239d39e6056884c9c4b014c1fb924c8f9f12ac3e790569b4f076c89847cf895603f402344ab80a6011c73387cf0955361e0ec8ed88fa7018c0cb86188f9f014c3e785591e111f3e02980f51ccd1cd600f800f0a4a4662255c0f11d210a262cc86b30945090686583ce808f1cd425582890fa6014c02382410f9e156474847cf8f9e156474747f98b2618423e7c55907763a5c37985570f5a15441db8f8e8ea71a1c9274241808e1cd414485591d15011e6d3873509560a243e983b700a6056c12092c51dca3b8c21b8f69068a15443e78047210e3892023c753015e0274023801b00be02f401d875f20b2091c2348ee1080e01ec09681311b0e39e23e7c0531dca39842578437015e02b43e7839d0b4616ac80f8eea8483369c39a84ab05121f4c1db80530aa21fe477d90231e16014c77d90971c5200ec05e83f702b6155c34582410e3d425e02983f7210f155c843502380a60fdc1db8557204638a4843c9230e3d408e029855707ee056c1db80bd00761c7c0568053008e007412086890c7e19d484b8ed9040a3c34783823b1d9210ec2d381fe848302bc056809d00a6011c00e8469080e191420b82051e0e3b242198241056608441438ed892471c64057809d084e454c23447f9851212ac39a85510ff20edc72383bb1ca2408c7fd47f98fa61eb43fc82888f5b14c405780ab00a6007c00d86af0d4a1c1404b8dc32542131c25787ad1245408e3798e50a03f19ec3314eb5876e025c73283bb1cde15442ab86f31f1d369e39a84ab05120edc02980511d6e3ac475a83bb1d7a15442ab86f300a20fbc7c7473580a6014439a8da71fe93e3e7fd871e9b4f0a246d385570aa246e26d3cda7203e00d439a84ab05121f4c1db80af015a02740298047003a42bc8448685204615640b2846923ae43dc2038645084e10cc06082051f1e463c12082b304220a1c8d54da7a03e0f2439a9087015a027402981df03b647048a086891b4d421e14483b70de63fee057809d0d0a3fea80fc05309561cd480f4fed906e1b9239ac4ab05120ef439a90b3210d1cd614485570e6a117429383c3077a0024255909d0e3e0a241de84ab0786156407b91090de61cd422e83b71fd942761db909d0de63fb438f50b381ee156487a47358e6a002414483b7015e02742348d3f8aa21a2a39ac3c3077a00242558289076e02bc04e805122f611a42a881df108a46f2255c2890fa61cd425590b31a7e0f0c7dc855901ee3f9a69fc3b7003e003c1c48e351ca212bc69f84eb0be624d2859c05b076e45e425587350fa638d425790b3076e02bc04e8468a2f31f4c298805305120edc00f800f09560e2424c84c70d560e2c2ca82a289570a24293831f076e12aa155c2ab0ebd447e0fb92228e6b0a241db855100a60fdc255d0ab0ff10aae39a853685130a241db801f001e149c292838909560aaa838c6c5251912ae02984ab1c920f1c80f44ab87820ee472342ab80a6393481483bd20410a26155828907823ed43e98289095e14c488f42898fa614c415e805300a20a248be84ab20e10a260298fb10fa60a2429882bd00a645e48df84ab895624e28cfc211233d45e60ef82ab876e014c15592c523a10aae3e9853100a60aac7848e6b095e447e15e893885571f4c2988289057a0edc155911f22f242ac8ea84a9077e0c1438f8b5d0e4e3ffa8eac05307ee399c785871f09561c8c39391d4a2f3014c8bc90f9877e0f1477d50dd815e02b400f8dc32592024a155c531015e02ac00f801b055619ec3458dc325424bd40498ba3085d0aae29882bd076e02bc056809d00a6003c00e846921f20fdc76c8e670956437438f855f0c8a109c44388d7040a0aac71450f98a620af42548938a1bb1cac7ff42ab855643e2859c0511c7a014c724801f001e117433d838b1ca617d42d5892a851343741db8053051242cc8e8cee51cc23b9c1dc8ee32156493407c8e8aa167437402990b323b2)) (q (ReplayFast.packedGroup 6 0x3da29fac80b0ee648822c1d2b50b054fce20287310a654fc631485e506ca135c99c53ef810a1f3a27dc06d09f54fb629793e4a7d70d9460653098e421b4c16b930889cf1b442738612a7d309c42f3866ca57303cc83f4aaba572189c316862915554f9e213871ea7cb18f41c853e38dfe49847014033806619c29f0d13103e54f2e136922527960c82795cf2b0ce12ade1388ab6a7bf15a4365864b038e16ba9eec495256a380a9edc5d51a594f66404875d07a11d8e1a9838a8e5f1cbc3b153d795e603b461f53d5934a05f296fc6bd25bd4f4e95a8584a7a30d9c99c53cf81da099c0e3906aa79b097408c53cb8e821ef29e4c47f24854f1e2f7827121954f161388a54a7870bc43965315a62a1c429e0c4471c0d4efe135866ca77b11fc35c53bb8bde4ee613590caa76f0b5c94c53b5837e0a8a9d9d3930082053a9d8c36126494ebe136866c903b0df42ce473f8e7e20729d5c19b0b914ea638c8340a74f1bfc65d53a5888e0ffa9d1c36124ed4e8637f872ca5cb15b49724cf38c7633ca9cec25d039d4e662b6859ca5cb0e94972528f8d8a4a3a974c63b25d14e5e31d85a0a72b0d847b453938296053c063808ca723005401583889a8f15b46a3535b8dfe4d6a9c7c26706414e361d685c6a7171b1c3618b148c4315a43258620997f1aec65f538982d6052a9c3c0c9050d4e1605a80a3050d4d5693884c6a5a74b4c2164c33869e0ffa55ccab90c5618b45444ab9957618e461a4a85a6aa18ac316862715092a1e55c862b0c5a2a1a55ccab90c7230ca9c1c7190de9061e0c3833ea70318ec1c8537d88d612729bcc1cb26e717242e2844d07594a463209290a6df0434281536184ba19829adc70119254d569aa8c310c722ada9acc34f08054d5631886331505138623a84e0a5734ae4319862f15514d463638b18a573328431b8ab689c3138495c534f8dae15d435c4cc58d7633129a6c35f09454d2e91e86dea69318ec2b685f50b311efe36a86b88eb71d6c3df53438a3e11dc02184a2a683313c2898c0c9ae718a46b98e02a67f18dc39653399c0636be6d78808a66b0d9c1b28bbea66710f47035319887a4c62996c5110a2e307a3c9c7930f754ca6021838ca64b11bc6cc532386ce1a7a98dc1b1247d4c6622e8e06a5d74bac40453178a2e1a8a670c73f105d174e2b186c30ba50e0e2d0859b0706338298ac7870f1522ce23e88b2a617033442382829b331afc6cc53098bf61bda983c7ed0ed6042a982c0ed0fda1dac08253038daa0e9425e530189de184a97fc03f01211cbe314872ea5f3034414147638ec618dc31a8a828ec72aa431c8c228e5f18b43158a80882301dc397876308214bde2cf859b0c060e225c1c03f0115271e5c1851b138d4bce131822ea5df005c04552eb8eda125a2bbc35b0aed4ba62b685f50b354b9e21e83fe9a07340c24b52e58daa170a222c355088a0ffa96fc6ff0aca18a496ed2610afd4b6e36a85cca5ab489c24f52d3887a36f2968c0b306294b3e295838109454b1e17c91e4a587011c47d527f8c5e49fa5b3c62916cd4a0637f85690d8620ac94052b98da212f295bc495256b1db440452b386b60d3c2cc52a98d661a9c25e52a38bda1b7a948c377125d4a3e2668cbea517178c336528190621b8293fc5e324d71cb4934c8310dc9497e2fb856d24a949763b68494a4af034414552558d9e170a927c4810d7133c62408cf0a4971a7c418524182d20cfa918c64b18bd16b61ca85aca4570d9493b5229815a00b290dc5cd0c1d485e1bb859ea3cb0c8c91651dd870606f42cf51db82d202da8ecc62f0e21475e1388d16a3ab0d942c151d1849a0a2a8e7c8310dbd4706023885a99cf1af46734f5b8bca3cb2673c6ff0c5215946734269847209a2001c23d0005104e28d84128ca302fc32847399eb61ce259bc165166d36463628d9082870bbc0a147d3809a1f4a421c843239d047e0b0811e9e5b18a47964d7b81a235ea258c46d0961445e06893b08f6b090c3da47b188621ec23d7c04f0f5d36ae2928daa8583069416050478e52411a2c1c6290b0522b631388ac8fcb032c3f247fb8e4649523d6c705025200a496680b31b7a05bc049401b803a02b4105801b01564a8497580971a26035c02983f7003e1c140578dbd024e10c488b805107de08ec3d6845b0a86129c0ae809326564ccc3fd83168fff1c8c3ff48ef8c7223ba282c70311a512de0b885048897112c25b83d4a373066c0e7519f89d61be28ccc35f1a49463e26f849ca2fb13a48bcc4771a49454e2eb81b10c6e34b28a0c24f03a944c6401878885830b040e950f78336074a87ac62f0af94376350848ea19719c46b286e4a16f032c0474273832e09ca697cd2f05d60bbc4e350b394160bbc5ac50afa6ba12424f5c51113d542ae85590af0c6218bc61150afa156328431a8c30a157189c315862918493646266846d096527ae28c851713d5222e4458d91216d4276292849ea12f1b243628cb4a10f1b6436b83b0a0b72fc43258bf6a0b31b5c2b685c2a0af17bc2ee8beea04717c42f78be8a03f2fc41b18c2e9ff7147423b8508828714540a14ff78aea00b27c7c34d1029369e7fb81df1b4d3ad6066818f05060a2c39ac5290cbb1c9c893465b8cb602d432e455d808202222abc6350af912ae31a923e808f155c2ae84ab008e1cd41e08eb51eab) (q (ReplayFast.packedGroup 6 0xfcc97e811500fd546e31e864505094f560d381d2858f0b040be93d500560b1c0e9551988620d241cb40d581aa055408d506581fa03dc7d547d1a6ba1f423e3c0f720c90da63e383688cbf02bc056863f0cbd545e14882b6aa2b0de46795261a4c2155aa89c6371fd9544607980f11d2d543e28c8cc4aa17542c7dc550d80a2396c82680fd1f4d542e0f18e349b3f367c36f550985220be415b55078c7e1ca413e8690a8db15b4029805128d954161bc892ea9fb1b44a7e546b810e51aa30fc6290c3d477632291dc9c0718a47014d7b87b635ea68fc51d1a3d538e32194e2aa0749c404940e9809603a299fc6bd267d365e35e8d96aa03144c32954ff82f61de2a7ec4e50de953ee274855ea747145c9d1432386461b823bcc51508de038c2488779028553e68098ee701e6422aa7bc235046609dc10554f580820522a79c0b101661982216c06700da10b2a46c8431dfe523478b54f1a8f6522aa77c25d0d2153b62b783730b31000e05f8002a453029c91454eb81fa03c472f54e99bba024aa73c6b50d4e0b32474c4d309b623a2a6dc52329b512562378494a9831b5c2e45485870a5212a2dd45b03765304a3a54e58806024aa71c571036a166aa70d39b0b8a537e32c820aa9bb05a494f54db9b46048401654a1a9422ed2a6cd16103b63b82a6bce07012544a62b89128a9ab11fc1ae53bd8db24ef2a69d1431e2e076c8bf5495837e5252a68c2931a91533e0fb82169a3f14ec68f545b88ba18eca60945b0fce1c1499980931aba1cee217873b063952fe9998092a5ef1c0c37f8b6ca49f0dcc23c84a2a3171b5492751298c764bda7c4c6b10d153e0e200868a9ed701b4a5f4d399a72462c7c48213226534e669c820f042a3e0a69ccf6b042244a21dacd390769533604d80a705053cbe23e8f2ea99751049c654c3816a530aa64c0430b31531e13381f2a59702c496554c585d6294a6aec80d1ab9530e0518282a983516c95fc5290316054239dd2bf0e7608449a9419d833a0822a15c05b1dfd32060b7929e98e731cca158c80a97f0d3c01654bd880615bc1a7859ea977528c12f9336a5ef005401592f69eab3d547f18e4d295f03dc7da545ba8b61ca4a5d8529295e00fc0dd94a4a97718ec296871f0d5e1ac425193b505460dfc0dd8d10a973071c5f84f55a96e3d5473554b781e203cc74a54b58d221154a5154b38e5209f4117833f2963095c10554af8c761ca438f86ad258a0ed42cf841d01260ca4195842f295e052a69cd2bf1a7152be20e80930f0a52b493a8087041234e2a56c02b004e1c1494f8785016652ae6e18092a95352749e4d48b27914e3e178938ea94f3b9c8d681df22cd516e31d945b0fce1ac49da94a4a827027ca0954a588ba3442a51c25f0cc9523ea478ac0a9432dc417c8b1ea93f36b42cf526b8d7649aaa4ec2931e5d516ea2d94998d6a33d2a46c3bb1e1104862918120a8b718eca46945a82431214090949929374e9428654998a4651a428483ff02424992a38d4712031525e17682f116655256a4382a0a9271b5ca3d86b8a9230be45b651578bbe2fc288dc34d290d35868ab8e9f1ac2446aa47ccbb03ee2dc2a46d4830f95522e36c924ea91336b42cd5487852a0a5c016548586e651f2a3dc29929091f2e02087caa5031aec9405157a8f6455aa42c29b0059520e0dd9474a90346d477b81df22ed3c2e73784af1e1509268d291f705c643820ffc24903fd51fe34b848ea8fb22bc1518295005951ee0f281d91d6151e6774916ba35e077c8b554778db2120414d86b8a5ab14b496a47e78a521f9aa3ac2a505460a4c16e5473837608d2a38d09501e63bca8abd1571ac23b4aa37c5291a0151b62fb86cf0b91517ea2f915703c63b4aa35c52f159151a62918506a8cf2c7417c8b6ea8cb150426354638d8a1b0c63e546184a60a2aa2fc1e103d63ac2a2ec6311bdd516e0dd859ea8b314a45ae545789ae2f825c7cb8f09ae515a5c7cb8f09a22dd29a0d32d268130f626c8c3ca8af133c5bb5455801e007c029838f07c930f62698c3ca8a7319c2678c84a8a3136426d8a6ca89f136454a544d89b2136c5e6544b88ae512626d944789b22f42a22c4d909a62a2aa21c4d717f9510636a85c4a87b5104a1e4bd3a886135c2678bd2a88731042688bcca87f50fca20c4d7099e2f5aa1fcbd109a2311aa1ecc4509a22f3aa1dca93099e2a72a1cc6c5190d50de3638b1ca86b18448f05433808e220a311c1f507ce188aa18c34d0761187e2b2861e89f7112427d542f8a5234440a8542da2fe47140ef8f16a8570fb460954298e564f9e0c5852927ce0542a13d38b0dbd5096237846d18e1508e076908aa8431bfc632527d88da49f2a07c367281d4f9e29493e68b5b192c2d645838b063da2a0fc4270f9d507616e829ea8371c9c41e541985b60cf2a0bc803103e4892a0ac6cf0e4613bc94d54138146150aa08d4110a22144c6055411989a145c60e540f86ca2f0aa06c45f08a202da9aad3c126a9502e39482810681501e36a86b91fef15cc7fb534fa69e00b29bec35f26f94c6e363931aa80b0dbc251540380860e2ca00c02b03814c6e2b2862926353fb67f6857ea47b18a491e4ce589be339298dc5e926354ffe13581f29fdb1d247f64df7836237dc372523d8dbe37de91e8df6a7f70b7415053f98d9e17ec70453f78eda) (ReplayFast.packedGroup 6 0xe0a858c6ab053d42b63208598a0f718fc1c850398dfe18ac28d872ca0634d2c701502f8192022a815c6ff0c4e32fa813c62f251535de3178d769fd71a343084fe38832032c21e84689f9b062c2af4fc987ca3efe065842316b536ee2b18dba981f18bc3188c0e9f6f18a49f143238d8e0c8a7d9c6590d213ec636b82d285d307dc1744fa1a8824b6c1d286109f1f54948a086909a470b5c6914f7b8c9619aa7b3c2eb05f2488c19081f525e53d8617c8f5d8e060bac9224f4f84b64aac0e781a5053d3d2e0d890da9e6b096c08c42c985da533a0d3c6b90b9a069c16447fd802a1ff2164c25b0592073a798c02b039d3cae14a829e9e53190c0dd90d89e2b190c2cd4ea9a9e200b2729cf2b0b09392e0e395168b5b176c2d64e419c823d9c7544e419c82077c0ed91349c83448c0f2915e9c7f079c0ec8ebc9c6f1c1483d4e258a3a14a40924de1807e34426c1d4ab069e024a660c6c71bd908f6227813c8473330411c823c9afb19042d04cc788ea463a660c137047932c609b812f1e89096612c820a98671b2c0e39508948710fc1d94747a4460be43a347f58a5612923e3c3630aad1a8635084b28f1f033c2af47818d7e1464396477f8efe04d40978f608eff3d3c09b90b0881b1034798433986723ca229bcf351f9a04c47f144b79f8e04c47ee440d9fbe04c47e443399f7e04c47e9423d9eba04bc7a54239826a42b211bc2370bbe17a42f78c9a846f08dc65385dd193908de2eb85e7196106ae2f58ca68347378405b417f83be3dea09ec25f0cc1036606c810301ee41fa06cc0d91cbd035606a81030f8d036607c8eda81ab3a9c07c8e58817b00941c5400182ee000407f8f550a9212642748001017a04f403792bf006e0c6407880d91ade017c39585251f1e39b404b8e6702b6013c21b817f0f021dfc96c93270f1e01ec20380d51caa30cc0d18e63049608f47389065088654ba0d1c16f14850356736810d01aa360c78a40d981fa0006395813d00de4afc0bb800101b214940d1855f09d227920d1c0f70a92040c7da40d982ee03646b785250abe393c2748f8f13b239242578e34800305dc05e806f257e35bc09e872b0632149400084b709d612642a481a32a5605fc0d5877f1c6a393c3fa8437095e14da0d5c1a3078600bc02783b7063e02f402f831902fe1e043bf932700f2083407b8fb7086e39043c782391f71068e1db8f8f1c9203dc7d840019ade0edc7c780bd027a0c64a96815502fe1dfc3fa80011c92068c7fd902b248e409c2198d7c83471524081902880030c6405e813d2a5a05540bf8781264e383c96c81a305ee08dc00080d98a920ce2000ccc71ff6393c92384371c960d2427e83f9023604741f9800101b210340d58078846f068c18c80bd027a54b40aa817f0efe1fd411b8ffb248e03dc0aa8fb71f6610dc6be42379ade152422081731fd5068e18c80bd027a54b40aa817f0f024b641db82370346152419c83c1295d0ce6726824781f238d211bc24701ae046c2799247046e152419c8e4d077e394219cc3c1078640da123ce3507863ee211bc2370786393c27e8e4a846f40e427e90308347013c18c80bd027a05540bf8781264e1dfc18f817700be1cac292855f1ff613ac92381a31c9e40bc017843100f20ce43c741a3809e0c6405e815502fe1dfc18f805f086e1e3c11b8cc11c8a091c12582431c7a394c71f81a30b6e0742660c319017a05540bf8781264e00bc03c8339841a08e611b81770472389419f423982ee445c19c413d82ee1cac0968131026e04f41db8d6f1f1e08e466084b71f9a0f047e44cc18472330409881370a4a12642a48e3701ee3e82a95c15b02ae3eda71bc16f025a38da720c16f1c6f4b3428382ab882a30ca11cc13d076e35bc7c78177017a33040968131026e1cac7248e371c6a055c25b85491c9e12bca9583b71f1e39242a48e4f086e013c02f83291c820aac11b8239047638fc71e81a3041512de29284b6aa671b7430844b78abe12dc24f4cc1825a04c4a98813d076e1cac29295332a6a3304a9780b3087a290a660c72b198154d6098813700b638da712c8451c4a22f2a99c12d0e5605dc292813d076e04c4a9884412a5e0cfaa98c7ad1a2554be38f8421108a54a606884689ec70f4c7c7413d826e1cac292831f027a1c7a664c6330c5e29c209ed531213a152427484c90a4a54bc09e8421026e04c4096952d2a5218fc2c58c331ec5162e04f80b308d104f62108625026e0c7c09e813f0262004c014838b0b1654b406d86b90d82332465f553182ee04dc098812d0e56149424c855f096e38dc0818fccaa5f04dc098812d02ee1cac2928bfd09d6157c24f84b72a5930ce21e8c32aa5329ec03b8bc4a9d7048c687c0132a51332666480f71a1d0b9e14882e6a0cb4194a758e40aa5b3e8407b8e36aa5705dc7bf552980520e2a8e5d163055e472a12ac1a304aa073aa93c63f045d549612e81d48a7b14f421e8506a0e3136428c8cbe8e871d0c83854fd8e4653f2a91c51901c6125a690c2d71a414e962b983a90b910d6e35985090a1a0d6c9d25307a60e125aa22c6b70d561302a1dd4452875548616a9298aa3f0bbc396551d85aa213a9cfc27d0e520cfa290c7050a414c7e0218f6aa5fb1c8c27786f4a2d7517c8b5416982d2048a03fc3490862013c032815d0ebe4e7c04c931f264e)))) (q (q (ReplayFast.packedGroup 6 0x346f588df001a25b400381eb03c60124053809b00da019c02e806b004601c4467802f0506225c0fb91472312461c7be918503a20f0c218834901760bf417d85a3262100be00480a7014a019c034802f1d6a0522038c0a7014a0c4a017c06700d608c4321863f1c410036467887512da001c0f481eb03c6029c03580230b9e00340e881cf005e4164038807d112e07dca8e82d505ca460a03ec0a9014e36fc33040719b62029c04d806b00d20a0c44b81f71c26435a017c9530bd6179c47c846312e9003643a80070092029c052806700ba01a4038807d01ce10c41a4811103f207ec00688b703020c3446f82f91eea432405d802f021d0446033806b00d2430c7b781351fdd039e036806700d23de410190ce80fb019c0348f77219a04d47fa400d8c2e001c038806700d2173c0068f711e8a33ec17181151eea250c1948dc511be247428c8f5c801b0d24218861d03f607dc0fc804900ba01a405d802f021e435486290bb02220acc03e874d001a039c821411180da01a42038d89248e163ca608acc821f043c088873680e30124036806700ba01ac03491651ee6431c8b19149017600bc087811108620d240fc81fb0e6d001e05480a700d6008c00380710236074408f816312da257c4678db1112e07dc3328404823f046c03885cf023e1b4c39192a689c323140fb8940881b07dc46283ed1181101620285a70b4a4532202d1a30b5245521fcc5a91e190efe3698d20873304d47ac411b800e01c42e790590236029c04d8399023b5484141411b823a36c40358d2312da233c44b81f71d82099c46f82d51d8501c600385cf00e20efc08d43f39b620a0a1dfc0a9014e029400c809b07361df46df81a30cc2171a1cdcdb12999046e038811b073336c4003411f9e1e25d208dc0a701361ba4141407f9ea21032038c071014e029418b407591e601d470e820f1c4501d610882131d3901c6003806d00ce01740358069023e01c442888b712da237c467839b05f239ec7628e271de23b5473181f903ee07ec05f84310692057406b807f080a1cdc1f692f100ea046a038c0070b9e0e644b280a70152199401181d700e2448a1ccc0a9014e497c1cc863b0cc10e6e03580691d92457c73e40718b5201c21ccc56d0d9e17248dc90d8823f019c035877d0c8608c2039c06d00d21aa428e850c800f01cc003811f1292257c0b185e712b5058e36985cf1a41058675981dd1d41047e2eb895480e7001c455807300e3029c0548665014e008c0eb806d1d7201ac0388ebf0b4a255a04ccd511cb901ce2d4896480e33ab430e8ebe800f029c052800700e21b5c18b4071823e026403880070b4622ac05380a500da173c0b081630b861acc2638317054e0e640398f11095e24cc2f3892880e7019c02e8069073618747198f1d00e63a0a1cdc06b00d2232c73a43999296179c4b44163823a058600380a7014a173c18b8d2112fd047e003806d00d2173c28e850d0d521acc2e185c91ad6047423187270dee254c2f588f8823b02a4053866080e3001c2d188ab00da019c012801100d2173c0388e171cd202642798dc50a3a143435486b30b860474732838d08c608f208ec34908620eec2058e110731026605480a50b9e150c18186d5023e15244a9811d0131047e23a84dd0985047622e89750bca115c47c4099923a254c45580250022173c1c7890b07ca0d9c47c83bf1dfd01c64558e6d00da39a41a480691caa10dc27e80671c2e02641fc83f3080e102c03892471cc902660b087d925e21ccc71a407180da39a40338e17004a0044203840b1cca50541c540079156013c036806700ba0094008806b00d225fc6c58b371682058c72a8e171cba39b473484fd086e0d2400387b107e639c4203840b222e39941ef838a800f090c27e82e30fb61f6404c879525e21d7c08f811d00e2001c3da430381520294a7e854282c7173c3678db51b16168c033806b00d2058c7178e811d9e0b8c18187c925b2357c09a8e4e860701b478883490862009400885cf07320edc1dd8f0124f60e320b1c5a300da0094008806b00d210dc25781631cfe3b2c1718303073a0e6c1a283b71dfa0e34270893a860701a40368e7f00ce1f2496c83031abd058e2d1806700d21ebc3e492d902c637c470c82e301ae047a0b1c7af0f9a1cc4257843702c601ac03492b11ce937c62d187af261e10dc0b1804f0152029c02e8069048601cc98980bf1cee37c49bb85c69b17168c036806700ba01ac0348e271de239ec7628b371cc601cc77a4b378d9e173c074c7230a921bd2039c15d01ae0d2421884af09fa2cdc3d78d8b0f924b64707811f02360fcc0fc81fb00e601d40744db58d9e02a4053809b00ce004403580230b9e0b6416b86f70e321c84330828b24aa08c46da518f8e3208c2710ce2112a5232e06b8b371d9d224e449896903ee232a710c5e712e923ce7108e9b042a3b02455c8ab11e625fa8afc2e31ddd35ae05380a505860c5a479c5cf0d9e463c16b8181014e008c0e78eb700d239f40358ec9014a0c347338eef05c635aa455c8f32516175c8af80a70046074475b81c705ae22aa945c5d712a5491e012801112160e3c1f68dc51285457e2e7915f231f1c8c37b515f8152029c01186d30cca075c891cf0d0b4e3ada479c9490bd6179c479846312b5445e05480a70cc213e433243838c82) (q (ReplayFast.packedGroup 6 0x236416a82711749236614982cf0b6e232e02d8ee8918b146446248c989c612fa463c51913b523160718cda842310f420c8e06841f08447c58f6d041e3e12461c71906752306a7c88c11f5a040473048c181f603d472148bf84fa0cea45bc63f0c8a11a2188c23d062122ae14b8cf488230bd431c84108c43189c31048a98c86167a3eec7dd0291226e23683670a2e123a449c0132725223e0dc82a2911b032c044423f84be3612062c0c5047d0846108918d042644d2108c215042244aa08ec24f023a4dd2445c34d0759222614e885e90f711a4435864516b921de33e946090e354748a0423f847e4c4a436c443098921ae293846890d3036c06e85c18b7a170435c43db87b62052433c2270ea51d1e1758746841706a4105485390a63852430c5250945214e79080f71e4a15646b1476590a6073a21ac1c90eca03ba0ffc43503fd217e1a98d4e90bb113c33048538336069415144f789ee131a3b8c0ef0ee2357a428c08102a11f6e4f68c1718062e14a7f8b428fb318dc31a8a88847308e444d47cd83d607948a147bf975a2da417c8b148f6b2c445d482f916c91ec625c84b50d711ebe5348795947e0be4529475f81f604040818fa28e7b1cf4109820f1e811cf679d821120c51ce636c84c08e6f53a475a473380860e3a0bfc17f0e66388c0f08e1e8e67078c0f58f7082ff3e2c0bf8e30880b517ca3c43f38e723d7c74b41dd83ba078c75541119e9a044472881df1ff9044608881e11c7900be7208405005e0fcc7208405005e3a7230bc1d105a5141628289f909ae2762282c4d1099e275a270caf916a60be45cd443196b22c0c17c8ba0880b39040f381e903ba3aba1f9c1e11d310c0e5c082f305d626ca09fc13f11450b9631a8a6a84070bc4179898683f7146428d8c0483470fb403b8f9a82c711d43df411f80ce01a46aa411b88da133424840078346047c08d80071b6217bc0b141f98c820c0a08fc11b023d05f623780e30921058e0338069029221c44498db88237068c03380690292068c08d84050a0a07e417281fb07e6001c0d1817d0862058c6e286bb00ce01a40bd84e10c2e386c2f485f30bbe07ac48888e512260c9c6d892910405185e0d1806700d23f647dd82e31b2638e40f182c30671138605380a500ce01a40718fbb05c60c4c6c943f3800e068c0be8dc5014e026c46180e302f638e42f481eb118e0fcc7eb443191a6029c052830d11c636520fdc0070346046c0fc817d1b8a101405380a510ae218417584d903f62154186829105f236948f280f101ee3912172c0070346046c0fc8dc5080a36e442b886105d613640fd8855040f48b4943922283f7371443087050526141400385e90be6177c434885d10d618ec6d88d47125e4a44235835f03f636620fcc17d10b236e445f81f91b6223740fb888083f322fc0fc861703ee237208dc1a3080a1174103843103f2185c08d886710ae21a442f886d03ee0bb41f68ce683f3001c6df81f88237185c172811b127a231c270894a8c2f001c2f4888c88631174103800705ca10c40d180070bd201b4034893d118e252c08a817b07da42d2270c1f70a6d081e103863b08ba36c4270861710ed1cc631d840c8c2f01b403486171512223c43d83ed022a3564206461780da019c30b873100ee1ccc46483ed1a0e1032399c069022a344c2064731918207dc483461780d601a429b88c1022a3534206453780da019c035806900ee3e047a383ed022a2322270c06700d6219c481888900ee138467f840d8e4e34a2103c1a31b62081c433888909c236e2103c1a308ba01b4035820710ae217c436885307da07dc80190f101fa3b2a103c1a300ce01a46dc8207081a245448388c9111e038c03b81151e45103620683ed1511058e17982f505de22fc0b1887a895f222c29b440580ce143c30b840502a2219c28984ae8c2f019c0348dc50292185c28c851b08ba23fa30bc8610a2e12be22e885e880b11746f1420780da019c0348207080a42d409b8f52886317a4434440580da019c03482071f950c0e295837f08590bf61bc8cc685f714942748ce885cb001c2f4890485b313a484e42038f721cb40fdc91911de2a220fcc5e911b5068e052809b02fa01740c7417daa423a4a08fc11f000d058e0038dbf1b62047e08d85ef129d046e2f480068223078c0f58ff081d3084c1088fe8800f001c05480250b9e25fca7e83ad282a05f2073c7050a3a1c7a069c6450fe101f635586b50b8500663198d68801b03cc8084007800e173c006807d0032034c36980a70136019c0358d2105ae0a2c8c786f681a70064369807d0152029c04d80110046173c14182931a420b5c14f80e7038207443309058817737347de40739eae429c09a8fd080bb14a46e040198032173c181807301d10066036806900321474285401980fa006405280a90136029c0d181e302220c54036806b00d20174861914f229613f446288d905f222a202ec07d00320294054809b014e068c0f1811100d20c545a0804900da019c02e80d3219e43347a29043219210cc1e180bb095e090c39e951881a701f405380a5062a07ac0f180190152026c0d1806d01a645c4837916f22b213f425783c3051623ac27389248223029c052831500d601a48a8917501a64342073c5cf22d501f62e782d90302382c374402f83c607ac0f49118801b) (ReplayFast.packedGroup 6 0x3cce2fc90d89e5f150439c4f259c8a03ec7d74f238ebe03fc12344d5940e13544f24f218c6218bc6144f1d83a2363c127822c99a3166466881bd0b413c4603084fd08664fca787c13500053b3e76789d28f1f1e3c0c7855e9e1b0be43e14f0181be3fda77accbd04e22ed2778c28b04593bae17c82e69d9f0be44d74ecb9fce544482e42b3845a363c01740bf817e0aca764cee1227207940ed91a72282458215fc2bf061d3b1635586b10d6e082a760c6b50d561ac435b81a9273609642e2450d92d2143275cc0db02513abe3638b029d5b14ac4204e9d8d9a2c7a74ccf350b893a4e31993ae9c2318d47084dcd819e37320bec51102f90b2631682c89c7f079471f453d8a3a14f2090c0270241000e0af80029c2714947094df18e5637c2492c72912493a1e3228520929f18ec4a74e838a56501239dd2d70e753a0613e95269cff1b549d24ced89be33b213fc51f04fd113635286ad0cb61724226870524e204f40494e7d85264f2273dc63f296539de35f928e9ceb0bc49e54e718c524f42734c6292671048600981209c9f18cc9dd4269887209a20ffc04d03fd392e07a94b69c831c147974e33a89250f232ac34d06ae128a063c0c716b5059e0b386549a431c946904e2f84b60752713d37f0b09388e92586e49c431bf499e82e69c3f1b2c7254e1d8f8e0d8c9ec4e198bfe382a3c9d1530f261e2a70ac6310cd521762b687750b86097442e41ad839606b266dc6bf19b5384e275849e9a631cac6988ce29acf359c3704e118a2e4c8a462c6bf1189383e0718d9e9be314a47e64de389aa4e526e6c443047d36e626994228e8b1b7c3a28dd89b6b1c1423b9343033d22fe39488be9b331e3c2344d958bba277a6c5ccb5197a192c65d4d89a1fa424407b8eea8f370bd403b851b0f36086a6c2c6bd0d7e2f226b5c46309e11cf626c8c46842b085439e8f3e9ad30aac5504d63838e03b415d4d5f8bba4f7a6acc6011aab18ec2cd4d5184a20a1c6a7c09f1a65353683680f71d61075e12d81d69a6f0c3c8d34d2985ae213a691c5910c15348616d8d068eef0454177817b05f2050c3bb82e69a0f0a7c35586f89a0713ac9374cff84e246ba67dc5630aad33a614994a899cf1c0c148882a970b17942f18bfc8d031a0433b871e96831c94a0c45b78b6e54924d8c3771af9260e4d8898505d6260a4d8c2f105da26c259bc2f505de29424fcc053223525d635f8d0292d3048c09481710a0d0856037873d20c2085483b4965934a0eb2423c0a1108d256e013802b27220e0c1c64957818e023a4a9c7032a3d253e301859a92970be45c04949807e053a310c1f70c4125161b393dc928314fc49ec43f097d24ce2cc856f25a524a614994d1269d249631f8e36923b33440dd88a8923306eca3e4915934a0ec2489c5e917d524460dd89078e3a5214a4f481190221bda482c4850906490a481d48729561ae247fc8ff12063a240ed90e8920707940ec8e8691ff439474281df21c523ce0138013038123be38182ef197d23ae29593e491cb18f4393923683bb07748c0914503b63c7a0eec1dd1d7e07a489248e385f205ec19148db8bde37b41388cde906736b42ce455786ce155a410c6b727691a6e34d923e903b15b42fc881c8ebb05ec79c43cf8d2e1a4c28c8cda83e320843638b09052607c415142418bd206c431b82670afe3fb440587870ee61e2c08181f283e31b043628c750d8e2c243618c9103e232341498241035e1a5436e85e910661d7446d8fa10b9a17f41c98be109b6016c1e7836511de238a1e7c3cf0b01236e6468c930c5216c446d8be109c6434a46dcc8d0bd206bc26d8fec8ebb17a4a2085c70d660e4c1d28c9317c2436c26d805b11c60f3e404875d079d20ce36089450d8a31d43638b090d8632444a38c8d0bd206bc0e181cd10661acc64990db10161dcc0f7805b17c216f4a328464906732340d785e9038620cc3638b090d8632440e58293128e1b1463a89450d2a3ccca458c4f005a13640dc9513154d20ce0048832848306bc2b983a9277a09042e680090b9e070c419cc9321b644c40f742418ae60ea42e141f18d8632443638b090d8a31d43608241038620cc2e785f50bf232545f084db00b61b9441b878d03e207bc13881af2a3a2e92419c56d128e25142e18f29074a2a9c5f085f309b6016c46d8c9504d61b9441981f091b70c1446d42418d8632442b686c518ea1b042e6944107260ea41d285cf17c223ac472835f09b6016c12086e491cb1b0c64885f5192a2f843638b090d8a31d436e90c111ca1894a8e93c7174923ae3618c910bea32542e78947128a1654475924291cb135447288ef88ea313a475c1af0d8a31d42408b5f1926189c47286e5106206ec3c88aa704d60b22472c4c909aa349462748e386be0d9462784dd1a49237e1d287749043208446f85ef1929237e41085f311b3118c5f048218d8e2c244a386c319221b1463a8945104232546498d6f189e136437288311006236446d8c8d1c063cb41b38be111bb116460f48db852615b4a5492e891b3324c69b84e317c23cb464685f50609208633386c716120a4c3628c750c9253cc649862711b22f8446d82d5174a09c4336882126c61b9426c8d6f189d236e4a3894511b6097423248db8d821b1c1678b0891b3136c31386c319221b1c58486490d821b9441b87410cda))) (q (ReplayFast.packedGroup 6 0x5ec39a91c0825b25844bb88e104e20c5400f80790de6173c4be8ff112dd01e600f88e1003602b4055809d001e0074961889105063d540c78eb511ce09c444181c10e6a23b403c85ff28de256432f8fe080f3224400e8315003e4b0c14188ed1c9a3d54055809d031e0c4c0a38e2d006e04b447080ad001e006c75a88e704de099c03c874d2576014475d82711106070439a894d04ca05dc0d785cf05ba18244b982a70b463f440e482f703323ce43868fec86270a0c18a801d001e4b0c00f8891015a006c0558f551d6a239c441829d013a063c0e087350a52053c69d946f0c120c4c7e848ed912202b400d80ab1eaa3ad447380510ba6077c0798ff891cf3b6c34cd2b920190a0e44882831d4e3fd434c8eda8507239c0ef86990505239e448801b015a02ac0288fc322423ad47fa915c9123216c448801b015a02ac7e088e71d6a3f140ec8fda91cf040407d81db1f49224642d801b015a02ac75a88911f8a22c608080fb1f55224600e8315003e4b0c7e0800f0156027442d818f0a52238400d82711106070439a889112e617fc16b88b09123238413884d309b23ffc6728916910723841338271003e181430194831121216e7919002906b23fc06c810301f203543fbc1d91cb51a6673c801e8ba7014434c907e8507014414180fb2266076c8ae428380a2418c0ed906a803f011c00d80ad01560274028800f003a174c141802f0382044441a885b031e156429488830fee007c47b85ef11ea227e3938d4a803f0bec00f48838ba6011c470827104ce220c231889090b7027405685d30506014408883f320ca03c44b381e12a1920d600e800f0ba6014404e80ad050600bc0e08315008e2384a7e82d728da20d4277889f11e250cc9e788e6906b027405685d305060144017867f008e20d400f88fa906b027405685d30506014408883f301fe3d5233fd27b09d61aa484e45d38ba619fc00d863f106a02b40558eb520061d4c7aa483591c205ec2e9863f00361f9c23191c08cff174c31f804711c2006c02884630cfe0fcc0bd87e710b519fe00d924c8ba7006c056809d00a20a2c2e9867f106a253408888ed12e617a44b3924d07e5259e07880fd1cdd23b6056809d0516011c47a801b0156014c028946f09de063c7e4886f07e604dc0bf483580a202b404e828b037600ba33fc5d300a202b404e828b005e06ec470827100a202b404e828b003602ac0889065106a1fdc1f985ef031e51bc4a845d380a202b404e828b062a011c47086250e3a190c32281110ba623b44a68f9504e225442f787f68ba70c5402880ad013a0a2c01781af008e238441a827111ea259c2b28de521b61d2441b8f9512e6174c7f6923312b21324498867f28a93e5697e86a90dda127ca2a4de58bae17a44ac8f9512e520d6056809d0516014408880470fee179c2eb85e911ea2564a0a89728fef3b7407990808bb30b4c299c6b70985124e3258e9288e317647f843979bca14cc3fb930f106a0e5c2388492a0170f8c83343458d6e128a0bcc1790689400e3af8ffd9cae03d471c4fe180a23f8475d4ff580a207940ec8eba9fe31b0c313864b1acd3f66380950090cb146c28988649b43021c3228234895b014c8068fab095a402a3a1c4cd0e8614647ec438f8c6a158c930401f8036014c00f800f07ca115c9268597071d0c5618a8f7e91a3136448f431582ee4b0c460929909c622e44708315015602b4186897d11a20034076843091a336844684fe9a46a428218ac7970629379e02980511fd10c5618a92c28ff71b3c37c4315815a1fec303809d051623840558051062a25dc45c82711bcd3fbe84191c3095a471a3fdc7fb25853fa68e590929f2b02bc056805300a21b3c7ca4fe79dae456c76d4fd9899a40b27e8c05105ba0a4c7d84fcd83ca3aea64ec2ed05de265a5f7cfcd193a17ac5f74fcd8bc2175c5f4407d8d6a1aac35886b70b924f3403e4a9780862a5a7e5c2ed05de261a7deca2b05ea266a7ddd12d0de644ca7dbc0dd27251cfe7c781c71d7919b62eb92208cd7357c39f866c8c9b19343354faf8a5a129208dc51901c6046a05dd1fb23e618748cd407380e602ea7d1d10921be04bc8124f4380d2476a039c073026e04bc7a140038262000a7cdc51d0a4a121a7c5c77b059106ae0d585e9204617cc5f341ab9f1606ac5fc4f8b8bce408a002c005012533fe2f78cfe9f0b4ff455f4f818db2130c86986af0d6e3aa27bec26704e22af27bcc6bd0d7e315a757c6c51d5d3dde2748f758a4a12927b9d22709450d161a28f009d534ef47544f01809e10e498844858e0a1ae4241c485090600b2434c3a110d200b273bc6b31e0127a64f389f513d227ac73b4f7188fa1b4429d84c086230c440494f6f88522d6a7b6c63524c53c2e7858f1a801b00347704f5f8d764dea610c5f920b1301692d9440977b05bc5514877977a30141b28c2090931a340688849088621ec43b4ecf9d9e27027acd207233a1874900416582b6059482e404b8096013483a4f578a36145c4eb4f5388fa1302523c2f5148d3d460a481510a4632027a6d299061d3346321860319a2538c4524f478a2e0d9c975855689971aac35a85c4879b132c93b87d107990ff622483fc8f8f17542b187c69e8b1af431789529e7f0be44258c329b533bac6d48c328eb71af47db41438eb6050a05ec0110179) (q (ReplayFast.packedGroup 6 0x425477980f7220106a60d482088f6f26943db4df3a7ea454a6f3c04311e137962ef8be29b9b085407d80749b5f1adc6924d7791e2127a5dcc5150a362ee26b2c51313a92fa606f92cf00592ce61818b3917d22dec4ee88e315c1356e25180eb08f611e40dc81b30059201605088049a7723343138be49a6301f41504cf79a1e217a468c0a30166063a32fc65f11a22eea055c0ab029d33a60d988f099a30434775474783ee1d1a667c16f2711333635b93fa8cdb06c48a9826710161dcc336400f801e3dca663c00f1e852f760078f80890b003c2424869801e21a2241c00f090525f60078e7692ef003c7544973801e33424b7c00f1b9925ae0078d309233003c48c4911801e2442482c00f12092476007891c92b7003c4ad4967801e3fda4b0c00f280d241e00789069207003c4814929801e24a242fc00f10bd2226007888892bb003c98f423f801e08fa4acc00f2925254600794da929b003c7b54939801e39f249ac00f292924c60078ce89257003c96a4927801e521a48fc00f2909246e007940c922f003ca3e490f801e51ea484c00f28150e0e0078382914b003c4524901801e356a13cc00f04f123ee0078cce91ef003c5ee4825801e2092183c00f060d0a06007828091eb003c92140b7801e02da232c00f08c900b6007802c91e3003c91348ed801e48ba407c813101d239e2f4889a91c30bcc0bd832691a318d43178bc0919b18a43178bf28407080c4e182f514a9231e31b862f14ed23062888517177122e61b389d4825b20243b6812c85cb18dc17248b58a32145c4ea448b8aca40c42458ce68bc7178c387836711361a5434b8daf21e9229e1498964913738448e7474f89b21d3a44ac08728d6053c1f3936e912318dc3148a74910f1444463488389b223123d5c11502fa1eac17347e58fca436a439c645010e08ca437c51124fd21963638f5e90c7454c0d882670fcb3e2c4054797835e34a23a7ce1124d11d361768f5e8cbf18c431a8be68bfb1bfc5fb45ed899233e22e9cbcf281e2fa22d6c557256a226a055d4dd02a1014606691d0808f4a8c2f68d651c29007616d82a4801f007400782db008e23ec00787970156007400787251bf6229c70c892b00a23e1c2d68eb101e63fca055d2c3015603b4007801d1c3225842d6c05120a112b617788c4895315a42d643978e4a0c5637c83138d560a8217fc6930d3a367a15ec69d215d0ade0dd86431c010a0e45b828684df190412241c58c6a3f62082c72b2639003e00792c281d70d1415140af85461adc85040ad85461adc24f40ab803a548445c409d8522071417f82b6801f118c007407980f20a8a007c01d2a42003a029c807257d003e00788b8803f13640718f46803711bc462400f801e14c400d84c909c613a44be86c7245a20bc3f7893924fa247a00dc053003623444be401b803e003c00e872b003602bc05585250e3e189404e9179198e150a04ec35f07c20de46728051126a24c449386c70bde345471f8d7680a7003c2a78f54803f03ac00e80ed020a1b3400e872b003602b404e84d3099e25cc48d85250e3e189400f8263050e190c4b58951119a1af42f385650ce2207c4018ce71c0611ac8cc401f89a6133c48d80ed003e04047e081df0959007e00d801d0e56149438f862500a2396c6668e5f038e076413581e112ba396444a8e6f0bf2201c32289511eee33e495f8e351c2e24241af88651be621ca007c2a701d600743958053001e37c415e826f126a03b400f85250abe0ccc14183131cda12a4733431382023ddc7e083e12a150a0e2e98e6a84df0af400e893909a603b4082ce6b0ba60ccc7aa400f81d6006c26484e309d204149168831001e24c448785ef08ae1d4c7278901110e38443218926801f1324916883126ba03b400783e3003a014c02890751e16077c840833320ba259ca85400f89d2007439585cf0bde177c2f4891712b2253408d9291001e21ba082c4e3015a02740288973126a03b408285cf0bba179c4ae89511e520a1c44a826b20d6078c72f410580a209bc08283e320e909be1f18e6e820b077c0ed810507c64202082c01b015a02741438753044e402a075c0511182138c14180eb126a03b48368e6103c60412075c4e909c613241db8051245a03ac13780ed20da078c73042838a963dfa137c4c9245a13a427183b701d603b4082c3e3211d03ae41c876910624d74029890f05060c54075826f21120abc18940eb81d642340ad8104862b00740718f7f0316218a137c26f20290c4e00e8f491bce0cbc3a7428380a6014483691631d6245a407580f304df10dc1cb400f80360074294871f013a014400792bf0fca0234403802e828f175c7d4412d899e40b203cc6b72139007e43988b51236133c07680e31f69007600f831500f21bcc4be8315003e01e4379812d1fa20bdc26485cf008e2384372883b0f0e007419288fb11c209c400f812d0bfa25da00ec8e1062a007c03c86f3025a3f4417b85cf09921b9441d8787271e003c00e8147286617e40e09474828f007c03c814707c60c5400f80790de60b741498cf50c21051e096801f0bfa051a132c51f19ed04b618a801f00f21bcc09683e30c1904b60968315003e01e437984c90b9e011c470801b0c0618ec47b86e510761e1c13294330f1605ec3f391c084cb007c18a80790de6520a0a3c8e10036) (ReplayFast.packedGroup 6 0x189438a871d0c82351c453885d07be072c15181bf120a4d6c484848710d2224ca9089830bde50e463484d913d632fa484c1cd20b2114c33048a78b9e15b4003890912621964453448f8bde35c41858f950b9e43640df81b710ba15b42cc86d725220a4c003848506be31a41859439284a136466e8f69091e145c60d4f9586163d2e2f785f317f5217636b85cf074a41643ba845326c114f6550853d07fd0f7e2b686d70eea17141d18f4a87a74e641ef90d90e3a1c649cc855f07a621727c5c64328e53e1e2e788329f0302c404f82869ee70744127822e9ed717bc2ef8cb29eaf001c47a4f53995a18b45594bed8be61b7482b85df17d93d2e09e8fb08063100c0184f498ada1b5c00385cf0b364e6438a838506e64de47074909aa3a51d2453c6d7114e2422797c56d070a383a484d0590eea0734330482d8e76024a32cc43f08864162185c4631ae218ec00385cf06161494a76828912321962144c3850511196622e86dd1ae2516c85b830b0cb23baa144c5cf0511196622a84670c76173ca7680070dae4d24974856d0086196405b882d075a4dcc82c81cb0d0623c4707873b120520b623a84dd1e5d0c2e1858d7103760c2c6b885cf0c760dc6a4c859a86171b746b8945b1dd6001c2e786d726924ba4021882d00520dc41a8834d069e22843ba90591252195c049873b29d24b8c6ae830b121120b62b685cf08ba20b27a2ce270125196636b8659039a1712416c63b209220b42cd4f4389321ae23ebc16f0fad3ce65c182309e4723d42b789308707001c2e785a106e20e0a785d50712de22fa775c5f322ad3ad626984d9187d359628b8cbe93df145c4f74a5f94be0bb45944b2b94c20bb45954a4187da44424c1c9831aca0bbc17a8a409d5300ac00b81c09807146c6014e7d956a0bb45b44de58bd217cc6f24e798e52230c3484e7784ca53ac7fd4e6d902a5232735c6570756170a4fdc51313f533a64478ce89ccf1ae438b849e9c7f1c1423b86b89c4f40d439d4e0f91e22562243c3a1090e1702074c85301d23f526b8c9131793118c5e440318062024a6b2c2f31305244e2f989129a77004c0418f50879f0bcc1e74d1fa0723f644fd4ce78d6616f42634cd189b62f5a39ec4d30e79333621f8964879f038c1e74bc98bd22f22245c703091522ce29d88b28f3718e43cd48c588da2312664c5190a2228325f3c1cb2981120e241892897b31bfc6524bc98bde32a25dcc2f30f012e1623f89608f9b3c5ca6987cd0c2a471259ccbb91aca276a45ac8b51eae2eda571c4d91c1d2b6e1b38e26907b04cc5fe474589ba33aa173c7050a3a2d72099cae702661d14173883d15b635bc5718beb17ae2ce467c8be096732ce459f4ae3967e2fac36384dd17ae2ce45f0892514f62b8c4018bf70bd23d2a59cc6c70d7611cc5718ce70aca2fda41ecbd117d613644f28bd10d8e2b8c28c935d02fa038c5f084970e0a0d9c41e4ae3906217a436f4ae18a763d4a41ec8e517891d16173813315ce0c0c5f589e50d8e17f422e8bc50c6a146c2f48f5e89170bb499f42e785ce04cc2458ae7167e2fac5fb883d05ee1d1456dc4d31ade2f5a41ec18b10de4e7c1318a7b036217a43f2474585221b1c6b88bd70bd21d12245c2e702662b9c3638b3f17d62f4414884d90e521aec2fe8bf70bd2159436f889b10622f14415863d08de14845f042e792962b9c24582e68d3f132432fcccd2139122e59f865f09a6122a32fc2911b4a03b4245cd7117ad0b9e5738133167e2fac5e88b810e4e0bac2fe8bf70c520b9c2f4886485cf144428b8be1178a1c1441e413397fa06ac57386c70d3e2cfc32f848b0bfa04cc5f58bfb13ca18bc7af8be70a1e146c28a8831178a2f84409872b08ee35bc7438bd714f62fdc269923d03ee06bc5b388af07ce1432099cae70d3e2cfc32f894b167204cc4188be682671ea41738bfb13ca2e047a2813306451a7e0d58ae709161a7c6b8818b17ae03b43088fb9208a39ba34fcae70916197c59f852d12961a7c26488c7999a127a34fc6c70a5a1b7c41887a905ce04340a58177258e2e0232fc65f0d3d21be39593568cbf122c6e9852d15ce1b1c59f8beb170a0bb453d8d5b06be35cc5fb45e38c2200ba245cbfd0356122c2f194470bfa2fac5738bfb17a22794363862f2a1d122e0d5865f091621bc2458b3f0bc6197c5738bd1170213345f38bd71062347c3d48cd089172cfc2f18d8517d62fec31785fd15ce2f4436386df198a20c42458bf68bc7178c5fe486f899237c429d8e328bc7197c59f944705da0bac5f58bfb17a22e0453d85e3178a1cac743465f97fa06ac32f944715ce1b1c6c2886f17d5197e32f869f967e0bbc4f2465f83562ff434f94470cbd21be2fe8bfb17a22f8436f862f0a224d1232fcadb0d8e1b7c32f8bd11b0a17f45fd886f17c1197e41887f326ba17f45e48bd90a2211bc7b4926b0cbe0d7c44a88c695b736142fe8ae315c22b6c93f496b831637ac4b58df08d3f2ff4a238beb167e2f845e88be710620bb4387870d0d3e3844237835f178a20c43f98a7b112b14bc44a4887910e38fc4eb4b8597d62e145fd4be78dc21b1c5734adb95b6144456f465fa6c620c46c285fd0cbe1cb44608bc71fb22eda463c8c719922f9a466c8cd1a762f9a71fc5190a2a2f1a4a5ce3f15a638fc4a58b209c7f2cfc17c8ae69c2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a846ec4b2b81da3102507cb2b141e144c4f84b2b8a2a146c60c437b86f6195e47882d886e33abc7af42b79ae20adc32185cf057b06ec1b842b7a0463dac32b8d71056e173c59582bc932b2dbc1768abe857b17bc01886571ae20af481185cf18360bec6588c5509b248b4418935d1e72265408d8a9a9e73408c15e82f5144d36f60db800e856f35c401885cf0dba0b7415b9023057a17bc7974d658e3a1c547db86b899cb13a46dc489586be225262aca0305ea2a42594cb29136e0bd45244b2985da0bbc4c749c9939226dc1798b2898a7314c4de82ed1329314e17782f5149d272617582ef13910f3e35d83cf20e130b62928ce4984b30a428d8a1a93f7138c4fd42bd8bde0af260bc1b71f85301e46f939d25c9300e6328b531736447c54a4b4d89a62ffa561c29105d10c2e05790a1037e3d0a15ec30b057a195c01886dd0cbd1f066dc8b9e8cbf13a4296865f015a42747bb872b03164afc3578dbd0e3e21443e049098a762b0a185d0230616315426c865708ae301c37f902318061b1c8558d6518491d0e482828d844a0a32185c0310cae0c2c36e881d18a61d0c9fd47659872145c6344743857a173c32b8b2b0617408c48487650dfe408c5a686c709b2195c01880070b9e1b741858cbf0a2e1d0c1bb90ad13621904356856f048a3d22595c18b103a3ca4948942e91db00ac1ab88ec8e87177c61642bd9e721d0c15e4765a046177c65647438cae0de47c381bf000e0f7e0db88f11b550af679c830b2046195c0189437057a280c5108b2b09b21bfc9488743197d0af60189023286e3ce418583df1212146426c80e320e20af494643df9e720c2c81186570062173c948876507be27ba3b2d0230e8600c4a1b8c1687bf237c972825d0ec90c2e81186570b9e3f5418583df037626c27ead2911e522a1215ec2bd106130962f48c249e73408c2f48ca898ab17a462a4cdd935628844ca89cf223e26f2629c0070b9e300240ec1bf1039305e1448cbe980f408c2f48ca0980301f41d08926965717bc6294a0d941a146c60b49fb88fa14ec98149ef89a61364621470993d61c2428d89b98a2a30020fdc9b903f627ba4f4c9e91402145c4f849e98a32146c60347098e121c3c4f589fb13d11d0e3a18b2a99634b9446f825d0015314e2ef8a1c969b00c45a64c03806217a45874afd89a62bf2580c4d316012d362ef8b129657302428d8a02949718fc79c8e8087332cac17882eb14950ce619c8cb1073242a2582cb0515e52d0e5a685171685297e66e8a5e97233f546014a8d95e6314c546911f17212bfe3618afea047118c32b50158d664282679c6b5052a0a5c4528cf287cb111415583e4a023136462c500d89b2317a601cc0313f926e60fd89fe932326e44c882ef149526e617a82ed1371402e17a8a52a00700ac00b92ec9fff11f42838ff7888a12fa7facbbd05413fc67f482a106d70dec1b589269fc32bc428b8af89fb72e3417c8b48958711f4263447f88fe130a516d497298a29a2515ca2d05e20bac5154a2d95860bb451649c7938e281c28b89f6938f146428d8c0c938b271c28c851713893f5628c851713d93f463868eaf251a20c4859935d205a281c4778b52961b2d240fb8c348877249c15041678876059a51dcb0d146e18a451d4b0d8c5a18dc5864fc98c5a32927e1c29505453f069d588ec9f670d9c5c64eeb8dfe288a4d0ceeb15d2146c4d04eeb8a32145c4cf48df8daa237a32bc6571dd53ea60dd8fa5a9323c5257fc6c50d8e2bfa7cacf39045d3dce05a81ce9e8706dc4784d8f870a0dcc01649138a5a493c056849f08f623d232bc5f31e86195c48980311b1d2efe5df8a6b0c5629d25dfc62d0c722efa448c89114e218b45f2483f8c8a20fa434c56d10d13d4e0658b829b1f1c9c29285cf0c764ba49a481b70e3e363c3528d6f11653d2e39d833e941b283428989ec982f145460b4f4985ba24d232bc6571e953d0e2f78bfa9e5f3cbc17582f1149d3cbe53282ed165d39aea798316983728f417a89aa94ef306c5f9862d14ed36f63e592be9837189c3198a748e87146428b89f28caf195c2f98bd08caf00c4489865718364d241af86dd28b617cc3a14c1ba5d206dc9a48043000e15b42e786d5183639ac1878d830d72120442f46578be62f4448985f326920d7c36e945b0cae1d0e5eb874313c9195e2e78031122618ec9748729036e363c9a480430ada001c36a8e7f0cae306c24288f51b7a120435c83ef206a383e0f0842e8a1b14742864d8fa6ea3ecc0e74cdd85d60bc4524420783ee081a615c421070d2c162888b048caf195c1d585c69837001c2e7807d0752249a5f6c56d000e173ca76859926e6072c4494ab18a4a003a4a8c58f1e85243e6c78f729213177c62e43df8bbe0f7a482c03f02a122ce2b68775069a4dca453c4750ada52721efc3df1ea50c2e2ef830b195a18ac61643838c820e0a449c3731e5d21a61bf90ac90bb39042b88950904307dc8ca448f8c862d72243caa1088a22ca1efc6270c662ac2185c6270c6230aa144c6ff197100c61858d71090e00c417d8bec806335c418584871ade15b429280070b9e00c438a82931a8e11e4410847b1c1e23d40e583df1e9100c66b8856d0dae001c2e7950529da0a242cc9373121e0dfc0e58e3f00623cba243c30b1ed60a4c1858d710dba001c2e78f29091e) (ReplayFast.packedGroup 6 0x1b7c41882ad1c222e22156c0e10e1a039413ad3c718c104be15b812e840f18ec96287e682132a347f840e5975e038615b82070dca20ec3c380e501c2099c9c788e11d9d038615b80e102120394103891913021ebc3ae4179837e36f2072c10901c21b7416e82b7040e1b9441d878704ea0a140bc80e504ce1e2c76980fd2009039651e827119fe11c451c85f901ca28ba0bcc2b704ea1b9441d87871fe205e49c781a50f6905e614282b70dca20ec3c388370e8220c440186dd10f228f451b8a3304e233fc7018f5b204e11c48d6861107ba28ac3278179235509d636e82750c5a28ec3158139146109d615b86dd04ea18ec4db945a84eb1bfc15b8ff1147e0bc40d2926b160a2bcc382851711ca2bb2103c0e115b106963168df6827709c458e41098dba520c084413988b2516a084c2b701c20422097c6dd136a04cc30888ca82131b7416e86e51062200c15281af21b62c42070c0e1056e1b1c36f883b0f0e04bc08481a504e2260c6204109825e189c0708a81056e1b1c36f88310f520694084898313a60bfc60141098d8e1b7c41c87690dba0b7410389d31c9e1b1c52a8d6f00b6296c0768107021204e409d902a840f149436386df106e1d5c274837905fa47846928ce50bf2422c23582ad173904be0708207056e1b1c36f883b0f0e20c43d481a5025e0adc66e817b11c609d20b1c56d02c509d63c58a4e825f038410381a50f3a2a0415b86c70dbe20e43b488310f521bfc4e78de514ca3dac36e82dd04ea2df402d8d6f173e03b40838109025e2b0c59742758a4a13a417e87c081c303843ca80e1040e2c940d2cf71150103866b18a81040e0adc36386df106e1d043ab88310dba0b7413a82851bca2ecc6af874b034a2d0c070826b1702039602d8ed281c31b5425386ff0dba0b7435d887d14b221fc4408a55126a193402d8029002e0d0c1d48909258a3b9452e8b85073a11bc371828f0f920394070882b0ad618625a1c2850c1e298413591ae834b138c0d291ad04d629823a5c6dd0e962d0c27891ad1b723de25a1c5f9235e423c13580ed14b51d2e5ce8a6101da09ac83e427595020adc36386df106e1d2c36e82dd1b62341449a835f06da2d0a0bcc27502f20c9a0d2c5f911be301c0d281b728393de61358a5a9ee31b74a414e9d83760a926edcd351b43368402888729ac72a0436e82dd15192d0e5c0805b07a12a367f48dd306e624d2540ca810f2a3dc41038ca895033a745d44a578466140411a49c98dba51d23cac627278d081e15b86dd040e2724a418a5715020bcc36386df10761e1c0bd875d0f161e52540c2b70d8e1b7c41887a91502447c4e04a818dba520c4cc4a57856e1b1c36f883126ba1b7410389c92906118c4e98a8114ae18b437f8983056e1b1ca878b9a94af295452c851901c6125c1b0845d14ad2a0636e82dd040e18ec5404a5f81c6404a524c373124d272610386dd28b6081c31d86dd05ba0adc4dbc6031bb61f9a4c7c60328b51f6e1488d62840f1b1c15b8f710dbe20ec3c38a5f0fb62ea44e489b7040e263a4e4c8e302f61e2c52447db94be0adc36e8f710dfe0b7431f872715022724546850f0a3a149c432862b0fb52a3631f871f061e1ed46e84a81a58a103252fc2b70d8e1b747b886df10621ea416e8f7920ce3fc49628a5f0dfe0adc3f388e50c4a21945a18207151a145c54050678dba418e16e92c50e693fc61528a971fd13de67b88ba89d8b3b141174f718d8e1b7416e82b70dbe20c440182b721b606bc1524e9d856e1b7436386df1062200c86d8e83835e51d2738c0e314410bfe071851905fe1e02500ca01142d3796316862714c92e4e28a851313ed2c965b78207157d25ce52c8b971726188459245af99320e545f242ad8d8e15a43259281055a16ba455cdb1115625ca48cc2f305e22602364c8af0d9222a435a888e8b4336c432194ed0b420e1448c49338d5e24ca60cc6b71831339e3538ce682671b740994da985d636a25f7cde517dd2cb62728f70948f1b1474e469b8d261a6a4adc02312b5247e48f830b9ba60c2a4dacdd31fe1237e2fc88de9227374c48940ad8a5a02b2090c0290241251635d8f78821f11e4741406180c2043a49cc6351289238e17588e28823146c20849338d6624e2383c64112651a6e383869a92b700544ad491d8a2e39c2488cdb112211b266d8891c89531b242544935926a0a92311c8730c4651aa4c5c98b05de291a4c5c9b505da262a4c9c99313770bd417689ba949b0bbc4c04993949a0bbc4c9491f9ba6247a531d06114c60bb4596506185e20bac52649cda0c2298c17a89cca0c30bc41798992a0bb13642698b4a97132e241758b44a0a3410c59682ef139941161758b52a0870bcc17589ba94030adc4f8889b14012ffe31f840c95d30d941b18ae901da2ffa78dd20524260ef478d5031a3e23bdc1de91ea9e871b5435a8f43124d40b615b8a2316322ebc4718b6ca04b2a8422289089fab4d6c9354763911e1d8a6d5c37b1b551a7e36e869e9f6f2bc428d89ae98830c9c6208320810b02140224f6b972e41c44e74f499ba602bc1b582a29e870ea42e649618e0a368c23e89609e73316428c8a1a9ae306bc9a6858498ab270428a8b5e988305ec7674c1b8d6e3a0c60c447f875211fa60cd2cf124d220ea4883208d2f331434b86c715f2220c4d746a181da)) (q (ReplayFast.packedGroup 6 0x164c2c38559053e0d0419e86b70d5621246bd81a6855b0dbc15643d185aa060448b43cd9b5e0a8a184c2db0e4a0c24264882b0df10c6e82d8bfa86130b6c2758dd70b5d0b3e16d951d05261b4c1848d8d059d08e6a1f823909e20c6c5ea89e3179e038c1e682d515ca03b47da43cd979e278c07184f120250c6e11c84f106360f3416a8c6b1912189c23683d101da3ed40718a2887a326b4071887d159d0f3618d823909e20f3460b8e9d0412523c8c843cd8be250d218dc23909e228946428c6701c638143f6876b079a0b5418d43cd98ce297c512431b963603b41e6423985b60c4c18d8bd70e560b6c18d82390bee1b3c5e8846d0b9e4b141e89239178a24745f543d18e560b6c37c952107a108e618d823905b65484395865b20b6478c3058e9d07a10c6e16d831305b6548411c872b112a0c6c36785f70df2173c2548c7b1106282a254d2c50c4e1cac37f846d095248e428480ed13424fc456584ad134d12a639583d18ab20cc218dc239112a173c16d95210cb6182c60b8e9d03a60824962826f0636231c1e88a0a8637232c07684a91336260418d88209197232c18d9090912b173c16d95210e5622542fb92c5122248e44714911870e14249eb8ae900b63b8a471c8e3169630fc545826b121306c43f248e38a1203b457c48958c16238c74e8c4701da2252471c65b24624242465c0e31f59231e4d188c715d50f4602d83d11d62071c60844a99c0a1fa43ab84a915de231e02d83d0910714640718882912b2bd45638a330952203c310423997f631a411c8a090a32038c02d889518f217ac441489585b6305c74e8a9b04122d5c0fb8ec291070d949758f2c8473289c63482db1c0a038c3f6876b110605dc11c488380b6042a440c0b5266d21fe11e81a684731c945a08239068121e65d788790fe91eae17787aa90f332ec16d8e190e4a37ec43f84c91a42496437c86a9250a43dc43c83e11a4921e643c84cf190521fe16d87251bf613bc942908b163203b464143138626382243ccaf710f22cac836487d8a321c0c1778cda90f32bdc0e38c5a84730a947fa9321047121961b293d324551fd65d787f51976132416d87251b3a1be45e9882b8d4a16ba3facbaf025632ea1e8c51907a11f465fa85f1196d176e2c985911b5e0a7a095c72505b604ac18a45af85b61c9437c86cf0d5249642928d251a461c7a095c2db0ffe13aca90812b162e31845108c7f17e639c428c846d01da12443f6876b079b016c083412b85b61ffc27595210fa20b6c392812b0fe90cc61a08d51067904ae198865b05b61ffc09584eb13d220ac1e695210e4a16bc2a992c50e3e164c15245af9906362482d805b1cc203b458c43cd9932308c63b8be50b5e176c1b083cc905715e499a860b070e179c8e9412baa42149c415864116ba04ac04a482b8e4a0b6c30587f586261bda198c2db0ffe13aca9083310fa32bdc5e68b2b0a13016c730433185b6382c2fb85cf09d60cc44f4850918462f9450b805b07a1142616d8e0b0bee13ac19883870ab24cd485e8ee28663149c16d833102ee152c0c282a10d6e2a8c2848a2316da1de4649433185b654843928341067a4b149298d4f0661174607184978ba2158c7a343d186c2038c1e887d1092d121e27184868f931c14291903e8ad71c3c2b589b913cd1f062698a9e8f4f134c63d479d8f3a146c289898c8f3b262428a8a7e8f2b3324624851513f91d766a4896712b110461af84108e972a0c5478a99274629d2386c69b1ebd1c2603580671b651b8e38188648d3f22547b4465d83761914151865d0d6a502232ec1bb1b620a8c48b86b523b9193e6b487448c9b17e460346198a3a14ec7ff456b8c56347a22cc70b0e110ea692780eb070a245a1cec1b3122d0dee37f85650afa4df430d4375922236c40dd86c919ea493c1c2892686473ddc1bd81b300f10c8632090c11af90bf645288a8855b3064150412f88ee526c7fd40e586fe0c2a070c0e501c213641568c6481cb039407084d915f204bc07084db09a6039415b832106460dd429282fd15cd0dd626d84d30dfe13244d18add05e60de48bc8d2515f61acc28a95151602189c1b8432395aa33b45694321825e038426d80e5056e2b641908c2d15cd0c8626d84d30992268c56e83210a361454575837515f50c861798afd0c521bfc1b8412f81c213640978af901cb0adc19080e1055a13640728b528643038426c82ad17350bfe1bf87f485731324489412f81c2132436e812e855b1a7c07042758c0626c2103c1bb06f21b22099c4d9173504be29688c681cb1b1c370882f0f3e0bac14882f9057203e419140e181c2039458c41098e0a147432e40e58212039407090432059042615b86c70dbe20ec3c380e10dba0b74072812f021241841038132821304bc07282b70d8e1b7c41d878701c241840848133a9224e3c55b832082130adc36e82dd01c21b1c36f883110761e1c072812f021218f418787e70f4e3742084c109026609d4554938f05f22d8213ace1115062d1417c938e82672a3c9c782f9169d04be36e948301c20394833812f056e1b1c36f883b0f0e32e41388882825f419c07080e5056e1b1c36f86dd05ba1c3409782ad05fe038413a870f0e1a20c415b8d0d08ae04ca13ac70d04e90ab636e82dd01c2419c386812f01ca0ab417fd3c719410ab607082b70d8e) (q (ReplayFast.packedGroup 6 0x22fc0c694b108ba3e52392c65d037206cc0dd803d0fa2268438a87190c8a230c1a080bd1a1e0e2c4788929069a19444d187250c2225bc2e349a389d6184469849a1807a4b1469347d1807a1f4438e87fba46a128a3e8c65d007a1cac69383410d5e156469247258e4a1fea32ec1bb007a09f4113865d1c1606ac1828d268cbb00f413e81bb0c221c94367919e8b4b417c83482131e790fe61fc8eb70b4a3afa189c72b067d00f63e889a1007a0c4ca8e8fc3134626dc4dc802f007a0c4ca8e8fc31342268c3e889b713720ccc32e863b1c0126e61048e3309e218540e992e9107a11744ab8d390f9a17ac8118aac936f3a0412c95068fa30c4c4d089a30fa1197618989a11346547401e8e3309e220f42008683108a1974a46843f0766132c4db49b5a9a617ac8118b6319462ab40fb805b1d99268e16d90b11c1124b630a8d57067d10a62148fe51d4e077c8994429a2ba3f348904313925a2684189891d1c66100401e89a7134224b44d18313123a38cc01e8401085226d414e89b7291a0b5441e49b7902a10fc1d99349200526d60218769134f18ec926442993420c4c48e8e33080200f44d3863b0c7a19d434482a1070e39e435b86ab05263cd441e84cb0851269e49689a1062624744d3431389e20b6c18949b19362077c34c49b19ff203cc83949a1807a24b44d089a91c6610044d6c685249926a639482db0629268e4d0892d007a18fc4d189a79c66100492649a3807a18fc4d0892d0e520b6c37c86a5249926862ac892c933739b441e492d9efe0b6c3e8ce3309e23d523a5cdbf1e151a5e22e86890ea61c1499990348b4f118481a43f98b4e0fe22edc3c90bb5197620f83868b73290c2dc83da866316543b4412b8f5a05bc7128cd6818f46ac8d483bd1da500f601e812b17a60cc4690951d1f861f443e6803d02560cc469087d12a3a2f4c20083190c2221e4063826f13d22a1434b40c782560cc469086110c86183c2b688a9007a3f0c5e9865d29ee031c7aa4331807a2f4c0958331123a1f440ca4331825600f45e984010632173c19886110376164c1378b5d0a3a21e454289e917a64d6c372926b10624d744dd874a86631cac095803d17a6100416d92970df21aa435586a724a206ec2c9924d06611f4615b87d0923b0b6c92c48c793263f5234bc99325ee1a5a435d351198904ae01e84c9025613c23b4d401071919469ba92ab067510a6521948c85bf187490f42398842091201ec2390dba13c415b8e33007a065678b90a301e640da085c8a90c8610a45ae403d84720adc36e8e33123a0b5475786df26c654cc278840104de1cac435860f0ada305c35d86ff125a2a14104803d06be164438f850f1fa2194a01eca850dba3abc27886ff21821c744c6817706560ccc4ab89c70dba38cc27882b70dbe20e43b4883126ba4d8c35d88c70ca6016c7668eff1d4e38b47798edb0216065416f803d028219424c6c72b0abe21242c58441067e24d69568468925b22a43218fbf29ed10a6a7b804108523dbc817896301423b12435c2392a661b742788e330802164c926886a918f1aec3298fcb131626cc08d8b3490d708e436e8e33123a13c416a95330b2610045ae826f118e162c395833f11020c5c050886a923b0a9411c95330dba13c471984010b26493448e872b0681247611c86dd118d2466128858b062d24461418f590bb70ef42ed48e3a0ae2fe2465c9a524ca25922dcc5b91349231e30881bb109209bc2788e33080122564ae834f036e0e32441c559068120ae7528eab0c3a3a6a256c25f1cd50cbe197833087073b1c782861d1df90c2602182a485073c4c768861d1e3d05e611c830902f20a0c1c184ac8b5f210c8b944ad89923dd21c1c2d50a4a12747df882b115e12b40d583830be216842d744ad89920c14254802f04aa08b410784d1153912a639583332a5e11042af449d85aa1494395861106fe16445ae8e3726b2024c159d2af110211a2141c2830992149439592c50e3e12a41598d250d6e11e423d829f11ea20540d588431dd10ace7b184ad035642fc774428389a224da0bcc23906121494141849d056605e4075482d805e38bc19f41798a4a05e416a8655094621f4416418185aa060243ec6b30d523f02416cd8b0cb6016c78f42b3893a3efc41582b306e60e141e842b385aa3d8c292872b03560c1438f84210c8e1ff4159807d05450ace78e82b3159a362c0ee482b85561494415837f0b2e06ec424882d16b920ae02185250e5606ac182871f0842191c3fe80bd044e23c424f8559067e35d4000c3f3000205fa24ec2d50c22127441086c9064242dc2d78849216e20aa424c0d1135120ae61d8a2919122c7c56080ed04d601dc7a048218a4a164c25186af16b9195625186550d521acc1d883ad26e602d48dc4179800e06ac0bc8f868dd33a5c0008e308bb74854905861d234116be5128c85157a2c6c61b805b00ee03b470b4587957a142602d8074893b0dcc1c2859507a10a0e292872b258a1c7c2848815087e3d8c23c849d0ab20d0419e80d104a20a0a284d2c509521cac292871f0a1252342ac8341067a0344128828706ea088443d81ab2326110c21e91df0c3a24b2284d2c509521cac292871f1f7e12b40d591e11f22156400090fa895b165c1b98385053e213c493807d0dd112a639585250e3e183c30885db04de) (ReplayFast.packedGroup 6 0x135c549414d9ade0002072c029071900f648383a8803b547418b4001800200f407282db003a338c0828251029a08949c3414d800203940bf82db020a14bc67182511bd6062c0a6816f123505fe00080e505b60414294818b054a1d0c95f40e5800203940c58529020a338c94c92fb029503960bf800109e209a4072800104d24afc01e861103560c14213945884d300040bf84f1257e09a418583750f9509a6000817f09e214b40c592bf0e56060416a803d0c2206ac182945904d201043fe8d3d125a178c403940284d314b40578d5b1bc105fe0bf81d785b60e5a0bfc1d702fe00040c587cf1a6a1f2a0ebc17f00020ab44898e330802075c2cb945883af00040bf82ad04d23e94a8e803d03ad0ab60bc8387017a1ff40568de7093d09a6000803d0c22244c0bf85911c661004a2c42019bc24afa0ebc529031626320bfc72b00023ebc719840127ce000401e8df1088203ae23480cb257d00f6000803d01d605fc16d81d70c76180470486a528dd075e01e800101d605fc16d830927f208041c3838d020a338c9f6802b069e40d416781d6840305e416d8dd3054a0ab415094030d6241ea0bfc00109e2062c95f945b008205fc296814b1ba61ca4756836f055a34d4a5681c107a105fe296818b0296516c687817f28061cd43c2939e82ff516c95f804103161ff473d94a481d726a407541798a5a14bc1c340eb807a1ca400080eb28b605e40568269093d05e6000945b007a1ca4719838708022102075c03d000214b4297945b070d00f6075803d000205e416d93f9020a338c13d82cf03aa1a5a0bcc00109e2374c057818b257e356c48294a481d700044b58001007a03ac48e945b0e520b540bc8faf1c6610048938ea9133505e616a8001007a03ac48e945b0e5202bc71984010e3e20f4a4682a30d6e1aac35a8845148619d474c886e81d703ac4b5800081d700f400082db1f5e38cc7c1403d8a52000621d803d00021ca40758339053a05fc24d849902f21f446a587ad01bd05e601e80eb02fe126c19c817900021ca47df8f6308ba500ca83827d0c7e449c100823082ff03ac19c804300021ca401e817f093e1abc23c8ead1a960e2a19cc0eb02f2000421d82d5007a0ce415187290a4a1ac47b18559108a01f441640eb82f20004394843b05b60b5401e80eb0a4a195425184a510fa1abc87b8d4b107a2fbc2ac88450222016c11cd5111cdd076e2f58caa82f310ec0c0803d03b608e40bc42698d5e11e40218ead071508e60db8595037e2ac20bcc43b03b6000439482d5007a05e42928239124a09f4893845d26b2024c96b92af170508e601e843b05b6060400081db02f2010c306872911e63aa4a01815312ce3ab4352823882f300f4000817f02f2128a11cc67b03df0f6c2e641db807a076c264807883b703ac01e800103b6126c7c482a283b70004200868b02ff149401e41798d5e1a2a0a0c63b0ae2167a000c43b05b60b540008179028206dc41e41798876000416d8141036e18440d5830502f208e43fe4179807a3dd401e843b02820b6c00081b70c2206ac18281b3035e0b54264852516ba1954251862510fa05e41348aff04c61b7c86588311952200c86d93db1959050621d8001005600541e8400188760b6c16a8001107a00f421d818109ea00040a0804311e2127416d837f0376165c04886a10f5a344c18e831f060a0adc09a89e2828300f421d818105b60b544578d8f1079000601e843b09ea06040ed804311e242743f584f503b6010c21d81c1007a0a7424e82db03560c1416a85db0c8a1d8c36d803d03b610ec0c084f5008623c424d849d05b61fac0d583050bb6189414e81c10c8a1d8c36084c902f21b7c41888031ae220dc3c6838b069a1cac4038227035e00040e1804780b607ba000cbd90992171c32494f302fe0444000854b1cee28346548def008e05044f641db83b60ce603c803c83b700f421d82d509ea127416d87eb03560c142ed82a30672005c02086e903a600bc19981da8dd31ad4355807d26e63dcc1ea433983020a8c60d82d513f201f40e9802f066634f40edc05b0dd101ce03981db06711fae3f582b702f11fae27a803d08760dcc1c2818107a2165c478849d060a1a8684e85db807a126c5ae449d85b6127227ac4f501d700f429280ea89eb10ec0c0803d1562004c00b84f509423e6c25244f58ff610ec01e8181156206fc0dc882104d300f421d82db0a4a06ac1828b5d0c8e0b5432a84a310fa196c134831b207a42940798f1e84d310ec16a803d0a4a1954251887d0cb643dc1828b5d0c4a1cac264826502f2105c2a4855928c61b7c78d833f105e059417b92730f3e1fbc13485db118e1fac27a8c6f191e2c1c1ca86a08bb7176c1414269a40247fc8de920722f609a48ce482188760ccc13182d5007a1fec16d85250caa060455881bf03560c145ae8625099200fc0098265107a04a40bc90cb144e3e8c03f83bd1c3639420bcc31902f221e23fdc43b05b600f44108610887710ec15247d19a9616541b98f57060919763958697110510ee32e803d0fa2010ca90877d0876197454b87d1807a14943fd474b856e238a392c251050d10ee1b9843a8cbb0a9401e81bb0cba1cac392863f208e10343a586a5233e1832392c03d0cba06ec3058d0317de0c14693822711864a94202465d83661974392863f208e)))) (q (q (ReplayFast.packedGroup 6 0x4dd40c08283087e11a4140827d0d0615047548c05127d01fe0258045066a0ccc16d82d500020a8c35582950a6624b403f80c39ade0e1a03fc83d19d6034421f846904fa35fc07489b4809701140c082db000201fc14e804b037e06dc107868d0c1d02e64f689f1131227d498d899e80ff012c137804500960a8c03f80b90b221d4a05cc6b50b3e22a431d884880ff011415186ab000235ec299407380e639ca025c04505b63faa022c2db05aa0004022807f0256012c35687ad1a2610bc18f830501720cac0499365018606ec66a90ad033a10749a98f0f0639030e1f384ff060a20f41dd82ab07e102e62178713067e4aac0f083ee809701fc137804b066e0cac095807f008a0b6c16a8001018606ac05c8255107a35bc91c88f302a605a401f855901d2095a05cc04b0ab20b6c06181ab00960cdc095807f008a0b54000883d02ca091491c88f301710496021876881730cac0c284a70842153c20b8aa1024a02e41e3917b03be46f20b2c2db0356394478b80f51cdd030e22e807e81733c5c8e291f722fe486490e90a321c2030c21980b8809701fc137804a829b3b6c0f08eba8097012c189405981ee3b2a025c12b00fe011416d82d500020cb495588e5048a48e40d5883d11e6053402584a70a92105c55081290262016407b911521de43cc88990b902ca08ec78840f781fa03dc7dc414d8a4e35bc2af84270a8214ec09282f6826308e4728412b808a0b54000812b037e06ec0a686af0d4a1c1410a8713067e04c49578088829b04ac137807e825701fc0c082db05aa000430686110daa1ca431e852102561abc3d68d13029a0856195809324e213da0a6c42f0d5e1b5419f8539255e05545d185b5104a131a095c2db0c22239403fc0011ade01fc195812b042a053438a86ad0eaa024a0a6c045042a06dc0df812b000201fc0c6829d03020b6c16a820f21ee269c2ac924d08d2165c21f814d0507523442190f90b5d085603f832b042a000403f818d0ab20dbc03f8185249a15542ac8045000235bc1c3812b031a2e0c19581770e560b6c16a8455224e19d430c8e0711e6049441e819d05660a0c1e29023079617ac1c18ca28507016c26b84db0506318a159c257204617ac50c8c8b16c61de462b4257a38a43848d291f7206e3c3c7cf412b808a01fc19585550256164c5ae82158e0a52fa095c55906560b6c00086110c3252fc4d6407f8e560cfc022807f0376000414e82d5037e02440988181036e083c09582b30e5618eca5a412b80020604022829d00fe06fc0db81bb012204c410782d50e560cfc95582db0b262d7428e860f026235bc22a8d3f0a9a12fc1d7802902523d5410a875f1ce6275c26c89e280ff04ac16d872b067e01fc02281b304ae06ac16a92ab067103a626b84db18d501fe095804500020b54395833f25560b6c4798ea925fe04c4184807f0c8e1d4a03fc72b02621d4c264833f25ce19d45508c810672408c0748bef00fe1584a204339822203a411c43098e560cfc02288f325fe0b5495580011ade0b6c30c883d19020bde10a8f5484d30f1c739412b808a1cac19f82db0c2209a409582db0c22011497f81311a7d04ae16d8611008a1cac19f812b04d306cc12bc4672962292a095cf55008a4bfc395833f11e6000416d86111ade0b549558685025620f410ac4db09ae03a47398a04841f15b4085414d8cb60c6c3a591c91e3e077c8c041318e263d2a03fce731432278c2f58a191c3a27d203ac07f1ce60ef43bf885300ea04c47e3410ba3162e1401640e981d203cc07e904d03be413a074c0e91fae077c7e940e9a0ca03dc0ef8fa680eb3f741de8fde808b0534022936d04dd011616a80451f860ce42ac814d008a000416a82db054635bc7e186b10d6a1aac0858d55106622841048075056e2ff42f8858680eb082410787cd02fe0dd2022c14d03020b6c000825709ba3f0c184860f0daa15b415186b70d62042c1048045065606340c284f70b6a16ec1d58268808b00040a6825705b60c2430782a30d6e1ac426e8fc30daa15b40858209051e1324395818105aa0cfc49682f7177a0dfc2da8f43008a228403a8ae717fa23fc6d280f7069e03a203ac07500b603a647f906501d2386c4cc40e99c76076471e407580ea085407980f701d1011685b804486ff1b5443f84c6869f01d410a80f711fd0c2615186b11a7d095e0a6872b03020b6c00083090c1e1b542b6834f1f860a8c35885330b6a16ec1d58257065606340c280b7288a09842a3903f0411095e00082a30d623f0c0a6872b05b60b5419f94450a820c5c05082570216023c214837f17fa3734a28437f8a1205fa1bad45114f10d3e000849d0e890c26974863b1b5a167c15186ab249214ca0a6c2db05aa053430883091f860d3a184c2db029a18440d583050e560c2491c824505aa00046b78fc3084e20f4104820f02fe1f32184c2db029a184439582d506ea3f0c2ac830886eb053416a800105460dd40c6836e86eb1cac19f94451282150449a436f8a9e24f4234414d88ba3f0c16a814d05461ac469f834f8ab20ce20a6cfc305aa0004151814d0672153ca2243398e560c26496802e829b0b5400082a30d5614cc358814d070e3f0c0c082db0c1a16d42dd8f43008a26b4395833f288a150418b80a11cf6023a167c20f079601d20bfd45102fd09a613080b682ff) (q (ReplayFast.packedGroup 6 0x293230ec26b14cd186630c8a130a2627d230cc51b0a2a30722f1c5f91e51176e40e85f91801174e35a897c817302e417a82ef148916be35d88228b4b529c14e8428840b08146618fc28b2306c41224587915a203c6af4577998233846af457183a643dc795443b84ee11920a3c14708762002281c3b7000111ce31a8c08871f0d9c1c7445981da071c2d2443b8f3e387a1b7c1151b510ce61358d668237116457f82b7023650ec21d836e82370adc57f8a850dbe20c4417935d0fe61e7c23983390236140c0be8a2107da27ca281cc6107da3022239caff056e1b7c41b87410eae20c49ae935b118e32fc4c589911abe192c9df898102fa28d221dc63308761d3482e433995fe046c19c8c4302fa282219cc4730672140c08a89ab0fb6287208dcc711896046c508441d815610749d945218a4227441778b308ad730ec28d8a2885670acc2e945578d7a1f5225bc77f096e214a2a3ca43050514ce2928559094914be079909a8a430bcc17589be8a13027c09144f7a0ca3f5c74480f3209d07ee27b86c303f513de35d8cc50dbe27a44f5883126c615aa27ac35311ad130e6cc80b30f1d12c67208577154112a631b8988893b1a54122445192e62e52220c3091d262a5221dc7010e06134c5aa441d80820c5a202c6c711350ce65a8833909210fee5a3851716a10f4674680f320a50bde26484bf1c650a061408a6705020bda1d4cbf517860fb45ef439f86ce4adc2ab4397873e23221c2c1011da90dfe1bf810301f2398a1bfce8d01f6414a1bacc130a2e31121b7c9ef28a50d769268b26869f3b3c28a8ba518aa0be4584433ba02e3bb407e90fe867326f40718b50866f1d4c2a484170a0d0c4e64480ed163d03de77b80f722050b7e18982de86670ccc818433593ae22e44ee433386663bb41e191e686670f241dd8eee865b37d48cd423986660cb411c4333a3ce3bb41e091e8865f0e14524432d878e0ee47774317862e02aa109d1972276084c7c94317811a027c94f431385da0bc45984311816a4b4216fca5105d6299a13dc27b05be329a184cc692462319217bc2f3132d0b961728bbb0c7229c216fc62f0c6a30da159c2b318ae0d841b28c2685670d8c1b28c0a854b225c0fb88ce85030bd417889d084f718c43178c26848b1af496e42399de60ef48f74221991231ac2588a28841713645a6418d9b1635e20c2c0070492234a0b2c64b193d05561fd835c808b082c116400d801a4212000c045258a5484000401d88421c7a000c72b008a055400e8341134e000431f924c80031cac022801d0682055411c833b030a3d3c0008ea905421adc35586b509ee0c5c44083af04be26b4a65401d82aa09f43be801d030a1154140401d82aa00749ba8001008a1cac19e82a11a6615040c6401d800201140aa872b067a09ec14f801d0d6e1aac2a08165031b1974a2241558e56011400087ff047205540dd86510c221014022823902aa1cac91c8227249a246419e415584721cac02280010efa055419d8341031a0a8435b86ab0d6a13dc440822104de11a2110c72b1102194475483af031a1ffc440823f1f410556022872b065e011415086b50d561adc11c800126ea1cac3ff833d019a0a1c12984f704423e840aa4239808a0a92110c26f1091085664e8b37137d055e2ca860c82ab4e1475483ae81d723d4a76871d249d011600082d5008a03ac0ab818b08ba0554107832901261c1493886a50d5e1524263420f831614e4098886f085e12b45d141558a721c5c38286a50e261abc2af819d08be11442a083110126049c480813d06524d4c217861d1746055404a415781d61c1435286af03020b54000935501264abc44084690e0a1abc352935501260ca4217832b0a72220495781570d4a1abc2a4845b02b62e8c33d94a3060a131c0f085bf07dd055e29c87170e26157c4128ba30263055c04b40eb81d650a402240eb81d60114a2c8131257e08a442441318a522112075c0eb008a00040c585290e5621bc0a5903f199e080415186ab204a354a075c045000203ac09882ac81d70114075800110de14a40c581810ea6083c32392bf10a234ec1158fe310f6245c15186b5087e5352107c2db008a03ac294804b0ea621bc0c582d50e6a25e40b7831704b60804017411392c23202075c001008a062c294872b10de157c220853b01d651640c5873512f2320400994a5257d012e3458610808b0b6c16a8001008a0ca402586af0d4a1c14049927126aa083c20a86ad0d4a1c542cc859f26ea1174089921a841f024c3829271107a10541fb83f107763fac182419da4e2130a095cd9513c101fe32d81dc809701fc137807f0096117416d81ab008a0ccc02c40e9a4320b7c8d2407f809601fc7d480e880ff000403f812b026313741c3405980b204c20b2c24f023104ae03f80450256219c074412b808a034403f84c900960cd4199826305b60b54000831901d209f443d81ab087a10fc22184dd0ea62a847e1862504424d6c49685c7107a24444f487f510d64e2c8658a0105de2daa074c04500fe21242a8884481870c6c0ee407f818601fc025804503020004254871d29120a740df81b7041e49242a284be818700040c0804b00fe20cc14e81b7037e083c0dd8045066a21246a5904908aa15142b783af255101fe00080c305aa0b6c41e804b00fe0114068800105aa) (ReplayFast.packedGroup 6 0x120696594c30a850a6e14d84808e6718cc6cd93be8e1b08dc304861d050a196c6c591c88dc71c0c52946cd8e0a034a364d3ed070d0e0649583810949194640b838b094115f62b186bd0afa36ec404869d24b9186e61d836718d5176e1e993ea892715e443b83670925168608a8b3c89071c1424144818902037a2c8c06b00ce08c22c3c6b101a50f8e05880b30cc90a369f7838c841f038404ec5e90002118c04e418788ee35c204ec01f0ad602740c3872b0a520a34264896b257e201c112820e851b007c36e856b013a15e485586db035e1b947f688310aca4d7463283e31869061e2b5809d003e14a40c589050e564afc046828d255e061a2bbc6370b21007e00f80e08adf47c42d591768ad7115c000453d807e0a8a00fc00108ae15e400f44ab975a0bcc50f401f8bd20384255801f096606bc57886c7247e147e2b28c3489571d2c855401f81c217a400f86c7000218d425981af09561b842b28831100616141af83670a3e0fec4c981b3037231944b886568a3f27a48be8a0e803f000431a84b3035e3edc1fd8651036606e445d8657003d1426808926a89671b7404e9474893b01dc1f68f9c89270d8c5e544918a4a53ea097c51f025d0e7600a839c835b15d40d6445183761b22220c1bb0b4110de38284572666024c2298818880b54145f642ef821e2fa20a1c2ef02850e6623e853c86fb133c462424b8a322b8a0b3c24b02cd08f628b8938834f09ac3cd410d8c6a18bc61c409d8732000402a8bc9013a118c36e81a6813b00041be823d0e96547402a810d013a1b1c57c410d938e04345788c3913ee2d243638f2109b223ba086c9c70c6a007c1b38e230d8e043211ed51d00aa1aec5888a1b184a1b1c3a58ca91e4237b4418895316c9069e6f5818b00020a8c95f86b70d621aac35a8295052e020ca2c802d00b234f4030860910de08f40d343fb8d3612747af43e38a2e0d9ca3f889a8733547415b839900aa1cbc00083fb07c606c43a584051062200c6fe857f0d2a10dc6ff8c68886f0d9c61c84d92771101637284d915f2330463443fb955e404423193b919510f8e51f8a89152a136420243d386ce0d8c5e843cf86ce16121ccc00106fb13a403c437184be0cfa1a5c4d319a10d1605a87a486730e546d387331d450ca60e582d285d314b400980aa8533024c19492c4835b0a640d64287a97a024a13ac5f907a509be0e38c5e84433da450a42198862252c1ca87be80ab015436480551b6209bc4e4410d89b202764e38b53181a281c634870305de5172030c3e31be10156745805500c24e6407085f9000101be2fc8cb080ab015436e833900de1d0ca2d406f8dba4bdc02a891f056e01bc149951d276a0864542810d0e7a0274720856f10b908666d68508821b09d497b810d0a2e30e43728a89106e1d045c68c2f092630d2086ca850dca20dc3a0926b14c60e647bd8f2e80df0ce402a891f0dba03846d685090b3e01bc38e82a30d560a1c812873c80df0ce402a891f056e167c38e82a3068a509c41887910f521c3c1478a8501c2062c11092bf0296145c037810d151208641fd82e9186108661358b0d04310d1654292f724d626549c58e7d068a0bb41d0864b16d90a1e14b818b0296354c64080b1013e0a1c43743459cfa2aec2bb8a3e86733a2c030409d945a40349a0809c84eb1b9441b87411062204c228844118d1018603080e104df00041be836d122d08869c5830918d20ce454a42158e4e039a04ec6c30139066655c926a828b13641e740559d160152048c26b0ce1015603086dd00aa0384000929104ea1424356826e80c31df4070401f935e2be400f84d90d2a226a02ac05500c20adc05c872f012206640a240b98172402c4e041999ade271a0a2c1450e063d7c34a86c7048a06c451f414595a2294c36381b10e1902463978b29184a2d943718b1080c3015403080e10002024438180b9138e3f0c326938b1572027205cc2ed05de266204ecf5f197e177c8064091938e2d4c56889c11692294c36382f50c721364071849080c301540708ced0001015e60580771525015605c93a7042a0a8c1478b71145230ec560856b00ee015c02a874d01222284132875480af02e45148c3b158201dc2b58b71274e0854151828f007a01566448c6b08da1afc58f86cd12f628a4189822101c6381426787e30fda1e7c3f7861b0ed61dbc04e82bb09660d2c0838145033210dc02a805700c1046ea6c91388173046c1a28eaf01721c0c39e8b6516a6239c5a440b98e5e0dc42f4873d138e3abc65f898b113602e21b8ceaf16522e4475a8cbe868b0a8ca3a80010d6e0a546d5411b85460a5c35b80e10002176c6798345138e2a1408d850d07ce0dc462986511322161c4c94371856e4bdc1b843458d6a0a5c14a8001114a167c38e834489234a3465f883126ba1c0c34e849116a51d365148c3b15820c4c3a680771e751d565b88a29192e0c4c3a6811520811d3665581b115811d2e23180008e87180c9cb43178dd202ac01f83168e5301ac033809b014e3bc2284c6410e52166a048c091011e004c284465586a61952399cda71b0e3ada30ecf7d17623df430e4729a42e183a1d0c6330671069e1d081a68dd325249c9428d807e0a3236dc65f00011a8639687a118651a5e1f68c628cbb247c546891306160a744a846558e660a8a328cfbd05da))) (q (ReplayFast.packedGroup 6 0x10c1a9882911d60e2a19dc4eb122a00041e6872107f20f4c4794335866a0cea1fcc0010ab20c3c472894b21ee0f4c97f833b07e60cd496581231b250f4e2a89126842701cc00082dd008a1c8400c83d3042623aca018525224d0f4e7ba80010ec608221d9c94b070108264a5830f070101ce104807287230c3c05d84d1086101ce00c80450722000416e93ed070e01cc1d986f314860e1c00083cd861e0ccc3df84e108621ed41ca83650baa47fa1d9d46f0d0a151a1c8c00105ba01141e686f31f86074c2a883b307210f3603980450032000447283870ec50ece344802e80e701cc000830f12960b740228721224e15441c043b195a62c845ba89c30f562de21c0c0bb28e10cb6379867e80e701cc00c80450412084e47283868413000416e867f00020b74379807881773c9408080f51cc501ce00c800105ba011403986f307624fb415182c128de0a8c14a8209015e14a4000830f129600bca6186810766077405d8a7114e6175c2b740bb876600bc1098d3d002e0ffc5f58bf717e2175c05d421384260cb41c083f909262f8a1d8c04500e6000416e86f305463f0c47282c1216e000401792cb261635fc55184588703078c0f4911c85cb2fac1e98bc480e7000416e804500e602bc15182c105461c8435586f528de1a1ca1f842881571a14a37407380320f3402282a30582361447282e5116a000428282030bfa211c9418073085229b42678a6e80e705dc423928308524c545c740458032000416e860b008a01cc055804304563aa43b481c103420ec493c86a90ca108ae14e8043036608ac37886ed01a633da115c179055a0e0406986e7105102ae022801900e6000416e860b05460a5c35586b702f249e4378871f02f219fc1c3842b08360544055854b28d10536a378559014608ac59340a3a8de156459384271bc101ce022801900e6028c000814d05b914d62968d5a829b43dc0a6946f0a5208ac2ac8150829b182ca3782270221028e00c80730002028c30590f700020a142ac8111822204ac0a680f50202397c0f08e5a829b26c40a6412b832a03d40808e6e80e7182c00082dd00e61c8c15186ab0dea290c29a40c3816a22da039c2a3058201ca022c01900020b7402280c300860a7409583870ed220a432286e7083e34721d8c6f10dda126440840c380320114305800105ba030c1c3895b03a600bc14281618e4648e2072c01301c9030e30580010185028e87b8285014504ae00080190c16030e33f82dc808b0064061804521ee0004095855910ce028a095d0f7050a1564051c60b07e5011600c80c300020b7437686f10c1604ac02281610582245429a40458c16000491c82a30d6e14d41d983b1016a028c00b828b0116011229ac30f06660aac2f087be82c300040b042ab8ab20162095c60b0002252c187807303aa074c05080b1108e0054013802b02460e7404480591b2604aa0b0c60b050a00ba061c01900020b74391800105ba182c06180d902c248e407cc00101f21412066c0cd0515058630580011d520ec4141850511a2211c331830f12960c6c80e909901e63be207cc00111a2056206cc4a1094a1aa438d86f48187000416e860b0e461bd435582a280e7182c32d80c28033036431d87e700020b7406c801901f21bb42758073037e0a74472896280e718047d487210c763e3c000895b0b36117435982091f7e0aac2ac855124ea25a422c830f00e63b3c02d816100b103e606c863b00021cc43aa40d98032000416e80d901f21bcc37886ed1f52248c32e8285272249d40e98889005d03e606c801900020b7407c843d0b2e51ba21ecdad0546166c355938281f3000416e8d2328dd036600082dd01f21bcc7d4801901f2000416e86f10dda1bcc275843d037e0a7406c8962887b0004142853481f3006407c81bb0c863f0c7df8a5681f3006400082dd01f210f42cb80010eab4934282453592b6074c017443d8032000416e80f9050a50fc214800103aa0c46423850481f30cbc15185950cfd006600082dd08a203e400c86f30de21bb4419892328de14a40df81b7053a16346b28485062d006600082dd0eaa03e400082dd0a6a290c391865b0616114400089231bc251bc29481510b26153c0ac86f505060c4421e86a9063651a44a5801923da3e5c20591f48a6b0004228828501f20c2c1878757148608e43df84e108620e5426b8f09205203cc84f40f980020b7407c86f30de21bb4419829d0a6a1dbe31d87528a6b245441981b7037e1144000876f111a1d4c06c85590b1a162c40884850a6a0c3c03a8ecf06651dbe32d800108a20a1418d830f129647ec8db81eb1df103e600082dd01f21d56300872119fa412207cc755037e06dc3b7800101f21d8e521830f0ec503e632d80010eaa06fc0db876f06360c3c07c476f91e212823aac45100020b7441987550c020c3c1428a430eae1d8e11c8ecf0f7e1384218839501c6135c81447578cb60c3c18d894b236e44fc0f28ef88c8334e43d740f9929650fc8fc40d98c8248da06ac8ff00b603e406a87f701b11d5648384a48a0b3d545c7875f0a0a05ec7fe43f389ee016408883f303d607840788e5a803317f45db8a6b16e62f0435f88c100311166039899d13be276422c8986854b0a944b6474d8c1208dc182423199b24d7c11847438bee1bda1d3c379202a16620aac3a702a9) (q (ReplayFast.packedGroup 6 0x4dc4280903500724d949a9927109fe252c17185c90b5209f404a81f714e50cb6707830c86531c4c38a861529de073a188c5cf0d5a1a940e181e11cfe17242d3842e861b0afc172883d060a17ec573802b03a652e41f7430b80020c3a174cac5038e2cea172c70505ca2f7ca2d89e30b4254c2172c60106090afe00080e085631b3c3a1426183760152123cbd7212e2fbc1498bf117d62fdc5fe85630c524dfc91f423985ae0062115c6cf261217ec115422d8bde0e82115c72100321bda113c6b70d520ca210dc34b0e8a5122104c6e10d862fc20dec03117f906a60de81b50059068600082dc82f34acc9734169a90205a40f581e322b105a676a81e11d65056636c85d882ab11dc16c414d8a5a33e49498faf08f6107207cc6790ce503de01883fa815702ac1dd83c91d21036631486bd0eb64b7c351835f035e1d6431140d58bc60002061c6bf262d02ee1bc830a815f1af431c88030f221cb46fe840f0435027e1878092810b00fc40381c0808302c4020407d9eaa1d7c03e8e4b01fe395a03ec75f048e38e202ec05d04e209ac52c405d9522099c5cb404586fe3852020c09f0515007641a84288033000416e80190d9e0074356830f0126118402086f324aa1724224825d1e62370a020c001003a0c3c35886ad0d5e0b7400c86cf1cce4d94200894b09ae138200ec00105ba00643678045003a19742b685f700821c8c06a40418bee0c3421e401d80020b74022805d003200740428041010a0174367829d00fa010c11581c102a60684061407da142036435986f101a9010615180af015a22bc14a807d069a112c016846104fe010417440858a5a1bbc379871f015a4a4c7d78479008603e200ec00105ba0064367801d053a35b404280450e46053437a408580020b743798019003a0a743678001061e082466680ba805f089c142401d808a000416e801905460074042946f052a1adc36780f702aa00bc08c80a1016a11a42ac941e82ab01cc30a87b3099503de151852900fa0a5435b86cf0e6a03dc0178119016a0eb42ac8017294a2c9a07bc6150d02132a073c0e7227a46d40f28ef681cf0ac476a81e9225d021616e86cf24f10076022800105ba1bbc379808502f20074156408580020114151801905ba17ec377946f01ce16d42dd86b50d6e017436782bf01ee02142c3951b124e06a40aa826111f6507a07bc5290c8e10fc0ac885108d1039e00082dd0de60a8c10482bf017708e43da84e107220d9477f852f2041011600082dd00321b3c05d86f30de203dc06a86b30ada15cc02280e700860e2c41f819e81cf000416e801901761bcc37880f701aa1acc2b688610089035614e86cf1022030c43e91b9016a2592022c0f7053a000416e80190d9e35b407b829d00020b7400c86cf199a006400082dd0d9e02ec37986f101ee0a74188887d00020c3c97b82e50606252c06a80450a3a039c31283371b0a000418188b502d21f0c0bd833481ab4bdc000830f035e0c0c6c2894b045a221c022816111e6067c4488169248a04a401f8d9301a90c4643e86b90ae6239435c81af05ca08b428e80e706b60424479850d024602cc83c42e580020c42116c4c917d62fdc5e882e50b062f8207bc0f700020b7419680ba81ef0a8c14b80bb0d6e006400082dd0de601f4230850d1d720a5418680f70de21b3c2ac834f045a00041428461061e0cec293871f0352152440a843f084e117c0ba8025016e00bc12e833286770a140178805039d08b600082dd0176058400c86cf0de61bc418680f705460d3c03e82950aa21c7c76080a3005e08b40e780a1016a0cea1a7c559052e1adc03e84610a1a3ae414a86b529c20f4c47284610aa21c7c4228675216e0cce02c84f700b617ac0f38e731056285a188c30f06660aac2f587b4861b1b3c41988b312b6073c12e80b507aa497a07bc0bb00020b7437886f300320a8c03e8f630002252c26482970d6e01f4230850d0762221c1878d85060617f40b4830d02c2224492282b101ed0c3619a80f702f6439c0f48e8c82d305dc2a98ccb0f85035613889e08177000416e80190d9e49e400082dd0dde00642fb80bb01aa384c7ba84790a4a010c38f80f988420e2a06ac00105ba1bbc00c85f70b9e02ec14e81af09f21b3c18780d511e63aa499480f90a4e1c7c55582090a0a05a4666854f082e08e428584310f6a13841a7886481ab000416e801909f2058407c40bb80020b7400c86cf24f20a8c03c86b700020b7400c86cf01760c4408c40bb80020b7415186b70dde00642fb84f90d9e0afc06a8285017606a41be8647084e0c321bec001050a01e438f85270a0a255c18640bb929602ea06ac07909f200040b083b30eaa1c7405184c30a9e035219dd2ef07590c3618783910c820e0206ac0d51ea902ee14280bb08510ac60f381eb1d41030e35c88ed26e502ae88283c31d1d028e142925701a2030a039c0b5056101162fe8b7b16fa2dd44e18b770c5e0df200cc00100320c3c04983e726ca086427f40198032017400c80a50002029c18680070136019c03482dd031e01643798f5506fe1d7c739885510ae0be442c4019808a01cc00082dd003202ac39a80a281570064039804500020b7405590f728de1a2408840ab8002011416e80ab0031084e883910d077a3a5200cc073053a011400c800105ba084c37986ed0676) (ReplayFast.packedGroup 6 0xdda0acc08f0c761c9c3488f2907c5023e04781590a9213e20acc08f0c021d2c002863b0e4e12043c183e30d21023e047874b000a05642408463031e17d46a08c890f060f8c2a48fef176a099c560418f800a504c22e874b0902063c31d87270d22113c412854504b9023e2a2845d000a4f0431d808f0f0605cc0498b5c811f18ec393845d011e00140c7941309021a4422a882504b9023e393845d27821b744c780052826023c1a78054800b11749e0853f0c761c9c23184670a8a096433d868d000a153212cc63b04b21ab42a6425988ce11740c782590666118ca2d808f278218ec2cd80bf0a99096623383330a7e150413c825908ba18ec393854505a1063e6d8845d27820ce419984630002516c0ac863b0e4e533418e818f07d20d0e34885450d150c760338025002217d49a4831d06860e2445380e0867302a405285428553029c01181d1004a02a41d6805512be24dc19c88f882b30564054809b0c92118c22e93c10c761c9c15486910a8a001434542a988c600041cd415982b20aa41ad43778a8a1c9c81f92ca86b7151442242a988ba4f041838092800b18ec3488601000a024ca2d81731c4e0b4485b415988c60004393863b0a8a115422e815902e609720acc7270c9218ec47b86910c021154233845d0a8a118ca2d85f50552023c9e0835b02b2096c12e435b8bea18ec165834f817e352a0acc6490c761c9c348860108ba1514231945b08aa150c23385f50552023c2a493c1069e05647138d4a869f18ec393845d08aa0c3c12e42d184ba24047ca416b88ba18ec168816b069e02fc926434f8c76085498c42d185a205ac12c8f528687001c44b887512da242c24e894285a31804a7e84630ab20cf4937416b85a205aa19fc6a70dee0cf61df8018859724fc92483590b3d05ae0b58ddd059505ae231800102d50b2e31d82150e4e117422a855504b9063e05380a90cc905ae231945b0ab2119c423818f02d6117402a846325d218ec33382cb05ba0a4c172912903a210a416986d91c650b2e02a833d29ce0b2c2cf81d105ca4e4219ec1d51ac10cee28d86390ca50cd602a8bfc86671804a7e432389d20c8a196d23505b10cae15b8d7285c7071c171431d817e4ba2172c2e51a5225fc01e82e5a76e32f431d897f041206ec97f81b7037e23c443081b7037e23c41b9909d0936227c97380be824f18ec44f821526b20b941fb8127072a31ca188c46f0d3d07a658e8b150c962c620f3c57105c501fe32582710cd501be18e806f00fd04664ac811880ff01fca7e831080ff01fc32d81e680ff01fc1429385098a21c40ee41e783d2079c78f81e52289079e0f581e71d5507a68e48edf03d244da03fd4fd0c86538c78a856d121e01546c5807e86531c649d4872506790c766d6894e804300840138bdc84df09bc57c431180aa362a186c43f061a11a43f3808a861b109c45b8d10846b17ec11a42e39d620b8c6a6855921d50b8e171916685d30f7425c84b50f6d0b8e0808ff285a336b46ac425988c6516a11ac7211bf108ce13581b11be5088e7939152843b09ac0d885e70fc907de16d8e19000106d62bf81af1bb500ee356803b03763c5205fc0931c4e35d4962403b8e2e1c1409c8407041a08cc9cd81f7036a08742ca82232962096456493ad07ce49c427f930d07e254c4217831d07d210e401d87c5017d07de119939b0d621ab435286af0c8607dc2118235082a40d2119c6ad23ba04e432181bb0466108c6a1424d826214e209ccd3508ba04e40dd8da082733ea409c8605000104e604381390c8606ec7c588731b5a167c12683770002495a154c60d28b63e2c5ad845084bb535c38f421191560002104d45b0c060e9a0ffc5310866206a0fbc59f0e2a1ae20e7c595070d059e2e786bb0c0617d41048bbf2689057e6268c1d06c22f7a08bcf09221a02c607e9028812b12641c64063a9ea1f7202fc82500ce2c9a027cf81248101367e48aae800700ac0318003009e045c1f7804d0cce1c1435686a50e26005c014802b07ce49c44a684ff07e20eec1088305063a1a3433d805f085e1cec1f485cd26764d942d587bf02ce0cfc2a7845a809f1c146ab93190125000e9628063002e1c14014802b009e025432d844d095a0964a798d450b6a4d940499353254213ec1fb894d1a26094c1f8842f07723f8c200831d0ab2000c29c4095809e018c00b87050d5a1a94014802b016240d401c9271129a13fc2e683f107760252058c04f00c610bc05881178616024a058c3e907de1c1435686a5002e00a401583e724e2253427f85cd07e2045c04ac3b9060a0b44200404f802e1c14014802b273618546ab81cf26a610bc1549365012602c405a825d26760f9c4a692a11c0e0fa427f83f11a26101c02784391fc6057c876831c80c71c4c1a18029005602540fb81ff2736074c2db86151aae073c2dd935307ea168c1f4842f000a4d9405883f700c64cec4a592a11e0224b46848d1283ff00a401583ef03fe12b412c94f326ca4d4c9508d1305c60fac56241ff87de4b1438286ad0d4a00a401583e90636168c2e6839306aa13fc0499035061e52c4640832b085e4d4c99781fe83ef2fec35686a5060a07dc22683e90b8a416a0fbc615039e10bc12e866907d10256962830d0b9e00ac19483ef012a0c44174409580560c342e7832907de1c1435686a5065a))))) (q (q (q (ReplayFast.packedGroup 6 0x17146c583e8826b0d7c09a437f835e12ca1bec62727410dee11a85fb03410dde35e91d883ff07fc0eb40d78362035c3c5436da65652aa07dc12b01f63ee21b4cbef0c1a0c121adc575127d0d4681a842e8697158c2eb8576858f1b5423f42bd948e32220eac1d5016a0b1a12ac6051a1508be12a9141045d09a625b8269095d0a3e00194aa8417132439e820b051e3dd2105c2bd04161cf41a584d312760c8a105c5650dfe082c15b87c10aee1f0410782f12a42134c5d042bd89a6320a15ccc470a2e3052105c73d0bda082a147c7a706f20d2a105c28f0416144c2698c14851f115c1a5420b8572132415b81f10dc220c4401882f0416143c35d8351057a436c147937e86a3134c63742b984160d4415c84d318d9082e61e85132896082a1a8c4d306a2282c28a8c7486a3134c2648cf91416146462340ef81de22c44d8434fa0fe03cc76d419985ae4bf40cc43498ac608821a3cbfb04d64f1214fc1bb053d0d0e38182eb1e190cfe17987e111c109ce16b930109ca006209fd0551d1e03cc7ee41359ba614d2063c3b7018e08e427280ef026a46ec0809008826b0f1c34c40ef9f8a3b6a063c723076e1ffc06386f90d9e290c5918fe6818f031c8d78ed3079246a2063c4c91f761ffc1db80c707b6290c2fb8ea881af0bc431b8791027e365a01bc4a7214640dc153806921c203bc3b392c10ec2035c036921900ce3e7c03591a523c204d401b877104920b0c8bf87d304e60d241a385a3241e4924901425780d201ac0338071299a095a19ec6cf25350cee31a880315b50ce601886e084bb09c412e407f8c4e177403f42238bae099c0d88222866f0bac3504333837634a2058c70525c2540a055c0ab016109e6453827882f34dc40bc40218026008204ac3510129028e34480a2866310fc9b4431daa421b6a17ac2a7041d0b962ba8be685a3144424a42cb80460e7215ec62906f50616034818485531af41c742818a4e0cda0d2c5e9034909e636b840484eb4ba413a425d8c6219c212cc5e51c39088628b839e82ff0edc0bf421b80860cc210ac04311290516179814483ff13bc00041fb8dee068616b9415033353f400c418f8e0a000ca724179a9761e8a0b5cf8f1d79059e1b6892e82bf420476e80f3201d056e039952882b30bd419d41418ae20b8a093c5f71e51031676986f31db902c68879109077a3a5a045c5650aad01d6a90809c8093547404e401b8c0a53f2007c51724564ad43e340058c76085422e80c50036022c02a84630b9e003c002804903764d6c507944d0331012600081bb139900160a086ff018a006c22e808b00aa16540248393001e17d42e7846302d600040dd90b71306049c0588167000a01a403a41278e1607ea002c16b08ba118c00d808b00aa1624062800101c20a4c0dd90b7036e06fc0248393000a02c40938cf112ee04a4998412788ba022c231800100aa06ec37f801b018a173c2fa81411306059c05886bb0092518c3728127106232fc1ca90390c5a29f20a0c01b011601542ca84630435049e04586ff003617d42e7845d1ebe18ac61740c5803618044c740b1801e006c300898f140e006c300898f08ba022c00785f50b9e118c058876d1072287c26a8f36816302c44fb836113c902c626a82208117006c300845d1876022c007845d00361804a088463131e31ac514836100022ed4a21805b011f038c0bd93068117006c300846317f901260248463003617d468c8601000a11740b5863b08ce290c165893f0b12005c4c7808b017e1d4c68c80bf288a4ef40d08f7e80cb135412e4049801e006c3008463000a11740b585790e4e023c2af93190cf61a34294814100aa16547a981590092136c05882128093049c032804902be47f47cc920d221a48448df8035068e102c0ad81ff06d203120afc4d9289a2f1c1f68bb682b33c1c7848efb1c52136c26c840b176d05060a08f071e120ea426b8c6a8283049c02d83a8824f442c0819208811f0fdc3b74057800251d2007c08f0c76003c2cf86ad0819003e0df93190c76003c02b8067017e103202bc00f011e14946de400f811e1c9c002816b0a4a006c34680570bea180423182a90282003a047c727000a05ac292801b0bea118c02b8a430c02173c22e859500aa049c65a401b800a05ac393801b011e1494275855e811f006c1df863b02be023c231845d02b20e24001801b29fa118c19e876f0df5057e00d94fd08c61c9c19f408f803653f4231863b0e4e0cfc2cc40578a4a13742af401b80360adc0b580588037118ca2d800108ba05ac31d86670036110485b82e505ba0c3ca50808f1f19006e30c935b00020af41408a8700ae13240c7801b189a057c071897480372a1c140801b17322f3c549826702f6016c4708cd30fc1006e54382810035015e0bc90b700ae097413c82591786135c6054279989a135c5ef425d93c6135c502425984b205fc03b805b09ae1a5c715425994f22fd45bf817b00ee0fb47b24057950e0a0430c935b031e015c5ef8bf517862dfc0bd8a4080af2a1c9ad805704b2006c60e42598d7e4d6c1b0932508262a9202bc05700b638b20c7c61913c6284c4fa93b114090566a64859a811f28a4560807718750016047800508ba4f040b980930bea0f8c31d872706861a340474005800a1e0a047c0050f06056422e93c102e6024c0b5808f273e) (ReplayFast.packedGroup 6 0x1cdc4268d6f02921d4c0b58036805b0004043893f052600b497c817f839a3ec20b5c26900c9049e0b580e981d209245b6402d8002021c06c843f127e205425380390526049ca4e9477044e223c0164127927e0a4c089c5bd1f61021e00080d9087e24fc40a84a70072034403882c3010e0944145889d01461a0c18394410ea6496a043c0d1087e000403880d9127e205425380390526021c089812702de06440cb817f004e15d47208c80832f000445b82308323000406c82d728e9049e06c80d1010e2054093829b1ea215540a7412782260364068843f000201c449f8815094e00e414987df0ba61ec403e4113800203640688293087e021c8438815127e0b0c08981270fbe129c01c807d040e0fca093c2a3129215540a44113802605bc3eb8c810246148c0f781510a9e156439c4087852614f440a812702de10fc0008071127e129c01c82d705260c34212841928ea044c013817f010e2a84966417f821615b40e0412785ae000440a812700e20a6c016803f28e9049e21f8001127e20542538039002a0c3421282e101130b2c0a580888073168c1c982a71b8613fc05894ab00723d141f7842f012e08ec0938d1302ba10d45d18191032e097c33094df26a5049e9a387d7049a2e8a068c43f01960344093873b2955049e093893f052600044068fb082d700c40ed4127927e205414985bd0f62049a096c2cf02fd049e067807c81b3205406c80011e9903661498cee818f43dc117409d97523ecc5cd40478c8600ec143400f89d6075a001c047192e4edc0238c97001e2f844a38b09013a2e940638aa701b2324400181c70d6e1ac435586b5052e0a540f393d516be0c3c14e82f905d630cc17e8799191a1eec2eb936b22ee181c64a40d9808e325c007941517c1000e0638aa7161202745d2800f17c2251c06c8c8d00060c8c62740d9818e33d455340c7961202745d28047192e031c1bd8c91038e088c0028c8c8093223c478404783e2011c64a8049035e03645d282711bda20c43c8812703762a9c64982c916bd049e06c8047192a17bc5d2827103e232343178d1481b3548404e8b088093015464680d900922e9206cc055191a011c64a81f10dba003c5f0812d04e237b4627883b1e921e1c0b5404791b2003e06c8c8d008e0edc0008c970be6003c3728831100651d40d790db192503660238c970be6003c37288370f1a0edc02d8055000209840d78ba5298e2a9a023c3b70002011c06c8127154e0dec06340d9876e32342818ba50006313c06c8d6f0471036602d8c8d0a062e940018c4f001e13ac773404780b6324402383b7276e2c2406c8c9482d7238450a40478e4206840238c8d1922178400783b7276e2c240e38001174a079c001801902d6313c36886f308ea10049ea8eba834332440238c8d0ac606d40d08aa6836b003c31f8645192a096460f41a19922011c64685630bc2003c0d08c950c7a387460f41a1a2a6202c3b981b127fd011e1db8001008e32546488ba5036a068458441b5808e0ccc10640c5818a3b6a06ccc9300fe00045d2404780b632442f087210c76180402382a70e7d011e30083bf1611003e1db945709a2313c6b78c74800706d40968047035e036418c81b1154e34a45f08365091215e40018c1f070e07cc63a822b001e32420f9cbe109ca515ca15400382c20c3c35883010006223c1c68dde836b03640f9822d036907ce09685d7282a32420dac1b501b204b42738c7508da07cc06c812d09ce133c63a41f39cd2324a023c047025b325c0f98c1f06ce324c0f8832a808f03642448579025a2f841b285eb03ee011c50a8be10e42016c1bc86f3258a1b24771437985d20e1c78142e98c7a0c143f8412d81b204b4116c36711b904b606c84e718ea06d427784f91922158c2eb812d0b0107de06c8365008e07dc3f4874923aa324a0fbc4c906ca548a023c5eb0e4213e494b8c911612158c0e3858110161dcc02341f388ba03620dac0d9091211749a040d9992a036464b862f09b24f1a06cd35b192a09c431780d9045a285206ccc950bce324c2b2827103ee18bc18c80d90e1e1c8c5af8909154e48e40da800910161e1c3b9936b03e61e5c18040d9992a179c649856503ee0ba406c8577154d0ba61758b5e845b0bcc3c087b911c108360638aa683ef32542f38271183e0d9c31781f7035e394a0fbcc9504e24cb431786bd1a522c247b08b5e818f2e941068285192a099c0fb826705ae2c240638c91034301fc64940c78c660834a0a81a117c2173c2fb805b191a06c40f98789100616141af80c683ef1ffc94c8c75161203b483e409d854e027464b81f705d2071c648409d854e0274646826100aa2a9c0d7822d06f232442ef8395000a32521cac26b19be33021bcc2a7013a3234363800125220de45af422d80021b1c153809d191a071c64892910386237c63a85f900aa06bc1308aa7036e06fc4a38657000a313c9a08c9508da1334116826b0bde33043248d9f106e20bc2e3878d0fde0e4c0f980f31b210de61308aa7183e18e402a81b7037e251c38182ed0cae00149a08def19290ba616d81f703cd07be359847d03de1712152c8bd0509081e21f82e90b7100f610380bb007a37140fc889710ea250c48582a50a6d00f61bc803d037e0f7a1c8c6bf104d0e3e176873286970bc41a543898d4a1ab4182844d056e)) (q (ReplayFast.packedGroup 6 0x15243a98cf10b1a3c8c9de807100460b4a012d29900520b5c30685590049004694c803900520b5c00b84f10a4a128c23c847b002206fc0db800511ea499404d81f908d10046014929905ae004400b84f10c1a14cc02c402d8d521b640164049800218740d58043a01e03f476e40378b8e170c3598ce7005b21842784029a5320b5c00b80070506015c01486850ff100a600b803f005200b477f8e47249a03fc747402da5320b5c0009475002e3dd40148007050600fc94c82d7005a184434586850a9a155417b8017006d00b694c802d0052005c0038283007e0b5c0028593008649341e08037809200da016c029002e001c141803f25320b5c22e8527005a18442c9858905fe493421689311c6600dc77f804981fa4082014c017000e0a0c01f929905ae00a47ba80570092117429386110b261624926842d126238cc08b4049a532005c16b8007050600fc0148f7500ae010c34585550a523d4c02d8f091d2238a4724813700c9010e14180010c22056c2288593249a010c30e84db022d010e5918ed8805b1174016402987724a6416b80572532005c0038283007e0b5c02186110b2600a2021c017000e0a0c01f868b0aaa3d5201fc017000e0fdc1f8803f0772100201fc7170d5e4a6416b8017000e152401f84a309e100fe35286af098d00e60a49298806f005c0038212805b0c8430840278c1a00143074017802e3a2a011d22903a1005e00b86a90d4a008c013807d249a42746154027a5320b5c00b86d700462fbc0ab82aa8047165c00b86a500464a6416b80170dae055c36c84f1093634742ad802580220162011d24d00f9005e94c82d70526000400b81570046163c2cb81bb004e0b0c01286b90e264a741c48d5d0d2100960118001004e01c494c801705ae055c01285970d5e24cc2788e33005349347aa402780024a6400b82d702ae008c01281b70b1e010c14982d31b1a029c05a8d830d722224498896301ba13c420f8423029e211c03e40258b2e06dc2c7804305260dcc01282d31b1a029c05a88f1120500960db82d7052601c416180eb11e2037c35c87ad04120e22011c293002e4a6416b83691ada010c1a9838b0a562fbc0ab80010046054c0cf809508ea108422e870d054a082ca16402385260da46b6804306a60e2c2958023036619143a98d76802f010c1498017004a03941c38829042a108c05f4025802e4a640038027036600944ae84151a1d009e02182d7052600040a981c11d52500c16982e50aea14ac30885cd04be19f407c92c90e7652b44068088804b4a6400b80230086001c149800103660094687885f12ce1c5c04980bf05861e1440683451706173411f814a804b0a4c024800700020bbc01382c3004a1ab43eb85cc804b0b5c40b8645107e23940fe926d0049009e16b8817021e19141498fb10126073408c88e503fa16cc012402380860004011806d00e202f40e080930a56191492985910d1e1c2200bd29905ae001c14980010b1e06dc2ca8597037653042e182c3002e38fc43483fd0126224c0b1895104f225fc4748256802f163c0038595298207342e18017015200143304017a532163c003859529820b0c2e181b70526005c42f82150125005e94c858f000e1654a6082c30052005c04984492955005e93a858f000e1654a6081cd0b2e196420f85cb0cc1004601885e11969001e0138007069a421c1498001006e00e4008807110be0a8a008c007069a00041499087004e005c01f83af007200dc166802d00220b5c02b888900d602940c2401780720d3401b9087052600044658043002d00e61a68815069a421c1498001007200fe05a83450756185a01cc34d006e51dc1d7856d1ade039201bd0870526000496280b105a60d141d783ad094e00e2013c007069a0d6c0138023002a0d348438293000200dc01f9391071a23d442782d709e239043d892710162024c81a842f00760ed201fc44b004e0d3471f849924e21ae415082cb0162024c7a28785206a10bc97a880d068a2e8c2ae806304be0db201bc34d000201f401b803f0a5a4a5424f888b28620d14113403f800223446b783ac806f009c0118015069a0e3447a8d29069a008c0138015071a23d402b40258356016200bcd2928e9001e149800700560094014801706aa0d5c1ac8037012600fa01bc00706b20d5c00b8029004a00ac1498001006e4b1401fc9770eba290a01bc3550052009414982c50586269404b8785206a20341a28d13085e05745d1831f047e03c429c401180220eba003c0d90526000421f8815127e129c01c8087002200b40bf8006805b0a4c08987b080230a4c2dd8fb0800f00fc40a874501b224fc0688001087e129c01c8087005a01a416b908705261c6438e8007016e15047d88ae124b6157c2df8cc7040a49c40088031006e049c498859c806f0f2c1e284d70706318a008c0e9025603ec72840078e8a008c035801100ce001c6d18037025a0704002870708d100fe06c881501a210fc16b803f016e001c01b80a589b625fa01fc0d9102a24fc0688001087e129c01c8087052602947d881cb0b7a1704a3b810b0976052401f816b249a05d20b5c2931c82331c593812882930b5c02b4069887e0b5c1498001116e16447d881cb0b7a042c0dc9474805b000406c843f127e2054253803905ae028c016806900ce01b405280a7000e) (q (ReplayFast.packedGroup 6 0x1c00c406d86ca00da035c6050da64bf2034c1b1298d019e25489ec80cb0a9c070403d807a001a031cca50c9632a202bcc9902ca326a024c037000e016ca50830f1dc100de03489e500022e0401b804900c608d45fd806717d61c8c02b92c50e3e143c2fe8022806f0004003894b0002001c024823900ae1b442728b2d00d634ac00080690606012459694fd006e17f44438bd10d7e01945908b3b1366019c2fd817b119a1f0a032c00100d20c0c0328049165a01b403880e313c90196024800100d22cb4a7e80370bfa2f6c5bc89db00ce17ec0bd8beb00ca2fea038c06900022e043bb89e480db01a4003800115a6267456f817b01c6050a035c6af033a027a034c0070002015c024946f12964d9a033c03b00910196800878706ed018e5f8803780022e04033800715ce00dc5fb80650b46015c02485fd038e01fc0f38bfb047200143908d6f00c62fac3f88bd10bae0aa45e2406780022e041758b3e806f279403382f3006d019e5fb856900ce019402b85fd000e2b9c0348beb0d7a18a439686fd0f724cf42eb8245035e00045c08f67167d01a60038ae717ee00145fd800100fe2e02033c067000a2fec01b8a7b04da0bc418c80650b4617f432d831b0bba1ccc1428dca80cf01945f580370bfa0d2c53d40658b46001c57381c7000e000428780570092079c680806382f2252c9b2405780ae012438a871d20f62fec000806304e22e02031c0570c860004003894b00922fac35e86450c4a00dc5e28b3f1eba144c28b80031a362f4202bc05700c62fac5fd85e700020d1c1428049000e252c18791a7236a1bcc80383852365018e0008b8114f62fdc02b8beb167e099c0d880490fca218c2e78bf129fa08aa02bc71d00921c549c08bfb00020a141a3800712960c3c01d865b20b646da025c001000e0382024c007057e2ff2021c7010a2a1cb201fc25306e100ee2fb872329fa08e4158402d8a4e00ec2474025804a0bec0034025800a00942b686d7000e17e494c82c30eea17141d1813c804b0014130800725320b5414280550bf24a4440e81b7052615b436b8021106200c435d80171b8e3724016802513062a1439640258526351c0039291103a06dc2b686d70a521ba46e080dd11ea121427a88d506ae0092016d341138e047c2424027804220c435d935b0e59008601886e5041635bc024802d00621b9426c83a5007e00c437284c91242009c32180550042059c0d440278086009c22b9340804f00c4a90802918d231645cd86e500960bac013404b84e218bc01883390d261aec68b403faa420ce434a80310dca00fc024804300064d042888b9b152a512494882412021010e01886e513f6512201fc0310dca1364024803f009600a463486330085012ea9080310dca00fc178813280930ce43618031201a1b92021d52100520ce4349869500621b940168017074a16bc3248c210aee404201fc031289e1b92014c463000d009e26c8b52804b07342fc856d2092002c82c40179f0a09ac1388a68800f005c012802704c2001c5f5802d04162f5c36285cf05262fdc9bf923c804f001c0168bd7004a1b1494c82d7002e173c1498001004e1b5c01f8bfb0c220a141a38a771ace01542b68649037e00a42e6842f12ca499c1a288d4807f001c0028beb14f600b4012820b000e06945fb402d800e2fdc74581af000e00b45f5929905ae005c2e790db0e9220dc5fe86e51ade512201cc109000500b694c82d7000e0cd4016856d002e17d4003800103760a141a3842f11fa24c2016d29905ae009c00b4029835e070c0a98bfd0bea1b145fd88db1701005e9db8007037a00a400b8007004a2fec74585fd005a06ec5f5862f007209c44f288e1004605143dc850f0a2a2f444018187000500e6003803780022e02016c029004a001c00b8bfb0002080c14283471dba403c02181010dca20ec3c39001170100a6003800117023a2c00b8305000200a4142802f044a0d72014c007002e2fec138815e804b4edc0038bfc804718bc35e8271067d005e74581af000e17f400083bf002e008c0dd8beb02120094182845d17fe2ce40148b7f13c62f0c15982f31ed900a622e8007178a001c00b8e8b004606ec5f5802508ba0c145ff80010052042459c81af0e9e18d45ba82f301ed00a64eb874f13a9008e00283bf000e00045f58bfd14f62fdc2b28036802f0efc745800705260004a2d8beb002e008c22e8735280600a45fe802d04ca29ec01b85611c8213c4088403784822e02016c029000e3a2c1df945b002e008c3f387351d520004a61867720f22a849c6824680533a2c1df945b002e008c39a88f308ba14a418b4025800e0efc0de40238d4a1ab4382830506d20fbc2e481e124e20d4200bc3bf000e005c00383bf28b62fac74580010e6a239429488f302a624144a481830312047494f8bfd268600c453d815f04ce2dd43a78b72802f06f41824011836232aa003c029007e1d4c0089299007200fc16b80070e3a00940258007002e00e400880250e3a1c64312929905ae00a401681af099200fc00082e50a9215640518085006e02ac5938675088606ac01194c10cc21acc2b080a110c211a445b828100924bdc4c18fed0f2a49aa011c67500450096002856d0b26530482c8023839a002a008c01725320b5c014802d007200fc00382930002004401281bf036e) (ReplayFast.packedGroup 6 0x2ed2033c00b197901960058c3a80c7002c5b8405f8016322202bc00b18d501560058a28809b002c633404b801632ea01ac00b163d00c60058ac0804f018c02b4025804a2acc1388a60804b099c1358baa8043099c56b401f8c9a066c46f400b8102002c130801f004e002c002804b090e0094a90801700422aec55f84711569008600f80270096002c0aa8ab9004220c400286bb00622ecc1448765278500c60058005002e007c0108ab9106e1d0415b8670803f009c02580ab0016009c28e80e10e0a123c00f80310016009c28e870501c2123c01a8eaf056e082c36f88311572271c05c80b6804f002c13080030016015400282b7009a017c01080271062226455d8a89157e4d7440983ed115a2ad42b6802500ca012c04b893109c6513c70640658b2a17e43a280371bc62a5202fc04d0016015410080e0804f002c002802705da2dbc01088370e822ae415b8090804f002c0268ab9004e025c9a0404d9572000c05c8b93004e000c5c980b90016015455c935b035e001415b804d0d763d7c3639437135e069c578404d80ce1e747af403580160bec02540319a224afa005c00b0062286c02f80750c9e00d40058aaf194a017c03a847517b21aec001804d18520fb402584df08221282026c08900ca00d422b804d057d022602f80750a2a193c001407580ea012a026c02126c6002c5ec86bb009a194a03ac20b00be00d4018845709663aa40448075025d0226005845709664bfc0018403194a2abc61484e9034501d60058bd9056e082c01a805f08ae00c425986bb00ea05c49668db50d821b7c9b18aaf02b230a203ac0350062017c22b84b311e601d413f812880eb00d4018845709663aa447983ff0166048a032c0350062002c594405f806a00c40058b29056e002c02f806517b2002c28440658062002c79c405f806a002c026403580620adc0058a1b006a316402f820b18f61b1436f883126ba381202fc031006a012c02f802110624d740058c59143640440be800313f6028414984b080bf002c01a8c590062286c15b82bf01c22c4439586c720221b7c418935d02fa000c74380aa806b002c4aa8323009500c60188065003a002c5578ca904d62aac15b800b19521b7418e9011219500c6040806501c2008441b874100160adc6148ba904ba32a200fc1bf00a9002e03a820f006200844188803010200d425981af21b64d8c005801f08ee000c02f86bb20a2071201ac035035e029a01ac05f041e008400580351062200c0188635026a161200fc00b0dba022415f865f003d0226005805f0c6a00c401088311006012c0449521010212cc0d7857f0ac234b41498d710e2e143c35c83fb0dae12aa044c52d1ae23d2202fc081001600d4025890d0645002e1078081006201942bc90ab004220c4401800b2a42017c1bf857e80bf017c040851e80bf0084418880300621b74741805e80170204606800b2a4241145cd400b852602bc01a888f284201940408089004220c4409880326c600c42bc86bb038a1cb4001800b0242319470190db081206bc5b3861f0e5207d418481ad090502be032808101120084418880300621aec25981af0d36436c05789e90e5902bea908d2e814f0204259408593f6000a03dc507000500d603a803480cf1b1c51f40358096019422b803480cb118c0254035806a01940338021106e1d0441885e9052601ec5cd833b171901ee2f4807b18720cec634407b80f64894544407b945a0ceca108a95002e0212033c5790096014e6e9805280cb17a436e82bf0cbe28b403288310dca1b84a2786950d26019c2bb406580ca1b7416e8a2d0d760a14033872d002e36da033c2f51fc101963148637157500d600f8a2d009600d422b84e9096606bc03287d9004220c440180310d7616141af91790086000a032c04b08ae15e4032863500cd019635d8a2d003e00c401093631062200c01a804b08ae12cc0d78585014e27da01ac04b003e02f401a89850176115c4e24035817a01945168999003e008441d8787106e1e344188791100600c431b81b11bfa4e3c8a9878b04ce01a4451869b0afe02bc10b81ed006a030403d856704861d440e440bd803e008441d8787106200c405e80d7003e02fc28c8a94817f1b8c0258021106228b42bc86bb0e5a115c39740bd9736146453480bb804220c42458b32816f1aec39686930d3a3bac1259420814f0d7c1b18fd9006e45f4001408188ae012a02fc635079d014e27480a6807f0d8401b401d80021cac00587c90a52123c1088643016a00747998055031a011a00ec1bb001702dc437803f02e600040c58deb00161524232825b0039002e00080b700161cac2948052807f000405b818b10de018401f825b07e500fe00080b71bd621bc2948ccf08c9002e082886f016a062c395853902621cec2178081174600fc02f8df10922138c6b5800a816f000405a856b04ee09f405b86a50d5a1d3405d80bd00c20f6400585c2817b1c149e08298817737ac6f8843b0a8210da05bc52916ba08a495f40b589de075a058c2a7028232d2056c84b1bb102ae29d8397073102a60718e05099e4c12053cfaf015a4a4c0a682ad06d633a2052c81f0ce1028e22b8006814306cc7e1409b8d9a000a04bc0bb00950256a0a8c7c8127176c01b40898c5e11ca043c6cf0e4607ea01dd415007502160d880ae80e3)))) (q (q (ReplayFast.packedGroup 6 0x311c00d800700160064623801b000a2e6c17984e1007209c408e936b0f7a1d0401d83090cdd00e60028c68806f00645cd8037188e008e01a8701004500de623800b00020b5c27280350032002c5cd8af918d213e462f836f16a500d600584e50da2042c00184c08063002c00c86d10d5e042404f8131026e12f2016c11d00b63942014c1271bf9008680d81eb1c89007e0e381e8802704ec56c400da82e454a000c00b0026002c0068019001e00043ff872308624b1408f805b1dce13ac270801f0f6a049c0368ee91dc6086c91c81ce803f002c006800f0032016c0008005037600ec14287af21ee1efc76982e304d60082006c0190019007600e801f1dde04ac8f7401f824200dc779401da3d23bb409691e6803307fc005400d801e0c3c00640138e4613bc18a400180161c8c00084ef1a0d000600587230002001c96280190d9e0ac437c84eb002613843da805b00da3a7c77181b1070e48e43d740138016001c00c808700020c3c00585fb0236004c12792568033002c0038001061e1ffc5218ec9000e000410c805b1dc9004e770913903ca469a008c5d70f69003e9db800b801635bc008800f1b620bec228832f00e20a7a007c011000a002c00882fb007a003c05b828505ba007469b40118026118c008800b0026006402940138026002a00cc00b08ae004e0078d6f00310046008801300aa003c06080bf01be1af405880a10e221e1c007817b01660c9a009c00f00e90046008801308ba00c4007845701be01d403381191ce9007600780e48023004406f8457024d004603180130022115c3088457000e00d402a800f0182037c35e808b016203a408a80388027003c22b80e48023003c00584571ade001c055830f00e24732007c00b0002025c191800b001e0154000845700ca004c85b803100ee214a005c00b002200040168057003a17742f380d701be004ca908035003e036402f80bb1baa133c3f187ed0f3e1dac08381e305760a44031401d8052015c35f801d006200b402380108053002c0008049009617e4014801f01763ee4009800a8097004433380ae8093007406f8011006209ac03189090095011e050838f00c5007e00f85f900dd00b6005856b00ae145c032401d803a00b402b80650016035406f80110bce00040098047047a012a023c46f08da021402f401d80160044333801c805b15ac0054029aa42002a008c0670e96002e008806700ae002c02a8075011202845dc87b904e22382005c089001600b4024805700ca018c03a80290062145c35f804700960df43dc888502ee0284061875907221dec13682c90c42035c36b81af000e09d4064402980ea018c05082eb0a2e1afc01491d68093028c005402d8022019a005c063001601d2014c5cf0bce3ea406f400b806a00a4040829105d602ac00882dd0092024401685110015012600885170a260134138800b8092002c05680850179020618780ab0022022416e8dcf01663d72014c30f01560044014813905ba115c30881ab239900a600880b700621d1c025401180c600a40408005128a022405580110162030401a813300a900468318010810300e4008c075010202e400289450062004413380570142022404680a724750236288810911c9020605c80650062015c28b800501be004406880810113022406f808b8c52012a044c00500ce189c025408180960284045404785e201d2016c08104e2022200ec0b5037602d432180e1005a1cac02385450039011e81f8047015e35e2016c45301ae183c094808c803b007405a802d0026196c065811101b633d2065c0af022e3f3c81d84fd206503260088030816b182411b808d802602bc32d903c80f311bc1104061821e000c08584e31fee01ea027c36705a1004e03c8001016a015c00080b50026038c02a40138e5614a495f818b003a052c3a580cb009e018495080130ad60232030c74b0e56062c29492bf01920b6c0c58135257e0074a2c84271bc21f2c000806100b204f441980de827b04f409f80f11d1e15ec742413f9cb215ec732413d81fa03cc09f857b209504d62a48134826f111c08b4135831601f203cc74b00f103261a0871f019208a419440798a4a000422b8f7709d20bec16c832d00f21aa435786b708f6060442f81b30c8e2d72099c11501d104c6222809e825f173c11b92fd0da604bc58985e7161504be2ee85d7161d00de1de8036825b0f0401b412b878e00da02dc05b006d04a62f08036824f17ac01b412389ae00da090c3b9006d047e2688036823b17c401b41198bca00da08bc4f31c0d044e279929e822313cc09440038a76000a087c51d0005042e23e800282131c14001405385f6014a082c2eb1e7d03fe31793e881f71bb413940478e0a011a007c00f063903e62888310809f05bc02740f7851a0e1a075c5dd046503a63818e2081cb001c05540e185ce000a058c0e10162115c0008019800e006402440b19ade02c2070c0550a360192058c0550a32015a005c00b0161037e0058caa807b002c01e404980160122008c00b0021036600582bc81af002c65a40d18016186a060c00b0a4102fe005827a817b002c1ba40bb80160c4a05cc00b05bd02de005861c8167002c77a40af8016362a055c00b2941029e005948e8143002c9d34097801625fa048c00b181502260058b8a8103002c61b40758016) (q (ReplayFast.packedGroup 6 0x236044800f01ae01aa00dc05b0246006c068808d011e0364069812f012701dc20040878112003c01e809b26ca18f40928054805702e4015809b000a003c01e80b701ce021c07680930c6a051a015c0b90112003c0158107800e0174090402b801e001408c802b0022006402d8123007f3c0c03b8efe8057001408c8089001e04a401f806d1dda47ac03b801d0d1a24fc8d8802b03be074c8b6403f82520224007803f038e048408f403f823202240078aed00b600fc77640b9801e035404480b901f2001402d81070232407c77640b9801e0354044804b000a046405c805b1dd902e601f81268097003c06a80890242001a016c0b900590066025801880a7012c02940578172015a049c04b012504be05c82e8813b012c04e410981720422096c04b0ca903de02580f68257012c3b24127809621da01ec04b0079034e05c80d2824b02e43f8411d80960f5a060c0b9018104660258386813f012c04f4071809601c2083c04b18a103e60258c5c81e3012c62f40ed80963032073c04b15f103360258c64816f012c62c409b809631a2043c04b16a500a609180288103182c003407b82f602a2034c0050102001a014c05b018a21b478c401b824e00a489880688017049402e400780b2001c007800b00ba003c0668087020e00ec06a80b70bba0652005c107016e0e02003c00704e2002c00d804f00b205a4042800f02be177406a4059801e0252027c085001e046487b82a28037001c138800b04e213da005c00b0106026c00d80588017002c0278038800f002c003807b04c6013e08380b70d4a1aac02782a28137003c005809507a203c407e8e6280f7003c02e809502d2039c007808721ed001e005800701c6289a003c0070096027c1388c68800f012c0058107016e1a9435582a3000e013e065802f009d01560258006809f0d3c0808fc48077012c04f84cf014100b63f9935d01f2026a013c1c700dd005e03f8c828017005c016800f002e002c0668087020e00ec35280e5004e012c0668095009e01ec35f84cf0142015406f8c0f1bd22c0c5ac82b9066d01ee0258095007a196c18491fa809f012c2f385dd0256133c62840278016041c35280e5019a00ec05e8087001e025400b9019009600f406a80d7092e043a010c64b00c5006e00785e70bba035c79480d4802f003c04a805d0042012c131811d001e017404a806700164d9400b8177010a00e4192914110da033408380bd01ca00ec29480cb0f721aa4017935d0a9e0f940ee807b061230e40278026802f003c02e8095017a0112005c0170106403c066812d00160124043812f01da006a096c00b023a020c0648017201e04bc09580ed81da020c7d5412b8bba0152005c00b0239049613580d08017002c041800f002e025480790070bba032406a40218042401a02ed46700cd006e0668c868017019c08e800b28ce012c08e800b0106025400d805d200d006e08e80bd0016020c04a9019200e099c00d411d819a012206ec05b023a031205dc0b10981013606e8112809735bc02482d901720134354804b0175013603b8525009a0f84252412180ee011a08fd177228243dc073406b80b6048c77b80771de5006e00284cf0246006c54d404780b6011a000c06b0001046e0ea8000820f041c00040fb81f6000208cc2c10001033e95e8000816f02dc00040b5816a0002057c29d000101de03b80008113003c1854085815e02240268001019e02bc04480850a9e01dc08c8331097e012208cc0af0112046421f811b001e0394185828e823700040578d810112022c03b811b023e003c1858019236604ac76a411f8236000405780891b02153c045807700925114151812520123b5c08091ba823702bc042801682330004057854f00ee12fc0578089009102be2ac80af017202ea08ac0411a65044605c855e81bb03749444007800e281a087c10f15e101c600389fe80d702c40384019807a01b406b40138032004a008c0190021002e035800a804b0064012410f80323f6a043c0870015042e1bd800a818b0314005409d80320272084c33d0015041e0cc800a81f703ec00540e98032056a00dc01b001500be00c802e80e7006403940e582c2002a02ec01900b9010600c804081c300646d040df803210c206dc0191459014600c805081b3006476740d780321ed206ac0190f7d034600c87ae819b53f400540cba8de002a064d4150015030e273800a8183087c00540bf8c26002a05ec4ef001502ee37a800a81731c8c00540b78dda002a05ac6eb001502ce369800a81631b4400540af8d9e002a056c607001502ae00c8b8c814f00644e540a38032274a050c0191741027e00c8b9a812f00645c3409580320c3a048c019174d022e2fb800a811317fc00540858bf6002a041c01905090206302800a80ef1bcc0054075803229a2037c01915b1019e00c8bb280cb00645d4406380322eba02fc0191759005e00c801680af034c0a8871f010634f202ac00b29fa025201cc0190071014e0038a02809b35bc024404b801635bc276804980e20002023c1231de5001e00c800b001e2be400384a717360bcc0008071282a03b4137803d056a1e643dd936b08c631a201ec01909c100ee00586430e46000403881bb09de095201cc847019900de005805b005a390c3798e4c800f001c28a8035188d001e01b8c590016) (ReplayFast.packedGroup 5 0x3994246803c803b115c00040118002004c00f84570002030c0418039001e014400584c902124504436804100e60454018801d0196045c0178229115e044c72d8e630132395472e8e591c2e064c0b68010803f0004061800f022a03042e7800b0992042422b8031003a007c022800f007a036423780e3000a003c06a80d70692043a00fc0010186020c2948056803b018400040138002002c264810901ea0074009807d0023001400080c30106098c06085cf001e00e402e803d01aa035c3178563002206bc070801f021d004e000801d001603d4061800f0992216c0278e3d01de0abc009401f844211bc030401d8016132403e83810037003c0674019801e025400584c9070200f426780de802b118c00040118bae4f84696400b800202f4000800b015a006a005c00100223aec00c800f0212002c43680270029002e00080111d76002c784801902123c642d5805e802b000400280190212024400380b50022027c20085a5003e025c09683671dfd00460008019001e042471795251de63c6406a80110042019a005c001000a00640078401021200748a081d3023638bc76d80150182030c779811d00163bfc04e8645018d007600080190212007402f401f8002001c2e781090032027c20080c5004a034c72680e3014d007675d8019001e009a00dc00100320424003801100bd0066000801b003202fc0598109012a0354779401b803200460028001017e02cc0568f1700360044779401b800202fc05980948033006402c8ef28033003c000810900ba03541388edb10da450478c8ebb0c96071c58c400580d2000600780010cce001c2e78077000a00f4091805b0032022c00d80d504e203740149141003e3aea00cc0010cce0064040401b8002199c003808b001e001406a80010cce016c01e8123000e01dc32d80630c963c6200cc0010cce001c03b800f000a00f4091805b0b9e0124042808b058e006401f80f7006e038c06c400581124d940008667000e01dc02d8047013e09c476a808301ca03a2000c089001e000404f8107013e042c0368005001e035400880190246016c01f8119003603640718e4d00ee394200dc12f0126506a000c01b0216012c00d80850112003c003805d0b9e01dc0458119003a16c4015800700ee003c044818f0002012429480cb0222162c4bc804d0005012e00d80850112003c085805d26ca012ca0f81248097003c00d810b00ba001c2e7802b80d6014a00dc089001e00ac00d80d526ca012c038941b01f1012e007802b00360354025806d811203ec023401b801e021c00d812900ba01aa00dc005001e04a4046806d003604a4035c08900d5))) (q (ReplayFast.packedGroup 4 0x3940554003800a00442eb800f0016002400c8003000e027c03786cb038e03ac03a80d30156027428b849719f6384407988090f421db486e82ba800f175c1388007001a003c51f810514a5001e33385d7001e034c00380e715e2384440f81e901fd001e138807f020a2db2001c00f0012040c0808007099e000c58180170075001e007809f01ce01fc06640038cce001c03b85d70ac6003c06580030442004c055806f0c8a03ac03a40138026007c32280da803f003c578807f1869000e235846f000602ea00cc0010022175c2b1800f0016002400c801b002a026c58e866d0202133c55f8c8701a6018400ec0791871006e0008067018600ea00cc0010022175c2b1800b0012006404f80670186506c05085ad0155006600885d70ac6002c00c80fd002a000404d8f4708ae30e200cc011001e002c0048793002a1af458e8abf01a60434095834316dd00460058011002a32ca008c00500be327c31782710bce00640528005193e179c00880f11c2230bc0168ab5195e08745b44019800a327c02f810300260bac5b440138bce09c431780328023001400080f100be327c0078b15143e14640bd80a918fa030c0118cb28017004442d800a802300640088013003a0014007800b099200c400d80b11cc6397c0278e5b03b239640578e35025a) (q (ReplayFast.packedGroup 3 0x2c440328ca900fe3292001c0010022158c2eb800300aa001c004801b0146038c7a384570155002600380110006003c0048015163900262eb856300120054513400980020154071817b015200546438457003a00d2003c01100160024001800704e218bc02a85d70ac61af4007800d0026174467d83670b5a282c40493f70069004e000845700aa004c4fb807b15e10036138862f00aa1af40058101099e0034009c00108ae27dc60a82f311c200d402187b8801b01542eb85630a2e0d9c110857d08de0bcc01a8a0a800f000402a85d70ac6028c07180070076115c01a80790155001e007806f01d601d405180550ba2) (ReplayFast.packedGroup 0 0x80c90022000c00a8005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37284 : (runProg 6 (evenMask 217) (s37284,get4 s37284 0) p37284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h74 h75 h76 h84 h90 h93 h94 h104 h112 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s37284 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R (R Z7108 u28 28) u74 74),(R u1 Z5 1)⟩,⟨Z1047,(R Z5017 u117 117),Z7806,Z1047⟩,⟨(R Z1921 u117 117),Z5709,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2703,Z6652,Z2703,Z2703⟩⟩,⟨⟨Z287,Z4204,(R Z7246 u75 75),Z287⟩,⟨Z1228,Z5262,Z1228,Z1228⟩,⟨(R u121 Z2125 121),(R Z5812 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2913,(R Z6776 u68 68),Z2913,Z2913⟩⟩,⟨⟨(R u12 Z561 12),Z4518,Z7457,(R u12 Z561 12)⟩,⟨Z1574,Z5478,Z1574,Z1574⟩,⟨Z2316,Z6060,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6860 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z787,Z4922,Z7632,Z787⟩,⟨Z1756,(R (R Z5597 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2584,Z6360,Z2584,Z2584⟩,⟨Z3470,Z6976,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R Z7148 u74 74),(R u65 Z28 65)⟩,⟨Z1106,(R Z5051 u117 117),Z1106,Z1106⟩,⟨(R u104 Z1962 104),Z5738,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2741,(R Z6719 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z321 71),Z4324,(R Z7279 u75 75),(R u71 Z321 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5287,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5857 u117 117),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2947 57),(R Z6797 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,(R (R Z4588 u63 63) u127 127),Z7497,Z632⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5509 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6144 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3301 126),(R (R Z6884 u74 74) u75 75),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4956,Z7671,(R u65 Z847 65)⟩,⟨Z1794,(R (R Z5624 u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2612 u122 122),Z6448,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3574,(R (R Z7037 u74 74) u75 75),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7174 u75 75),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5222 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5757 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2815 126),(R (R Z6737 u68 68) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4380 u93 93),(R Z7310 u28 28),(R u7 Z339 7)⟩,⟨Z1369,(R (R Z5312 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2238 u75 75),Z5910,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3018,(R Z6818 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z669,(R Z4636 u117 117),Z7550,Z669⟩,⟨(R Z1658 u94 94),(R Z5534 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u112 Z2434 112),(R Z6228 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,(R Z6906 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4978 u63 63) u93 93) u127 127),Z7716,(R Z913 u84 84)⟩,⟨Z1827,Z5660,Z1827,Z1827⟩,⟨Z2659,Z6512,Z2659,Z2659⟩,⟨Z3619,(R Z7056 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,(R Z7203 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z5242,Z1177,Z1177⟩,⟨(R u104 Z2072 104),(R Z5783 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4466 u63 63) u127 127),Z7393,(R u12 Z444 12)⟩,⟨Z1450,Z5448,Z1450,Z1450⟩,⟨Z2271,(R Z5996 u68 68),Z2271,Z2271⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6839 u28 28) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4706 u63 63) u127 127),(R Z7588 u28 28),(R u7 Z720 7)⟩,⟨Z1723,(R (R Z5573 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2507,Z6292,Z2507,Z2507⟩,⟨Z3424,Z6938,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z977 20),Z4999,(R Z7764 u28 28),(R u20 Z977 20)⟩,⟨(R u104 Z1856 104),(R (R Z5686 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u20 Z2676 20),Z6576,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3677,(R Z7076 u74 74),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7120 u74 74),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5026,Z7819,(R (R Z1074 u93 93) u117 117)⟩,⟨Z1929,Z5714,Z1929,Z1929⟩,⟨(R Z2714 u84 84),Z6672,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z294,Z4224,(R (R Z7250 u28 28) u75 75),Z294⟩,⟨Z1232,(R (R Z5267 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2136,(R (R Z5816 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u104 Z2920 104),(R Z6782 u68 68),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4546,Z7466,(R (R u12 Z571 12) u28 28)⟩,⟨Z1584,(R (R Z5487 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨(R u62 Z3182 62),(R Z6865 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u112 Z799 112),Z4926,Z7637,(R u112 Z799 112)⟩,⟨Z1760,(R Z5604 u117 117),Z1760,Z1760⟩,⟨Z2590,Z6392,Z2590,Z2590⟩,⟨Z3509,Z6988,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7154 u74 74),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5056 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1968,(R (R Z5742 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u62 Z2777 62),(R Z6724 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4340,Z7294,(R u71 Z326 71)⟩,⟨Z1352,(R Z5299 u117 117),Z1352,Z1352⟩,⟨Z2194,(R (R Z5861 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u121 Z2956 121),(R Z6804 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4600,Z7508,(R Z650 u93 93)⟩,⟨Z1637,(R Z5515 u93 93),Z1637,Z1637⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6176 u75 75),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨(R u126 Z3305 126),(R Z6888 u74 74),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4962 u117 117),(R Z7689 u28 28),(R u65 Z854 65)⟩,⟨Z1805,(R (R Z5642 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2623,Z6464,Z2623,Z2623⟩,⟨Z3591,(R (R Z7041 u74 74) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R Z7185 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5229 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5762,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R (R Z6741 u68 68) u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4408 u93 93) u117 117),Z7323,(R u71 Z363 71)⟩,⟨Z1378,(R Z5423 u93 93),Z1378,Z1378⟩,⟨Z2242,(R (R Z5959 u68 68) u74 74),Z2242,Z2242⟩,⟨(R u57 Z3032 57),(R Z6822 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4676,(R Z7568 u28 28),(R (R Z699 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6244,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨Z943,Z4985,Z7732,Z943⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨Z2663,Z6528,Z2663,Z2663⟩,⟨Z3644,(R Z7061 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,(R Z7215 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1194 20),(R (R Z5246 u63 63) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u104 Z2079 104),(R (R Z5787 u63 63) u127 127),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2885,(R (R Z6758 u68 68) u75 75),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z496 12),Z4480,Z7412,(R u12 Z496 12)⟩,⟨Z1472,Z5454,Z1472,Z1472⟩,⟨(R u112 Z2279 112),(R Z6016 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,(R (R Z6846 u28 28) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z733 71),(R Z4712 u117 117),(R Z7594 u28 28),(R u71 Z733 71)⟩,⟨Z1735,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6308,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3437,Z6950,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z986 20),Z5003,Z7772,(R u20 Z986 20)⟩,⟨Z1874,Z5696,Z1874,Z1874⟩,⟨(R u20 Z2681 20),Z6595,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3712,(R Z7084 u74 74),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R (R Z7128 u28 28) u74 74),(R u65 Z20 65)⟩,⟨Z1079,Z5033,Z7829,Z1079⟩,⟨Z1949,Z5720,Z1949,Z1949⟩,⟨(R Z2718 u84 84),Z6704,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z298,Z4242,(R (R Z7256 u28 28) u75 75),Z298⟩,⟨(R u57 Z1248 57),Z5274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,(R (R Z5831 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2926,(R Z6786 u68 68),Z2926,Z2926⟩⟩,⟨⟨Z605,Z4568,Z7475,Z605⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5498 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),(R (R Z6104 u74 74) u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6871 u68 68),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z811,Z4932,(R Z7648 u28 28),Z811⟩,⟨Z1764,Z5611,Z1764,Z1764⟩,⟨Z2598,(R Z6412 u28 28),Z2598,Z2598⟩,⟨Z3519,(R Z6999 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7161 u74 74),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),Z5211,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5747 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),(R Z6729 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4358,Z7299,(R u71 Z330 71)⟩,⟨Z1359,(R Z5303 u117 117),Z1359,Z1359⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨(R u121 Z2960 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z654,Z4610,Z7515,Z654⟩,⟨Z1641,(R Z5519 u93 93),Z1641,Z1641⟩,⟨Z2401,(R Z6192 u75 75),Z2401,Z2401⟩,⟨Z3320,(R Z6894 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z877 20),(R Z4966 u93 93),Z7697,(R u20 Z877 20)⟩,⟨Z1815,Z5650,Z1815,Z1815⟩,⟨Z2642,Z6484,Z2642,Z2642⟩,⟨Z3610,(R (R Z7046 u74 74) u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,(R (R Z7192 u28 28) u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5233 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5774,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z2848,(R (R Z6746 u68 68) u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4418 u63 63) u93 93) u127 127),Z7329,(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1392 u75 75),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u12 Z2251 12),(R Z5968 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u121 Z3047 121),(R Z6827 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4686,Z7575,(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5548 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6256 u28 28),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R Z966 u84 84),Z4989,(R Z7744 u28 28),(R Z966 u84 84)⟩,⟨(R Z1844 u40 40),(R (R Z5671 u63 63) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2667,(R Z6536 u28 28),Z2667,Z2667⟩,⟨Z3653,(R Z7068 u74 74),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z261,Z4112,(R Z7220 u75 75),Z261⟩,⟨(R u20 Z1200 20),Z5252,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2091 57),Z5793,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z6763 u68 68) u75 75),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4494,Z7428,(R u12 Z547 12)⟩,⟨(R u62 Z1515 62),(R (R Z5463 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2292 u76 76),(R Z6032 u74 74),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3116,(R Z6850 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7599,(R u71 Z746 71)⟩,⟨Z1744,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6324,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3445,Z6960,Z3445,Z3445⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z5008 u117 117),Z7780,(R (R u20 Z995 20) u28 28)⟩,⟨Z1888,(R (R Z5701 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u20 Z2685 20),Z6616,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3733,(R Z7096 u74 74),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R Z7141 u74 74),(R u65 Z24 65)⟩,⟨Z1100,Z5045,Z7838,Z1100⟩,⟨(R u104 Z1954 104),(R Z5728 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2731,(R Z6715 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4252 u63 63) u127 127),(R Z7264 u75 75),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5281 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,(R Z5853 u117 117),Z2164,Z2164⟩,⟨(R u57 Z2941 57),(R Z6793 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z4580,Z7490,Z620⟩,⟨Z1606,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R u62 Z2367 62),(R Z6124 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3201 126),(R Z6880 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4936 u63 63) u127 127),Z7654,(R u1 Z827 1)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R Z2607 u122 122),Z6428,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3528,Z7018,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7170 u74 74),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),(R (R Z6733 u68 68) u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,(R (R Z4366 u63 63) u127 127),Z7305,Z334⟩,⟨(R Z1364 u28 28),(R Z5308 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2223,Z2223⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6812 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z664,(R (R Z4618 u63 63) u127 127),(R Z7522 u28 28),Z664⟩,⟨(R Z1653 u94 94),(R Z5526 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2427 u63 63),(R Z6208 u75 75),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3325,(R Z6902 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z907 90),(R Z4974 u93 93),Z7705,(R u90 Z907 90)⟩,⟨Z1820,Z5655,Z1820,Z1820⟩,⟨Z2647,(R Z6496 u28 28),Z2647,Z2647⟩,⟨Z3615,(R (R Z7051 u74 74) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4072,(R Z7196 u75 75),(R u12 Z159 12)⟩,⟨(R u71 Z1171 71),Z5237,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2068 104),(R (R Z5778 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2858,(R (R Z6750 u68 68) u75 75),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z404 1),Z4440,(R Z7333 u28 28),(R u1 Z404 1)⟩,⟨Z1427,(R (R Z5442 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u12 Z2258 12),(R Z5980 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z3060 121),(R Z6832 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4698,Z7579,(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6272,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3385,Z6933,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z971 20),Z4993,(R Z7750 u28 28),(R u20 Z971 20)⟩,⟨(R u104 Z1849 104),Z5681,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2671,(R Z6560 u28 28),Z2671,Z2671⟩,⟨Z3666,(R (R Z7072 u28 28) u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z268,Z4195,(R (R Z7228 u28 28) u75 75),Z268⟩,⟨Z1212,Z5256,Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z5804,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2909,(R (R Z6769 u28 28) u68 68),Z2909,Z2909⟩⟩,⟨⟨(R u12 Z553 12),Z4508,(R Z7449 u28 28),(R u12 Z553 12)⟩,⟨Z1554,(R (R Z5472 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2304,Z6048,Z2304,Z2304⟩,⟨(R Z3120 u122 122),(R Z6855 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4728 u63 63) u127 127),Z7604,(R u12 Z764 12)⟩,⟨Z1752,Z5590,Z1752,Z1752⟩,⟨Z2560,Z6344,Z2560,Z2560⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩,⟨⟨Z1038,Z5012,Z7793,Z1038⟩,⟨Z1897,Z5705,Z1897,Z1897⟩,⟨Z2695,Z6632,Z2695,Z2695⟩,⟨Z3754,(R Z7103 u74 74),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R Z7112 u74 74),(R u1 Z6 1)⟩,⟨Z1049,Z5018,Z7813,Z1049⟩,⟨(R Z1922 u117 117),Z5711,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2704,Z6660,Z2704,Z2704⟩⟩,⟨⟨Z290,Z4206,(R Z7247 u75 75),Z290⟩,⟨(R Z1229 u84 84),(R Z5264 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2914 104),(R Z6778 u68 68),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u12 Z564 12),Z4524,Z7459,(R u12 Z564 12)⟩,⟨(R Z1577 u63 63),(R (R Z5480 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2320,Z6068,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6861 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u112 Z788 112),(R Z4923 u93 93),(R Z7633 u28 28),(R u112 Z788 112)⟩,⟨Z1757,Z5598,Z1757,Z1757⟩,⟨Z2585,(R Z6364 u28 28),Z2585,Z2585⟩,⟨Z3501,Z6978,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7149 u74 74),(R u65 Z29 65)⟩,⟨Z1108,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1108,Z1108⟩,⟨(R u104 Z1963 104),(R Z5739 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2744,(R Z6720 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R Z7288 u75 75),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5288 u117 117),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5858 u117 117),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2948 57),(R Z6799 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4590,Z7499,(R Z646 u93 93)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5510 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),(R Z6148 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z6885 u74 74),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4957,Z7672,(R u65 Z849 65)⟩,⟨Z1797,(R Z5628 u117 117),Z1797,Z1797⟩,⟨Z2613,Z6452,Z2613,Z2613⟩,⟨Z3575,(R (R Z7038 u74 74) u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7175 u75 75),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5223 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5758,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2816 126),(R (R (R Z6738 u28 28) u68 68) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4384 u93 93),Z7320,(R u7 Z340 7)⟩,⟨Z1372,(R Z5418 u93 93),Z1372,Z1372⟩,⟨(R Z2239 u75 75),Z5930,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u57 Z3020 57),(R (R Z6819 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z675,Z4644,Z7562,Z675⟩,⟨Z1659,(R Z5536 u93 93),Z1659,Z1659⟩,⟨(R Z2453 u127 127),(R Z6232 u75 75),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3337,Z6918,Z3337,Z3337⟩⟩,⟨⟨Z917,Z4979,Z7717,Z917⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨Z2660,Z6520,Z2660,Z2660⟩,⟨Z3620,(R (R Z7058 u28 28) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4086,(R Z7204 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z5784 u117 117),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R Z2876 u127 127),(R (R Z6755 u68 68) u75 75),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4468 u63 63) u127 127),Z7398,(R u12 Z453 12)⟩,⟨Z1461,Z5451,Z1461,Z1461⟩,⟨(R u112 Z2273 112),(R Z6000 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6840 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4707 u63 63) u127 127),(R Z7590 u28 28),(R u7 Z722 7)⟩,⟨Z1724,(R Z5575 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6296,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z980 20),Z5000,(R Z7765 u28 28),(R u20 Z980 20)⟩,⟨(R u104 Z1861 104),Z5693,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2677,Z6580,Z2677,Z2677⟩,⟨Z3707,(R Z7078 u74 74),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7121 u74 74),(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5028 u63 63) u127 127),Z7821,(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R Z2715 u84 84),Z6692,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z295,Z4230,(R (R Z7253 u28 28) u75 75),Z295⟩,⟨(R Z1233 u84 84),Z5268,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2141,Z5826,Z2141,Z2141⟩,⟨(R u104 Z2921 104),(R (R Z6783 u28 28) u68 68),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4548,Z7468,(R (R u12 Z572 12) u28 28)⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨Z2345,Z6096,Z2345,Z2345⟩,⟨(R u62 Z3191 62),(R Z6867 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u112 Z800 112),Z4927,Z7639,(R u112 Z800 112)⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨Z2592,Z6400,Z2592,Z2592⟩,⟨Z3510,Z6990,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z7155 u74 74),(R u65 Z33 65)⟩,⟨Z1121,(R Z5208 u93 93),Z1121,Z1121⟩,⟨Z1969,(R Z5743 u117 117),Z1969,Z1969⟩,⟨(R u62 Z2780 62),(R Z6725 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4348,Z7295,(R u71 Z327 71)⟩,⟨Z1353,Z5300,Z1353,Z1353⟩,⟨Z2196,(R (R Z5862 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u121 Z2957 121),(R Z6805 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4602,Z7510,(R Z651 u93 93)⟩,⟨Z1638,(R Z5516 u93 93),Z1638,Z1638⟩,⟨(R u126 Z2391 126),(R Z6180 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u112 Z3306 112) 126),(R Z6889 u74 74),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4963,(R Z7690 u28 28),(R u65 Z856 65)⟩,⟨Z1808,Z5644,Z1808,Z1808⟩,⟨Z2632,Z6468,Z2632,Z2632⟩,⟨Z3593,(R (R Z7042 u74 74) u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R Z7188 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5230 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5765,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,(R (R Z6742 u68 68) u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4412 u93 93),Z7324,(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1388 u75 75),(R Z5425 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2244,(R (R Z5960 u68 68) u74 74),Z2244,Z2244⟩,⟨(R u57 Z3033 57),(R Z6823 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4680 u117 117),Z7569,(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1675 1),(R Z5542 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u112 Z2487 112),Z6245,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z958,Z4986,(R Z7734 u28 28),Z958⟩,⟨Z1838,Z5667,Z1838,Z1838⟩,⟨Z2664,Z6529,Z2664,Z2664⟩,⟨Z3645,(R Z7062 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4104,(R Z7216 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1195 20),Z5247,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2083,(R (R Z5788 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z6760 u68 68) u75 75),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4484,(R Z7413 u28 28),(R u12 Z499 12)⟩,⟨(R u62 Z1504 62),Z5455,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u112 Z2280 112),(R Z6020 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3106,(R (R Z6847 u28 28) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z739 71),(R Z4714 u117 117),(R Z7595 u28 28),(R u71 Z739 71)⟩,⟨Z1740,(R (R Z5581 u93 93) u117 117),Z1740,Z1740⟩,⟨(R u57 Z2525 57),(R Z6312 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3439,Z6955,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z989 20),Z5004,Z7774,(R u20 Z989 20)⟩,⟨Z1876,(R (R Z5697 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u20 Z2682 20),Z6596,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3713,(R Z7091 u74 74),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R (R Z7133 u28 28) u74 74),(R u65 Z21 65)⟩,⟨Z1082,Z5034,Z7830,Z1082⟩,⟨(R Z1950 u40 40),Z5723,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2722,Z6708,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z305 7),Z4244,(R Z7258 u75 75),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5275,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2160,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2160,Z2160⟩,⟨(R u57 Z2938 57),(R Z6787 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z606,Z4572,Z7477,Z606⟩,⟨(R (R Z1603 u93 93) u127 127),Z5500,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z6108 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3195 126),(R Z6872 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4933 u117 117),(R Z7650 u28 28),(R u1 Z814 1)⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨Z2599,Z6416,Z2599,Z2599⟩,⟨Z3522,Z7001,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7162 u74 74),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5212,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5748 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),(R Z6730 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4360,Z7300,(R u71 Z331 71)⟩,⟨Z1360,Z5304,Z1360,Z1360⟩,⟨Z2213,(R (R Z5867 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u121 Z2961 121),(R Z6809 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z656,Z4612,Z7518,Z656⟩,⟨Z1649,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1649,Z1649⟩,⟨(R Z2423 u48 48),(R (R Z6196 u28 28) u75 75),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3321,(R Z6895 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u90 Z895 90),(R Z4967 u93 93),Z7701,(R u90 Z895 90)⟩,⟨Z1816,(R (R Z5651 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2643,Z6488,Z2643,Z2643⟩,⟨Z3611,(R (R Z7047 u74 74) u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R Z7193 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5775 u117 117),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R Z2849 u63 63),(R (R Z6747 u68 68) u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z387,(R (R (R Z4420 u63 63) u93 93) u127 127),Z7330,Z387⟩,⟨(R Z1393 u75 75),Z5431,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u12 Z2252 12),(R Z5969 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3048 121),(R (R Z6829 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,Z4688,Z7576,Z705⟩,⟨(R u65 Z1695 65),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2493 112),Z6260,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4990 u63 63) u127 127),(R Z7746 u28 28),(R Z967 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5676 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2668,(R Z6544 u28 28),Z2668,Z2668⟩,⟨Z3656,(R Z7069 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z262,Z4114,(R Z7223 u75 75),Z262⟩,⟨(R u20 Z1201 20),Z5253,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2905,(R Z6764 u68 68),Z2905,Z2905⟩⟩,⟨⟨(R u12 Z548 12),Z4496,Z7442,(R u12 Z548 12)⟩,⟨(R u62 Z1516 62),Z5467,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2295,(R Z6036 u75 75),Z2295,Z2295⟩,⟨Z3117,(R Z6852 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z751 71),Z4722,Z7601,(R u71 Z751 71)⟩,⟨Z1746,Z5587,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5009,Z7785,(R (R u20 Z996 20) u28 28)⟩,⟨Z1893,(R Z5702 u117 117),Z1893,Z1893⟩,⟨(R u20 Z2686 20),Z6620,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3735,(R (R Z7097 u28 28) u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R Z7143 u74 74),(R u65 Z25 65)⟩,⟨Z1102,(R (R Z5046 u63 63) u127 127),Z7839,Z1102⟩,⟨Z1956,Z5729,Z1956,Z1956⟩,⟨Z2732,(R Z6716 u68 68),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),(R Z4316 u93 93),(R Z7268 u75 75),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5282,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z5854,Z2173,Z2173⟩,⟨(R u57 Z2942 57),(R Z6794 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z621,Z4582,(R Z7491 u28 28),Z621⟩,⟨Z1608,Z5506,Z1608,Z1608⟩,⟨(R u62 Z2368 62),(R Z6128 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3202 126),(R Z6881 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4952 u93 93),Z7658,(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5616 u63 63) u127 127),Z1790,Z1790⟩,⟨(R Z2608 u122 122),Z6436,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3531,Z7023,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7171 u74 74),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5218 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),(R (R Z6734 u68 68) u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4368 u63 63) u127 127),Z7307,(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6814 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z665,(R (R Z4620 u63 63) u127 127),Z7531,Z665⟩,⟨(R Z1654 u94 94),(R Z5527 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u112 Z2428 112),(R Z6212 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R Z6903 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4975 u93 93) u117 117),Z7708,(R u90 Z908 90)⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨Z2649,Z6500,Z2649,Z2649⟩,⟨Z3616,(R Z7053 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4074,(R Z7198 u75 75),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1172 71),Z5238,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2069 104),(R Z5779 u117 117),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6751 u68 68) u75 75),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4448,(R Z7343 u28 28),(R u65 Z430 65)⟩,⟨(R u90 Z1433 90),Z5444,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2262 12),(R Z5984 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3069 u127 127),(R Z6835 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4700,Z7581,(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5561 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2499 112),Z6280,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3386,Z6934,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z973 20),Z4994,(R Z7752 u28 28),(R u20 Z973 20)⟩,⟨(R u104 Z1850 104),Z5682,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2672,(R Z6564 u28 28),Z2672,Z2672⟩,⟨Z3668,(R Z7073 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z269,(R Z4200 u93 93),(R Z7232 u75 75),Z269⟩,⟨Z1217,(R (R Z5257 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u121 Z2119 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2910 104),(R Z6770 u68 68),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4510 u63 63) u127 127),(R Z7451 u28 28),(R u12 Z555 12)⟩,⟨Z1555,Z5473,Z1555,Z1555⟩,⟨Z2308,Z6049,Z2308,Z2308⟩,⟨(R Z3123 u122 122),(R Z6856 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4729 u63 63) u127 127),Z7610,(R u12 Z770 12)⟩,⟨Z1753,Z5592,Z1753,Z1753⟩,⟨Z2576,Z6348,Z2576,Z2576⟩,⟨Z3456,Z6969,Z3456,Z3456⟩⟩,⟨⟨Z1041,Z5013,Z7796,Z1041⟩,⟨Z1898,(R (R Z5706 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2697,Z6640,Z2697,Z2697⟩,⟨Z3756,(R Z7104 u74 74),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R (R Z7118 u28 28) u74 74),(R u1 Z11 1)⟩,⟨(R Z1072 u117 117),Z5019,Z7815,(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),Z5712,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2706,Z6664,Z2706,Z2706⟩⟩,⟨⟨Z291,Z4214,(R (R Z7248 u28 28) u75 75),Z291⟩,⟨(R Z1230 u84 84),Z5265,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2128 121),Z5814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2916 104),(R Z6779 u68 68),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4532,Z7461,(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1578 u63 63),Z5482,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2334,Z6076,Z2334,Z2334⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6862 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u112 Z794 112),Z4924,Z7634,(R u112 Z794 112)⟩,⟨Z1758,Z5602,Z1758,Z1758⟩,⟨Z2586,Z6376,Z2586,Z2586⟩,⟨Z3503,Z6980,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7150 u74 74),(R u65 Z30 65)⟩,⟨Z1114,Z5054,Z1114,Z1114⟩,⟨(R u104 Z1965 104),Z5740,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2772,(R (R Z6721 u28 28) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),Z4332,(R Z7292 u75 75),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5290,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2954 121),(R Z6800 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z647,Z4592,Z7500,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5511 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6168 u74 74),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨(R u126 Z3303 126),(R Z6886 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4958,Z7683,(R u65 Z851 65)⟩,⟨Z1799,(R (R Z5631 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2619,(R Z6456 u28 28),Z2619,Z2619⟩,⟨Z3579,(R (R Z7039 u74 74) u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3875,(R (R Z7178 u28 28) u75 75),(R (R Z87 u68 68) u74 74)⟩,⟨(R u7 Z1145 7),(R Z5224 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),(R (R Z6739 u68 68) u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4392 u93 93),Z7321,(R u7 Z342 7)⟩,⟨Z1374,(R Z5419 u93 93),Z1374,Z1374⟩,⟨(R Z2240 u75 75),(R Z5956 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u57 Z3021 57),(R Z6820 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z677,(R (R Z4646 u63 63) u127 127),Z7566,Z677⟩,⟨(R u1 Z1663 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6236,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z922 20),Z4980,Z7728,(R u20 Z922 20)⟩,⟨Z1832,(R (R Z5662 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2661,Z6524,Z2661,Z2661⟩,⟨Z3632,(R Z7059 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4090,(R Z7211 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1187 20),Z5244,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6756 u68 68) u75 75),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z455 12),Z4476,Z7400,(R u12 Z455 12)⟩,⟨Z1469,Z5452,Z1469,Z1469⟩,⟨(R u112 Z2274 112),(R Z6004 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6841 u28 28) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4708 u63 63) u127 127),(R Z7591 u28 28),(R u7 Z723 7)⟩,⟨Z1726,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6300,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,Z6940,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5001 u63 63) u127 127),(R Z7768 u28 28),(R u20 Z982 20)⟩,⟨(R Z1868 u68 68),(R Z5694 u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2678,Z6588,Z2678,Z2678⟩,⟨Z3708,(R Z7079 u74 74),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7124 u74 74),(R u1 Z18 1)⟩,⟨Z1076,Z5030,Z7827,Z1076⟩,⟨Z1933,(R (R Z5716 u63 63) u127 127),Z1933,Z1933⟩,⟨(R Z2716 u84 84),Z6696,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z296,Z4232,(R (R Z7254 u28 28) u75 75),Z296⟩,⟨(R Z1234 u84 84),Z5271,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,(R (R Z5827 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u104 Z2923 104),(R Z6784 u68 68),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z599,(R (R Z4552 u63 63) u127 127),Z7470,Z599⟩,⟨(R Z1600 u93 93),(R Z5495 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2346,Z6100,Z2346,Z2346⟩,⟨(R u62 Z3192 62),(R Z6868 u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u112 Z804 112),Z4929,Z7641,(R u112 Z804 112)⟩,⟨Z1762,(R (R Z5607 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2593,Z6404,Z2593,Z2593⟩,⟨Z3512,(R Z6992 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7159 u74 74),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),Z5209,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z5744,Z1975,Z1975⟩,⟨(R u62 Z2781 62),(R Z6727 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4352,(R Z7297 u28 28),(R u71 Z328 71)⟩,⟨Z1355,Z5301,Z1355,Z1355⟩,⟨Z2198,(R Z5863 u117 117),Z2198,Z2198⟩,⟨(R u121 Z2958 121),(R Z6806 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z652,Z4604,(R Z7512 u28 28),Z652⟩,⟨Z1639,(R (R Z5517 u93 93) u117 117),Z1639,Z1639⟩,⟨(R u126 Z2393 126),(R Z6184 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3318,(R (R Z6891 u28 28) u74 74),Z3318,Z3318⟩⟩,⟨⟨Z859,Z4964,(R Z7693 u28 28),Z859⟩,⟨Z1813,(R (R Z5646 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2634,Z6472,Z2634,Z2634⟩,⟨Z3596,(R (R (R Z7043 u28 28) u74 74) u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R Z7189 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5766,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2828,(R (R Z6744 u68 68) u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),(R Z4414 u93 93),Z7325,(R u71 Z368 71)⟩,⟨(R Z1390 u75 75),(R (R Z5427 u93 93) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2245,(R (R Z5963 u68 68) u75 75),Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z6825 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4682,Z7571,(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5545 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6248,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨Z961,(R Z4987 u117 117),(R Z7739 u28 28),Z961⟩,⟨(R Z1839 u40 40),(R Z5668 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2665,Z6532,Z2665,Z2665⟩,⟨Z3647,(R Z7064 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4108 u117 117),(R (R Z7217 u28 28) u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5248,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z5790,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2900 u64 64),(R (R Z6761 u68 68) u75 75),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4490,Z7419,(R u12 Z503 12)⟩,⟨(R u62 Z1509 62),Z5458,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2282,(R Z6024 u68 68),Z2282,Z2282⟩,⟨Z3107,(R Z6848 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z740 71),(R Z4716 u117 117),Z7597,(R u71 Z740 71)⟩,⟨Z1741,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6316,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3441,Z6957,Z3441,Z3441⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5006,Z7775,(R (R u20 Z992 20) u28 28)⟩,⟨Z1879,Z5699,Z1879,Z1879⟩,⟨Z2683,Z6600,Z2683,Z2683⟩,⟨Z3715,(R Z7092 u74 74),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R (R Z7134 u28 28) u74 74),(R u65 Z22 65)⟩,⟨Z1088,(R (R Z5035 u63 63) u127 127),Z7832,Z1088⟩,⟨(R u104 Z1951 104),(R (R Z5724 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2723,(R (R Z6713 u68 68) u74 74),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z306 7),Z4246,(R Z7261 u75 75),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5276 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2161,(R (R Z5836 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u57 Z2939 57),(R Z6789 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,(R Z4576 u117 117),Z7486,Z609⟩,⟨(R Z1604 u127 127),(R (R Z5502 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2358 62),(R Z6112 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3197 126),(R Z6878 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4934,(R Z7651 u28 28),(R u1 Z817 1)⟩,⟨Z1773,(R Z5613 u117 117),Z1773,Z1773⟩,⟨Z2602,Z6420,Z2602,Z2602⟩,⟨Z3524,Z7007,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7167 u74 74),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),Z5214,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R (R (R Z6731 u68 68) u74 74) u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,Z7301,(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R (R Z5306 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2217,(R (R Z5868 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u121 Z2962 121),(R Z6810 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z657,Z4614,Z7520,Z657⟩,⟨Z1650,(R Z5523 u93 93),Z1650,Z1650⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6200 u75 75),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3322,(R Z6897 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z897,(R Z4969 u93 93),Z7703,Z897⟩,⟨Z1817,(R (R Z5652 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2645,Z6492,Z2645,Z2645⟩,⟨Z3613,(R (R Z7049 u74 74) u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4064,(R Z7194 u75 75),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1167 71),Z5235,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5776,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z2850 u63 63),(R (R Z6748 u68 68) u75 75),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4430,Z7331,(R u1 Z392 1)⟩,⟨(R u90 Z1421 90),Z5434,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2256,(R Z5972 u68 68),Z2256,Z2256⟩,⟨(R u121 Z3058 121),(R Z6830 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4692 u63 63) u127 127),Z7577,(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5551 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6264,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3382,Z6928,Z3382,Z3382⟩⟩,⟨⟨(R Z968 u84 84),Z4991,(R Z7747 u28 28),(R Z968 u84 84)⟩,⟨Z1846,Z5678,Z1846,Z1846⟩,⟨Z2669,(R Z6548 u28 28),Z2669,Z2669⟩,⟨Z3658,(R Z7070 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z265,Z4116,(R Z7225 u75 75),Z265⟩,⟨Z1202,(R Z5254 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R (R Z5795 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2907 104),(R Z6767 u68 68),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u12 Z550 12),Z4502,(R Z7445 u28 28),(R u12 Z550 12)⟩,⟨(R u62 Z1520 62),Z5468,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2297,Z6040,Z2297,Z2297⟩,⟨(R Z3118 u122 122),(R Z6853 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z754 u75 75),Z4724,Z7602,(R Z754 u75 75)⟩,⟨Z1749,Z5588,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6336,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3447,Z6962,Z3447,Z3447⟩⟩,⟨⟨Z1023,Z5010,Z7786,Z1023⟩,⟨Z1894,(R Z5703 u117 117),Z1894,Z1894⟩,⟨Z2693,Z6624,Z2693,Z2693⟩,⟨Z3750,(R Z7100 u74 74),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7144 u74 74),(R u65 Z26 65)⟩,⟨Z1103,Z5048,Z7849,Z1103⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨Z2735,(R Z6717 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4319,(R Z7270 u75 75),(R u71 Z319 71)⟩,⟨(R u90 Z1316 90),Z5283,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2183 u122 122),Z5855,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2943 57),(R Z6795 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z623,Z4584,Z7492,Z623⟩,⟨Z1609,(R (R Z5507 u63 63) u127 127),Z1609,Z1609⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z6132 u28 28) u74 74),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨(R u126 Z3207 126),(R Z6882 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4954,Z7665,(R u65 Z843 65)⟩,⟨Z1791,Z5620,Z1791,Z1791⟩,⟨(R Z2610 u122 122),Z6440,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3534,Z7025,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7172 u74 74),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z5219,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5753,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2812 126),(R (R Z6735 u68 68) u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4369 u93 93),Z7308,(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),Z5310,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2236,(R (R Z5872 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6816 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z666,Z4628,Z7537,Z666⟩,⟨(R Z1655 u94 94),(R Z5530 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u112 Z2429 112),(R Z6220 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,(R Z6904 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z909,(R Z4976 u93 93),Z7710,Z909⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨Z2655,Z6504,Z2655,Z2655⟩,⟨Z3617,(R Z7054 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z4076,(R Z7200 u75 75),Z194⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5780,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6752 u68 68) u75 75),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4456 u117 117),Z7367,(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5445,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2269 112),(R Z5988 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3071,(R Z6837 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4702,Z7584,(R u7 Z716 7)⟩,⟨Z1706,(R (R Z5562 u93 93) u117 117),Z1706,Z1706⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6284,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3388,(R Z6936 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z974 20),Z4996,(R Z7753 u28 28),(R u20 Z974 20)⟩,⟨Z1852,(R Z5683 u117 117),Z1852,Z1852⟩,⟨(R u20 Z2673 20),(R Z6568 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3670,(R Z7074 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z270,Z4201,(R (R Z7238 u28 28) u75 75),Z270⟩,⟨Z1223,Z5259,Z1223,Z1223⟩,⟨(R u121 Z2121 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,(R Z6772 u68 68),Z2911,Z2911⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4512 u63 63) u127 127),(R Z7452 u28 28),(R u12 Z557 12)⟩,⟨Z1556,Z5475,Z1556,Z1556⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3124,(R Z6857 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4730 u63 63) u127 127),Z7614,(R u12 Z775 12)⟩,⟨Z1754,Z5595,Z1754,Z1754⟩,⟨Z2581,Z6352,Z2581,Z2581⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩,⟨⟨Z1044,Z5015,Z7799,Z1044⟩,⟨Z1919,(R (R Z5707 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2698,Z6644,Z2698,Z2698⟩,⟨Z3757,(R Z7105 u74 74),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7119 u74 74),(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5020 u63 63) u127 127),Z7817,(R (R Z1073 u93 93) u117 117)⟩,⟨Z1924,(R Z5713 u117 117),Z1924,Z1924⟩,⟨Z2709,Z6668,Z2709,Z2709⟩⟩,⟨⟨Z293,Z4218,(R (R Z7249 u28 28) u75 75),Z293⟩,⟨(R Z1231 u84 84),Z5266,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2131,(R (R Z5815 u63 63) u127 127),Z2131,Z2131⟩,⟨Z2917,(R Z6780 u68 68),Z2917,Z2917⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4540 u117 117),Z7464,(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1579 u63 63),(R Z5484 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨(R u62 Z3181 62),(R Z6863 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z798,Z4925,Z7636,Z798⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨Z2587,Z6380,Z2587,Z2587⟩,⟨Z3505,Z6983,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7152 u74 74),(R u65 Z31 65)⟩,⟨Z1115,(R (R Z5055 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u104 Z1966 104),Z5741,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2774 62),(R Z6722 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,Z7293,(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5291 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u121 Z2955 121),(R Z6802 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4598,Z7501,(R Z649 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5513 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6172 u75 75),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z6887 u74 74),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4960,(R Z7688 u28 28),(R u65 Z853 65)⟩,⟨Z1803,Z5638,Z1803,Z1803⟩,⟨Z2620,Z6460,Z2620,Z2620⟩,⟨Z3589,(R (R Z7040 u74 74) u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7179 u75 75),Z88⟩,⟨(R u7 Z1146 7),(R Z5225 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R (R Z5760 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2821 u117 117),(R (R Z6740 u68 68) u74 74),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4400 u93 93),(R Z7322 u28 28),(R u71 Z362 71)⟩,⟨Z1376,(R Z5421 u93 93),Z1376,Z1376⟩,⟨(R Z2241 u75 75),(R (R Z5957 u68 68) u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u57 Z3022 57),(R Z6821 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z680,(R (R Z4648 u63 63) u127 127),Z7567,Z680⟩,⟨(R u1 Z1666 1),(R Z5539 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2484 112),Z6240,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R u20 Z926 20),Z4981,Z7729,(R u20 Z926 20)⟩,⟨Z1833,Z5664,Z1833,Z1833⟩,⟨Z2662,Z6527,Z2662,Z2662⟩,⟨Z3635,(R Z7060 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4092,(R Z7213 u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1193 20),Z5245,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5786,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z2878,(R (R Z6757 u68 68) u75 75),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z494 12),Z4478,Z7402,(R u12 Z494 12)⟩,⟨Z1470,(R (R Z5453 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2276,(R Z6008 u68 68),Z2276,Z2276⟩,⟨Z3104,(R (R Z6844 u28 28) u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z725 7),(R Z4710 u117 117),(R Z7593 u28 28),(R u7 Z725 7)⟩,⟨Z1729,(R (R Z5577 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z6304,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3428,Z6942,Z3428,Z3428⟩⟩,⟨⟨(R u20 Z983 20),Z5002,Z7769,(R u20 Z983 20)⟩,⟨Z1871,Z5695,Z1871,Z1871⟩,⟨(R u20 Z2679 20),Z6592,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3710,(R Z7080 u74 74),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R Z7126 u74 74),(R u65 Z19 65)⟩,⟨Z1077,(R Z5032 u117 117),Z7828,Z1077⟩,⟨Z1942,Z5719,Z1942,Z1942⟩,⟨(R Z2717 u84 84),Z6700,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z297,(R Z4240 u117 117),(R (R Z7255 u28 28) u75 75),Z297⟩,⟨Z1235,(R Z5273 u117 117),Z1235,Z1235⟩,⟨Z2157,(R Z5828 u117 117),Z2157,Z2157⟩,⟨(R u104 Z2924 104),(R Z6785 u68 68),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z602,Z4554,Z7472,Z602⟩,⟨(R (R Z1601 u93 93) u127 127),Z5496,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2348,(R (R Z6103 u74 74) u75 75),Z2348,Z2348⟩,⟨(R u62 Z3193 62),(R Z6870 u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z805 u76 76),Z4931,(R Z7645 u28 28),(R Z805 u76 76)⟩,⟨Z1763,Z5608,Z1763,Z1763⟩,⟨Z2596,Z6408,Z2596,Z2596⟩,⟨Z3515,(R Z6994 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7160 u74 74),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),Z5210,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,(R (R Z5746 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2783 62),(R Z6728 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4356 u117 117),Z7298,(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5302 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2207,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u121 Z2959 121),(R Z6807 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z653,(R Z4608 u117 117),Z7513,Z653⟩,⟨Z1640,(R Z5518 u93 93),Z1640,Z1640⟩,⟨(R u126 Z2394 126),(R Z6188 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z6892 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z864,(R (R Z4965 u63 63) u127 127),(R Z7695 u28 28),Z864⟩,⟨Z1814,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1814,Z1814⟩,⟨Z2635,Z6480,Z2635,Z2635⟩,⟨Z3609,(R (R Z7044 u74 74) u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R Z7191 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5232 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R (R Z5767 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2829,(R (R Z6745 u68 68) u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4416 u93 93),Z7326,(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1391 u75 75),(R Z5429 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u12 Z2246 12),(R (R Z5964 u68 68) u75 75),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3046 121),(R Z6826 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4684,Z7572,(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6252,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩,⟨⟨(R Z964 u84 84),Z4988,(R Z7741 u28 28),(R Z964 u84 84)⟩,⟨Z1842,Z5670,Z1842,Z1842⟩,⟨Z2666,(R Z6533 u28 28),Z2666,Z2666⟩,⟨Z3651,(R Z7067 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z4110,(R Z7218 u75 75),Z247⟩,⟨(R u20 Z1199 20),Z5249,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2089 57),(R Z5792 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2903 u40 40) u64 64),(R (R Z6762 u68 68) u75 75),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨Z519,Z4492,Z7421,Z519⟩,⟨(R u62 Z1510 62),Z5459,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u112 Z2285 112),(R Z6028 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3115,(R Z6849 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7598,(R u71 Z745 71)⟩,⟨Z1743,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6320,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3443,Z6959,Z3443,Z3443⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5007,Z7778,(R (R u20 Z994 20) u28 28)⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨(R u20 Z2684 20),Z6604,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3716,(R Z7095 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7137 u74 74),(R u65 Z23 65)⟩,⟨Z1098,(R Z5043 u117 117),Z7837,Z1098⟩,⟨(R u104 Z1953 104),Z5726,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2729,(R (R Z6714 u68 68) u75 75),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R Z7262 u75 75),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5277,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2162,(R (R Z5837 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u57 Z2940 57),(R Z6791 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,Z4578,Z7489,Z615⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5503 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2365 62),(R Z6120 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3198 126),(R Z6879 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4935,Z7652,(R u1 Z823 1)⟩,⟨Z1787,Z5614,Z1787,Z1787⟩,⟨Z2605,Z6424,Z2605,Z2605⟩,⟨Z3525,Z7008,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z7168 u74 74),(R u1 Z40 1)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),(R (R Z6732 u68 68) u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4364,Z7303,(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5307 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2220,(R Z5869 u117 117),Z2220,Z2220⟩,⟨(R u121 Z2963 121),(R Z6811 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z663,Z4616,Z7521,Z663⟩,⟨Z1651,(R Z5524 u93 93),Z1651,Z1651⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6204 u75 75),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3324,(R Z6901 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R u90 Z899 90),(R Z4973 u93 93),Z7704,(R u90 Z899 90)⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨Z2646,(R Z6495 u28 28),Z2646,Z2646⟩,⟨Z3614,(R (R Z7050 u74 74) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4068 u93 93),(R Z7195 u75 75),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1169 71),Z5236,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5777,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z2857,(R (R Z6749 u68 68) u75 75),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z398 1),Z4434,Z7332,(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),Z5440,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2257 12),(R Z5976 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u121 Z3059 121),(R Z6831 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4696 u117 117),(R Z7578 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5556 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6268,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3384,Z6932,Z3384,Z3384⟩⟩,⟨⟨Z969,Z4992,(R Z7748 u28 28),Z969⟩,⟨Z1847,(R (R Z5679 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u20 Z2670 20),(R Z6556 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3663,(R Z7071 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4120 u63 63) u127 127),(R Z7227 u75 75),Z267⟩,⟨Z1210,Z5255,Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z5803 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2908,(R Z6768 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u12 Z551 12),Z4506,(R Z7446 u28 28),(R u12 Z551 12)⟩,⟨Z1553,(R Z5469 u117 117),Z1553,Z1553⟩,⟨Z2299,Z6044,Z2299,Z2299⟩,⟨(R Z3119 u122 122),(R Z6854 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z758,(R (R Z4726 u63 63) u127 127),Z7603,Z758⟩,⟨Z1750,Z5589,Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z6340,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3451,Z6964,Z3451,Z3451⟩⟩,⟨⟨Z1032,(R (R Z5011 u63 63) u127 127),Z7792,Z1032⟩,⟨Z1895,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1895,Z1895⟩,⟨Z2694,Z6628,Z2694,Z2694⟩,⟨Z3753,(R Z7101 u74 74),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7145 u74 74),(R u65 Z27 65)⟩,⟨Z1105,(R (R Z5050 u63 63) u127 127),Z7851,Z1105⟩,⟨(R u104 Z1961 104),(R (R Z5731 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2740,(R Z6718 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),Z4322,(R Z7274 u75 75),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5284 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z5856 u63 63) u127 127),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2945 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z625,(R (R Z4586 u63 63) u127 127),Z7494,Z625⟩,⟨Z1614,(R (R Z5508 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2380 126),(R Z6136 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6883 u68 68),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4955,Z7669,(R u65 Z845 65)⟩,⟨Z1793,Z5622,Z1793,Z1793⟩,⟨(R Z2611 u122 122),Z6444,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3572,Z7032,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7173 u75 75),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5755,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2813 126),(R (R Z6736 u68 68) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4372 u93 93),Z7309,(R u7 Z337 7)⟩,⟨Z1368,(R (R Z5311 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2237 u75 75),Z5902,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6817 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z667,Z4632,Z7538,Z667⟩,⟨(R Z1656 u94 94),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u112 Z2432 112),(R Z6224 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,(R Z6905 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z910 90),(R Z4977 u93 93),Z7714,(R u90 Z910 90)⟩,⟨Z1826,(R Z5659 u117 117),Z1826,Z1826⟩,⟨Z2658,Z6508,Z2658,Z2658⟩,⟨Z3618,(R Z7055 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4080,(R Z7202 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5241,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R Z5782 u63 63) u127 127),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R Z2874 u117 117),(R (R Z6753 u68 68) u75 75),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z4464,Z7375,(R (R Z436 u74 74) u75 75)⟩,⟨Z1449,Z5446,Z1449,Z1449⟩,⟨Z2270,(R (R Z5992 u28 28) u68 68),Z2270,Z2270⟩,⟨(R Z3092 u64 64),(R Z6838 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4704,Z7586,(R u7 Z719 7)⟩,⟨Z1712,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨(R u112 Z2503 112),Z6288,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3390,Z6937,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z976 20),Z4997,(R Z7757 u28 28),(R u20 Z976 20)⟩,⟨(R u104 Z1855 104),Z5685,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u20 Z2675 20),Z6572,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3675,(R Z7075 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z271,Z4203,(R Z7244 u75 75),Z271⟩,⟨Z1224,Z5260,Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z5811 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2912 104),(R Z6773 u68 68),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u12 Z559 12),Z4516,Z7453,(R u12 Z559 12)⟩,⟨Z1564,Z5476,Z1564,Z1564⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6859 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4732 u63 63) u127 127),Z7628,(R Z782 u48 48)⟩,⟨Z1755,Z5596,Z1755,Z1755⟩,⟨Z2582,Z6356,Z2582,Z2582⟩,⟨Z3469,(R Z6972 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z1046,Z5016,Z7801,Z1046⟩,⟨(R Z1920 u117 117),Z5708,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,Z6648,Z2700,Z2700⟩,⟨Z3763,(R Z7107 u74 74),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37284 ok37284)
