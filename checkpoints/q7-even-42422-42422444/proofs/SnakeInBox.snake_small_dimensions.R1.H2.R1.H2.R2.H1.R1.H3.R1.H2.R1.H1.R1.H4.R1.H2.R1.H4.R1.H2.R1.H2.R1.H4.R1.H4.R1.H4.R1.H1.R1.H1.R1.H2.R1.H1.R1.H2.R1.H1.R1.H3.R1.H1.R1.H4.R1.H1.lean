import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 8559982887014198624278) (lf 57349)) (node (lf 15369347237) (lf 109958276907032) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 918828887755554860) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024039) (lf 1026943867859796064) (lf 6913024039) (lf 6913024039))) (node (node (lf 109960357789828) (lf 3187075) (lf 1044931877552914464) (lf 109960357789828)) (node (lf 3154468903) (lf 819740900128636956) (lf 3154468903) (lf 3154468903)) (node (lf 51132727140427) (lf 9150539923744552026166) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584178255) (lf 1130507970141470742) (lf 7584178255) (lf 7584178255))) (node (node (lf 14026940557) (lf 819749699509993516) (lf 891820490707484740) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 102266124582956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008921229322190992) (lf 954868681635692608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130745) (lf 1130517867491098672) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280076) (lf 9329000538) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221944865) (lf 14227783764) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305037) (lf 1008918473831350348) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 999900281473581064) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3391829) (lf 7305703369191469744150) (lf 1597573)) (node (lf 1400875) (lf 123151745499160) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1116987273641639980) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 137998105485324) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 94560952975371) (lf 1044957166320730144) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 864776896402423836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301325) (lf 1026920777712959542) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722695761) (lf 1130511268944838682) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474323) (lf 837769590141796363) (lf 8560172060188781084734) (lf 14295474323)) (node (lf 11584834534455803985946) (lf 12214517814) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1531287650685304900) (lf 1035933474525855808) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140754267504860) (lf 1130514570432561222) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6375858207) (lf 10469212184) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 15435874394) (lf 5570601027) (lf 5570601027)) (node (lf 14966964382) (lf 1008922871206723668) (lf 14966964382) (lf 14966964382)) (node (lf 3244321) (lf 5682272791614206427148) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 8560226081394077073430) (lf 2483134469)) (node (lf 1417261) (lf 136347495825432) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7379535399074901999670) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 1130494775062216712) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385035) (lf 85769423388683) (lf 7674728331454972461094) (lf 385035)) (node (lf 1466531) (lf 9150503880653881835548) (lf 1466531) (lf 1466531)) (node (lf 6375989319) (lf 864793390553235514) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1130494776941264932) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 1116994971498381370) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009373) (lf 12483117114) (lf 4094009373) (lf 4094009373)) (node (lf 16711852233) (lf 109958277021768) (lf 16711852233) (lf 16711852233)) (node (lf 3260675) (lf 8559919828922833928200) (lf 3260675) (lf 3260675))) (node (node (lf 87045020344130017658339344) (lf 13690830872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505150531) (lf 917610) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 125351037190230) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8560027917512914272268) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3285391) (lf 7010528444612839030810) (lf 581639)) (node (lf 130303739125925) (lf 6715389547731715719196) (lf 130303739125925) (lf 130303739125925)) (node (lf 50032947060803) (lf 864791191529979958) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194667) (lf 1130496974353940492) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695903) (lf 14227767307) (lf 855785096081817648) (lf 1695903)) (node (lf 11437512784544503578662) (lf 85769423896604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 62127843418129) (lf 102261695660090) (lf 62127843418129) (lf 62127843418129)) (node (lf 974951) (lf 1130517866820010022) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 112157702848523) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 13422477384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765570287955624935450) (lf 954875277229064268) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293449) (lf 8560027915313891016712) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 94565516541976) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 837764096207568940) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425509) (lf 136347495776342) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 936849886958714892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 999881586956828694) (lf 548869)) (node (lf 1368103) (lf 112157300195352) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 918828889500385324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 123152819372128) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 106507) (lf 3416479) (lf 111063023042592) (lf 106507)) (node (lf 385063) (lf 819740901605031964) (lf 385063) (lf 385063)) (node (lf 44535388872717) (lf 100063075024950) (lf 44535388872717) (lf 44535388872717)) (node (lf 925775) (lf 1130514567211335702) (lf 925775) (lf 925775))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1044942878038360132) (lf 1204243)) (node (lf 16711688377) (lf 11543429164) (lf 16711688377) (lf 16711688377)) (node (lf 5839167571) (lf 105560633163840) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315186360) (lf 138002266783818) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832345229) (lf 123154362876000) (lf 14832345229) (lf 14832345229)) (node (lf 1441187618913386528) (lf 126458065109076) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 1026932872743518284) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7674701293364533772296) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3359063) (lf 882806692101259286) (lf 1597575)) (node (lf 58827831861283) (lf 1026943867054456856) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729796874309) (lf 8412724198492798189612) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 137999850315814) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 123151744958475) (lf 7674737337554715590692) (lf 95118293049477)) (node (lf 106114751783085) (lf 864776897878818844) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 1035927977370370102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 1130525562596212762) (lf 974965) (lf 974965))) (node (node (lf 1745053) (lf 100061598367755) (lf 7674737355146901635140) (lf 1745053)) (node (lf 105015911276699) (lf 12214681654) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745107) (lf 1116998268758130752) (lf 1745107) (lf 1745107)) (node (lf 778303) (lf 1130517869235929162) (lf 778303) (lf 778303))) (node (node (lf 12819095703) (lf 900805692213133336) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 125359358771296) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401457348688) (lf 1117009263874228308) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227941) (lf 8559964867118130970636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122437) (lf 3539297) (lf 909811792090497050) (lf 1122437)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 8412553067204515938358) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080077512) (lf 1130507969201946632) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 8560226090190170095654) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 9150539909450900865052) (lf 12282388627) (lf 12282388627)) (node (lf 14027448519) (lf 8486421110491804434490) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 1130507971080994852) (lf 1859795) (lf 1859795))) (node (node (lf 86871553228934) (lf 1008911876090232843) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244527) (lf 112163071557696) (lf 35738356244527) (lf 35738356244527)) (node (lf 16644735176) (lf 109958679707720) (lf 16644735176) (lf 16644735176)) (node (lf 3326211) (lf 7674521149379438624776) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 15033171992) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 7084369473998944649260) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 136347495645270) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7010528436916257636364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3539313) (lf 909828290133966874) (lf 1630343)) (node (lf 130304007577741) (lf 7527046286976412385308) (lf 130304007577741) (lf 130304007577741)) (node (lf 99739700883462732043010058) (lf 900819988549009462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194661) (lf 1130511268005314572) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140957193) (lf 15033171979) (lf 1044936280431722544) (lf 1140957193)) (node (lf 105015777091751) (lf 1008892085552283676) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553901283135817486237712) (lf 9150593969139103825978) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 138001058709546) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897477251082) (lf 116555346771979) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 13422641224) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321755) (lf 954875278705459276) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 7674593206973476683784) (lf 3244301) (lf 3244301))) (node (node (lf 15235113123) (lf 1026922976333217816) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 7822284272944942678060) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 123152416637018) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 7674728317161321299980) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 8560027923010472411158) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1026937269984591896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927851487757353094) (lf 954857686116761644) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608413863) (lf 9150621013826612281444) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155211) (lf 3539325) (lf 882809985133166624) (lf 1155211)) (node (lf 12819243183) (lf 8412553052910864777244) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301387) (lf 1035927976699183158) (lf 121510062301387) (lf 121510062301387)) (node (lf 876623) (lf 137999044313114) (lf 876623) (lf 876623))) (node (node (lf 1269907) (lf 94567328858156) (lf 936859785516154954) (lf 1269907)) (node (lf 34638710399003) (lf 11543593004) (lf 34638710399003) (lf 34638710399003)) (node (lf 102157552558725185994768402) (lf 105560633196608) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 761917) (lf 1130511271360757822) (lf 761917) (lf 761917))) (node (node (lf 2214846487) (lf 125351439925259) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 737366) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376087639) (lf 112157703094348) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 7674728314962298044424) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1044936278686892054) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1117015860944044056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101532530700077023300) (lf 1026915280557473836) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66528037642341) (lf 138002266234954) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 819740897712504843) (lf 855785095410728998) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 900805694495195164) (lf 97318457409680) (lf 97318457409680)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 138000520839200) (lf 974931) (lf 974931))) (node (node (lf 30238247673875) (lf 100063074762763) (lf 8560226106682844512324) (lf 30238247673875)) (node (lf 1126004372998078618) (lf 109963645616186) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 47834326425623) (lf 918844282260521032) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 1130531064717836382) (lf 17248821441) (lf 17248821441))) (node (node (lf 35736342749209) (lf 85769020735512) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235326147) (lf 136354475212896) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 1026937270790029396) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 828747003226963980) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 6272631660065350516762) (lf 11074117765)) (node (lf 59926672416805) (lf 10469687324) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 9150422830154240180278) (lf 13490495625) (lf 13490495625)) (node (lf 59930565173291) (lf 1130517864806744072) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695889) (lf 12482723847) (lf 909828291207708714) (lf 1695889)) (node (lf 1466533) (lf 1035913683047989276) (lf 1466533) (lf 1466533)) (node (lf 14966972615) (lf 8486457139288823463994) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 1130525563267301412) (lf 991349) (lf 991349))) (node (node (lf 18143619768329) (lf 105560632983563) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592311) (lf 123158187999296) (lf 4362592311) (lf 4362592311)) (node (lf 52233044189211) (lf 1026930673720262728) (lf 52233044189211) (lf 52233044189211)) (node (lf 3482023) (lf 882780298318970888) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 16643981336) (lf 3422871587) (lf 3422871587)) (node (lf 97926681079912863791333380) (lf 9150404810258172526636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 123152819290198) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 828759097855049740) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 7674737332057157451802) (lf 40133852274697)) (node (lf 1062946280693907596) (lf 8264916049926136627228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 113813212455107) (lf 8486421108292781178934) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 1130525561656688652) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731785) (lf 1106026) (lf 8560172052492199690288) (lf 2214731785)) (node (lf 105015642841255) (lf 1026906484464451612) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573325) (lf 1035930175990972474) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 711654513434574986) (lf 123151745466379) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144299327662) (lf 13690912844) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510321749) (lf 112157702930508) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 7231916385199915925512) (lf 3162383) (lf 3162383))) (node (node (lf 55528357404677) (lf 1026926274868150296) (lf 55528357404677) (lf 55528357404677)) (node (lf 7822338331541218279556) (lf 8412580083304722071596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040484) (lf 125351842578522) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178821) (lf 8560181039900245147660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 828755799991205910) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 6040502296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 1008900880974135340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108013067185963174) (lf 126451354255462) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1155085) (lf 3441023) (lf 1044942872669356064) (lf 1155085)) (node (lf 855780697969082534) (lf 9150422815860589019164) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 130305886871693) (lf 8412724203990356328502) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194609) (lf 1130496975293464602) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161207443) (lf 94567328989228) (lf 1044949475108126800) (lf 14161207443)) (node (lf 34638576050203) (lf 105565330604086) (lf 34638576050203) (lf 34638576050203)) (node (lf 1744981) (lf 1008911877164236864) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 1130525565012131902) (lf 2056413) (lf 2056413))) (node (node (lf 4228112411) (lf 7517061131) (lf 4228112411) (lf 4228112411)) (node (lf 140750441873584) (lf 868438) (lf 140750441873584) (lf 140750441873584)) (node (lf 123160269275294) (lf 1026937269984608340) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 7674755336560062316552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3539291) (lf 7674728322658879438870) (lf 1089541)) (node (lf 783720904639398026) (lf 126450951569432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490512069) (lf 94565517049900) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004680) (lf 1130485978969063432) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7527046286980775231620) (lf 85771235835932) (lf 936849888703545382) (lf 7527046286980775231620)) (node (lf 1466419) (lf 918820091930968092) (lf 1466419) (lf 1466419)) (node (lf 663631) (lf 864793389076840506) (lf 663631) (lf 663631)) (node (lf 13651122103079349665842) (lf 138001997414432) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 47832447000599) (lf 102261695397895) (lf 8560226107782356140102) (lf 47832447000599)) (node (lf 4094124077) (lf 12482986042) (lf 4094124077) (lf 4094124077)) (node (lf 12618104419007622332438) (lf 9150539933640156676168) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 7231754255613330292744) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293661) (lf 12214255640) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 136354743648356) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 116555749605460) (lf 15101305041) (lf 15101305041)) (node (lf 3244331) (lf 8191048000041778364428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 7010510430214329516058) (lf 13221798021)) (node (lf 97318390292645) (lf 126454307012636) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 864791190053584950) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 1130488178260787212) (lf 7181262891) (lf 7181262891))) (node (node (lf 1302663) (lf 12886040640) (lf 7453340383171314171946) (lf 1302663)) (node (lf 34638307680295) (lf 1008892084881145884) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412361) (lf 1026922976333447226) (lf 53331750412361) (lf 53331750412361)) (node (lf 991351) (lf 1130507971215212582) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 112159514902604) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 12885819456) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 9150620998433449492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 6125057697579801018376) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 94563771711512) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 837764094731173932) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280612) (lf 1117018059967332438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 8560081960708442816524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 1044925280483049504) (lf 9740205143287027277830)) (node (lf 3288719403) (lf 774704905331245084) (lf 3288719403) (lf 3288719403)) (node (lf 112163810721930) (lf 8265096208204882935862) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 1130494776001740822) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 1138800) (lf 8560226095687728234544) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 85769424027676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556881) (lf 900825486107148352) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 1130507971886301232) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1286173) (lf 123154631229530) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 126457528238156) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 112157300310092) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 855785093397463048) (lf 3293455) (lf 3293455))) (node (node (lf 11611185315) (lf 1116998268757737496) (lf 11611185315) (lf 11611185315)) (node (lf 47833655337027) (lf 900814489514475564) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892455) (lf 7517061210) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 6272586621870053474326) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 101165136347158) (lf 90117)) (node (lf 125905692565637) (lf 109958679560216) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 918828888023990316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 9150612004428334268512) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960827576454) (lf 3219847) (lf 104465953177632) (lf 109960827576454)) (node (lf 4228243499) (lf 8412535038512355262492) (lf 4228243499) (lf 4228243499)) (node (lf 59928820162635) (lf 1026920777310191670) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584178223) (lf 1130511268676403222) (lf 7584178223) (lf 7584178223))) (node (node (lf 11879456905) (lf 837764092583575563) (lf 909834889216999492) (lf 11879456905)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 1008921229322158224) (lf 105559156768832) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018089) (lf 1130525564072607792) (lf 17249018089) (lf 17249018089))) (node (node (lf 10478164998020038606860) (lf 7516930059) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702576) (lf 14227816532) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 1008918474234003532) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 1044936277747367944) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3424597) (lf 7674638250666331865110) (lf 1138823)) (node (lf 58827026571307) (lf 7114276888) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874311) (lf 1008900880974168108) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 137998776573974) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098442) (lf 94567328481304) (lf 828753601907441700) (lf 81000834017453136398098442)) (node (lf 11216124826914795126800) (lf 8412580074508629049372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323533) (lf 1026920778115612726) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695729) (lf 1130512368456482842) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1745043) (lf 864791188308672523) (lf 7674737351848366751806) (lf 1745043)) (node (lf 11584825526706189451290) (lf 123157516910646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1531287651155091524) (lf 1035933474928508992) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 974943) (lf 1130517868967493702) (lf 974943) (lf 974943))) (node (node (lf 10671579287) (lf 774704900767711256) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 868442) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1026937269984641108) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7231799293808627335180) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 792718200034033690) (lf 4630618117)) (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 7822257256844736544822) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093924) (lf 1130496974085505032) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385055) (lf 85771236016156) (lf 8560172046994641551398) (lf 385055)) (node (lf 1466515) (lf 954848888949997596) (lf 1466515) (lf 1466515)) (node (lf 647239) (lf 9150449853951027707962) (lf 647239) (lf 647239)) (node (lf 2056419) (lf 1130496975964553252) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279848181766) (lf 954868679756480523) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11658630518499585654812) (lf 12483166266) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16711950537) (lf 109958679674952) (lf 16711950537) (lf 16711950537)) (node (lf 3285391) (lf 828744803935240200) (lf 3285391) (lf 3285391))) (node (node (lf 87046200935750735069642768) (lf 14227767320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412161093) (lf 16643981418) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 126450683035734) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3408241) (lf 7453250302382673575962) (lf 1122439)) (node (lf 130303739125901) (lf 6862963500321660567580) (lf 130303739125901) (lf 130303739125901)) (node (lf 58829979623499) (lf 9150449851752004452406) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 1130500272888872972) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695919) (lf 704523) (lf 882806693846089776) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1116978477548650524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62128917192777) (lf 102262098313274) (lf 62128917192777) (lf 62128917192777)) (node (lf 974935) (lf 1130525563401519142) (lf 974935) (lf 974935))) (node (node (lf 50031738707987) (lf 1117004867103031372) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405495) (lf 13422510152) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765561280206010400794) (lf 8265096220299510841420) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326217) (lf 828753600028393480) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 837769590141796376) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 9150422824656682041388) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497681061) (lf 136347495825494) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375425) (lf 1044936278015803404) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286727) (lf 3244363) (lf 1044917583901622294) (lf 286727)) (node (lf 10846928735012479320070) (lf 112157702848536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 9150503889449974857772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 1117015860944126048) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 221195) (lf 3441021) (lf 114361557975072) (lf 221195)) (node (lf 516143) (lf 9150404801462079504412) (lf 516143) (lf 516143)) (node (lf 100344827939109294114947084) (lf 1116992771199778870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925743) (lf 1130517865746268182) (lf 925743) (lf 925743))) (node (node (lf 1812127763) (lf 94563771711499) (lf 936857586492899398) (lf 1812127763)) (node (lf 136352328261814) (lf 123156845821996) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107603027) (lf 1008911876090445888) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 138002669437008) (lf 2056379) (lf 2056379))) (node (node (lf 120956816408716) (lf 123152416636939) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691389105) (lf 14227947604) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 9150611993433217990732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 8560145008904202862600) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3424599) (lf 891813891356016662) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1035951066443415576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1008900881645305900) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 138000118751274) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 10469212171) (lf 828755801064947750) (lf 112710479093893)) (node (lf 106114751766673) (lf 9150449837458353291292) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 100063075188790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 137999715434528) (lf 958563) (lf 958563))) (node (node (lf 1745029) (lf 100064886997046) (lf 8560181070686570725444) (lf 1745029)) (node (lf 105015911211163) (lf 12214730806) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295916741) (lf 7822338331533634011208) (lf 14295916741) (lf 14295916741)) (node (lf 210014640521278) (lf 1130525565817438282) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14966579351) (lf 85767946993688) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 126458870415456) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348640) (lf 1008922871877861460) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162407) (lf 6051225687487578062860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 936833390257373210) (lf 11074084997)) (node (lf 59926403964941) (lf 109961632350236) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399365) (lf 8486340043499488362550) (lf 14027399365) (lf 14027399365)) (node (lf 7315742795) (lf 1130511267736879112) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187979) (lf 11543863340) (lf 8560289140584953397286) (lf 1187979)) (node (lf 12550824099) (lf 85767947468828) (lf 12550824099) (lf 12550824099)) (node (lf 14966989007) (lf 918836585679126586) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 1130511269615927332) (lf 1859763) (lf 1859763))) (node (node (lf 100065692762246) (lf 1026926274868150283) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592315) (lf 116561118134336) (lf 4362592315) (lf 4362592315)) (node (lf 16644833480) (lf 1008916274808094792) (lf 16644833480) (lf 16644833480)) (node (lf 3350935) (lf 7231817306008113594376) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 15301640216) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8412535047308448284716) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1026943867054456918) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7453250294686092181516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1044936278955327514) (lf 1122313)) (node (lf 130303739076749) (lf 7822194192156302082076) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 1130512367516958732) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 15301959780) (lf 7453340386469849055280) (lf 2214731789)) (node (lf 105015777091735) (lf 1008892085954936860) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901350691461298487312) (lf 1026922976736215098) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 1130507971483648042) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 116555749425163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 13422690376) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869909) (lf 9150539935839179931724) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 8560036922513145774088) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 102262098051096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 864785692227010604) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 123152819290202) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 8560172032700990390284) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 828753600967917590) (lf 286739)) (node (lf 127005875298467) (lf 116555346771992) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 954857686519414828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 125351842627684) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3359103) (lf 1044939574134423584) (lf 1269899)) (node (lf 11745452199) (lf 8486340029205837201436) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323595) (lf 100062672404534) (lf 130306155323595) (lf 130306155323595)) (node (lf 876591) (lf 1130493676758532122) (lf 876591) (lf 876591))) (node (node (lf 1466515) (lf 1008900880973791243) (lf 999910180299456586) (lf 1466515)) (node (lf 33539064422427) (lf 11543642156) (lf 33539064422427) (lf 33539064422427)) (node (lf 14295916739) (lf 8412724209487914467392) (lf 14295916739) (lf 14295916739)) (node (lf 1711431637323710524) (lf 1130512370872401982) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 4228128799) (lf 125353654567012) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 15033172054) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376087583) (lf 1117004865827848268) (lf 6376087583) (lf 6376087583)) (node (lf 3293467) (lf 8560172030501967134728) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3440987) (lf 8560145016600784257046) (lf 1597587)) (node (lf 102816082665643) (lf 125351439925272) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532530700077023240) (lf 9150611975841031946284) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129454227529) (lf 138002668888144) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7526974222789667537028) (lf 819740903416971292) (lf 882806693175001126) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 900805694897848348) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465227) (lf 7527136375461634375738) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 16845832224) (lf 811091) (lf 811091))) (node (node (lf 47830433718291) (lf 864793387331960843) (lf 8560289157077627813956) (lf 47830433718291)) (node (lf 1126004372998013082) (lf 112162668904506) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232641372183) (lf 9150503904843137646664) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303889002688) (lf 630578716770140168) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 53328528793625) (lf 85769423388696) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 9150611997831264501844) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 7010456379322219577356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 6493992588950267789338) (lf 13221601413)) (node (lf 33538124849165) (lf 10469720092) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 7379562420672666271798) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564976683) (lf 1130525561388253192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302667) (lf 12482723851) (lf 936849888971980842) (lf 1302667)) (node (lf 1515685) (lf 85769021210652) (lf 1515685) (lf 1515685)) (node (lf 999913480378728646) (lf 954865382698156090) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 958565) (lf 1130496976098770982) (lf 958565) (lf 958565))) (node (node (lf 153933775577110) (lf 109960491778120) (lf 153933775577110) (lf 153933775577110)) (node (lf 4362592303) (lf 125357211287616) (lf 4362592303) (lf 4362592303)) (node (lf 51133398278171) (lf 9150611991234194735176) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 891787497707929608) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 864785690750451736) (lf 6644097059) (lf 6644097059)) (node (lf 97926681115943859833552900) (lf 7084387488397454164012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1117015860944044118) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7305703363693911605260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 8191246166121964421146) (lf 9739988966106397196292)) (node (lf 1062944631225090188) (lf 8412490002516081475612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 927853687049044106) (lf 918834386655871030) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1130488178931875862) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 868363) (lf 7674737344151785357360) (lf 3288473609)) (node (lf 105015642742935) (lf 9150611967044938924060) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573321) (lf 1035930176393625658) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 1130517867088445482) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 837756402579759242) (lf 7114244107) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299327646) (lf 13690945612) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 1117004865827684428) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 7305703361494888349704) (lf 3211535) (lf 3211535))) (node (node (lf 1315075282931302404) (lf 1035933474257109016) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8412670170696942895236) (lf 8486367059599694495788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1044961022799544484) (lf 1117018059967332442) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195205) (lf 8191264172823892541452) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7453250300183650320406) (lf 1138821)) (node (lf 1035927981061849222) (lf 123151745466392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 1026915279752052780) (lf 1646665) (lf 1646665)) (node (lf 1044962122311188646) (lf 1117019159479058534) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 42334217805837) (lf 3506559) (lf 936857579513495584) (lf 42334217805837)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 1008906379203444790) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161873) (lf 1130500273828397082) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 94565516541963) (lf 1044957171689521246) (lf 12013756563)) (node (lf 32439015923739) (lf 109963377180726) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995625029) (lf 9150593972437638709312) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105581) (lf 1130531062570352702) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 9329049706) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 917590) (lf 1597507) (lf 1597507)) (node (lf 15034212510) (lf 116555346788436) (lf 15034212510) (lf 15034212510)) (node (lf 3522845) (lf 8560199052099731406856) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3178845) (lf 8560172038198548529174) (lf 872488965)) (node (lf 837765199746654346) (lf 126451354222616) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147973) (lf 1116987273641803820) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835916005) (lf 1130488177992351752) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 1026906483658555403) (lf 999900283486847014) (lf 253969)) (node (lf 3959873587) (lf 8412634117704157593628) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 8412580091001303466042) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 138002265882656) (lf 2056439) (lf 2056439))) (node (node (lf 47832446984211) (lf 102261695397899) (lf 8560289158177139441734) (lf 47832446984211)) (node (lf 4094124061) (lf 123157785346106) (lf 4094124061) (lf 4094124061)) (node (lf 12618104422856248573974) (lf 109957203279944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 7305541231908302716936) (lf 3219847) (lf 3219847))) (node (node (lf 35736342700049) (lf 12482723864) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 15435907174) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 1117009263874359380) (lf 17248821457) (lf 17248821457)) (node (lf 3309867) (lf 101164465258508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3457387) (lf 8191102050933888303130) (lf 73735)) (node (lf 97318390292621) (lf 10469851164) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012041) (lf 8412580088802280210486) (lf 15638012041) (lf 15638012041)) (node (lf 58830516477995) (lf 137998104789004) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433735) (lf 13690830855) (lf 8560172049193664806954) (lf 1433735)) (node (lf 34638307680279) (lf 1026906483659063324) (lf 34638307680279) (lf 34638307680279)) (node (lf 62128917192783) (lf 102261695627322) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147495) (lf 1130511269750145062) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397651) (lf 1008918476045942860) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341791) (lf 136352327729216) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 1117002666804592712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 7231862342004387381256) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1008900880973791256) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 8412553061706957799468) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304034852) (lf 126451354222678) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309885) (lf 882806691430170636) (lf 3309885) (lf 3309885)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 101166210138144) (lf 79174032212100)) (node (lf 3288719399) (lf 9150359765465805717532) (lf 3288719399) (lf 3288719399)) (node (lf 113263322349706) (lf 8412670160794827784246) (lf 113263322349706) (lf 113263322349706)) (node (lf 130307430383788) (lf 1130496975025029142) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5436219409) (lf 16643981323) (lf 8560289146082511536176) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1116978477548781596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085524113) (lf 918839884214009920) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018103) (lf 1130511270421233712) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143888236557) (lf 125351037190155) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 13691076684) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 112157702963276) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 882806691161735176) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565667) (lf 954873077803057176) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 8412616112101741101100) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 136347495776346) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 828747003898052630) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 855766396733489174) (lf 155653)) (node (lf 15369281669) (lf 954875276826345496) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8412634126500250615852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 1035951066711900256) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960827576452) (lf 3375485) (lf 107764488110112) (lf 109960827576452)) (node (lf 385067) (lf 8486322014807327686684) (lf 385067) (lf 385067)) (node (lf 44535388921869) (lf 1035927976699150390) (lf 44535388921869) (lf 44535388921869)) (node (lf 925799) (lf 1130512368188047382) (lf 925799) (lf 925799))) (node (node (lf 14026940553) (lf 864785690750451723) (lf 936856486981271620) (lf 14026940553)) (node (lf 16711622839) (lf 112161729380396) (lf 16711622839) (lf 16711622839)) (node (lf 1008921229187940496) (lf 1026926274868330560) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018041) (lf 138001461477438) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361549) (lf 9329049690) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047702560) (lf 123159530176596) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832804045) (lf 9150593979034708475980) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 7231979435594699227144) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3473749) (lf 8560081966206000955414) (lf 1204359)) (node (lf 58827831877675) (lf 7516930072) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 94565114265644) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243941) (lf 16845283360) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 105557411430411) (lf 8560054952304818077732) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 8486367050803601473564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8707854109071898132676) (lf 9150611981338590085174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 1130514567479771162) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286277) (lf 918834388870463542) (lf 8560181067388035842110) (lf 1286277)) (node (lf 11584834533905444192282) (lf 125356540198966) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832804051) (lf 105560633327680) (lf 14832804051) (lf 14832804051)) (node (lf 974911) (lf 1130525565549002822) (lf 974911) (lf 974911))) (node (node (lf 12819095707) (lf 837755296490422296) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 917594) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051105) (lf 116555346821204) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178789) (lf 7453160222693544607756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 855768595756744730) (lf 4630814725)) (node (lf 33538393350187) (lf 100066027552796) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012103) (lf 837769592020877366) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 1130500272620437512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 647199) (lf 1116978478823964700) (lf 7674737338654227218470) (lf 647199)) (node (lf 12550856883) (lf 954848890023739420) (lf 12550856883) (lf 12550856883)) (node (lf 778319) (lf 900822187169611834) (lf 778319) (lf 778319)) (node (lf 2056403) (lf 1130500274499485732) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279781031942) (lf 105558888153099) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 15034122440) (lf 1008916274136957000) (lf 15034122440) (lf 15034122440)) (node (lf 3293443) (lf 7231799291609604079624) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919820304) (lf 704536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 16643981424) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 7114276950) (lf 6778806339) (lf 6778806339)) (node (lf 3260721) (lf 7305658327697637818380) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3457393) (lf 7674611231267590848538) (lf 1237127)) (node (lf 97318390243469) (lf 7084324429206577840156) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979639883) (lf 8412616117599299239990) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 138001058463756) (lf 7315742797) (lf 7315742797))) (node (node (lf 7600842271574581133446) (lf 1138778) (lf 891813893100847152) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 8412724189696705167388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 62128917192721) (lf 1008908578226700346) (lf 62128917192721) (lf 62128917192721)) (node (lf 974903) (lf 1130531060959739942) (lf 974903) (lf 974903))) (node (node (lf 85231410240267290920763402) (lf 116557561413716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 125357748158536) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765570287405265141786) (lf 8412670172889455689804) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 864791188308672536) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 7379562415175108132908) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 1026943867054456922) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 7453340366678639755276) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3260747) (lf 7231862349700968775702) (lf 548871)) (node (lf 10847144907794593103878) (lf 1117004865827602456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 954857684774584364) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288199) (lf 1117015860944175200) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 352267) (lf 3473789) (lf 122058139484192) (lf 352267)) (node (lf 11879702699) (lf 7084387479601361141788) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114897932) (lf 1008906378532306998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 876647) (lf 1130525562327777302) (lf 876647) (lf 876647))) (node (node (lf 5570256915) (lf 94567328825388) (lf 999907981276201030) (lf 5570256915)) (node (lf 1531963) (lf 125355869110316) (lf 1531963) (lf 1531963)) (node (lf 6107619411) (lf 1026926274868363328) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 138003608961118) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 123152819290123) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 14227996756) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338139) (lf 1035940071595622476) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 7305793433487435923464) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490135) (lf 936849887629803542) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 123152416636952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 1008900882047959084) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 138000521404464) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552835717) (lf 10470121500) (lf 7453250308979743342630) (lf 112711552835717)) (node (lf 864788446912544912) (lf 7527172387765978988572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 1116992771199942710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 137999849668640) (lf 958547) (lf 958547))) (node (node (lf 116558702723204) (lf 1008906381418037302) (lf 7674755369545411149892) (lf 116558702723204)) (node (lf 102816351084699) (lf 136351656640566) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 918844281186779208) (lf 1810645) (lf 1810645)) (node (lf 17249018081) (lf 1130531063375659082) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966841503) (lf 1026906483658555416) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 15033253984) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323032608) (lf 1008922872280514644) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211559) (lf 6272586616372495335436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 999883785980084250) (lf 13221568645)) (node (lf 33538393350181) (lf 112160655638556) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 837769593363054646) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 1130512367248523272) (lf 7315742763) (lf 7315742763))) (node (node (lf 1302673) (lf 12214255627) (lf 8560081977201117233194) (lf 1302673)) (node (lf 12550824083) (lf 1008892084881113116) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 918836586081779770) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1130512369127571492) (lf 1728691) (lf 1728691))) (node (node (lf 100066162565254) (lf 105560230330379) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356211759) (lf 12885606464) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354475966664) (lf 1008916275210747976) (lf 136354475966664) (lf 136354475966664)) (node (lf 3416479) (lf 101164196823048) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 868376) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150469) (lf 819749697295401004) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007363) (lf 1035951066443415638) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 8191120057635816423436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3391859) (lf 7305766421785276301338) (lf 13745036271621)) (node (lf 792728653582860428) (lf 774704903586414620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385855918090) (lf 918834385582129206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 1130514566540247052) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 15435874315) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 135802505339063) (lf 9150593952646429409308) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901350691461298454544) (lf 1026922977138868282) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 1130511270018580522) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008792731) (lf 1117009265149542484) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 136352864600136) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 1026932871938097228) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 7231889363602151653384) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 864785692495446060) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 1117015860944044122) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 7453376395475658784780) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 7231871356900223533078) (lf 548883)) (node (lf 127005875364007) (lf 116555749425176) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 9150539918246993887276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 1117018059967381604) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 3383707) (lf 891820483057057824) (lf 1400971)) (node (lf 12819226795) (lf 837755299711893532) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 100063075057718) (lf 114912724082829) (lf 114912724082829)) (node (lf 843855) (lf 1130494776270176282) (lf 843855) (lf 843855))) (node (node (lf 1728659) (lf 1008900883859898412) (lf 1044946176573243466) (lf 1728659)) (node (lf 34638576115755) (lf 136350985551916) (lf 34638576115755) (lf 34638576115755)) (node (lf 14295916691) (lf 8486511185782886891584) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 1130514569895690302) (lf 2105595) (lf 2105595))) (node (node (lf 6375612447) (lf 125351842578443) (lf 6375612447) (lf 6375612447)) (node (lf 140750441922744) (lf 15301640278) (lf 140750441922744) (lf 140750441922744)) (node (lf 6376054863) (lf 1117004865827897420) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 7674737322161552801800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3473755) (lf 7305793441184017317910) (lf 1597603)) (node (lf 102815948431523) (lf 125351842578456) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532530700077006856) (lf 1035922479409578028) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500738633) (lf 138003608412254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 864776894657298443) (lf 891813892429758502) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 7822338307344378200092) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465223) (lf 7822284280641524072506) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 138001460477984) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 102260621656075) (lf 7674755370644922777670) (lf 30238650343447)) (node (lf 1126002723126591642) (lf 116560715481146) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12618104422856248672326) (lf 8412670170690432434248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 1116978477548142616) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 15301689444) (lf 14161600707) (lf 14161600707)) (node (lf 17248821471) (lf 1035944469642133588) (lf 17248821471) (lf 17248821471)) (node (lf 3162411) (lf 7305604284502109274124) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1351813) (lf 3359083) (lf 6272640667264605274138) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 123155772080156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 7822284278442500816950) (lf 15638077641) (lf 15638077641)) (node (lf 7181459531) (lf 1130531058946473992) (lf 7181459531) (lf 7181459531))) (node (node (lf 1433739) (lf 12483387450) (lf 999900283755282474) (lf 1433739)) (node (lf 12349489316) (lf 85769423863836) (lf 12349489316) (lf 12349489316)) (node (lf 1712209) (lf 954865383100809274) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 1130500274633703462) (lf 958549) (lf 958549))) (node (node (lf 153933305790472) (lf 954875280517398604) (lf 153933305790472) (lf 153933305790472)) (node (lf 4362592287) (lf 126456722931776) (lf 4362592287) (lf 4362592287)) (node (lf 51133398212635) (lf 1035937872572366920) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 936823494652723208) (lf 3547567) (lf 3547567))) (node (node (lf 3422904355) (lf 918828887084204056) (lf 3422904355) (lf 3422904355)) (node (lf 112713432342723) (lf 7822257251347178405932) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930162274341) (lf 125351439925334) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473723) (lf 7453277316283856453644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 8560181047596826542106) (lf 79791760533807327459983364)) (node (lf 1062946280693858444) (lf 8486276978811053899804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 927853687049044106) (lf 918834387058524214) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 137998775877654) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 1138794) (lf 8560181059691454447664) (lf 5435957257)) (node (lf 135801968320663) (lf 1035913683316555804) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085556937) (lf 102262098444346) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 1130525563669954602) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 837755303000948874) (lf 7516897291) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 864796144299262110) (lf 123158993305676) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321693) (lf 1008918473160212556) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 7674638242969750470664) (lf 3244303) (lf 3244303))) (node (node (lf 10773348923200854310916) (lf 105560230330392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 864785693569187884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062975421309026468) (lf 126450951569498) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227973) (lf 8560226075896518934540) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 7010555464011580047382) (lf 1204357)) (node (lf 1035927981531652230) (lf 7114244120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 94565114232876) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 136347495825514) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 1044943972181000224) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 7527136358968959959068) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323589) (lf 1008906379606097974) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161841) (lf 138001058578458) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161240211) (lf 94567329038380) (lf 7305793463174249873470) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 112162400469046) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12544308438262509879364) (lf 1026926275271098432) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105565) (lf 1130512371275055172) (lf 2105565) (lf 2105565))) (node (node (lf 4228112407) (lf 136348770959466) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 16643981398) (lf 4765294659) (lf 4765294659)) (node (lf 123160269275294) (lf 116555749441620) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178785) (lf 8560226073697495678984) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7674737329858134196246) (lf 2483101701)) (node (lf 837764100167843978) (lf 7517061144) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 1116987273641852972) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608659657) (lf 137997836353544) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385041) (lf 85769020735499) (lf 1044936279760633894) (lf 385041)) (node (lf 1499315) (lf 918820093004709916) (lf 1499315) (lf 1499315)) (node (lf 6375989323) (lf 8486367067296275890234) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 138002668584992) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 102263910383674) (lf 8191291228506517274698) (lf 47832447049751)) (node (lf 4362575917) (lf 125356808634426) (lf 4362575917) (lf 4362575917)) (node (lf 15101239497) (lf 1008916274136924232) (lf 15101239497) (lf 15101239497)) (node (lf 3227907) (lf 7453115184498247565320) (lf 3227907) (lf 3227907))) (node (node (lf 53328528744465) (lf 12885426200) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 15435956326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564942032) (lf 1117009263874408532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 909804095509102604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3506539) (lf 6494019610548032061466) (lf 188423)) (node (lf 130304007577771) (lf 10469900316) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 8486367065097252634678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355929156955920744490) (lf 1130493675819008012) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695879) (lf 13690830859) (lf 8560181056392919564330) (lf 1695879)) (node (lf 34638307581975) (lf 1035913683048022044) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418185) (lf 1116994970223034426) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 1130512369261789222) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029725442067) (lf 112157300195339) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228309039) (lf 112163608428616) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 1117002666804641864) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227913) (lf 7305649318299359805448) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1026915279751708696) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 8486340038001930223660) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132963) (lf 1117019159478976598) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244351) (lf 891813890684928012) (lf 3244351) (lf 3244351)))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 1044926379994693664) (lf 900799099506311300)) (node (lf 4228259887) (lf 7527091322972686172188) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 954863183674900534) (lf 1679437) (lf 1679437)) (node (lf 7584178279) (lf 1130500273559961622) (lf 7584178279) (lf 7584178279))) (node (node (lf 9731940489) (lf 16644137080) (lf 999903583229689918) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1116978477548830748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 918839884616663104) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956299961) (lf 1130512369932877872) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 33537319477275) (lf 126453166162010) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356260913) (lf 13691125836) (lf 35738356260913) (lf 35738356260913)) (node (lf 105180088500219139439820828) (lf 1117004865827717196) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3162391) (lf 891813890416492552) (lf 3162391) (lf 3162391))) (node (node (lf 15369281699) (lf 109956934729752) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 900814490588217388) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274535) (lf 136347495825498) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 7010456384819777716246) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 936831191234117654) (lf 286725)) (node (lf 1026915284114751620) (lf 1026932871938015256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 918828889097732140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1035951067114553440) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3391869) (lf 108863999754272) (lf 1138699)) (node (lf 4228243495) (lf 819740901202378780) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 100062672371766) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584145487) (lf 909809595953266710) (lf 7584145487) (lf 7584145487))) (node (node (lf 14027202705) (lf 954857684640038923) (lf 999906881764573252) (lf 14027202705)) (node (lf 136902151184567) (lf 116559775957036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728595) (lf 105560230510656) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 138001998348358) (lf 16712016057) (lf 16712016057))) (node (node (lf 14832345243) (lf 136348770959450) (lf 14832345243) (lf 14832345243)) (node (lf 1441187619047604256) (lf 125358553464916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 1026932872340865100) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7305766411889671651336) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3490133) (lf 855785094336987158) (lf 1335431)) (node (lf 58827831894059) (lf 136347495645208) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 94565516918828) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 137999716098084) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 109955994812427) (lf 8560081973902582349860) (lf 112710479126669)) (node (lf 11216124835161333678096) (lf 864776897476165660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8117504253868195217548) (lf 1035927976967716918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 1130517866014703642) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295474309) (lf 954863185889493046) (lf 8560226103384309628990) (lf 14295474309)) (node (lf 105015911276715) (lf 126456051843126) (lf 105015911276715) (lf 105015911276715)) (node (lf 14295916741) (lf 1116998268758081600) (lf 14295916741) (lf 14295916741)) (node (lf 7986733119) (lf 1130531063107223622) (lf 7986733119) (lf 7986733119))) (node (node (lf 14966579355) (lf 864776894657298456) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 16643981402) (lf 5570650179) (lf 5570650179)) (node (lf 53332689952801) (lf 116555749474388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7674521151578461880332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 882790193923620890) (lf 9463472261)) (node (lf 26941055131661) (lf 102265050841116) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 837769592289312822) (lf 13490512009) (lf 13490512009)) (node (lf 136355080093896) (lf 138001058430984) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647215) (lf 11543085063) (lf 8191246172719034187814) (lf 647215)) (node (lf 12282388643) (lf 954848890426392604) (lf 12282388643) (lf 12282388643)) (node (lf 14027448523) (lf 900822187572265018) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 138001058660388) (lf 2056371) (lf 2056371))) (node (node (lf 819742003734659206) (lf 105559156588555) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 109964048269376) (lf 35738356244535) (lf 35738356244535)) (node (lf 16644833492) (lf 109958277054536) (lf 16644833492) (lf 16644833492)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 737304) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 42336097181701) (lf 6863008545114027376684) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504023779) (lf 7516930134) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 828755799320117260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3482023) (lf 828759098794573850) (lf 1368199)) (node (lf 130304007577765) (lf 7379472334386467536924) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829979607107) (lf 900819988146356278) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 1130507969470382092) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187857) (lf 15033171975) (lf 936849889374634032) (lf 1187857)) (node (lf 101717107957927) (lf 8486511165991677591580) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553310987325458780586000) (lf 1008908578629353530) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 1130500274902138922) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 1008922874092453972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 126457259802696) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 954875278302806092) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 864793387331960856) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 7527136367765052981292) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132933) (lf 1035951066443415642) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 7453367388276404027404) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 7305649325995941199894) (lf 155659)) (node (lf 10847144912193109417990) (lf 1008922871206674456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486189767) (lf 8412670155297269645356) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 1035953266137808996) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 614411) (lf 3506557) (lf 127555697704992) (lf 614411)) (node (lf 11879702695) (lf 837755298638151708) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 1026920777310224438) (lf 114912724082885) (lf 114912724082885)) (node (lf 7181492303) (lf 1130531059885998102) (lf 7181492303) (lf 7181492303))) (node (node (lf 1237139) (lf 94564040146951) (lf 1044943977549987910) (lf 1237139)) (node (lf 34638710399019) (lf 126455380754476) (lf 34638710399019) (lf 34638710399019)) (node (lf 5839151171) (lf 105560230543424) (lf 5839151171) (lf 5839151171)) (node (lf 892989) (lf 138004280049768) (lf 892989) (lf 892989))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 136353669906516) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338135) (lf 1035940071998275660) (lf 6510338135) (lf 6510338135)) (node (lf 3244315) (lf 7453367386077380771848) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3359067) (lf 999900282413105174) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 123152819290136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874249) (lf 1026915280154820652) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 138001460928574) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 828759099599880230) (lf 112711552966797)) (node (lf 105564995961004) (lf 7822320292945868685340) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 1116992771199991862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 138000118136864) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 100064887128118) (lf 8560199085085080240196) (lf 1237015)) (node (lf 1126004372998078634) (lf 105565599039546) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1745093) (lf 8412634141893413404744) (lf 1745093) (lf 1745093)) (node (lf 17249018049) (lf 1130525566220091472) (lf 17249018049) (lf 17249018049))) (node (node (lf 999903581552459926) (lf 1035913683047514136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 15033303136) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 1026937270387376212) (lf 15101321437) (lf 15101321437)) (node (lf 3227943) (lf 6493947545257412608012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3457381) (lf 1044919782924877850) (lf 1155205)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 837769593765707830) (lf 15638012101) (lf 15638012101)) (node (lf 59930565173323) (lf 1130514566271811592) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1433745) (lf 12214951990) (lf 891813892698193962) (lf 1433745)) (node (lf 1515699) (lf 1026906483659030556) (lf 1515699) (lf 1515699)) (node (lf 14966972619) (lf 954865381355978810) (lf 14966972619) (lf 14966972619)) (node (lf 1126035161941164210) (lf 1130514568150859812) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 819742003734659206) (lf 105562445267008) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 12885639232) (lf 35738356211743) (lf 35738356211743)) (node (lf 52233044189259) (lf 8486529204579442917448) (lf 52233044189259) (lf 52233044189259)) (node (lf 3449251) (lf 855758700152094728) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 917528) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 819749697698054188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 123152416637014) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 8560054939110678544396) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3506547) (lf 7453340374375221149722) (lf 40133852209157)) (node (lf 1062946280693907620) (lf 774704903854850076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 1130517865075179532) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 868359) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 101717107859607) (lf 1026906484061798428) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 9150611983537613340730) (lf 114912858317001) (lf 114912858317001)) (node (lf 136356019617974) (lf 1130512369530224682) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 102814874558611) (lf 9060434006) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869853) (lf 112157300277324) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 8560054936911655288840) (lf 3326221) (lf 3326221))) (node (node (lf 55528357404707) (lf 900825483422728216) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670172896167502018) (lf 8265006130714777223212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070778040516) (lf 125351439925338) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 7674737324360576057356) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 7305658333195195957270) (lf 548899)) (node (lf 819750800901554310) (lf 1117009263874179096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177416278150) (lf 94564040491052) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108013067185963206) (lf 1117018059967430756) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1663115) (lf 3408255) (lf 936856480001851424) (lf 1663115)) (node (lf 12819226791) (lf 837755300114546716) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 1116992771199811638) (lf 112713566560397) (lf 112713566560397)) (node (lf 843823) (lf 765696606900404250) (lf 843823) (lf 843823))) (node (node (lf 10403111059) (lf 94565113888779) (lf 999913478834339920) (lf 10403111059)) (node (lf 34638576115739) (lf 102266795671606) (lf 34638576115739) (lf 34638576115739)) (node (lf 116562394103954) (lf 1008911876761583680) (lf 116562394103954) (lf 116562394103954)) (node (lf 2056429) (lf 1130517868430622782) (lf 2056429) (lf 2056429))) (node (node (lf 2080595991) (lf 125353654616164) (lf 2080595991) (lf 2080595991)) (node (lf 140750441922736) (lf 15435874390) (lf 140750441922736) (lf 140750441922736)) (node (lf 15034212558) (lf 1008922871206690900) (lf 15034212558) (lf 15034212558)) (node (lf 3440925) (lf 8560181037701221892104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7453367393773962166294) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1117018059967332376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 1035922479812231212) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1130480481410842632) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582794) (lf 85767946993675) (lf 909828290939273254) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 918820091662532636) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376005711) (lf 864793388808405050) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 138001863180320) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 1035930177937129530) (lf 8560199086184591867974) (lf 47830836387863)) (node (lf 4362575931) (lf 12482953274) (lf 4362575931) (lf 4362575931)) (node (lf 12618104422856248672278) (lf 954873079682203720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 828739306377019400) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 11543085080) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 15301738596) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 1035944470044786772) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 7453178237092054122508) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1613957) (lf 3391851) (lf 828753601236353050) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 125354795368476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399305) (lf 864791189785149494) (lf 14027399305) (lf 14027399305)) (node (lf 7181459499) (lf 1130485979237498892) (lf 7181459499) (lf 7181459499))) (node (node (lf 1695883) (lf 12885426187) (lf 1044936280029069354) (lf 1695883)) (node (lf 1499191) (lf 1116978477548617756) (lf 1499191) (lf 1499191)) (node (lf 62127843434573) (lf 9150539925943575281722) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 138001058676774) (lf 2023543) (lf 2023543))) (node (node (lf 153933775577096) (lf 112156226453515) (lf 153933775577096) (lf 153933775577096)) (node (lf 34638576148527) (lf 12885770304) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905995) (lf 1035937872975020104) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 1044909887320227848) (lf 3383707) (lf 3383707))) (node (node (lf 6644129827) (lf 954857684640038936) (lf 6644129827) (lf 6644129827)) (node (lf 117111478853827) (lf 837764094462738476) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304280644) (lf 125351842578518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 7674638245168773726220) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 891802890870751264) (lf 9740205138888510980100)) (node (lf 1433647) (lf 774704904928591900) (lf 1433647) (lf 1433647)) (node (lf 113263389532298) (lf 9150503894947532996662) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676909) (lf 1130493676490096662) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 1106032) (lf 8560199074089963962416) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 1035913683719208988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912724066449) (lf 900825485704495168) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161204) (lf 138001058758704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 837756402512576650) (lf 123151745499147) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144030826654) (lf 125358016593996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 1026932871938129996) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 8560081958509419560968) (lf 3260687) (lf 3260687))) (node (node (lf 1315106069256880132) (lf 105560632983576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1630279) (lf 864785693971841068) (lf 1630279) (lf 1630279)) (node (lf 1062977070777794724) (lf 126451354222682) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342661) (lf 693636808134836246) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7231916392896497319958) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7516897304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 94565516886060) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108013067185733798) (lf 137997837049864) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 81000833945388945089052676) (lf 196619) (lf 1044949469739221024) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 864776896133988380) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724033677) (lf 9150593966940080570422) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 1130507970409906202) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286291) (lf 1116987274916986924) (lf 7674728344649111994430) (lf 1286291)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1531287651155091538) (lf 1026926275673751616) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1941725) (lf 1130525565414785092) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 136348770959472) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 15033172058) (lf 5033730115) (lf 5033730115)) (node (lf 123160269275294) (lf 1117009263874195540) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 8560289124092278980616) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 8560181045397803286550) (lf 4630585349)) (node (lf 837765199679471754) (lf 136347495776280) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027399367) (lf 7084387493895012302902) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 1130493675550572552) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253963) (lf 85771235967004) (lf 7305793449980110340134) (lf 253963)) (node (lf 1532083) (lf 918820093407363100) (lf 1532083) (lf 1532083)) (node (lf 647243) (lf 864793390150582330) (lf 647243) (lf 647243)) (node (lf 2023635) (lf 138003608223776) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 102262098051083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 126456320278586) (lf 4362575901) (lf 4362575901)) (node (lf 16711950549) (lf 1026930672914841672) (lf 16711950549) (lf 16711950549)) (node (lf 3252619) (lf 7674476113383164837896) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 13422362648) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 123151745499222) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 1044912086343483404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3539307) (lf 828755800259641370) (lf 319495)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 864791191127326774) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130494775330652172) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 14227767303) (lf 8560226092389193351210) (lf 1433759)) (node (lf 65425170161687) (lf 85769021243420) (lf 65425170161687) (lf 65425170161687)) (node (lf 62128917192781) (lf 1035930175722438714) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 1130514568285077542) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 112159515033676) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 116561655005256) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 954875276960628812) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260681) (lf 7674584199774221926408) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 94565113888792) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 837764095804915756) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474425541) (lf 7517061206) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 909828289194442764) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900799099506311300) (lf 3539321) (lf 936845484885409824) (lf 900799099506311300)) (node (lf 401455) (lf 819740899860201500) (lf 401455) (lf 401455)) (node (lf 44535388921925) (lf 954863184077553718) (lf 44535388921925) (lf 44535388921925)) (node (lf 925803) (lf 138001058545686) (lf 925803) (lf 925803))) (node (node (lf 11879456909) (lf 819749693805658123) (lf 1044939579503476798) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 941365585509941392) (lf 954868681233039424) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130793) (lf 1130514568956166192) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129505521691) (lf 7114276875) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 136353133035596) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 8412724216084984234060) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 936849886690279432) (lf 3211543) (lf 3211543))) (node (node (lf 11611185285) (lf 1026930672914726936) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 7822338316140471222316) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1026943867457142880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 7674539171474529533974) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p35172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7240ec818b08f63b2c3a68eb11d36398c7628ee71e063bfc0bd8559049229ba3a6c05d23a21d3491b8243048e39723a6c05d0e99474638c818b1cc23b0c74c8eaf1de23bd4127817b0ab229ba765c1a901a647e491a8e7a801b0a5c033800d03b248e400682970e2a1c2c76591d1031a06b40d481a507320dc416b9230a4c3495c0645251a4a2032292cc8710f01494e692868d1a4548c604892311dee4964929525f96ae19fc5ac525d939a496e33f89cea4b30144033807aa4af1e0492ac8710ee9494e9238e7f2477391c02e827f01e63acc74e923b02a2042c928c777231e04fa8e8c2970e2a1c2c8e8524f81921a7c152c779054a1d1c3e3524d8cb22f02925c00908091ed632c8ba2801709fc15091e30f82002c02e80610e6e39ec74287b5233208b4924c6591d11491e045808d1d31491607d80f31ca1490e74c81971cf548ce440877c801b003414b80670d8e48cc10b520980ba4822920c05d007a03c40a8923f80e6477e06491df0eb148f62998144a47739fc786805d098a032291cc2e9042d1e464308790a46f0a1404684bf0cb2309411687b70e761dcc06480f71d22156475f52358062481401a80e1035a06a423d8e7d1cee39cc7448e8d048619642ac8c24801b1b1c006923385d20b52765c7150e1603348e84b3f9d9638fc2108ecc921f1c2c112868d167d0b8658882098d1a2c3a006c031240a00d400f8717052e0244918826f04121c2c1a2837123b20de41bd80b5016203840c681ad035211f40bc847b001a39f473d8e751d1a39dc7398e8904fe023407b84c50ab2090c48791e2801b1c5c137805d001a1d3432c82e116511d36142808d1dfe3b3c75d8f2b048603dc26291e285c31c2c32c8b1116822e8c19c82bb0dca0b843e5874d0fa60c7c2ac8ed104863c0a006ceaf1dce3a6477a8ef101ee09fc045810b098a156400652318e16078411f522f86f60702916c70b071648ae1748370a4530b5c1bd921ea32b4654150522784f6017c38580c923c61dd41bd873f06e21ebc912c2d70415488e1bd82d706e148860cb813ea43f0a848ca820aa43b22043d5521b8e2e1c2c1388275012a0a5490b521984ea485e0ed823ea42b133c2d0521391021fe2406c4b500c2066c06487710eea1cdc39f88150ffa139c2c584028e87220c3b9400d82ce1e343c8873b0e861dcc40680c9001a11a2908c79d0385481e085805d240d474e38a870b23a5483e3858173812605ca906c37905220e628edc6c70d76019403382fd23b5482e06682aca413042c06492078ee21dcc3ba87370e761cfc3ce878d0f02070c0b3858b028148160d287cea407043c0a352018f0647fe43087b0a3fb04fc039877d11021d628fdc47d08d147e638591eb812a47aa8fbc49508ed47d63a387b2a3e70cdc38951f1808e01ea42bc88910ad47be07f82b0a3db1ecc06487470ef1479638591e4a3d70a5411d51e988a202028f3c1cf0415479608b8176a3c70a848f0c0c90f82477e4408770a3bb013c05851db8e16036406d8378a3b31c2c06680cf06f1475e033829723ab076410b408180c60202432c067052e076410c47518ea221928e9c0cf020647461cc8374a39f1c5c361804b009a17d28e6c04d08991f3e3858373812605da1b8c37301be0dc23aac0e106e907963aa87ce83c7078c0f286ce8ea71d4c43e51cb8aea06dc2d540a7814e12ba3abc8730eae224c8e4c6d90e5546de8db87d08e9f21dc3a787e70705471e8c38036a38b076c0288206a3871b9439547e3870a0b8c3f187c9912a1f228e0c1ad06ed46fe36886f6a37b04e417147978f2e208e43c88228f131d4c3c451bb80aa081a3ebc837108e1f5a8dcc81f105f225441751b7912a21ca3e6c74f0f9a0b8a8dac81f1053225441451b3806200cc2e851b18b0e029c0c551af8dce0a7e09c853683770a7c0dd8388a35b0a4c11c51ab8b0a19d41f484a4a3531bcc421c5a90a0b21dc43c884289fb13f40688504a34f1b941a882e0a34b1b54284851ca347007401983f0a34307740ed8334a33f0cc419a809503b60a5411c519d80c6040c03d519b80c6116c0404473876611ca8ccc097099a0ecc23d5197854646563d588810f810cd63858334a3270334068859ca32301a4208518f90c21e0a8c6c6090c1a1b3a8c5c2bf05a9462606b80dd006d2136389884d10f2222a8c3c1dd03be1b3a8c2c069099a10428c1c1150a2d4606031807aa2ff043c096517d8b0212ba8bdc06308b201fa8bcc6790e4116de440881488e7025c26684728b6316dc2d88720a2ef132c28180cd0b3945d672785591ca545c604b83ad22e1166e2648069086e0eac20945978b3603842cb517380c613242218412889b018c082844d00f945c624784c708e545be3898383110e22243f2516d840a07f401b516b8b0e1c828b4c56d08c619942ae8713105e459e44a8884a2cb078411b51638da21bd42ec916190ea212e444884aa2bf19e48aec5810e4113ee2b4855e89e713cc27d80e4a2b721cc8acc8951125455e36886dd0ded455636486bf0c2d454e36891518dbe1bda8a7d14f066e0cfc54b514f95520cec660514d9a020cf4609514b8a26145401b46838d0645263338bc08d07080458946818d021a0c06451478cda0a74353514585760d1c19b831ca2870784149821ea28315a42c5913f8a1a1572379c6d10de5) (ReplayFast.packedGroup 6 0x4ba61bd870b25d64ba2977c70b25dd4bc63858bdf06962fd2977d2eb197d4bb63948ea8a5d70d641a58c5ea5d30d4462652e78dc6163c39552e5a54e3c52971c4bf1e294b7e049870b25bd4b860d28378a5bf08f411d803101be1f3a96ec1c904794b6e3139162a3cb068c8f252d781261c2c96b52d981261c2c01d8e6725af04440c28174a5ab0aec1ac831ea5a70c245e152cb96224b0633f8b12a5733a6432c8ea4a3a703348e95175a2ea38ea2c9c1610b263aa291ec27904f63b4a91cc05d1dea3bbc91c819f24794ace26084bd25654a8638581a905d60de294ec1112409477606680d323b9489e75d81911d1147469508e73031e39d28cdc18d1d5e063c0c88e9923ca39ea170c29b05c11a5606487430f6d0b8600686c30d761a548cd862123a2011c025921b23f20b848ecd2c1253a39828e8c69500c61c2c8e8519b80c61c2c8cd91d180f6033406791d906060dd28cdc447239e0084031800d0e161b0c35d8083019a033c06891d906ea104c18386490c311cfe025919a8e6f16cc2ce4695a3a23bdc95c86950e6e12fc26192ba8e6f3bdc95c91d10d2a03dc39b8e43011a4b2239bc70b012a0a5411d823f048200c40e49205244e022c71d469581ee1c2c34a8095052a08ec11f921b004e00c401a92050e6e4b34045889f02a239ca39bc4b1097212fc262847b1e523cac08081ad01c91a5607b805f25961cfc25884b9097e130c96786950e6e1d649688e8902a21a444e652d1a3324a9c742803b02a201ca967cef123323bba965c08d113e054473d473f81ee017c13f80c90ee21dd439b873f0eb21ebc9648e7b02a201cc4e680070d1a0832964c05f04fe03243ba873f0f5e1dc439b87c12591474677b805f04fe003436186bb23a24a8c9658ebb2332188475c84c30c0e23b45dd92cd0cfe3abc48791e0a597017c13f808f097e03243b887750e6e1cfc3e087af25963abc966c095052a1c2c11d823f0482072491352cb80be09fc964c70b23ce49c416b868506e20dec15352c788ee4a9c23e803b013d4b160e7860704214b0e43887aea583093c1238ec2a3a3018c02f827f0e16012403d80cd019e03f408283752436396c75e837b23f202248e882471d5d4afe3d092bd90e21d7234ac05f04fe1dc43d580c90d2a49c295dce4f2332393277bcef725730194901c1a905d6480a935c70b010e022c0468e951da6069493552b78cb23b7a958c0fd00f53bde006800b9cf2017495a827f0e16002c7698095052a08ec11f82412436007c013803103b63ab49028ec101ee064474a808b24824784720869f0d3a03f403f8ee108b23b92005c00d1cf24aac02e92b504fe1c2c04682211d5a03dc0c880c90ee21cdc3ce87c125620b5c1b891d906f63bdc00582a71cbe0904121869f0d3a02447608ee11dca01448bd80b11c8205e40a881c0a56301740468191256a03243ba873f0f02495c09f81511c82018c024807b019a034495852b5897e130c959cedf23323b7292bc05d0192495c0a252b1a562168476e8ee323323b7c32c859117454aae084810b25554ac629985a11dc54abe07d80c8a55b22543e84f278bfa181c79352aba40a3a52954c0e106f14a9e04b919908ee39ac24a8f22a54b17ec70c52a381ee03cc71e4d219a421a1492942a38d0a0a8a950c191032e3a4294fc69d0bfa386294ec2431cb94a6e76f86071e414a664418766a3c3478415152979d2a3a9430391991d45459e35c871322ce21aa94ac72b0e26459c44952939e464a34797529180a202c2941c08f2506017c0d4928d1dea1c2c0cd92910192478c3ba837b0e7e0dc43d782d7041d4a460d4928d1dea15640cd808f00be1cec064928381ce03ec0798ef31c86110c941473b8482023c02f870b0ee61dd439d873f0f1a20243d7820f041a0b5c009801723b20de40b3846901aa05e423e809b016e3982947c7ad11061eda92ad2550f5d4a3626885a0a32f3b7c727927101e6465a945c18f02f6032404f92898ee222043b252878e1619fc67852858e1637dc679815f15ed4a0e032807d809201f2925c03b0e8e01dc1068759002e1cdc3fc8404a3ef131c8fb477b897e130c790474b900603243a5877a8e8f1eac3d987370e8e1d64400924aa5031cfc93fc77501914916922827f0e16491c74c8eef1de6390c261869f1bee33cc0b0927d81921dc43ba87370e7e1d643fe924ba49601da93dc0c9080a1dd493cc8710ff949de02f80611db949d6046827f0e1649d425c869f1c3237dc679822505461f0439b87710f56032493881611d2949d67708f2324e2130c3d98747100210141d192151e5149ce0e4823ea4e3073c10651f7812247da937c22519e549b63038404a4d71f3c14a9269806208fa933c05f0e16082c8f381c91dce499614a823ea4c712fc26192519dfe466477e524f8cb20e8c2ac846ea3cb024c8f24ef7811a091c076800a8e9b4664792400d801a486c8fc874d1dee3ba291dc781027d48e6084810b240a3a6277bc00d0e9a0a5c03387150e16023477b839906e20dd416b82f3019a06340d681a51cfe3b2c91d52378216494291acbc1044a2d0a918c073000a04fa8bdc04b22f5474607d84b9249d0a9615280c89def00343a68ef69d97012403d4a6f812e131c072474da43647e414b80670e321c2c174837106f2085c1bd80d301c206340d681a5006a)) (q (ReplayFast.packedGroup 6 0x16c06487710eea4c6444088710ff21e743c08247028649047585377850609e477c422382f20d340c6805b044648bc203931982764bec0c6805b0ee21dd444088710f3a1e040a193612483163c0e1522f82b2028c07880f51d7a396c8fb86591d75088e0bc933302b2028c0d2818d00b61c5404c80e90ff20904111824901921dc4440879d263248bc16983948ff303a40c6805b013a1d9c4418773080f0a14064434da66604ec97d81a7034a063406680df01a6016c3858f191d7e3bd40788151011a0a0c1a680c90ee21dd444088710eca1e743c09347027e0dec1bf8109000a3c0c0ba82ad02f24b5c120809d1ce10d360d3821f897e3cac8cc84c31e4904ee97d9345034e06940c680e101be0364069805b05ae0d347718f191d7e4ccc07881511dea023414191d51da200f40e6924100e61d6444087f90e6a12fc795919908f63c9401a839b075a087c00c8f1f0bf204ec2108406a6db1964795434da5f64d140d2818d01c2037c069805b0e164db499b8ed91d5a0544959937526e23b4c96f823f048200c401a817508f605e476f808f069a220c3b3809d1cbe096c76a837f04fa478a1a6c7730f3e03241a681c0a6e34d1495981a51db24cdc0ac80a3031a016c046828301921dd443887fd26e24ada9bac03b25ae397a9b9c05b007e10b403a5371a68a4acc97d80e101a6016c8cc847b1dba0e6c1d685330806108476d536d898a4db29b7c37f054d2cfe07080d300b601ac767919908f63b341cd83ad0a662cfc201536da6da4ccc16b92fb034a063407080df01b2034c02d870b042e00c401a817508f605e475d8f151de203c40a8808d050603243b888810f3a0d440e0536da6660b5c97d8159014606940c6808f0cb23bac757828b23aa4dae9208ec2a3ab037c06c91d4a6d3108420253678bf208629b2c5a709d94d8e1bd82b4a6bf037c069870b23ce082c9398e7aa68b4d1497d535781e24a8c758523181be034c38591e7041649cc75751fd80b648c441e87b30416004c00391fca68b4d140d3818d01be034c02d870b26ae0a1c9b1935f1d7e0544918883d0f66479c10592731de948c602d87610f0a48c29b1c0f101d24d8696b8e5aa6bf1ca49ab5255a4aa083a9abd345034a069c0c680d300b61c2c96c8eb51e3203c40a880730eb21d7444088710efa1e8409f81430212163c9ab535d8e160d2c623535b9d76466475c53598f461e0c0c680d300b61c2c0a8813f028604242c5935782ea05e40e1535590c21f7a9a9c26505614d1e0c680d300b61c2c0a8813f038204249a35345a68a4bea9a8c0cd01be0ad29a7c35912654bee8f281a525f63a029a6c37b04820ab29a5c25b1cad4d2625e84c11d1246647425345834a037c069805b0e160b7496c8eb501e2054403987590eb6220444187710ece4d14060827b05023be477592df04b608fc1208e67006202749a3c17902e94d160d28eb501e2069c78c818d01c2034c02d870b25ae04447338175011205e406484bd096e13049638f14a6873be416e8e7ca45f063406680df0e2e09cc755922f05594d0638592e185224b8290bd2e9197d1d0e00c80c90e861ce2762c70b1d8a3b9c04a9216a65f076c997533f80ca06ac0a447f590e21fd2401c7e11005096e048870b04b608ea99ed28901914cee44193398ee603222dbc0c909da16dc3b8533781e23ab299acee706323be2915c70b24554cce04a9304a66303fc1564e6582f205ec9488e64a65f1c2c04a825904794cb695f81c0a6570c640b2532981e203a47588eab2522396a993d2bd0ed14c96085813ea64715a4286858b0abd4c86385931ca63f019c97b531d834a0a441ba531b811a08aa97fd2ff0191480e3689202a6330a3c15680cd26214c5e146823ea60b1c2c9825315893e3cba989c8970fa722243e9525980b603c40c881c1027e49643d0531182221f3a987c06323e54c3618182faa617206c3f0876ea61303fc13282aca523024407f826525214c1e05287e6a60b0784149823e8f771eec00c883d0e894bee8f292faa6070a3c10b46f58dea4c0638988751112221a97fc8610eed4bf606680d91d954bee0d392f98e523a3237bc6d10ded1d4e3a98826a5ef0a3c8ea52f58a0a16aa969c70b07160dc2901c6d90de93bde77b8ed491df225c418c889106121de22084fe814b21e443b40a38e162d0438a80a3068a0d2c1ac8b5716520c0c1ca40a38146029494e8e90814b029405188f111de480c94e8e7291df39fc449d1e51d3902a6416884711350296051870b174602941bd837101522e6437185910e56224c44a887322ae0c145e148218da21b6437bc6f70a1615ac43a851f0fa3222441040a581462d5c05280a9a53a3a72052c38b014a23bc3e892d2814b1c2c5a088f106720cec5888a5b24360294054807b139a054494e8e3a8fa31b6436887d1112a21cc37b40a39d3e3ad48f28e81014623c44e681511c9247ce0818eca91df1c2c5a092d506062ca2051ceb51d3e1c541cb8ef916ae028c12092df1dd6091c96b8e6681473be41c080f71d3e479474081910e2e2c4405192d704e1028e3858b4104420c843ec87ef113a20e43e88895110a2e8c05184c5097e1cac3588564814709fc5888e2f0e162d045d188f311de03248f087710d3222048f987650ade15b452d8b7b014602bc73352f388f63c52975c23f1dd5) (ReplayFast.packedGroup 6 0x2c76a4039835a0544078805b0e6a481c01c87a10f4621c4430875d0f021ebc3bb87c500e605440c6805b000a05040a880f101c2037c06c805b00f2106c1a48ec51e060a0493885330bf2105c77e4349800e000c078805b0d0d00e639a81ad02a203c40c6805b038e07040bc83490efa1e0c44088610eb21f043bb87b100e600e40018007007600fc3438f030b4e1362343c18d04f60a9c06486870419136606680d31cc63bec9a28f00869306340788151038205e40e392070e2a1c2c1a482d706e21cd41cc81ad02760334069805b245e022c085817b1d8e05043e187c70b1e21c441e8f031ce23b443ae877904f60144059807300f2032401f84d9262a3c7a917c2d31d25481e385873502a203c409d818d01be034c02d91fd0eb21d7444088710efa1e843e181c703823b1c74d827b05420904121823b1d313b1e0bc81ad031a042c0bd81410b1e3c0c738827b0542399612091dc8e6b0d2416b81ad02a203c409d818d01c2036402d92d31d3a3c34045810b1cca3b1c01e81cb23fa1d643ae888110e21cd43be87a1003205040e3839b0a66169c7838f0b087e1042732c13b1d3a022c0a880f1031a0384069805b265e399477481c1240e0a043d180c910c212dc25e84c10ed64b1c78451fd80b648ba1abc14302a203c409d818d00b60d5c95a878f23fa3a7c77c810b264a49643be817902f6220499b8e670eb201d4948803d1d9147f695a818d02a20d5c078828723f94bee33f8ca8a56b0d5c097813b035e050c0a880f1031a037c02d8e951db2042c99292fb24b21e0472f817910e21f748ee93391da60a0c3fcc31906c10d5e097813b035e050c0a880f101be016c3fc8e951db24bec72f835702f2477499c92b51dae1c5c169826ea673090402d825b04be3b54760827d007a0a8403992bd0f850d5e97d8e5f02763a540a1815101e2063406f80d30e1607048ef87a306ae0c644308ed30f8a08ec12d824105423b5297dc13b1d2a022c0a1815101e2063406f80d30e1605ec0e091df0f460c644308ed30ed608ec120803b01394ad6045818d01be096c9488ed31d820a0c18c81cd23ba090411587b711064ad499c51df8216022c92081648ff304ec0a880f1031a038406f80d900b61c6438a82dd1d3e4bac045810b0ff205e40c592fb03820e5c3d087a304b621c44308eeb0e7a1d743c087770502050406491df00ea006420d83fb0736104478951df819a037c01e93531d911fe609d82dd1d3e022c97580f1025e063406680d300b64cdc9a38f1726ae00e401d803d007e399c7648f11016202cc9488241092e4d0c78a827b0966478a0a1c15101e204bc09d818d019a034c02d870b06f6050c16b83710ff20b7474f808b25f64cdc97593471e2e4d5c01c803b007a00fc7338ec91e2202cc948849726863c5413d84b323be01e29abc13b1d3e042c045815101e2038406c80d300b601d43ac88810e6a00641cd847b1e2a0e7c1d18f111e2610e42085347a66e04ec74f810b011604bc0d7815101e20384069805b26ae01d43ac88810e6a00641cd847b0b2e3c542d19346a6af03340698039007600fc73393451e214d1e09d8e9f011603c40c6805b00ea1d643ae888110e21cd43d0801903860e7c9a38f10a5d7037c069870b0392073c9755337825e04ec99b81aea68f0334069817b1cce013c9a2c49f01654c662d98596a5f704ec38582d706e20b7409781af02a203c40c681792632070c3d088710eba4bec99bc597266e16cc78b53378836038406c842508563c4c78883ab08214c6609d870b05ae0dc4097923b035d4bee0a892d981e2498602d8078a4831e34441879f247b070c91dc5a30b2d1fe61bd870b02860b5c1b883511db1050e0a880f10276063402d814306923a5404593250efa1e0c44088610eb21ddc95a80c90ff23b04917c03d00e51fe607880cd01a6016c03980390076397c94880b11daa097c91e434d80760d323c7c15101e209ec8fe434d82f602720a1c14306930544078818d051247f20a1c7190276062c0bc815101e204bc0c680e101a6016c74a808b02164c943be87830f02220443088710eb21ddc3c7816502ce050c76f919908ee47dc24b8edd1dc23b6c212803f00e9050e045818d0d8e1aec2ac8ee3035a0c0476c92e906921194064413b831a038406f80d30d8e1aec38591e5034a069c9a292fb0276050c18093371db23b8c756937526e23b4c96f823f048200c401a817508f605e476f808f069a0dfc9ae8ed526b2096c4308e5f0ed602721a6c15126ea4cdc0e087a310c21dac96b809d1cbd050e97d81a726660d3411184c50285088e38c8715011a02240478eaf1cc23bc496791f70a6616f477985a712e1050e999813b25f606940c6805b02863bac75780f102a20a2c0648775044621c4002923a84474bec9998eaf02a203c40d28eeb069a04ec0c680cd01be034c02d870b0ee21dd444088710eca1e743c0813f268e04241bd837f02ea3b9c0bc82ad2632090404e4143a5f606940c680d300b61c2c111814302a23acc75a9361050600ec08880c902ea1dc40bc88810eca027412482d31d55050e111813b25f606940c6805b0286001496c813f050649820a1c22302764bec0c680d300b61c2c0a18175021204fc3c188610eee101a111c0e9245d050e035822326ae0694111937702f20d3409d92fb031a))) (q (q (ReplayFast.packedGroup 6 0x3a640e7879280f34664789400b801606a403c82a385120a2c76c421f807a07ca03cc68f001606a403c813b05463b8c78c8ea9069a3bd418c821f0f8d1d363a68f2a8f8f0d3477a81cf02763aa4045818d01c2034c02d80c90ee61dd444188710f6e1ff411886591e56466423d8f2507360eb430393691e3d0d3609d8ea90116063407080df01b2034c02d870b047e00d40e481db08f63b44795803d097e1e4c06485f90c0e1dc479288810f090a8e347800b03520d343e387f900720a8c0d4872925d50a8e262818d00b6022c064877111021f040d487930e52037c069870b1dd63be411d824105451fe600581a902761ca474f47c78e2a002c0d4834d072e131409d818d011a1fe474a8e9f1d223a6c0e7837f0f8d0d36262868f0276063407080d300b60d340518e9523da491c74c92b9019219648cc847b0eea4a5c751839b075a21c475087fd26d147b609d818d01c2037c06c80d300b61c2c11f825b006a072472c8089007603243c987710bf2181c4408ea30f0b1d643c2434d801606a41a687291d690d36262868f031a016c04580c90ff21dc44408765001606a4394808b01be034c3858eeb0476096c120834d1ccd3a3e3948eea8ff31314347818d00b6022c064877510e21ebc3fe8773110620243db878d0ee222043b2800b035203840698761233211dc23d847d07361fe41d684d523ee3a3c90391ed1cd605ec963520781163b6c72f803f02f6027a8f6c05b1d8f181c9384e8f80b63ab475c8eb71c47181c9b447f981a6038400581a9098a063402d808b01921dcc441878d0f6e20243b0847b073646643ba88710ffa1fe47568ebd1d72109493647f98016034c07081a9098a063402d808b01921dcc441878d0f6e20243b0847708fa46643b88881102a1ca478b8f130b4e10942734761811613140c6870b0d021ca476c92eb1c5e3c542ac865919c208b4236846f06260c6c39187608d031c2c3408eb48f571964670468f801606a403c813b01be1c2c07880f301d203d47488eb51d7e3ac472d8ebd04b647dc75786819d760c6432c855919c1002e03c800b0276063406f80d300b61c2c7398e791d1a022c34093490d1e39ec11f803505121eac3c980f301d24d2c73e47ab81c203642fc86070bfa3a14747844508251e4e8f6820c8d1f002c73c828100f23a349a48681027639cc0458e23031a016c385868f1d12156432c8ce10e460c4c18d8e7501e203243b988830f1a1edc404822d08da11bc3b0c673002a0e9c1d4916702fe059a347c13b1ce6022c0c680e101a6016c8cc847b1d0a0e6c1d686071d06108420287fd10e21dd406480f11ce9136636186bb0e1608c467887b70c42220c8cc87731d1212fc0644079801606ac73c81ad1d0239d436386bb060201e497483490d0204ec739808b050e03c40c680e100b613643d9883d0ef21d8406484650972130c9688e8889b30a1c1a8820a80f3002c0d58e790d0204ec739808b035a3a041438e7501e21b1c35d8301031a016c03c820d0d1e39f43038e8523323a2425f80c90ee21dcc44088830eca1edc26c8e7b06321db632c82308d1f1a0409d8e7301163a040c6871505360e5c977868f0f8d1a0606f80d30e1607240e7823f1cf501e602d800b035606b4740813b1ce639e473a80f100f2022c14386c70d760c040c687150f661eac41e88810ef21f043b69343072e0a9c34092ee8edb06ac0058e7501e204ec739808b1cf206b47408287031a016c3d9883d0ef203243d788710f721db426c8e7b039e0c64348823089b304ec0d58e73011639d407880df01a61c2c11d825b04820d3472b407981160a1c0c680e101be034c385935f0f661ebc41e88710ef21f740648361063239ec11f803508f601b625f8e888017063406f805b0d8e1aec097800b00f21e4c0368345050e0b741808ec7240e03a491784d92462396c3d7825b10e23abc3ee87f8a45f0d14097813b035d481e0c682dd050e3b1c045805b24621ecc41e8779019247fe25f84c326b5136616e8ec7068a1c541cb814309b2317a77dc24104753b1e09d8e9080db01b40058eb498b3196477547c78512016c07980c90ee21dd444088710f821ebc153820d0cfa17e4690406d801621b475f807902763a44036813b1d22022c0c68eb307163ac40798eb1098a4b349648eae8f27002c09d87c710da1e4c748486d835a3ad23c9c00b0f8e3afc1bd806d1d691e16209841b00ed1d16444886d0d7101b603c800b0e160dc416b828900b6042c62c8ebb0ab212f4045818d01c2036403592310f6620f43bc87450f0a1e4c0649325028a059c95180f500da14cc0bc8ebd1d724ca421f81cb08220e6c00c4c59831a038406f80d30e16466423d8eb9006a14cc11f81451d5e1e0c14091ff23cd1f1e03c812f0d8e1aec1a282dd06021f16385877d86962c5a26cc2dd050e136239ac1cf06321a1e120822a89b3022c3438eb909b24c6475e44d9831a016c07a84b509b11a1e045818d00b6466475d859708ca16cc75e80f509b303243ba88710f5e48c21abc35118890d261a8935c82871c2c62c8359197101e60058eac80731ca476c400b82860d5c01c800b00f20b5c9698ed680f3002c0a18357007206b477192b3255649ac09d8e9502a203c40c680df00b64c9492c878302f6218472f877704b603241428ed280170d5c0a18039025e) (ReplayFast.packedGroup 6 0x42c97c4ec386324aca59fc13b00164ccc923822b045e07347688659167d39a697b82d305f53996261800b0276038406f80d901a64d1c23d92eb075a3a82298c13b00164ccc92384c3031a016c14580c90eea21c43c0877111021e742988e6526ae3aba732c5310276002c99992470986063402d828b01921dcc44187b70f1a04fc06680df06320594009822b04820ac2719c47d08ed14c6298817925ca04ec0059333248e130c0c6805b051603243bb88610fbe1dcc44187b70f1a04fc06680d31c660c64994816b269600540098e6904560904058934d084a39ba719c17925ca04ec0059333248e130c0c6805b051603243b88881102a1d6409f80cd01a63bcc757842502f63984948804f01663b0c23e803d09ce06dc03a453182f204ec0059333248e130c0c6805b051603243bb88610fbe1dcc44187b7027e057c994934b0a62001c01e8ec31cba39941154531a5ca1c5438c92c70b7a06ac2d1800b266604ec923828b0986063402d80c90ee6220c3db815f027e1dd4438877710c21f7c994934b0ade05740bc87810ee2220440a80cd01a639a473b935b0a6238cc75e8e5b084a02cc23e84e69c674b9409d800b2666491c261818d00b60a2c064877510e21e043b888810f3a1d640be8151264a01d40e382d7084a4ba47798e330c9a195c16f52c78b2e4b1a9adc13b00164ccc923818d1cee4d6472d8eaf26b63aaa73bce7b1cae39dc9add1dd0d0f0734343535980b605440a0534b82f63abc75581cd049208aa963c13f098604ec0059333248e063402d828b01921ddc43087df02be4ca40bc8345035e4d640bd92e50016038406f80d901a61c643638717021e39a409682d50a5e4d2c17792c709494d2e07080cd01a611dc0598e6d0ab239c2734c00b26660a2c261813f0276491c0c680cd01be036402b804f1cc24d2c734535980164ccc1458345098604fc09d9247031a038406680df01b2034c7578ebf26961a0475b83ad08f54ca6005828b031a033406f80d903b24d62972c13b00164ccc92384c3031a016c14580c90eea21c43c0877111021e749728eaf25e64ca49abd1df25654ca63b888810eb204fc005933300b605e49488ec3009e00f49948eed084201da972d2e5268e04ec0059333248e130c0c6805b051603243b988830f6e0c649ad822b04824d5a9add2e5268e0c6409d800b2666491c261818d00b60a2c064877710c21f7c09f80cd01be03640e4828b26b3085c16b936306c14d5e09f9353819a037c158534d8276002c99992470986063402d828b01921ddc43087df0eea21c43fe813f019a037c06c84050bf20ab610e82ad05ae0dec1b0534b80b603243bb88610fbe1dd443887fd0ee6220c3db8421073a10142fc8219043a072416b822b269a0d829a4c1d703aa19cc8b3534780164ccc09d9345a572028a99cc65908dd4ca606680d326894c6618b93158622459a8efc13b00164ccc74c818d00b6477a979c00b26663abc09d8e99031a016c730817b0e523bd48efc1ab1cf6054499291df068e0702972c4c30276002c9999247031a038406f80d901a6016c23b847b091e47dc23e92e51dda0a2c97580c8a5cb0e6c0108033006a1ca497252eb8eea21c43fe839b006a016c210936708094b9609d800b2666491c261818d00b60a0c064877111021fc438c818b25ca3adc01f8421079e146409652e58506130c09d800b2666491c02d92e503563aa478f92eb1ce14b9614184c30276002c999924700b64b947418e571ce64bae01f928aa5cb04ec0059333248e130c0c6805b050603243ba88710f021dc4440875901be03640a892e51d4200fc2108074a5cb4c9416b8216a5a705448ef45b78b4e16da968d22d1e1948c69168e7ea3ab4af440c413f801648c409f800d1df104fe9189263027d39f61a0916688cf0a0c18c8015002e05ac2338230827f04ec0059333248e48c47738283031a016c064877510e21e0409d92311d36002c9998ee70632063402d87171d621ca478181ab1cfa0544085813f23be0b5c0bc817b1cc6475413791dca58f11ec01a8216a5571ca4781527d80b649f2918c05b0276002c918800d26661a3c75a9247031a4aac757865923fe03243ba88710ffa47fc07080d300b61a3475d919908f63ae41cd83ad080a108475b42df85be0b6c8b352b587b617d2955c0a325563aba959c7291de94aae18c926ca5474664795526d8e162d0291ac00b26663bac09d924701c2034c02d803d039a0064116839b0cb24bca918c00b2666038406987150e2e00341cb868f246248d4936837f1dd63c1434e8f1b254600d40ec847b04de3c5432c8b10a547002c09d8e9f2666491c0c680df01b2016c10c82170c220b5c1778f131d02130c0a89236a4db002c0068715072e48c491a93330d1e04ec0059333248e063402d868923c548d614e925ea4631c54005800d072e4ccc09d870b246248d46888cc11a4a089474c8eeb0e52058c0af83591dea06ac73d926b82a2496291ad3330e160dfc91a8eeaa463002c999800d0d1e1c541cb813b031a016c38c871724d60dfc9188e9f013205ec0c5827114f149ae92382a50d223492918c0e106fe48c425c84bf09864b92918c13b00164ccc923818d00b64782917c1512649481e78c81ab1d0147b63b880c88ff347dc78a47c786fe0c645e9468fa6ee09f4775434da48e)) (q (ReplayFast.packedGroup 6 0x491c0c6805b0e1610440d681ab1cee04fc16f9199038205a43c688830ee64824064416982ce05a408583191d010706005815b035a39dc09d9333248e063402d8b3f0e7a032209fc411035a01b40ad80e10e1605e40e0813f0d0e4664904d2e306321a4467046879d721dec25c817b254d04fe0bc81c10016056c20881ad1cee06ac036813f02764ccc923818d00b603243b887731102220c3ac878d0f6e202434391992412042c0b583191d6a3c5499b81512672002403a52099d023a2423393388d0f3c4c18c86868383002c0ad8411035a39dc0d59333167e0702208c00b2666104473b8285027e481e9168ee88823002c09f815b244601b409d9333248e063402d80c9240e48b40d4923524123acc8cc813b00164ccc923818d00b603243b9888310121dc4440875900da39fc0a8841126723c22208c0e101b2016c1cd80090822106c03a523582b63c1a904c00b26663ba2903c773110620243db878d248e0634903816902ce00548ef83191e26466499c8f14a40f0334069817923be481c7898eb5233205ec78a8e670cb2013c236847d0165481e38583190d0e33848cc91ff8e524db28efd2b31dd53a0e3948f2a8ebb15bc18c86590ab2156c233822f046211ac71a872506824d220d7ce8d0ab23a22063c7291e4901b60ad800b031a06bc0d681ab018e39dc3ae8e8305be4664971831900da4b4c8ff42df835606b40ad813b00164ccc923818d1d723a1416f815124813a0e9998b3e9cef0a14999828b1dd51d7606381af035606b40ad813b00164ccc923818d00b603243b988830f1a1edc16f91990e7a1d740b2801302164924118475d835e031c39e877111021e740d68589031a0c64903473d8eea21c43c0877111021e740d6800b26663bac8ef8eae85bf3a147778f1302164caa063c1af03560b7c8ff800b2666056c59f80c702ba057c0bc813f0276491c07080d900b605ec25c84bf254e3a247368f2102a24a448ee8ecf048200f40e6822b0f7221c439e875d003201d41cd841b08213996438873c967f12fc96742df835e06b4005933305be21b6145923c85bf06bc0d681ab02be05e40ad813f0276002c9999247031a0334069805b01921dc43b987751102220c43887590f3a1e343db88090f020704343919905be21b475d84670cb211ac117847d0136090405b8e5a85bf05742b7815f02f206ac0d6813f0276002c9999247031a016c0be817b167e05449ac93250a1a0b5c2cb85a3038e399432686570cb23c5471882de9ccb054409d800b2666491c02d823125d2001c99b8074967f395c9488e768d0f05e475c817b1cd64a448ee86871d99070609d800b2666491c0c6805b01921dd443887810ee222043ce813f1dd63abc73d92f325224daa0d7c15b0276002c9999247031a016c3858407244639940d7828501921dc43ba888110e21e743c08b3f1d063a340e08ebe9d072cfc005933302b6101c09d8e65050a488c923818d0ab248248cc8ebb1d063a22904c15b0276002c9999247031a3ae47428e8382a2482259fc13b00164ccc923815b2446063402d8407050a03243b988830f6e05e40af8e8302be05e409d800b2666491c09f815b2446063402d84071cca0a14064877510e21e043fe877311061edc2ac923523323aec744817b1cda4a448ee8241167d48d60ae818d1d723a142c893589ccb002c0ad92232666101c09d9247031a016c0d4853106320a0c0648e650ee6220c3c687b702ca004c11892318e523c948cc936ca447131479284bf254539960bc800b2666056c20381a90a620a0c18c813b248e063402d80c90ee6220c3db8e651d073c9475f919902f63cac738865923ba09041174e658e5214c67898f192332156478a4407a59e156477a415b8276002c9999247031a016c261815b1d323994203415b82b61c2c298878399c219fc671453182b6493c298818d24461e0c0d6886d25a63a023c1d24f098604ec0059333248e063402d8e8301920a143c1810b1cf53a0e7419223a49e130c0ae9235035a1e0c963415b82b6493c29884c30276002c9999247031a016c911923101924bac9725231a49e14c409f813b00164ccc923818d0ee6220c3c68167021648c4740522382b6493c29884c30276002c9999247031a016c0b1922301921e0c975c1ad247b0a14775478380164ccc0c680e101a6016c1428eaf1cf63bd4299855926b23bc43c1847b10c20e6c1d687ff0806108477652238a6206343b888810f3a3a0c2c481ad240f21b4903815124793a0e3ba88710f021dc4440879d249e04fc005813b031a016c38581af245a3acc74181c182a2070491193249d07493c261800b01c2037c06c80d31d1a1564744847b25d60eb4741524f8a62130c09d800b2666491c0c6805b025e06a49038eeb050a03243b9888310124be49278f14a5f304ec0059333248e130c0c6805b0a623bac14280c901c2037c06c80d325ef11ec97583ad1e21056e0af815b246a06b491a81a900164ccc96392e5850a39ec77a85330d263712963d235035204fc005922d098604ec9999247031a016c064877510e21e047598e7f26b214cc786523582f214c4261813f0276002c9999247031a016c7758eb5050a05ec0648e670ee64a448ee88831d92090439c87b7246914c6261813b00164ccc923818d00b60a2c06485311cc93b0e9238ec302d6) (q (ReplayFast.packedGroup 6 0x18162fd8cf08c031a1467a45939dc61b0c35d870b1e4a1186310837d8c0e33c212dc28d04b505a609f8f2b097e05a478c82511dea19641be840b9dc64b44006437d827e094477a808b02b21c2c16c8f032592164c5a042d980161c2c1488eb706e90946045800b00b61c2c04a9305052a3b8c11f83790512072416b820b0f6620f43bc80c903a7063c75f4169827e12fc045805b03320a2c064877311061e343db880902d24ccc77a865906321d74118801302c905a609f84bf0116066402d828b01921dcc44187b71dc605a477a86590632073c1184169827e3b8c25f808b0332016c14580c90aaa156c71a81691e06094434f86990d3a3cbc79882d9019e038c0e98f25088213fc23e837c880f19548b3437d897e03243b98883101219fc342846b002e1e4a0e9c4bf0116066414580c90eea21c43d787fd0d861aec1fb83a30c0e18843c9840b041e4a1c0e881d30dce4c5216cc0950016016c385823f05be072426487930c0e3c92128c095051603243ba88710f5e1dc444087c11c6a1c2c15391e106fa090411e81c903b61e4c1058ed10c0a180416c825122cd05a604a877311061ce43b888810eca04fc045805b0e160a3412d823b047e39c412081c900760576911809d08c2051e0ae8018827f002c0a387f90e5205a407880e901ea04fc14b8ef7001905a60b481470ff21ca41428097098a066c045805b01921dc43ba888110e21d9440a87fd2472003477c8531080e3c5c755813e9cd3091c7345239898a022c0cd8169028e1fe4394828500b603243ba88710ffa1dc4440881500160a3c34092411e2e48b47854eab848e131c734ce332445388e06882b48ff3051c3fc87291c4603cc07480f5027e0a447344e23828e05a43fc8729012e038c23d83ad073609dc8cc84c50336022c02d80c90eea21c43fe8e23052249247558607167d388e02d85311db2388c78847f9828e002c3fc80f101e603d47348ef78d023af23fcc1690e520a140a39199098a066c045805b01921dc43ba888110e2205491c87f924912cfe77b8ed68ff31ebc3fe8285012e002c2c684070ff245c4263847708f600a41cd80e5167e13e434686851c1149267898edd25923bf291cc4c50116066c0b48729050a016c064877510e21ebc3fe8771110220540a3919900161a0491c9241a332002c3858407247b3c4c1ba838b1e0d48e63fc8f22a413002c3858cdb9db248241ba480d85ae0de2340c0970d011fe6142800b00b61c2c7708f17039e181c1bc82d704211a0626381070d0211ea203c05b084a025c2c8858d0806139c1cd847d08f105a60a384c50336022c005870b0e5205a499984071dd60a5c1bc8375017a0b5c179837b1cf63abc085853324d6495c0af869319b505a63948147012e13140cd808b02d220340718277052a0a3423d85311db23be41d6860701e61fe4788480d82d2051c005870b017a2034151827f05120dd476a920987163b5a406c0970e1608fc01a847908fa11ec263823b04821aec8cc86c30c4213140cd808b00b603243b888810eca20549119209015e1634406928509d63b843038f22901b19fc342928702be2bd20b4c729028e4664262819b0116016c7698eeb051205a405e9281246905a67698289080e051c04b80e308ee11ec23e839b075a05a440652358f02002c385837905ae48e473d92a11dd139a673491f71e0102f604b800b0e16039c07980e901ea02f411f802701ca131c780825b1cdd488e01d80a0a41339bc72f8e6b084a1e16303927c828f1564262819b0116051c3c28ef10e523c5414b8291241248f23c2c1470ab248d20a3c559028e3bc414284c50336022c02d8785019248260788eba8f0b15640a38ef1050a066c005805b0e161dd443887810f5e1ca478a837905ae48249118ede828f1564262819b011649040a38784a48303cc0748eff04b639b291ecedf25923bfa91ac2950e523c52911c2f3035e48bc75d478580b61c2c04a9305047e3b7c01380350392076c1448ecf019200f43b88793110217e43c2929aa413016c8f3414781ba035c2ac84c50336022c005805b0e164c1411f8edf0062072414480c90eea21c43d7820b05ae051c1bc81af05ba3c5276dc4b300b60e8c76d4f0d80b63b6e21284049d6f0e2c786413b80b61c2c982823f1dc6076c143813b1da13aae02d84c125022cfa734c0f301d2398a59fc05b0ffa1ebc202842124e23b6a406c5590336022c02d80bd259e3bb4074803b09821084036c06d01911fe6210927c85bf1c2c04a823f004e0b7a3ddc2470f8d0b7e38b870b012a08ec11f80e503b60b7a39ec05b0392005c0e7840526ce3b7a343d33d01391a0601480e48823090c96542df820209d20e0c5f90f2505a604580f5084a203209dc0c9007a01b63ba92bd00ed002e09d806d01d203d40058e591d4e47dc9a3415b9ce247dc797413f9e323c5c73385590ff102f677a8e611de615648fb8ef0801701b407980f100163ac405e922d1d6502f603680f101d2396c07a8ebd23ee3aec00593331d5e19643858eb5017a0c641cf8ce11d6e118424f8cca817b01b407880e91cb603d475e91f71d76002c9998eaf0cb203cc75880bd0276491c06c86c70d763ad434083191d7e06ac73a810b027e39a4755413f80b600f40e687bb046101b609d815b00da3a8c8cc934680db01b409d800b2666) (ReplayFast.packedGroup 6 0x1a345e041638016038c385821f017a134491e8147843e02f426884cb0d861aec0a38f1702c6003477086210c0e2eec33f8bbc82c7002c071870b043e02f426581471e2e0dd41c58f0a828f087c05e84cf09621624045805b0e1610940a3828502c608bc0068f151c5e3be42aa86590d3e33d40b0831301921dc43ba888110e220543fe84e91db6120c3019294845f02f42658163028e0a1421284cf09a212c4045815900b61b0c35d870b0c4208bc32c81d7019205843008cf2845f002c02d8eff253649d20ebc77510e21ff43b88881102a109476d86071daa165c34f81d682c7087c05e84cf0eba058c78a922d1e11058e0b18147050a0344071808b0e161964117860119e108be2fc8edb0ff60ac444182410f6e08ba0b1c75d017a133c071821f00161c2c0af8163101a3c541bc837505ae0bcc1bd8cdb9d7649ac744480d8962022c05e8147050a016c0b080c90eea21c43fe87711102205475b475d843e02f40a384cf01c6002c385875d101a3c541ba838b1e11203605e86bb09a21b0c310821f01c6002c385865919e2181c66d475d843e02f40a38285099e12c4071808b0016016c385816101921dd443887fd0f5e48240e786071db608444068f14828f087c0a3875d26660034775475d817a132c0a3842509a212c40ac86c30d7618843b38e2902c233cc303875d1da933ce3858cf29c533aac3bcc27f05123b523b3c05b00d63b9c76986072489051e10f81472666481c7754147817a133c26884cb0962022c02d86c30d7618843b38e211992051c12d8ed305121de48cd874a828f051c0c78e5a99931c6438b8099090a12ac6644e218e1638a2664c70b19961a346644767843e02f425880e30116002c385816102be38843b3814704b63bac1ba838b1dd1051e05e84cf096239840a38e5e9c4302f426784b11de23b7c0a3c289028d1d9e01d8485013e1d9c44188170e6d087e05e800b043e03c47108f31a51a3ae278fc2dd1cfb19646264e6f899613447914e21843e03c407480f51cb602440798eb11c620c64073800b1c4239f473791f71d7939f6033828f01c9388605e84cf1c4139be1fb86c30d761c2c3108ebb1d5a19641be44619e5219642304e319d5e096c72d4e279cde096c7794e21843e03d407480f3017a132c7948f011cde096c77987b38632196493641d58f1a1edc40481d488c30fdc36186bb0e161184770421f817a002c90a821e8e7b10ac2734245812e11ec1d6802908ee1c5c147868101ca03fc8be421f817a002c10f84b10b4108c61bf8cbe843f087c1418199017a022c005805b01921dcc441878d0f6e202411881d5251a3c8209fc199011604fa118c0bd0016168410f82830116066402d80c90ee6220c3c687b71012075471887b300ce1dd443887fd0ee2220440a8319017a162407184cb1e52109439e8231045609042338eff0eba091434f840509d20e948b4446781a2038c15841d78b4613b20eac31905060664045870b0ab61554233865908d608c449e822f08fa19cc00981cd03ae0754120872502ca05e41a0809b22ce3884713805101711ece1fb821f0506022c0cc805b01921dcc44188090f6e1e3418c86c30d761c2c31087b31c534a6c679d28719e51ece35d83f70d86188418c82830332022c385855b0aaa119c32c846b046233c411786730026073c0eb81d50c0605947148e7c8e6f109491d84e6843f02f410f800b2429087e05e800b0e6e0a2c0cc80bd0116002c02d80c90ee21dd44408871102a1ff410f93331de21ecc767cecf1da3002c2d04ecfa666132c7798eb7884a3b6c2cb85a30d0a13b210fc0bd0ff23adc05e81990116087a766c00b251a3b7210fc28b00b603240058e5d012a002c385823b047e09040e481db251a1dc444087a5043e3b3275bc28b03323aae045805b0192002c39c89371cbb038c2d04937812a1dc444087a50e1608ec11f82410392076c10f8ec08e73025402d800b0e16181c2d080e3047e05760e48792828f0254045805b019202f4005870b051a4cbc12d823b047e09040e48147251a3c843b988830e721dc444087650116016c7668e6b007a05720a3c08b00b603243b988830e721dc44408765126e00f434c8edf1cbe0e8c0a3469980b61a6249bc77311061ce43b888810eca022c02d8ecf1cba0e8c01d8147828e02723fcc28b0116066402d80c90eea21c43fe800b1de23b4c3bc87b3a51a3bba3bcc00b0c0e3b6c0b48ef28e6f4a343bd416989961cda0adc27d050e3b5209fc10b05ba495a05ec13f02d2466479280bd02b6053478c81d30817102c14284c30116016c0e786998c0e1e4a0a6c15b0116066418c814c82b703a407a815a829b0a1434c91991e4a130c04b805b01921dc44408765029a3c0c93e875d1e5e47dc2638e691ce11d76385869f0d1a33d20a6d1990d323c94261828500b603243b888810eea21c43fe87af029a019c3b988830f6e2054005828f0d023cbc3ae8f0d0bf208640e4868d04611d7614280970736005c23c823108fa19fc274414d850a3c94005805b0d861aec3858ee30c42073c3038211126e0b5c16e814d1d1902f609f816923323c94261809701163bd49828ee30512181c05e82511e3206643ae40bd827e3bd40b480f3017a0a34781475d8d32466493e8f248d3346647928421084a3c7c8b88f2e82d304fc0b480f11d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c62004c00b0012031c0b48291098a130c25f92930d021dec16cd28d1e5505a625884b50b423b0a063c0090e160a4400583750716476c05e8169018e0b6477081070d02039476f80951302196476942d9801202f40b480c70e160a4400583750716476c16c8f071e1646640838f0901ca02544c086591dd10b66063816900121c2c148800b06ea0e2c8ed80bd0d861aec1fb86210c0e3c2c4be810701c9074e33f8dea82d3031c004870b0522002c1ba838b02d23c1c2648f0a818f002c0b481d3031e3cc406341d382d20024385829100160dd41c58ed70e160a4400583750716074c9468f0683a71cdc26a800b05221c2c1bc82d70e321c542de81d305b109461288ef48e6f002c148870b06ea0e2c75941d38116016c14480bd0b4e37a4346813a82d3002400582910e160dd41c58169031e3aca0b4c0090e160a44005837507163b5c005800905221c2c1bc82d70116016c14486070277495406440c78336074a03cc28123cd002605e80c700124b8c39b8078801300240638f17001604ec0b48f18827700240638f17020e38bc76c80bd0116002c02d870b033604ec15180c90ee6220c3c687b710121cdc789806923323c5462c80e5051a3bac0e7865926723384116846d002a0e9c1d4831b06261c8c33981670af6459a62cc09518b2260239bced908ef1b0c35d83f708ed04ee00480c71e2e3b6405e86c30d76132423b8f12818f002c09d84b10b42031a39ac4b1001616742d98f22818f131426184bf2546031a09dc13b00123b4405e86c30d76132c2688e6f1dc211de310846e82773adc004813b017a1c2c23b91990e6a0c648ff8ce08e6b01a400587291e5e3bd4083816288ef02f436186bb0c42031c237c6071bea19fc6fb413b80120a8c09d80c70992087e3948f2e82771b0c35d83f70c423adc0cc808b00b603243ba88710f5e038c06b80bd0e16181c66f831906b21ca477a92730421002625c80091db204ec00585a1017a022c26884cf1e263c5430383a31db645c43fd81c191062022004c4b90276002c00485a082c7025414680e4828f025c23b4009833204ec05e808b00b6134426782a301921dc43b988811106205440480091dba3b7c1d1846f0e6d0026045819900b603243b9888310121edc3b888810eca133c26880e301ae02f43858147084a3c8410f846d08d219640048734828f022c0cc805b01921dcc44188090f6e1dc4440875909a2133c05e81471e42087c0b18468828f022c0cc8784827702f4045805b028e04ec7618eab1e323b64789819b00d2466478a82a301921dc43b9888111061d6440491710736005c0b1841b0382104a761c4b709661d32755c13b028e0a8c0638eb72332022c0cc805b01921dcc4418809017a3aac7618f1d1ded3b0e20d80690116066402d80c90eea21c43d7877311061e3405e839b002a005c2098ec302d53aae8cc87731106202405e808b1d563c748cc8ef78ee6220c40480bd01163bda003c05b01921dc4440875900ee001c3c9413b828e02f4045805b01ae038c258813b1e3238bc789819b23323c5415180c90ee21dcc44088830eca1e343db880922e2002400a8017074e0ea40b581670676481c775831b0cb208b423687230ce612048b352078e16096c11d8e67048212140505171a67211a4775848504b6399a09dc4b1028e02f4045805b03320a8c064877311062024063919902763bdc78ed3391d053bde3948f2b1dea11a412d84851ce104ee0a3805b017a12c4045819905460324063877311061e3475b813b08361dd443887af01ba0e6c00a801702d61054761c5f906b2084275bc7291dc504ee8cc87731106202475581990962038c06b80bd01161ca409d8f2b26723bd2755c77111021d640b147359dde096c11d8e6b0482028210fc28701a2035c045847d08fe121478e8e6b04b6014c77787350169058e02d8eaa828f02f4045805b0d861aec1fb84b5084a051c1518621043e3c6476c819b0c0e03246fa87710eea19fc4408871102a1ff4276858f02c5087e0a382a3096a022c02d8199043e0322237d339090a1006769825b1cbd087e02d84b5084a0fdc3ba88710ffa058c3b9888310121e343b88881102a1d640cc86bb0d86188410f809708ee11ec23e839b09d21a14786421f89aa1c5438c85bd084a12d41fb80bd0116087c786929b0c0e11bc7718ead0cfa4d9210fc0bd0116016c00480150746100403a81671d7606dc6f3416387ee100c204839b0746180c94d4147884a12d41fb80bd0116016c36186bb028e3c6476c819b0546188430380c91bea1dc43ba867f110221c440a87fd09da163c2044147884a12d41fb84d50116016c0cc82a309a603240b1821f01ba002c0a3421f8116066402d80c90ee6220c3c680e301ae02f40ac870b1d8604ec11f853303921a6473c41638eea21c43fe877311061e343b88881102a1d640cc80d7084a12d405e808b00b6100c204839b0012005423c807502ce11f427381b70c0e3ab20a3c10f029102f6005870b017a087c0a380e701e203cc07480f51d6a3ac472d829106ea024475e838b0996058a300c6c30d76180477e4eab801201da0a3c0bd0016051c2d0480d82b21c2c0c791d11d6a0bcc1bc475d85223bda301c09708f5058e8ed80e4828f087c05e86c30d7613440a38f131cde058c77e800d0c031a7c310822f977a) (ReplayFast.packedGroup 6 0x1ca475c41698416002c0b482a309a6001405e808b00b61c2c3268ed906261a7c1d280950bf247843c9824125b91936151808b00b603243b888810f82134c05e870b0d3e338c153c34b054d082e2698005017a082c999864d06273c4c775869f23320c4a326d333000a02f432684d1101919363858eef0d3e0c64671420b89a602f432684d1018e02f4269864d23320a8c07180d70116016c385820b1e2a1a7c6fc91e10cb2090411d8eea841702f432684d101c6035c3858657047e08ec0e482411d6e022c02d80c90eea21c43d780bd23c6082c16b83488caf001405e880c8c9b1b0c35d86210749134e00480051df23bf42698ed12555134e00484d12555001600480bd0d861aec1fb8005001a18841d281d71daa181c01cc67f1be9001601c800b02d21934999886d017a00242698039084a022c02d80c90ee21dcc4408883102a20240028eeb0d3e12044c284e91c663c52002c64d266621b4045805b01921dcc441878d0ee2220440a8759017a00242698039084a002c32b83190009195e34f84ed0e52168c2ce8ef48c9b002401c80bd07ee1aec36186210016168418d83a58d3e075a18dd2ab1df105a62d080c68073002405e80392666003426981690332031c77584cf0d3e0c4e78a86591bf105a605e800900724ccc00684d310da1094045805b01921dc43b987751102220c4388759102a1e343fe8169000a0c6418d83131c5e1a7c6fc84ed09d2195c326868d0ae63c3420486e3074a459a002c0bd0116016c0b5800500ed134e38593350f0505a67758ee70d3e37e4394868d1dea3b6c2678ef0807310941fb8009017a1b0c35d86210ef200e40cc81d70d3e05a477c41d79bf21a346fb416980b63b540b486070e8d00e6004877901c6022c005805b0e160324269877510e21ebc01c837905ae4b1459f403980121de4269808b00b603241fb86bb0d86188421280390e6a3b8c76c84cf0632075c710403980121de401c873581161e12269c00901c6035c385815909aa10943b3823f006a0fdc045805b01921dc444088150e6a1e0471484d28f03109423c847d0d3e13a23b3c3f70d761b0c31087668e6b3b5476281cb0d31102e07180d70e1608fc11d81c90482487a0b4c00b01c61c2c1bc82d701ae499c76a4009817a002c0048067051e05a425884b9098a12fc122810701ca1a444c043a7a51a1cd2122cf2f1e5209142ce416980120a3c00583a702d20024147933300ce02f404581590016016c38c870b08163a041ba837906f60b5c179897d1d660a14064877510e21e0475581070d02039404889810316196445c8ebb02f639b2759c00b1de63abc73d810702a2042c0729259012205ec730497d8116016c349828501921dd443887811d5613244be4eab80b63af49178e8a9d03102c0b48009051e4ccc03380bd001639bc74087291d853a0678b81070d023b3c0724e6f9cde1c8c406c7291ced1c8e78b84c91e251a4e77984c91ddd102e004828f266602f4005870b0e460de416b880d1d021a4c2d0840a901b1c8c004800b051e1c2c1bc82d702d24ccc05e808b00b63a04349840b0996133c7798f29050a2032740c7230012002c147870b06f20bcc0b49333017a022c02d8e8b1cf61a041428e89101b032424081c10ee51a4e045810b0a66371434992568e4705a4004828f266602f4045800b00b6203443680c90ee6220c40487230e523aca406c16900124ccc045805b101a21b40648e811e2e132c78c4e818ee6220c404816900124ccc05e808b1d56053426584cf09023ca2406c16900120a3c99980bd0116002c02d886d01921dcc44188090e521c8e7758f170d02120478a416980120a3c0058169074f0664406416982d20024005828f0e160de417982d7245a4ccc391416982d200240058e81074e3b0c78c928d1e253b3e62c8f149d874ccc05e800b1d73168473bc70b1e4a3bd48cc83190f563caa1d3c08b00b600247408e7701921dcc4418809266602f438587291c5e3bac7899199074e3c52740c16900124ccc05e808b0016016c740886d01921dcc44188091d663bac78c84810b3a091478a4eb38ee6220c40480092666002c2d0814d817a022c77a814d09023caa740c16900120a3c9998067017a022c02d886d01921dcc44188090e523bac2408f15012e4bda0b4c009051e4ccc005870b02d20d141bc922d101a0b5c179872292fb3a149178eb88e47022c02d8ee9050a03243ba88710f0239fc99281511d6512061d193388817102c77a43a99bd2163c6e2416982d20ea40cc80c709a23c4a1d4c16900124ccc43680bd0116016c38580c90ee6220c404897d1c5e3bac789919909a23c5478c83a78cb245c4670846d074e0ea418d83130e461204241916692fb00249998169017a1c2c39482ad0fbf0c643c142ad9dea134477741698012002c1568199032e05a474042ad80124ccc43680bd0116016c064897d0ee6220c40482ad1e32133c78a83a322e10ab6004933310da022c02d80c90eee21843ef877510e21ff43b988830f6e1e344be80d1051e019c05e8eab063205ac00a80131e1a08ac2fc824105593aae9998ef5099e1dd443887fd0ee2220440a93331d9e3bc24bec425001202f4045800b00b603243ba88710ffa1ca44be816982d23c124bece810a663714346840882d3019c17793030062053a063c1990336)) (q (ReplayFast.packedGroup 6 0xe6c1d68ea10842100c29985a11d510d6e00591e50636180c0198148800f0684002800b000e02de90a80b6800f06848cc8097000a002c385800704a23a8a003c03d0342025c005870b000e05dc019844108f5001e0ad845f000a016c74d8e95252e130c079831b0c060eb47508421000e1d1c008820c8637133c18d41a186b60d240d0435b86b64ccc1a4814288ef3bfc32c8ee686b700f4151834907ee1aec36186210ef600140a18ea51d2a181c23b835b19e511de04780051d3603cc39c92ec88df155c2a79166881703c40798eb086931c2c049840a854f4ddc3478ee6807b0014005870b007a087e1538e9e834300140058ea3251a4bb201ec03d0016168400593110635050e0029344807b0014051800b01c600f410f80b702864ccc14581a10d2619642378f2109923ca20d0c0e301ba4ccc1a491e50e16035c0058177006204249078179043e12c498182d708ee1a040d08f2f1d163bcc299808d24ad11de06880e3000a028c15a837b08ee196466d44779cf649ac7574349800a028c0058ea70d024ae20a1c005007a087c06b800b0e16050c128834888df46643408f2286933a9c2648ea2843f038c06b80050146002c38584cb099e3a9c79481770cb200c411f8ef2828700f4071800b02861a0410f4143800a02dc15180d700161c2c12884b101c6035c00280a30e163a5475292b9011e096c11f8e59039203a434c403d8692050c01e9333000a028c91892b288db1ca43a6403d800a0d240a180b7054600f20a1c0e301ae0014051800b251a133c0a186591e4100f606b800b0e16094407a84b101c6035c00280a300b61c2c751919925723a94997825b0476023c7498e590482032401e8485251202821a4c0d700161c2c128834888831c2c06b840b801609421d3c6591cf50e963038ed286930014051834926660e921a4c0050516109407a84b101463a543038349074b4ae426792ec8693001402d825b2496396218dc00525d90c4e1438ed2854f024c128c11102ed068607880f51d7905a69098758817b024c05e4143800a002c3858ea31dde02f69348176816f06740d08e8d23ca3aa2002c00501e203cc75880b7000a03c439b40b78286002c05e800501e603a407a80b702d2399c8fb87b51e29091676c86c30d76188478986071be9082e43487ef0fda0e220b4c70b017a1f7c0a1c00501e603c4758800501d203c471840b78d861aec3858f011e2e389c18c872919c23cbc32c868d1e52337c8cc84cf048a188200bc37f197100261a48142800b0024002800b098a130c25f83a70e99002600480bd02d2005c0068779016e016c03586c30d761c2c59c8ba30d1a089432c867f1742465c8cc8620816f002400b800d0ef205a400280bd01160564005805b0d861aec05b820b06263b4c5d1868d0cfe2e8431083f7259e4a0c92180c90e764782105c00502d2005c05b8009001a1de4045805b0996082c064819b04a1082e00580170e16038c1bc82d706ea0dec0028169016e13242658009001a1de43ba8871246a11dc0a6c05b081502de779829500161c2c1bc82d706ea0dec02d8ef3012a4c148fc823f1dc209040e4827b243d005e0b48005001202f4045805b04160a9c999868f01921dcc441878d0f6e20240a683a506363c5c78991991e2a316432c933908da005400b847d02ce08b40bc8241048e399c08080b6874b0534002820b0116016c0b48009054e4ccc34780c90ee6220c404877111021d9405e83a51e2e120478a809723ee131c7348e66874b053405e831b86321c2c3c1414d800a0a9c99980bd00163bac0a68e6f074905360a682a700164ccc16fc5a123bd05361539333000a3bcc775820b0116016c0b480090d1e03243b988831012132c394814c854f00141058169017a022c02d82a301921dc43b987751102220c43887c10f1a1edc40487af08de0b7c1538f171e263b648cc8f1524e24ce42fc839f0b363c42153c0bd000a088473782a30416022c385831919c205ac009822b048e4a9c95b80bd00b60a9c93842df88de0014105808b00b60a8c064877111021d6400480bd0016180478b8f130e463b64775806923320b7c78a80cf0636166c788803f0cad0c6e06487731106202436186bb0bf218643c984410635180623786011d9a3ada300c20b0116016c15180c90ee222043e08169017a193430082a78e161a3434282a719c1195e03b841b082d193623780bd259e117c3fc880c8c030254064877111021f04385813b0f260b5c0e48349047a0904150446f8416022c02d82a301921dd443887af07ee11bc30083191d8e3b62300c6bb0d86188405e870b19c21a3466f446f8d761b0c1fb86210546082c0b480bd0116016c385846f1db23bac04a86071bea1e4c0e4867f047a134e12091e088df082c045805b054603242378ed308ee3b4475b447781c624da237c6bb0d860fdc31080bd08dd0c6e27f801723f5082e0cc818f1d6905a60028009017a002c780816904163bf492884c906261ed47734313852a0b7a105c00d08ee3b520b4c009000a3c0418d84cb1da1001625c80bd000a1a7c5d24005800a00240b4800d0c021de4045800b00b63b5410580c903364a34781420b8016016c385877510e21ebc1058ee7012a0a5411f837903924892105d1991dfe02f43da4169800a02f400584d3041605a49998313074b) (q (ReplayFast.packedGroup 6 0x31340a1c67f189d030e1518027000e037c06987190d8e1b0c35d870b018e0c040a1932f04b608fc0c580350186058404580051c8238e471e8e3f1c6e017c16e84bf008205ec0758a872516118c54040c38e16001c06f80d3028608fc01a823b0482096c99786bb004e022c0c680e101b21b0c061837d0c32111c2094143800e031c36386bb06024bf40a1416186fa18648b940c7800e06ac013824501c2033406c86c30d7601ec04180210892186420c4027800e009c062c00525fa3922013c6bb000e1b0c31086c70342031c00382a30d761b0c310877b24ee022c0c680cd01be036406987190d8e1c2c013830104a20884997825b047608fc0c58241039203141878edd1cf23ab42008ec10746042c0bd804101d600640b0809c861f0b747428e751cae181c0758792818b0014188830f1dba39042fd80c51dc90c3e188830f018a3c9a188c70b189632440af8a84861f00147268e371c7a181c0bd8a8484a31aec36186210e16050c12880c5061e3b747698ee50632196430240c78d76001c36186210d8e031c0d0cedf253606841808e8905ba4bec65341a183563a0a063c00705461aec36186210ef649dc045818d0d8e1c2c0138301018e026412d8251061e10047708ead0632196407c81a119c10c3e16e831b063239ea128c70b061e053618c8e7c8287001472183190625031e35d86c30c421c6438b84ab0316031c7708e5f1d5a1214664817b06b229f2063c7170e3212ac18a831104a1009e00380df01a61c2c0d58245029a050c8ef4007800e00141a48e3a800f001c00283491c91001e045870b000e0254146823f004e08ec120825b265e0664063834d06920d6a1bec103004e007c224807e86b700140618e4e869b041c26480e48693001c04a870b051a050e0a1823e8187001425f8e4100be030a18ac2dd1d16395c1ac8cc884a3094464843118c0e3c8c73584850d1a31ca128cca708c631c2063c70b000e0254146823f004e4cbc12d823b0482022c0cc82510206031a16cc31706221c948b342518ef649dc0028e4f0186091408384cb01c9050e0818142848b00140d7c7291ca5058673287688287009c063c01f00f5030e0028e411ca238fc71b8287008212140778085a67a0282003c6c30d761c2c00393450332031c78a8ed91dd64a3432c86211e260914303816119e1001e923800501864d140428007035e392478a81030cb2050c2d080051c920fdc034853104a2110c03e41af835e1ca416c41af86321b1c35d83010e16050c3d583150b4206ba0a1c4d1028506be2ac81af05ba3b8a18ac3190629001e0028007043f4c3c72440078d761b0c3108085268a1b1c06183010e160c640038edf1d124a6c16e8c4a800f02149a286c70d76030c1808007248e05342d084cb043d0c6e38582dd1d0a0e9c1be421f86321c2c3d583190ef649dc18a831b1dc2087c756431ba4ee073c16e8e851cea3a2c1d3860701f2136218ac70b1cf90c4e002870b1c823c7c71c430f9c561b0c35d870b1dde18841d28c4b1922329c16fc3170622156c2aa87250caa192c8b342ad8e4e0c3c18a846e854f04e473f40c3810a030c9a242519e323ad438c87150b7a3c5c2d38de88187030c081817780ca3b2a0a6c3190cb21ca42c9414382860fdc264814d0e2a1c642de84b1000e05dc78c8ee31d7e3cbc73b805f043f03e40d0d33b03a905de2ac8e6f0e523ad42d386591bd1050e0a1814d9d063c520a1c1431e320c6432c85928287156439486590489031622c8645239e01fa061c0050d861aec3858e411c92393c18c865919c245d4946862106fa393205dc0051c7a03e472840b78d3632a2042d24705be3abc77884bf1da6017c0038085019203e477984cb23bd021625f8ed300be001472181030eea21c43fe8e8f1dea0ab426583a3074a3bcc202841b083a3bb401ec04d0109002e02392b0800f001c14182811db1001e1898eea800b1c2c0058007016e001414b837905e64c448e84005800e002c3858143012e00140bb803308f6038c267837506f20dec16b81a0800b050c04b803d016e02ec0618007000a002c3858e951d36031474c829506ea0de411f837b05ae00d40a6847a818b00f40028e9502864664751845f016e031405d80c3000e028c02d86c30d76188494b890f161e49c490d874723ee10947534143800e002c3858143012605dc01892650286479405b80050146466c32c922683431c2c049800b02ee0424907817923ca02dc0d0926b033e3afa0d0ce75032a3a320a1c03d016e02ec0618007000a002c02d870b1d2a3a6c0a1809523f20a5411f824106ea0de40e49228816f0d2400580b7000e09440d0821e84a3001c00580f101ea1d74205421f869202dc01e9199000e001402d86c30d763a547518e9b04f618842618607069a23b496640b78692001c05b800b03431c2c14b837905d2001474e40b7800e1b1c35d80b703424794205932126820e2c17e41a181e2001474840b7869200f40028e9b1d4a3a5425f80051d4a023c00392cd028500f6003800500161b1c35d870b05220dd41bc838b11260bf2003c00500161c2c10f803d000a002c0d0800700ce4ccc15380b72332025c22f800500161c2c1288ea302ee00cc23d84cf08d9094604b800b0e160d6c12880050016016c74d8e73248e03cc26180c90eea21c43fe831b0c06) (ReplayFast.packedGroup 6 0x479436386bb06021c540048397008e01f608892fd0f9d011e8f280051c82391471c8e3d05ba0dfc58c40278e164c5a00bc0051c8d00260048005043d0026003930f0011002e0318eca801305640518093000a1c2c72786591c860a3411f80310f9e069c0d74007800e4ccc9a280072666019c0028009002e392478a8eeb0cb2002c082807d1df2001472486c30d7611642218f1b0c2e3c4c34e92a48017005c78a800726663bac32c8eb5000a3924033800b0185005e38a8009072e001c999870b004e3bfc75d8ef106fe005a013c00700121c541cb8047004e012403380c880f707641034027800e002438a8397008e4ccc024802700ce01ec09dc0cd018b03442d04027804e1ca418c8f031d7e0dfc06240c9820a01ea023d333000a08c47224009808e001c00280091c91011e02380051c9e00240034047800e002400293330f66390a004c0b702060a3c99980670e2e0ac48f88272800f002474a805f1d4a023c0038e9f02b63a6c051870b1d22064c1bf80f7268a025425f80c90ee222043e091e326de090433e815d0479002600480071e2a022c38a83971d6a063c971813f02763be475a80f71db2017c13d80c90ee6220c3db80051c92018c0a1810508b2058403f8eeb0036011a09dcef901ee063c76c827b00be38bc04586c30d76186478d814d0d3a17f494f855b0aaa494c3c9813b0caa192c1c081d10dca459a0b0c27b000a392403181cf0cb208b412182471d92399c02592b082873be475a80f71db2017c13d870b1e2e1a7c0a1809502c2134c11d416181be39720a1d24d1dd504fe78a80051c923c642ac8c59027e050c023814d9df21b0c35d86191e361a740eb4047820a018c38b870b08b245ec03f801f008e09d411e4143800a392478a8f190ab204fc08284d518b23ad40c7808b1df203dc76c805f04f64b8c0648773110620243db878d00c63bac14c84810ec21c8c072413f9e323ad477c87190e2a3c5c2de85a70d3e37aa009c063009601fa004c00702b6066404586c70d761c5438583970026034c06f80091dbe3bfc75d805f06fe03dc3948f2b03560c0474492ef05ba30fc18c86910cfe3bc477d82a48013004c06f80d30e2a001c1cb86c70d761c2c0b081ab060204fc11d80091d5a389473a82dd0f8a0532004c2410d8e1aec180800902b60664045814306fe03dc9778465034239e402e816a83434bbc02f816b8cfe0a920a1c6c70d760c043858ed51c5a4d0c0a692e90696050a0a6c0090aaa156c38581d525dd04fe36386bb06021c541cb815b0e1605ac09f8ead1d5e39d416e814c827f00242aa855b0e160dfc07b92ef08ca0e9c32c86550c9638ac76982dd027e30fc371931882d71c2c23b9335242d05860038161255503163858659197d004e003815b0332022c0098edf1dfe3aec1bf80f7018a1ca479585a1096205aa062ceff1d760dfc38a83970e163bc400bc319197e19fc66040138e2a001c1cb8013018a058400b81a1000a031c71e41d58caa192c16c8c3e8343056c1bf81d50b421b0c35d84cb09a23b8431081a083ab03dc1bf8199011612fc2d0816b80be025438580e3047609048f14161800e0584063824482c31c541cb8719031605843948ebe82c31c2c1bf87291c6a39c40bd8aa1151a0b7c55340c58e523c0c15180179cba025438b870b243208ea009c715000e0e5c0ad819901161b0c35d82990622005c1188063018a024407e80e50962132c26892770c4208ac18c831302c21dcc441878d0f6e1db400981d502d508ae7578ef306fe068634f9252818b001c38a839706221c6438b870b04e2062c0d0830f002e1c54003839702b60314265859d0b4608aa062c0070e2a0e5c18887190316068418c871704e2094400b85a100be0c640ad8199011612c426881d511061dcc062831388c23c8a0d0c71704e2056c3858e2b1da63abc730805f06fe05ec0d08aa114ca2a3455385690ab6199c19c83170e4a101a118c0050e16390c71e8659063208c2188c15b0e1611dc76a8ee7266a498c49c8ce1197e1ca41a881d51e06220c3d6928d258a3bf2187cead0f76397a151c005018e3912115c05f0332022c38c87170e1609c40c581a10632073c1518251061e396c12380ed17be08ac2328694861f0c3c18c82510e321c5c385837f0f8e32fc8ec8463009632cc22684ac861f00143858e3d0f7638da151c0051c8a096e03181051d9506860cc808b1dce3984757817b01da0dfc0e28aa715421e8c23292fe831b1ddc06440178e2a001c1cb8017018e1c6438b870b04e2062c0c68319034209442ac8ebf0f7639c2128c70b19722f641bf82471cb506863858eb11cc63c0c0bd8559151d06367738e611d5e3bd40bd837f0ab22a8200bc0050e16390c7228e3d22ea0c6400b416189664aba063c04700c64ac2062c4b3019203ec07c8eb0804f1c5438c85bd1dce3abc77a8ef306fe15642d38d0a800f1c2c00380d301be06340138e9f1d4a3a54047805f050e4d14997825b047608fc25f8e931cb2090400f8041018a02140758e90818b001471d8487090a3a842268ea6804f001c01380c481873c5c78a87190e2e399c255818b090a05ec55e40b780964672013c027000e037c06980050d8e1b0c35d870b0186393c76f80c706023a2416e81611de208fc01a837d0c323cb48b985fd016e3ca20b0c70b0632)))) (q (q (ReplayFast.packedGroup 6 0x45843794cc9867a0e1265cc0590e9932ce3689153067a4c02653c33d053a45ba648c75110f531c6477855e98b340fc2fe9016989b00ec242809e97b31564234409da64e027259fc4d908852a3e04a829501c92a1614b8216930b128c435411b82360dca4c0c247039e4c6a4bec059006d24e62e689378dda1b3a487c4c30bf6101244ac1a3022e053a449c4d106292246110831a911f09a415bc0ff01690abe15b80cf055d22361b182c50635222e1ac915322b61caa444c29106f1221e3888881068a0e52442c5c10bb1220e284851e91031424973851f1046226243cc72f0e4121c62bf87de90df0a541bb4853866e214a436c1010a010fd6430852287df0fbc01083f490d7040405a486980a6125c1d683f090cf1b2c2fa48618962110a42dc72d0e4121662b485aa8fef198c3fb48558fa2212c2eb86b30a3915962c8856490a70d2c190484f882e11ec32e48478b124722422c3e90be920f631886f290771cc41ca4837868a0cc2416c8410b5120ae2e58036904f16342b0481d8962206e43e91be9027208c28f48118db246fa406c29506e92026052851f0d6246fa245c4df0cd6122a403c5cb0b9200da3f7c5750fdd1f762b587dc900b4c1c1c24255853a09523fec2bf06351fe60ed82388fef023c04687e08fe7029442c47ef8116022419f81b903011fb605291be8fc3170c32e47df8e621c82192c2bb06b20c923eec50b0ac51f6e04784bf0aad1f662c391b101ca1f1e048818a8f8b0eac21c91908f83014c05947bf828e180c1d6917c8f7b4a643fd47bb81ea03a40798fd68f7300fc079842d00ed1ede07687b5890e010c04247b3807e1084202816900e91ebe33c84ac8f570a4415847a981de010c24480a08f4f0ac407184fe8f4714bc2a4479b835205223ccc1ad0b3d1e4e08382b08f1f043c99f42b385220aca1dbc3b7076a1b3a3c6c3b107e11a561348694871f0e3c390478b857a0b523c2c44700fd1e0e08382b48f0312dc2ab477b81fe0ad23bcc03b00e51dde01d842b091201d4993809e8eeb48cc90847738036460218cc5850e41059618c819902c91dc614882b48edb0d9c0724767825a044c16a4761873a100a3aec149006646423a6c3b107e506be01d817b035d1d260d48747821e05223a0d2bf03851cf62b6916e8e77122404f47398992464239bc0cf019a0dd2250c26b0e4106260808189094202ca39ad2ad08311c9e2ab92108e4b1e740e247238756056a389c2bf06691ae602591808d330e742024695894602d221dc3ab08760fca349d2bd24c11a46080849f01691a3e1d583f28d0311242a7838487630ec41d786ce8cb7066c2ab4657888613642d440798f724b0c03c43a582a20e9217fc7070c8d0bde17b86c105fd002602f8008810b0224042465581ea1cf2329c4b726c9088e2c482228c9b1c2c8cf434d80d20d32325c1910f1d18160449222800b00148ba407780b601da039c05b00e501d602d807482cb022c0b240a181120282116c08d0459059e0458166880b0184202409d81120272235c08f08d5100e030840288130184204421180be0842106c05f0419083e02f820e828b01740a2414180ba0502234c08f08d1027e044809e8a431b5429045238daa148a28fc6d50a3d147636a851c8bb71b4c2ed45d78da6175a2ecc6d30bb1180643c882a88832224220459b911220422c9c8890f7915f643888528ab721c43d44557910247b22aac881100d153e3f787ec8a631fbc3ec45118fde1e6a26cc8471089134e42388368997211c41644b1908e209a240c8470f3111ee433885a88f3219c409447790ce201223ac867109d102e44a840a88df225442a44018fc21002236c7e1103511963f087f6868720f41a1446190c21e8a22cc8830fe5113644187a6889322443894443911e1c4a220c8870e2510664428712882f2234389441591161c4a209c86f0d71102e43586b8880f20ec2be4401903a14421a1c7db068500663a48018874f1d0400c41af81e2016c0d7407980be01e21d2c10b00ba48821c0c06726050df604a91ac8173024405c40b5812202d210bc067042d0d6e04b84748693025c23c421b80ce086a10cc06704310876033821c847f025411f4237812a08da11cc095047108ee04a823a866702548b2423d812a08f2198c70b0661053e032814e8107018c04140b3812202ca058c09101610526032814880ff018c03f432f8e160cca18dc70b065d05c6049817082eb024c0ba431780d2105218ac069082d030e22f80c2804f02540134313800a4aea188c3b323090c3e033914285bf001472942d9800a3942156c0051c990a960028e4a854700147224299800a390a128c0051c7d09160028e3c8463001471c422b800a38da10fc0051c75075e0028e4883ab001472a41d1800a387a0d7d32d00e506ae087814b80ca052a0d0c8670f7d05ae398915c82c319e4137415d8cf212920adc069083105363d788710fb9050e2c78c168187032400380c323b647ca09fc6851be9032600b80c3800e1c2c148838b00fb0dd406682b4808f22043c54009a3ce08948ca4007800e00140648007000a030c004804726661c541cb800700fa00147228e3d06fe00147218e451c3e1c5c38592d7022238dc13887cf048e4bc45f681a717a6194c32d82ad1ca5011e0038005008e032603e8e48818701f47274047800e) (ReplayFast.packedGroup 6 0x3ace1c485ad09b21faa758c67522d53abe29f86489d5b0d141fe4e97a226196486a45b98b7616e43904141833e14cc0a0496f853a0cf41c4481b903610ac2169138903744a4217912a89971b7429a84cb103501967a88f55083a3d4a014c41d1e9100962118e96800b162406e80d900ca018c01480250462180c3e78533000a25ba325c2dd0c951d060a8874100e53aae12780a09d5308948a24ea78ea6480a1fec7572405083613d81cb049e021405083fd0ed24b0c106441188220a62750cf99090e3cfa74fc56b1ca13a7684a8425212d3a6e1698e8e9d2f107c7c84e938b86198c2ec4e918b8e17c2747c6490c8e171c2fa461f8b82175a30dc61f0d7a186a746d02902a24212745c42122093a2633c80af095d3a1673f8f7c9d071f4442085710b553a0681f8151213904d63e88882826304d409887429cff109421591009cfb19a41254e798dd60c1c4674e778cee1c82735c6eb060a39aa3d9c39d0f6539d61089201028939ce0a8908c9ce339c486585fb218d39c630385fd227539be2a7889c907f20fc8d748678cee080443382d49cd7019c03282bd05f939a62e3861c907f20a441f4e6788b6020a3f1c19703321f8a732c6c90d9a07aa731c2c5066139760d181489cb7072c144820c9c8701348f4480b896611fc23483cf0feb1fd44054e3d84fe03b493f4e3783c6085a664c197021605124cfc3bb0d9d263e140821092f306fc4b6c80524051f9e41187e692cf13e42de49658a5e12ba4afc47b1069256e0a4830092b31c2c39049098cde2422497c049010124b61e4892b8b86175a493c5830b7924261e286350bad22062b88880882f0d0420b40b58e3e062c02780b488f3171c48444178ce6026c20b8479091924962b4858d0ab9245633c80af04e124461ec83e7006d24361a88cc891eb3d8c85984212169239647c867f11e9235637488cf8e5e1c2200dc01b11a91cd6368857512a9008e414853680371cd471a80230056006c29f812c917315e444140238046267c33f899c8e6b008c47288cf057622e44c7899d130e15a448f8667044a261c19c873502be04a446248b98046239448f898f119e22e44b649098c7a17ba45cc99d0ae21b5445c49018be21b2c16a48e58e5e3972461c8c31f4e11fc7d148c3890a121c81c41af831e06ba459c139205d19462c7859112f1193e06b80cb0a05092e59f85aa804720f432780230ca2092c459892b02be0254049905f044a24ba125ce371cb620f432780230ca223944618901049621c44bc424b8da203540488095005a024c2b7815f05760ce482f8fb11ff6092c2248531063e0b7410b905692031c6c72e48e58046194472448b9857622e2465c6d112b522e61ac89968ca304a43284413882622be258851c8ca338d44b3892d0dbe1942404c57712a9194637b89788047193c32888af00460ce43688129117215a48a888750882199c45f40239186008c2b8856912c91f662c384aa8047168c19c80d701aa034c01180930fb22494339880912bd230e461867f117d22be19c86d11c7a22cc09489270ae2110c25885711ca224aa328c6510c9d22b622088a390ea480a328c57506721b44328844110ea454c46746518cce23d2327c83d1202228c48488ad115e15e419d82bb0dbe1b4404b8095237e21d422088cb0e8a2464327865121a1232e2858910915b1b7c71a89150ae246fc43a87d11159228e480883d1c6e244404988a3025222bc0af8ffb0272243241ec30911fa239446a883d119523ae224853125a922b67288910907b233c47c8e451c861b7c3688e630cbe19e4456833b12b211044758875107925662bd856f12b1398e048809505a609ca722c091012a38b633b8e2c9c870b4c72148e591ca235271ac091012639623b9c0cb0ee525563f6841491cb0c2447e89551c6a22b40af88e49c6b399471a8e6305a63912732c0d50482032c048809501263eb41699051049e0ac482e4e638122024c12482431f5d397e2e185d89cbb035406980cb05620de41cb4e5b81aa034c04b8379000d38d61208e3492ab024404989551cb3160c0c5495581aa035c0698023012625543ec8924901315c4404495586721b4433989551caf105472ac0a5102120263688443082a12c4404495f8da2249c4add30122a125562bb85730252259a492c3390da224944ad9151014a257c20a8571025225524afc66712bd394e231855c9ca3142c28f4e4f8dce46f2726c5791c971b9c09c8537236a147a724c02b003604b2723c22508c6436480d82dd21593916048809501263eac828824720a5390e0488095012609cc71fc71f03151cd604a809306463a5c39a4e2d840209ca4cdc2e31c7e1bca4cbc3391c59247648e899b0cda246248ec6610cce24724c9c9930cd2198c4cd4993932619844cb4e418dbe39023e6c7cd1131390617191bf1c7f079443f4e3d8cce24ba71dc58d0abd181601d8075264e181271cc7530a3d38de01580d3029d38d606a80cb0561204e409841490c3218428e46f58da21bd2719c29303c20862718c28f1c4d38be5c38b6f078a2d7a716c667044a1064956831c83cf079c0f486ce9c571b3c0f483349c5320c442085aa9c4f076410c4e2581da03dc7994e21899213fa11bc28d04b2076c11b4e1f806624e48a5812c9beb18d43188d5699e719a44424cdf8c5618bc3138d5099b7)) (q (ReplayFast.packedGroup 6 0x358c2b985691ac1358e6b1856d1b4146e68dc8e3aa44f491c32685f0926f171c49b4c03a44e19943338c029c77142c71d52398b96172491c43eb8b0e19d401080ab07d63eaa0a6c14d06c13a9e7538520a48f1b2c2e591e8a48b369c9918d9c981300c428b8c08a46b48d418d523ba47648e2921c093005a47a2238c471095d4906895836302da48f60a482f692ab1b444aa447188e2140a91dc0db04710cbe198832f012a48d291cd235006e48de0b791e8a46b0b2c1668036a4631b7c36e8c569f573eac256522f851a08e239ecc071b0238246158de91a2e0a7439e4c098e160b2c2e586ce980f301c33286670cc23022916c05d246d48a691486650cce302a914cc3b0ce6364a913cc250ce635e2912c58f1a0545962f791650bed488e1a2895aa443084c30c521f8cea3c7a90cc67522f5256e37582c506360cc404e816d02de256a90bc5710ad2369290ac58f2395301e6038d910ce630e2908c5750ae62af2907c8330c0246ba904c3ad0691301e335866d180d481e29a92018c0220ca617d2010cda19a461752019c2619c461c51ff809e02c256fc5750ad22b7a799c58d1e6547ee37685cf0d9d47ce07f80b0a3e316442c68dd2a3db47b46f6856f15d947b62b4857515c5478636486bf23c1459e19e9166a3d30cd419882950471479e2b48a52a3c3084c3104dcb8b22372a72bc6d11cad477e11a8272a3b70b141b6831a9b0b3614560857315d936162bd85751b09473e8e785730aea2aea8ecc57b14a9473e6bf857b15c946f62c688331132209c41bd1c902b220da8dac70b058a1bac36751ad9086480a66dc66319b624aa8cfc67108813c4e2b58f12a3370f248cbc851125522be28483c9125a21464578850a32b142c2848dc8814f161c0534f1387963c4a7fdcffb0de535de2b585771aed46161e583c91a6145ee385916aa2eb142c8a85173879621528b8c6d9067a25526bac56b0aee15c46ba516f84421f82183c2c5111a0d8c3758307013a0be22e0c5c10db64b6a415c5f70be20fac4155167837e2cfa8b2c6cb0c99456e37682fca2a31b544305143868a4a524cfc3b9133d30163318c04a2570b141b18330a25344a4338866f180d44a661786731b0d301633386651809444e283851ea1ab2b242bd8d6aa1a306e434050cb86a231e2863c351070942b614d826ea12f04040595053898e0d6a741c58f1d061a52828c70b058a24e280dc31b034a05c2426c84d0bb1405e1dc811d2312180a7fdc875106245027ebc4c70a0532560688602945306e40da8a289167371c5128c950b1e22ca7d7c6e30b224a527d5c603098e12ba4f8c9f115453e6607083769e9316446e749b1837226c2282c5ab0a0a1bca799c58f1b813cc60da8f30841b03b41064f3186a23c0a797c7d706453cb636e89549e570a3411f4f29806200cc11f80e30c053c8606f80e11e413c763348f1c9e4f05640c54f2589ee03923f0c6630fc13c8e1dd86029de71f4428f495f89622142427c84f0d561ab432e895f0ac5213e20c884f105e3bca790c23f006a180a78fc3e108f1068e17d81178346045c0b84f1d8c6222b278dc15906613c662718b3e810b01840424db59b6a36e278bc6e90c2d36d63428db49aaf19fc3468d569e2b19fc3468e069b6f19fc3468db6924b142c4924f138a161f74788d1b90a3937362c88dcc9e1b1644459481d903a148a785c50524051d5e3ab91be9e13163c2d54f078c42186431f91909e0b0f842fa43e387c612ba781c80522a53c061f582030be93bfe2e18efa9dfb198470b4efb8db2458a77cc8750de527c60db89f09d9f1b4c7674eef88aa3bba77bc1e1052608fa777c43f0c353b3e33185c3109d3ae670e86691c291d060788740882f15ec20b488b8dca222a1d2c0f10749202e1cf880a9c7b022471e4eab89aa3b3a752c0411d5500962138024925b198c4964df58c4e37d239dc0ef0e7539362848e4c8acb14342b248278ad2209a3bbc0ef0eed194e07c865286fb12cc1be4ea3834e3ae274cc1a702e13a262c38e889cbb045c72e4e2581e63892679c62519e53a561a891c28d2b15c444140dd82021a5206cc08b011e3a948cc8ea3011a3a649998e950d861aec77740698e1605d4019817301c2180c0d28006800b03640318069055a037400285a105bd0626027818886670a4c1994ef38d66158a777c6070c4223b2776c4d10f893bae26f85a89dd3023c4b9914112fd1d4e3a991569dcf076410b4ee5858a0be2771c06b077e1172770c28f04393b7e0ec821a9dbb1a9c64892029db70afc198498f839e263a55cc56b15713b6688a865921ad3b5676a8ed90cd619a46c34ed99daa384c3378d909dab198433286631b112ae62bc857715713b4e51a8a0b07962852760c6331d813b4637683169c2318cc31686371c213b3e212881a9d9b1a1433f8d549d971bb4764c5c70c2d3b1e5b6862b16cd3b1619a82590c993b0e5b28ec18c6e2ee26acc3cb07922d726a7c6250c6618c46ac4cdf9aa6337c6a740739fd63e4c01d80729d7f076c1034ebd81de12e40424ebb8b9e00da234c3ab0e710df61cf847f08d102760f0837c80e703a404e80728eeb04741b943a5832e05443ba83a49d73133c2ce4eb783520dda733c1031ccd175e33785d68ed319bc8b141f58ed2156c0fa4eb58ad6142c28e474f8e9e480a59fcb3f0b59) (q (ReplayFast.packedGroup 6 0x18a48cb4e2989f213c40724dbf8b2236fa70ec35118e137be2e68eba9b7f14342218faf09a60d1478d855e9b5747ec01b4c198b2230626cbc591106d344637181391d2a02a60548536906f21d4439883122b220dc2af47578db21d5a44cd2e71caa2262011c02310e502d609480b4941f198c5074c87857e321c68840b5816a151a6b1c6710cc630ea68fc58f1b9134464468303013a49023b2d30b09cd15562aa8764991b38e49014a0f8de6458472f420b8dce082a459c30b2315082e09c8dab0abd074e1a88382816b074c10580b51751074e0e9820b17590b3633186332335074e4598597060e1cbc1058309110e0b340ac8129072a0d1464681d30ad6365c63c8f0d141d32360e98c710cfe3742638c6e30a1a1644638872a990f00c491b4c2f8da6329a459c129041630bc459867f185930be15f80b50dd6256c182836f13120b540b78055185d22ce1058c87059a347c68888b3191a15ac8654c8d86a23232459c8b31b7e32345108deb02720a74157901c9a230cf433186d30832456433f8d109a3f0d1468f81d3116715ac4594d1f867a198c369841922b2329c688cc9d1bd637442c88e94990f19fc68c48b38cfe36b2105c20b060e1cbc18482cd0252165c1ca8345190e22cc6e288811b490b3644a814b00620b348f44c8784160c1c3978309110e05640948395068a34442c68c87112e22644188601248e4962643d2e72386321a688c72f072a0d142c6867f1a22225c41892472489344697391c3191122ce33f88b298c315a471491409863015403d4c2f829201ec17e4b3f89be2cfa105c0b5179a082a5f6c33d1ac52f3661786610cce198c618420b9c3a056405a820b1e662f3468f8df11bae1b8c99184d311363a54395922319452f3610580b51c3a05647998bed18c215a45e68d110d521ab427d84d311363a54395867f068a256c6504c618cfe37ba5f6cf331a0a3bcc686420b9c3a0564105814317da2f3460f8c2713c24c8c2b481bf1c512f360a18c61179a19fc60e4bcda646134c44d8e9525ce0d1433f895b1799318633f8c2497db050c5f58bf71de62fb2105c6d31c3a05646308e6b0ad22e9414e8569067a19fc5119217037e15041058d469cd70cf42208419112e20bc6888e2b1d2a39ac99184fb19121ac48a1895a9cd739ac5124e2b8b1a163c6e34d11867a10644178441112e1f946888e951c564c8c27d86b1252a0d1433f895b190d38ae14e833d08821f946b1867f1445344614e833d1ac62862630cee51c56342468889f70a1a4c8c41984d30c02226c8d792e724463182772ce2b1dca3bcc33f8d069de71434991883309a6180444d92e7068a19fc4ad8c5f235e27d2772c67f1a1d082e31984e30415050e2c681429c3b0afc70e4a198b1a163c50c4e2b8b1a489270ece2b1c3a193438082d49c5747a401a80310252145a70ec70b1c5647a2105c20b0d4d20b614e9147105a0e0a6d5d2010a6d340e2778f24980b30148944c038a1a300a4c4c70b23d20cd401889889807162c9079322931300d428b81e692bf0f2c75a895f0bb524961e59196910f0afc1849264907f12c443e8810905b1d443f4473d907e16a2280c0e10a01195e14e8b4a81b748048a040b581b62e7c06d8129170a208405a40db8cae19d49318f1f016a04a406d8ba3239236d206dc6751e3e036c3468ba08caf02d40948657174647245c5465782521e4405a86570cfe369c36c91bf10ea1f444418dc68caf04a405a80dba39238ea05ad2630252249405a8e0b131237a46d582bf0c821b54516923901b60c1c1848c9b05aa165c6e7864d0b2204e444a902e81b730ac68b833d0e7a0d141a887fd1a06326a05ac92524c602d41f0921907d619d406d8bc2816b249405a8dfb0b1a04a46dd8d93242e387426f8ef3105902d60949217016a36946128c031af21b545118df909be459c687872f061237142c788870cad02d6931812917160afc90b850b016a0c2416a864d02b246e428f40db8e5e036a492c9251ca319fc5d24925924a19fc5d74d03813a1bac1828ee4924b340c49292190e5e36560948546924b04a47288dbd1ca219fc6ca8463124a20cc4118e9e9ca3340c93181290c820c1c39782bf06121c2416a86d70c9a05641ca83450ad216343958897113220c47798601104e118c9304d03a4c6340c1f0921907d619d439980db8c8245942f785f7012605bc0b685c901b5340e0948e511a0636f633f8dbc9a0739442c6867f0a161b546948c3d1a063652728d263025202d471dc67f171930262678146816b0afc3208569016a056471d88331046394205ad227181202d2921c4c7028d48e615f8675244e05bc0929243247217bc2f883db22d947262c685710db21fb441988991c7647240ac9267868a3b6a932c64d05a93bce2858ef281b707f406d916ca47716448b4c82f0abd39ae0df824a9a070cf48b440db9cd60afc92180372476036c1bb87fc982f340c19e8c16a4c704a42a252619abe31ac92b8a04a4b331f46cd8a1324af14342c591aea4ab0f0c8a85253813a4946174831a816b21bc06680b490df0cd44378330a49f0f9c2f94c09858a1bac8f4803518114936585829d16a1195e2b88656a497133c1ad524983b648ba6bac5c70be5358e0df83888f2335d46b143a78f220e9a421c843237d491e28584fa9b43007c01a83f09ac7) (ReplayFast.packedGroup 6 0xcec22048ad8da20cec2bd88aca46f0c0c3c552278da215ec19f88aca44b0164786486d892a21b22afc7d70abd466e8cd8810a4472d9c5b4867d16d5485e30385fd221d483e3358b7aa41719843328b7c8f9b1b943e691c2a40308cc05a51f98cf20aba036c05b00d947d6383900aa3e31b8c3e692e6a39347d41084e6f9cde39428dcc573088139ce8178e731f013bae2b98eeaa35f057c9915131884244c2648cc910de5469671c86f2a34714a4367519f8aee46928cdc8750fa246928cbc3e508f133e60578cf89e031cc44934ea58cf23c02495c6631255211633a884481db03b47524ded8cee37b2772c70b1dc939f68cc80069c3f00d470f420d80c20832098c05d02611f8e165831a89531b4c73e4227831e1f8a004c2270011129e254871f094d45d6215803f00e945c6369919ea2d31b4c22051678ada10528b2c057234604b28b0c05707e1201640286f2a29b16348e147c781261f1a8a1c091012e12b2894c5c907ba17ba87fc5f70be217241f849e38696278a877c6ed0c3937b62e581fb0be1347e8f88d1f1bd90cbe01b816f065d3af60218ebc906f163441b4997932e3782814c18b023e40a2865c2bd12713c6e1518f1b045540d61f484aea053024c01b501d8126025419a4f0d812e3c327d7c35106962f1a208c2a3000e10441284f758622186a7a2c28d04753c9639093110315013602680809e3f0bb41984f1d81be482a159c73705653c6e8fc92cb048e0a6239dc0430e753c460d28372800b00140c580931dca044494e8057000e3c361d680369e070d242e483ad0be93bce14a823e882347ac2084ee5806a00c41b9920501c23b1e30180069d770bf43cd82f89cd70a5c10c4e558da222b2728c33706960e12725c33725a938ee7ba90ef084243ca6f1c11f22d9348e37686910d9d318e6918c6298830d2c620477d9bc61df458c411985fa04643674e1b884610bc7be4dfd8be217242e58dfb823e00da6fbc2c1058600da348c2c71bed014e02986909bef0b2401b4de386a20d645974cc38d621472631ccc306b2318a6dfc34b066e1cac98983209b7b0d1c19b8f029ac7423c7c1903121fe43a432590bc9a53080413a4a21815e1f6250dc6cd05f10d5e1a583569433286451085911435349e37786ce98ab32d41ac8c549a470d441a58c5090b7160c42d4d2182260454367420b8db2082a67cc5870f5d33de7638b6a901315b47d7476d8da220221b2c3650ed9329e36c8cda9927124c3904c878ff21ff2638d0391e8a109481a455d8dce1434231856d0b22104c900855c98bf317c4fa81391a0d24262e18908985f088422f865c984f033c0668376984b0eac18b40c582520312608c6291c352fe631a863116d5205e5e1867f0d1a386a062c817018a1b64520cb8b0dee2e8a209c5910825142e28585091b8d205e40b80c5190e29045d0c67f1655290671d8e510dbe1bda40bc2bf102d28fe2b585771af126263768618902f2f34062895b102e15ac5d2856b0cfe2e8a40bc989102e2c4c4c486d322e1205e318867f102e30942859203106e164460e498996b218c433f8d0f2406142c41b85911a0d256e71d8b8a902f0cf4275c6d31e39104e286829e818b0afc0624307879639aa16dd30b09d5031606282db082636ec6f08dfb0b22321c51f83071959104e16d8413102e19fc6f14887a2d2106240bc591190e36f433f8a41060e32ba209c67f1bf90c1e2b585091c950b6e6b186d305b636ec61d8de11a4e0cf46fd856b1b7d0b6e6b186d3171e2e9c2b5867f1a5230f45d08de2859b0c2c16a420b8dc61b94645420986120e52062c0c5038215ac5c5856b1c7507067288ba2827f070440b40c5816a2f34396813f04120c1c2a1888702b20314166850b04160f2428e8825103e11d4417855f0b1216444938ddf183a135431985db0a161474412875122ea0934353420b9a82319c1058a00859b366c63e82cd1425031605a813f0412150c2e18307179a1b4c4ad850b018a1b5c374867f1aae0f248cb851d082618a440f8ddb1952456441485910a6e0b6c8e1420b8b22082a4adc95b0dd236da4adc3071312056433f8d9d18fe2854166c5910a1a082a104c13f179a082436980b512b60b34374854317f230e43428c3497f31b4c60883c922ea0cf469042cd8da6256c285898902b22fe46138bfd059a3072613c50b0da630441e491750a3a0cf440f923b1a0d304667b8ba11a812fe62a180b492b733fc6088ba11b350b362c883c91e22157a104c0b5179a04fc166867f12b61ba42a182090a161b4c5fc83c922ea465c19e86291a45256e05a8bcd027e19fc166898902b2150c6138c1f17ee31c41a2835112b62f3a613c6d317f20f248ba833d16b12fe667c8d4317430cf46df42cd8da619fc8a68dbf1b3904fe05a8bcd059a03143748543174204fc6fc4ba197062e846e38df71a92142472a4ba18cfa2e82062c0b5131205b43968309072a0e641b287930562031449342cd816a2f3475d82cd12b60d145a78bf91b8a3094284833d22a20f242a18d4697f32fe433f8c2697f30cf46178dc70a1245441e485431a910b365e686d3169e0b346128c931bf20d4465342cd9d762d3c16685090cfe371a166c0b51dca309c166854317f13b9619e9151079202d42a18b629d77369c33f8da49cd70f246994e5fa0521c1c81d4e558792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ea0a9c13902a54bd697a9156a69b4c8c0be8858a6971b742b891bf026a21d29a4c63f11a94d1e84f870721154d1610981eaa48f0aec72748138daa204a011c0230de5221e2b7815f110d0576188815ca2e715dc8b947438e1e491c1cc41378cf22562099c13702661d0a95cc3410cda10523a9c5790ea6220a7bcd2b91ef107ce0e5824f008207ca9a1d23d029d4d060ca819307f934d636986d51a694cee33992a2a563015c95852f985f60bf414b92f8a6730a4415880cd11114cde83d901302a23d8a99ac2930ffa0cd414b81a506ed4cce182878a88cb0aec3a243cf80860f3c232809ea5870d2c72b88110eae21fc2d292c2a65f0d2c973532d8322070a104c72f04112a361f0928294c72a34532833714c52a3619e833915193e461a0833f17dd2f8e1a0833b17c50fd636a83f49f1f3e442428f8e9ab335645b28b76a65700ec02080431eb54ca61db91909c5f007c018812c96cb38bc6ac83c316c94c9e092811f1bdd425e02b874c9ab3356471743a78c06129a0e6c73112b1059604581cd074e05925ecc4bd17b136ae15e90cb1b55384640382012609383e088817099bf013c84b40b3809e02ca62bc3b7062d2d9e1ab8c568c6718cc312862d16c918ce5b38633176518a63148bb69823337c7088c110c6a18bc7074c119c22385c2e98e1118214c9601a823c8e97243c261874aa64300c400e8206a637012c04053198676255298bc8070be54a361dd8348841f0d1c0da820ea49f171c31e924ea4ab015491b4fd9836a25b27e0c6b11f81054e90181530f1221f27e7c66b24a93f062bc881298c30a7494642498b163182121c2491fb23f041218fcea1f713d48be4de78d361a7c87d4dc39b86163c6f353159c5637aa988c1a706e5433e11283ff219d4c3e06f8218a60f17241db83ab0e2e17d297fc67909fd019e03392fea60b19dc2fa5303848202d26cbc50d1b2d4c061ac82bb23bf04e4720431d844a0aec1ac83390639147628483cb0aee1472866c33d22e1429e0fc91dea14b19e405a4df58e3a1c6c25284ad1abb04040584a218cf228826a7c6cb0d7a0be224bc4972411278e4f1835106b2279a3c2c0490f0909266a790cd0492429a6a7c24f048e42923c0c0f90f01337e66f8df51a9e357297fc1d912f94bee1d5919080ef00fc2158076a5f3078c10c4699896a107434c52f7866208fa30ac6130c2a1b3a2dbc1950b6d478616391e123f54bce261860708094bc62238310a5df11b42734761883a1d82976c1e7047d4bae07991fc9ceb14cc20440118d4a100a007c00f002239d22dbc4b70b6d09f60c9827d0aad25f61d8897c80ef03d403b529b899e4a6a01ec43d00794ba61328052a5cb18f433b8e8ea5c70b5496ec055025931761a58b349893312462d8359197531261a8834b1891312e62e83510696312a7d7cfaf17920d645e952d39d1a3dea922c27d00d911ae23f846a921f0e74487460581d21812201c47f2489005600a840293cb0cd40d2831a93c7278c4f252d1a5a64b4296dc5710aea293a969d2d3037e06dc52452d396a206d452a52d1939226f40dc89a0a59f04140414c4186a23102533c33d067e299a966c425083a3e4a964c10301051db636e876c967f15cc59f52c789be16b28dbc675258d45168a991b722893eb604b8091012a024c04d8fcb1f5a118c0af893ca58f16141f49142a58b1124961c54f1ca11f1e38e87c6a57f19e48b552bb8d821b2c30b52b9a1060544813481b8c46109c40d52af8dd603540658091012a0c1415a92af0e114ade06a80d30e260dd2959c41f1ec94ac629783f2a55f1c6c1384713812a024c389482b8cea20aa956c6c105a94aae33a85eea3eb47d480152a78c6a1b7466d4adf95be2ba42b78de8a54b19844aa52a3868215d422052a1879624aa24ac0b70731100624a8101098e13fa00cc40100311fc690987f0a2eb127c3e0480581ea45d2107c6df1009053614382dd029a083a94fc6ed060142b619b8347228a0e0c11090aca5370ee430152979a4200da94ac8551df10bc6367862103c60a5c1788216a527013c05c528d867a0e0a945c2c105a94a2633b82011d21402633b85f08337065c0c7819b20114a1602d9284a50f03cc07b80fb1ea94a1602e80611e8d42a626184b9215146a602d80f304f206323fac6dd0b1646a2054c6e301521caa235c39f08d61fd41e8486b80a221aa729cec7075a001a226c50d1ca507ce3d6844d03e54a0e33a85f694371afc50d4c5d997a0d6462e528189920c5293ec6b70a7149de36a85790881189e3138bb9178a18945df4c9199221a9a313c627176e18ac5d946278c4e18c45de41f58082093c0fa80eca4eb0b4c1cc474183221d02939c731072d3ff60c98ffc897710dc23443a3874612ec2025271807601d25fdc66d0cd22fea936c0cd01c213fa6adcd5b0cfe35726b9c2bb063d31de046808b1f5928365068d73027231da935c17b0082027a232c4650edd49a633b85ee935f2b9c4d781bf15490a4e0f08293042d3b9e773804b019e4602266c4cd0766056a17fc44f05fd492e1d6924a85cb131425c85a880bf017402f82e4a4cb1c6c137526186ca1ff40b18392a4b315e44aa524785361a9a42cc58b10b1491625984e8849715d41254c8d8a123232920c6310cd2213636986f50d5e2132863c33f218d48ee2c284aea473) (ReplayFast.packedGroup 6 0x1bd2451c98111451ebe335866f1aa10c1e69c83071aa50ebe11a8587015e2b341d783b90f5d2b362a98115006d09ee33a917c82e70cac0b9407980f209ea3b0c5330ec12ad62a981251bf52626109898894f73e3c79c48f788424302478c5091025200e100867712011ffe33a816a8ff70e5c3f8c5891d591f6e33791668f6f1cc41cc47b58a1211923d4cf4d1f02169c7bf47878cea4d722a9c8f70cfe23c200cc55300311dfe057867904e91dbe33b885a8d4b19bc94a4691832a070a282c4d5192112fe2b7923888a30ce419d8a7a888f0f447ce9131227110262c78504852b0a548fd440381c60de21e8ceab238e3e5a1d1cd210a5612f20eccad90b222b320cdc19b17f23b0c5db419b978a3b045b641458972131425f913c825f0fcc1f886751d210426008931a810b1224021841d073a1a643f883d080c702240478fb68097022c9164011809607642288ee72302033c713845b05a20b4c22380b70dda2ad4042812f1b1201ec12085f901ce03440638457083600442d1819f0d22185c2e6835b0212018c0a2876f21c61ea47e841458972200c23684ed0d3643d41d190f680c712e413f904b102a01740a2819100c642220a2c7db0aae022c834410980ba439c13f908b222244147f08191097e1ed2031d0851f763ea48454011816e012c0ec84511dce46040678e2708b60b4416984470dda2ad40428d8900f6031c12085f901ce034406582d725fa115c20d80630c2e17346f786a5074e0d6c08480110b3e0514880877f221a1644872869f2629051629991171bce441c34c87fb24f24a6440c87a908063fca008c19b08121ffc93c918f103233240a28e130322413c8219047002241220cdd1010efe066c3b787870f5233247da477f80ba43cc7f79135213609fc25f81910f6d066e236859d033605143bf92990f523fc47e980111fd9102626184089c2733247fb81449b13032c22d8ffc889b384c6eb8df1089a3622789c4631e253ffe36986d51b653ea602180a189661214273930b01413e9e14e8a4299271bc42a34ab7873a230a487d00b20660dfc81248c380c2130c93d44918922324a042d04501091d2e1dc90ca810b0b4c042873f0d233b9c15e8ee7009646040678e270dda032c03182fb0d221a960888dee8d23012c8c091d31dce033c71386ed0196076486a840d0c2d021634886a51dce012c8c080cf1c4e1bb405b84510f7a01ec12082bd05f6003404285cd0e7e185a042cee7009646040678e270dda041407380d10196031c05b81d921aa182c81d9041204a3ea48059001207e230c021818f097209fc04246a59dce012c8c080cf1c4e1bb408280e701a2032c06380b708a2106c03186230d22185c3a585cd1bde230c08f86a4918711f4461835b206e12247d246919dce012c8c080cf1c4e1bb406580b703b2018c309840d0d220bec00690d48d4b188c773804b2302033c71386ed020a039c06880c7016e114420d87bd2576185c03d82fb0b9a1d2c48783a720061a942d192d0921f3b9c06380b706c640123a5cfa701121d2a352d0030972139c40c9279121e1a945ac8a0b036a2afa487d021121e407a3a5d007204640f47ff903904fe01840c7874a833f19e487d419b825e06440cd819f20992ad6361861685932ad45608ab715720b22340c351067e1a028eccbc5162a0a745ad504b89721a7c2765045821e4bf40a4500587321c6c77b82709ffb1bb476585c7076e4352140c57323b108b6700858f1bad073e0e7828104593fde0c8904a833306640cb8191033a41120cccff7031e06648024ff79ffa3fda6c1d26b157e15d46c147bd8c7a3b2a008c0fb085200423b0c7610f7a1ea232dc08b0cb544be06680e10a05436e86d8659225d4a5e0ca819f201543560318049252d2abe2bd8577155d133e86a85790aee2b0213cc08d04f249fa0d3c1a7099e1f3c0198602986702bc33c8faa9817302c6c586731865302e338866f18154d863378b04a5db19ac20c52cda6521882395c6e10b1a1caa27dc6d30cd248e218fc7d310620c7c35b84fa8faf1f5c41346a789be1a9a938c63d1d2125b61a5896c9ae7024413643a582f60e922afc55f1ae510ee02c85eb08751de60748778a1a315d4868526b8ae615ec575521b868e35ca83fc1bf1ca11a7634d869d20fd481e651866319550a1e1438a350cc628f2143c6690cc228ca141c287050642aa4d8c9b11a2e2ba40da8a2c93ef28bc4fb81b9136547ee36086c70d9a4bb229ac50d0b2214d28f7c35925cd470e1ac91c2a2e71434903844c930319bc8b946298c5a18a213dc27b130139d62608e74a38f108c966444d8ada11328d4c08d23514716075926a800b1c2c00240c58ba603123b0c4b50ec145d612f91c49e37486c78d4f2d81d249c2436c4c710d9259e2c0896698ef022463b4f07820245d270fc02f1c3d0b2636a8f2c82330b2408c482d867a20b26a2c6e91e0d104e371841292bf19bc4af44118e161042245c573091534ee16391fa92cf1cc44b344ab9a76163c6a24469862211a425544bd80aa471a1bec26523dd04fe25e847f0b4e0df409f8654951f0694547490f883e243a742ce8522154d7e35e86cb0d86315a9aec3e109494d6e14b821c936326c40db81bf154d26c64d889f4a52b15cc1e592949e173c2c8e552c78ae64b1a9acc347248d4d5e05a917b8cf2)) (q (ReplayFast.packedGroup 6 0xfd61e183f48c6b2da431a86232512206a7cac679063135ee6bd8abf0ada2b826bdc57b0ade35ea20bcb7d1626105c52e4635998204a431a4637827616f231ac635180e18dc5be910314ba15ec72b46358c6e18d46608623176e36362e38d8c9f1b0f741608f0c903718dc31a8bb6804b206c0128f8d08523e5270dce1b1efe109c8855135822221ba898cb0914a2105c5b84c6d8af615bc636510d86822fc2660c6f10a912fde5fb8337067a2f825fbcbf706723302883cbcf0672313a881ca5d06822c4a880cbcf06822a2287fc5790aee2afa87bc5790ae2295287ac341067e2c0a697c2bb1a5d321e06f8367190d43ce5d68b4114b60c7c5d150ef86760ce452150e7866e0cf45ed50e5844a4512826cdef0c3140de1ed92aaa04309cc13780ff01653866719904c9b1f34840964c938cca18ac81c4c35867a0cdc5804665986a324a2a6c54d0c56482c5e0454d8a9a38643328d8e9f770f7481b4d8d87d24aaa61ac6610cda30d241fca3d0cce27822a6c6610cd636321f6c54d107e0fb429e862e87db299c41f88e51f761c5c15e89370a2614545f283ec9f77299c2e386ed11ca188c8cb91290bde408430c83e904263eec81b483f907e413a5b1ca5d0c56296241fc83f057a299c37887170a9224dc3118ecb081a460a41fca670c4620fc5c08b830b22143426583f71d9520fe5338b630c46487c2e385ef077e20fc5c8ceb51722467c5b94b6394ce188c2e385ef077e439c31b8b5f16c643945b050e7974a2e345cd90e58ad6466a871cb890c562e3286ac67f045d432e5b7857b149d34a633b8d288a9b15348275089a1122d62860c8e50c4617cc80fc5c9203d353e95586bd0d961b0c36492f9021e052406f81a91a9d42263158b54a09f08bc33f862b1775413610c828f04dd41261478792a08f41043158bab0ae22e22820cbaf0ae22e3281cd1491625324e70c8667186d18be31786f119ed18be31b862f1779153653386230dda171c81c8c9307ca17cc8208a670c46171c37686192072299c64983e50a9a188c22e840d0b8e17cc8cb871711ca084c102836ea0870ce4581504182121862008c0110be53eee1a48fba9d933bb476450398de2152a5aeceab16b90fb62e386ed11ca188c2f88d750e2e0fb41ee922106dd40de2e383ed06dd15363118a670de2153421f8eca8a9b171c31184fd25560fa42a650338c4644a447285ef0d921b0c35e84bca05317dc02b90fea04b188c9444fd19fa2001a811c8e50c46244440385ee9a9f172c10c8d4e887b10f40848e68945726bc0da81b91455408698d804d0bed407e2e58f0ca017052417d5007a3663482802c33d067e29ca801cbf1067232ea65ecbf3067232f27dbc66f2371298e5318fb706760d045e95001806a00841034dcb9b9637927fec2bd060648dc61882f89fef48dc92a82069fdb0af49864fe198623f4e3a382fc958715b45614fd181923c6a7a4cf4907510dbe5568d228023004422e436d86da0dbc0724d39804234e27ddc00705d2005a786c12b1e192a6e1628a9b06613ede19f8a629f6b1b642b4858d10853ea626493289f1f198c5e04a679df218c4378819b14ce3e3c7cec53d17193e3e77c86311f031b6437b8ba494cf3be43188f81175e2e6c4e781b70aea299c5d24f819df218c452e8b9b1df218c47c0812917193e0677c863126962eba797cb4318a62c4a786c123006d3be65db8ee78cfe2ed2759c2c50662397418046a3842643ba350c6a10d463aca761c6ed058a0d8c0d1912a9c27043c17e4d4786d60392695c1b914cd2dae19f927696d32da45b54aaf822204b20bfc17f155e34aa69fc1b7258d2da633f8b689a7b0d94709431f86760d648a6858d02be0c7c44b4cc5868245c2629c33922e112ae255858d0b2234f2598c0af0b0e062a4ffc13923e11f3609c85910f9915462a88b6c91d7057c2b788ea8aa3066c58d8b3118a6154450193011a85154636f89ff0cd21bcc37a88750fa60d641fe867f25aa15446a34c658e6645aa4ffcc6513fe4c0469f4c5399622ff419d8c5315652ff65fe8cc6996304a42a44c538cfe2ac25fec67f19892fee5fe8bfb1aa131066208c5318820d646584d2f844a34ba760c1e7047934be231850d02be3cbc2b147af8a52048c6f786ce8ec3443c7f1911b223240c43b09108844f1ebc1138d2e9d573aac750cea1090a11fc7ed4ea1a20612247ef4a7b94f63a8423f84891e793aae7f09111090e44123fac5690fe93a46137877b04e5154e36486cd25990e8e2a983a2897b154c25e4a8f8aa62a3a720c553262d38462a98e109bdf154c6f74e298aa64c9a6d5c5531b5529be2a98a6e92fb154c4be4e1f8aa64892691c5531a45201e2a988069c27154c91a4dfd8aa64982197c553065d37ee2a98dfc9bef154c7864de78aa640a26f1c5531bc50d962a983649b13154c6fb4d538aa638a2681c5531a0520ae2a9882a9223154c48841638aa6058a69cc5531c3d2f962a9916c81cb154c07244f38aa613ca01bc553006d2ab62a9914a9537397417d4a678b164bd23f6c6dd0fd921465338a9b06822f92203c1370189089e33786631a6105fe2bc85771559059e0f68e92808f0aec90d83471c82089c1c2810b02fe059c02384068d5f15dc1e586a50d5e1ac442885d69993260477c4bfd8ce2198c5fe4bf98cf202bc1394acd8dbe) (ReplayFast.packedGroup 6 0x2a9a680ccd5066e34026afc6bf0aa5327619f8337152931ae6cd8d971b4930d608e8abd19922b12282c679015a015c13a84af05361412606c1b5218d2f861de86bf0c392f6e0a88a18940b0f241e28c6b140a04e46af4b89a26644ec2108f9e950f44947c58421224129fe36783b10a56458228dca7f150e29f41e292a688171b442e18cdb0a36102a285c50b18fd29e654b8af915120c7453c4b1786a23f62533cc2d1c12327418e8ce683a704741a881d3228e29dc7ec89de93af15a42ba8ada903b2a0c2b78c8e90072fa45ea8c0d26b2275a317c359248d074e34f81d28c5704e493e8e4e88f315bc2bd8d78845b484489e857b1b010476317822d14ce047423c86770c4608042fb83bf07ca18ac6e6880321c518ae1f6862b164e2e24401c6df103911e65339025023b413c58b83ed0c5e299c90f811d045a23943118bdb10061cc429e86d908f235d41df881d18fe28546dc8d691b3a15746d3480397b62c5c3178a6710060fb411680b5220e1b7c8df8873105221d43e8871117c237046d34bdb962e0fb4317822d22023e3c29e8bdb22a621d43e8871117c12c5e3178a67243e047447286231f3a2c5c398853d08f235d41df8c34962f08b47ce80b507da2c5c802903306724c0458450338cfe2d02802c9b7067226ea58bcb1706722bfa7cec3ed0c5e08b463786df1f1e14f476491bf10ea1f447ce83411dc53e7633f8a5a9f1f18bc53386f11006151a771c8b916113b265278341160d38e68778a4706822c02401cd61243e171c472862307ca43040fe8aad1c723c3208eca6707da188c378830b1006047261ac3ed0db246fc43a88730fa220a45c88b83963e270c5c08413170504761168bf307da1bc4533862f11ca188c61a8bf7057e22cc32681251bc6047c403811d21120cf4589411da06e0f6408e4c358de20fb4317822d17e6299c38888e50c4618ac61a82bf116619340928de3023e201c1ec90372066047608e8e39881a00441de4c35986a410c5974dc1942a36b492b8d9c903b1c4440e4cbb958e0cfc6804c8582c60c6a61fd15710ea1f4445c8f9c98271f445f0c88317352f6e563834118252cfe572834118512a4659f8a9106822f6a59fc339067629ca2a6c54d15220cfc65d49b9a2261b3a465ce9f1b811fb605a8c848edb1db454b833914f11db619d834117c1153619b833b154508b61f6854d045a18ac59383ed0c5e08b42a688cb0c561db43f6853d243e2c7c58e857722191fb61f6854d045a18ac59383ed13721534465862f243e30fc116862b0eda1b4420a87ed164100462e392430022186a4dcc8cb0c5e08b4315876d0a9a0fb436881291646291459389b9036e487c59f8b1c96c719fc519454d8a9a232e11686311dcd1536465862f16c6487c116862b0eda1534094828107da4432465c62f16c6487c2a687910c5e08b4315876d11952d8e116862b0c5e1db42a68bab0dbe3b244aa857502522d8a3b6c6611776487c802454d8a9a18bc29e822d0c5e232c827921f0eda2a3633f8b8a8edb15dc33f8b7a8a1736e4609831d19a908b611681290a1514e64cc87f7132914867c785228a172a345c68dcd0a422ebc2b891530a1638e2290cb9b139e3734317915310fa1e24439882910ea1f4436f86230a1204e429c83f70eda13d42908ee302a91db676a876d16f90ade13282b6951b1b643178a8d243e15344aa904796fa15dc5c64f8f8a4215dc2848d70951b2a348714ec9a08e2552546cdcd0dbe08b431788e50c4615344aa857716fa0f849558a8d0b92378a23cc5831f1e1f7c23c86bb1d92324a7c7c1fd251217b48aa411d823a3e3c5f2515585a649d455a883b05220ac4081840d020e11727c7c3b522a9324e2258f0090370f8495585810cea1b0c390422d845a324c31783e5218214f440d83ed191215344aa481b9b0619d440d4c93845a153431786d919262d8c90f8dc312a9324e36c822d0a9a324c92c90e2992708b42a6862f243e370c72b454d8c5e188c7c7854d192608045464f8fa43e4a24603422d939e29748be822d0a7a18ba116cdcd0dbe2ebc2ba915312aa21f47c784d9045a472a8cbca9726022b52443c50d0b22221a8c7c65f06323b528bec6d914ba2e342bc89551f1e2eda886c6d1082a02948ab89550dbe2c826b0c205249d2ae611a81ea85932ae4164857b0ade358287fd0ff149a15b452950ff8af643d62b78b7295872b0c562857715792b0e2bc857b1acd0b263888ab915860b226e1d0ff1b85439e52b857b16ed4016330920ea0070cec4754dcd87da2caa6e5c6dd0dbe320a644c6dd0dbe32226e1cd690af62b1a340c1b50d010dde3fe89e506ed32f67998dca81cb3b6c3fe816d240203925eeccbd067a0cdc5ee4d779aee35942b68da2990b439c80146db8db6321263ccdc30b1a3732549d005221a2a8a53aca9314ea0cec5ee4a9386820ce45494bf3a1ea292419e8a42954b2fcc53a833d15492fce19f834117e531be522834115fd30fe61f8c6f0aee31e261fc5730ae231aa5e4c2d5024a36225e3cbc9067a0cdc5e34bc9987e0ce45e4428185022dd42ba8a4ca2db0d4444c514b8a1e230a8a4c2d526424b7289ed21115d1432e55c90caa1ef2dec2bd8a5a8c6b43dc96d8b848c5f18d4317513994b215ec5bc4c858dba1b7c6425033961e2de45938b550ce632ca40dc1232065))) (q (q (ReplayFast.packedGroup 6 0x3ca2354c6a90de91fb66368a7d0ada2a023b3c4cd09491d1651f8d068e1b170c66d8cb51d250b2638682c88e4b37942b78ae4869f033c97b413d869e04f417143d98402391443382d507b20f9c6c442cb859608d434cc33513ca383a275cbf517ca20aa232c6751d1e4a0a13ec3e51451074e37888b2803300645948019139a006434c827d1b9a074c232427d80321a6413e811d0dbe1bcc43f854f181a296a13ec699023a1b7c37988750fa20064378830b154e1c9464e8cbf04fa33fc2bc8523077e219c68e84eb1a4909f64a7874504fa34723a2c11d0dbe1bcc43a8aa70da2349433484bf1a1d1c9600c811d0dbe1bcc43a87d10e4a33fc74f8d0e8e4b006408e86990de20c2c8c5820118be06ac4fa90310a7a192234cc1290dbe0064520452196f6459c5d14505976a19a45e0446596ae00665d0925b0cfe0062107c1b717dd00665ac820f0032047436f86f310fe153c52e8b13036a243200cc20f00321bc418583870817080454f8866874306d455443879c8a09f610088671f1a0b52107c67f139e19fc10741b183620e1a107c20f025209f45c68b13207232cc1a3c56b174909f610781290032047436f86f310fe153c43a87d10fa61bc418586771c8a08044338bd7231642b41df83db0a423352107c11d003204a45ac86f1061623645eb80330de20c2c0a58b4d02721524818863d0cfa2d5203bc1fd0599011e13e87248033011c00c8c3516a619fc5ef8af0808f006408e86df0de621d442586f10616198c74981ed008e083c4de918b134a2b342b383a1068e01dc3f643a1942a2dac4d940778a0a1d9a023c11d0dbe1bcc43a884b1d2607b4331801900ee168c378830b0a32083c4de83a12316269495286df0de621fc2a788750fa626844dd92270ade011a1d0c6df0de621fc2a788750fa61b444d9918b067e489c4f58acd097e011a107c67f023a1b7c379887510963a4c0f680190de20c2c5ac918b14ba083c5a140198cfe04a400c811d0dbe1bcc43a87d1026b36c474f8df0803304d408e86df0de621d442b884b0de23a4c0f68129116600641a38a0f0fd90d1e36f8045938633244e04019823a04d436f86f310ea212c74981ed0de20c2c09488b305aa0ae433f86630dbe1bcc43a8857003225545fb8a0f068d006636f86f310ea212c49586d10b861d141d08e93008a215c3fb88730f92102c66a9359003104d65a9811d0dbe1bcc43a884b1d2607b4378830b025222cc16a82b90de621d4425892b077e3a4c0f685c30cc6215c439846516962cbc551840b13d101de378811d061604d403b416984e63cac13a4077a5a2423c324864308b6115422784450bf23d348459085210e01dc0b48698826b047436f86f310ea212c58b8135050e04a45f44c3596c628d25f4c6f1139627244e18e9317d207b419b88b3137504d60948134868f0cdc6808cc9199904d658b86f1023a1b7c3798875109630d405a83471d2607b416682b9026930d637886df0de621f426c8c35176e2ea45c381bf0ae24b1c6de85ad16ee2cf426a88b3024a047c7448a2103f237da61ac6f310ea215c42586f10cc63a4c50781ed0f2222cc4aa8337166a33245994b17823a1b7c379887510ae212c3788b5316a23a4c0f6812911662d2c2328b2f0ae2283c4f4cc531605049e71782bf231647a41028aae8243049c09088068fdb26ec87289b6868f047436f86f310ea1f4c05a87ed13d20d1c59e48039d1237dc5104135a2a621cc3e488750fa61b7c3318135159a102c4018ea9166925e62ba8e5488cb2d2c6648b4883a7047436f86f310fe153c43d875103a6047451e8b1715f108a661a8aee821b401c096405f99d633246654019a2a621cc3e488750fa61b7c36882bb1c964514114846500be043400c4347a1ca0d1c4bc8c2893d3277475489e89a2f4b3c689c4211f05283e3318a0e9a0f359c8b38da49943391433b8ca0941f283c2e18cdb196b07b41df8aa2994304946fd4c2f8cce4a8a422c845236e407a48ec91d180e407c4224bdf867e3cc2554caa9037e2baa514c12302562f7a4f8ce450cee44a46f68f0c935b26b451489f11a25101e2c384068a6b03ec82540c18dc614d2007c0c1001d20ae5fa882a9313173c4c44173834a05ca002c71900092fd62e4903680c7022c03143278da23ffa14ac3270529009e38b8275004e09ca099c05d02652fae02d923e924b19bc492420f866e083a354c6a91f812fa62b886f496cb0af497147819cf24aba106c7131bf90106020820c817f11f45b2400f817e003a13ec0f704f906760ca8780829b06740a64bdf9c8a38425ebcde317912f5690386690cc23282551cbf9185e33e24d6caa3135a06fc5724bd3a212443c20e9118953f015c3b34a95953e0d0419c8a94953f2f7c19d8a76934f269c5f483391969269e19e833717a926964d3833f066e26924f3cbeb06822a7a4d3c9a70676279a5e3c1b702a527d608e87b59a2e2a9c4fa8d070b1e3c2a09acdc10de621cc3e48875178e298c38885c302522f5c3da8339196a04d465b47b58da2200c5f587b517a52f5e5318dc102521bcc43987c910ea2f1c388833d066e200c09a8bd697cf2f9c5fa8339197d2f9e19e833717bd2a767c78a9d06822f9a7c7c33d067e29a26e6cdcd17ea0d045534dcd867a0cfc53b4dc18dba1b7c91883371889327664e8cbf0676) (ReplayFast.packedGroup 6 0x25c1888f0d075a0aac33c84fd10f30094911447188e232fa155c54b05561aec4674471824e099c06482ab990e152a0ffc12719560aac0ff81f9012e3c340198aad0a7e1cc41008953033607546d58bdf1ee90aae655812703f2025c78683ad197e4a44155826703f2025c786847109fa117c2a5852d10f20c4c15282d91812107425582de88e316142384cab99561edc6558cbf98be152a655c201024e099c65588d50336075465ac8710a9532ce2c284ac9957049c13382010c920324643c52d10f117f655783348bf717f42fd90b498db446488484891fc531a690b9336835f10b4210909d20ea06bc7f8434da4da0d3430d4c67a16a109485c4c5f86121cbc1cc4c4f86124ab44674a8587022a141cb4c3780ae363a61ac05707e530367b592b31ecd12f602a91870d9e12f42e4820697df43cc5944acda1fa40bc16e90ba91ef23dc5664a138db61bd2153ca3d0cda277a093c127054e15224afca131466288c4af8a0897d33aac5bd44af895e051a5efd31f23ae0e4a5edc033004204b24dcc2cf13710de6148926d06f1193e27e864f09d52f5671c86f48f33196486d84210f3118765cf861c979f09649244ba3857a1bb417c836b057a1bb47e94ba18c1a2e7e1db918926512d563d38398962f3d7479a8f591ebe3d6c3038084959b3da47b2841d1ecd2ac63978acd10a923de47b842b084a42fa47bc8f7218929ae79c8f3f083a3cea223cf71083a3dca0e3c0f1038d00960128446948310ac210903c9407280c215842f1fd5280e7fa842d1fd119667cd86591edd20f61818713107927a64e88b9d165a27a409c903e93d32e741ff8bbe8f4f041c3d34651824e092c32849cd8cf647cc253488986064d7c3d7c6ef23451e6689b865921b9194633f8bc48c9b27a4326842f08523dea326cf83085644222cfcdd90b2237ca201ce1b08050c6674289cd1d163dfa14ad1110cb2434a125c53f052a14fc1848d5711aa18ec397892f002e0c6437487af0cfe35345018ab31a86354466381b70b1e1b4c19d824a852b19fc14a44039f064464212910e852b08245cd83090c9a1ba449780170f5e1ba418488d50c76222414a923724aa0af41b4836b1a7207e409191891e1a08fc2cf80970ca23a5a14ac3090dd21cbc2018799241a034c572839914820c4499482951d2e283e7158a6a91131cbc1848889141e2152444d237057a0dac7f0464d8e5e0c2432683870c8a233c35d86c105aa14b444488788c9b2b341848ab1057e462c3268c871c1d2b361849237057a1bac1b4836b1c4e3f4a558d1eb03561e6418a8acd156226cc51789eb063e2892578c6cb07792b962e685cf1e192ac65668139203240ac1ff8ab0959b313c65490cf179d2ac69378c36824f049c2a44a9f965a04e45ce4a819b3e04e46404a7d96fe118c5d3494f8c5a2efa093c67f024d22be3988854903f1f4445c4127929e049c5018ab318d2350c69b8e4d0b223522093cb9b14ba2e3418485791172207c3e481270c4623541174127861208241a2894f139e22bc53e840b024d29f65a19247165529ae6e885912629290631082f1263e1b3416a49cd9cfe10747bd479981c64aa2201c1ad08061e62457cb8d176e22bc5cd43d996ae0f644e64a3f85aa01548bf4a018c260bf2431c3e50c7a0b4c6ba43d9978615042a1894f07b228f47048af91956377c6dc858f1c990f66184934907b2204e3428af487b30c249a4872f0a8615044a78a0110260f644314a018d0a3812409cb8b129e28045c5881306121cbc15f918b00aa04b40888ec524e92806334828717aa37547998e4c90272d0440985091731204e2bc833b102527d67558d30939b2d5c1538bc2934b015c95880330259254e1c38648854f0a9c5e047438e4217a432242a786120a9c3a188d51d991d0e4a989cd0612188c3a1923724aa0af439f85290246005c43386851aa91d0e55887431a9628040db8d410356319c09c91f4854f0c2439789cd054e48dc3758e790e7e14a42968017230e1c842f48ff71113099c1cc42a786121cbc4e68743054e1c2435d86c105aa14b4297888922f22692444c3090e5e1c2436082d5139a048c444864d190e05c24d2d31b09fa26944f4d1191efe10b4882488986121cbc42a4319a31e0e1c18c44e394b60cec5a042a786121cbc4e681ab13d2138c5ea8669231e0a1c1538dd489c727a437f89cd0c8a138c38587af8e260afc3d4c12b0f5d138e4f4874309c62ba4672833b13e9138e31183090e5e06ac3a184e307320e547338889035a44bc3d49347222e2f6c8164a0f857e462c3268c87024605c24facdff15d233946e786d3110e37a24f4c6ff06121cbc4e689e9070e215218cc65f0632301a4f4c70b057e462c2f091a2939b1d0c2a249a589c613746c047438e862f02431c12710ab0e6499c83948e871d0c3d5c68517751d0e29f8b8b0612235431d87ab1daa2ed418488d50c7614fc3d583ef1586253c0d5872f0c46461442a88630732399c7bd8e8d143a2804504850909ba1d0c8a847ab8b0214fc18488d50c76253c3978399072a399c00b91790f56452406682bf1111253e1849237057a1bac5b28e790e7e38bc08a810f002e3fb417e86cf0c1639aa49ccda70ade2b1a486ca6b0af62ffa46cca550ade2e7a433c9391bde348a02cc77f122a3a2451081db012a01641d68e1f065e)) (q (ReplayFast.packedGroup 6 0x14bc09380090612152c038820d08fa00a4032801f107a00c4720819b03aa00d40cc865f0a520c0c0a582c1029a0c5c13d86db094616cc27c84f10de621d41b283610dde078c0f3884b17124a5c1e880350062007c1bd81eb1a7a16fc0ba85d902160a547a08f97181a0104648414d8cf2197c00f80311c8200d436c86f310ea0534251873909f213c430d81e1209234f4121829502cb19fc588414d8cf20aac0e54071805200241848065003e20f40188e41033607540cc830300e200d418b865f033600c40a589e90db61bcc1b08365078a04ce5bc8b7d0cfa2dea085c1af08423a02038c02900120c24032801f107a00c4720819b03aa049c0cc85290606052c16085cf23461b5c03881e10c2a00941e88cdf0cbe0024184819b0606042c136820d05360e2c3798edd0ffa0aa2085c7a704862c3457f89b716122c1409c83c5207501c60938065058200a40048309003e20f40188e41033607542e791a30dae07ac00480650612066c0ea81990cbe19ec11a820d0da21bcc43a80a505ba19fc14a402980120c24324820d024e2114032801f0c8e4b9405c8e8f0e3e1c6c38b865f0bf217742e98623006a0c0c01882c10392152c8d186d70c1e18340f5814b06f601c43d38f450b7a23dc014830d0b1205341fe40718de621f43c4887b08ee052c1bd83810216135493690531c1e018c92e838f1dba09fc0388e2502aa10d42198387073a130c1e3813302622c82038c27f00de01c40b28421073207dc3d2855b243a1f0c72d82a1049e3f121ccd07702a2403a1c7cd7b174a365c5cd416580e201bc3688431082e44c41fc83fb1dba09fc099900d202a05947d14387963a04e45b84381a3d60e5a1bccced146a328c9808dd680cb049c297806486cb21d442583610c3e24ac5dd436197660d365db867d17690b76271852085b30f74786406580ca0302154c875052b0a5452e427b8012049c167830911120092060d0d50f5608ba032c127001220f40ff8065061235d40cd81d516d203040958f0d0a960664106827b024e002441e8303061207fc09180651aea2da406082cf033607540f9812b1bde1b3c36b820d0de621d43e981990cf2197c14d838b245e1ff415584d51dba29e414ac6d1174a12fc5a1427b8cf21cc40e584f909e2128c1cb8365264a090c96541cb8e62009418884a701621fec4b340c180ca002418481ff1aea066c0ea8127107a0c0c091854b03961cc42bf829b07020e2c1c7865f02560b3c6f7861d0dae09ec12e82a9041a1ff430d834d0de60fdc2de88730b1220a414a80c111162cdc5a08b3922e62cca060c7ed0a364c6462380c118890a5637988751062113433f8c9109ba361a13dcd750cf508462bd8cc483970194004830903fe35d40cd81d5024e20f418181230a961cc42bf812b059e37bc8d186d7041a1bcc1cb8a85068a186c1fb83fd0b1216f426a81ca83e7144c78641cb90f621cc23b87c9105210c40e581f3078a27045b9841316e107ce5ca862b1395072e59283c5163907161ac82bb0f9906660048309196a049a032c12703fe048c004883d06120c0c31186490c8e3a3c42292e50bba1c5c38d871f02560b3c7868aad17420ef42a58065163606641c587a7245e16f43fe85891ab6222c5fe4199a4862db4085854a80cb00241848647024e20f432481ff1d1e1c7c16787170bba04ac55686cf0c1e152c0918ba11e1a0ef41cd884525ca02e438d865f0bf2174c311830302961464106924300ca042a0b2c1f31cb5042e1cb87f10b79019601488f70b464a141bd838b245e16f41448e990332042c0b28a6b162e019499581cb01d609ec16e82110f5a1ec422c846126aa0f4c0e288ad06c109ee7c3841d1f110596210842b22463fbc838909b05ba0e92085cc7711ee0a2413d8a6b1f0a3d2c7b68b1700ca4cac085817b02c909ee74e80f102a2071c3d0879d257a155c8fe90a8849718dc158420d86f619441ec41ff85a600264978008810b397417b400983fe092c0049237231622ba03ccc671ec500a66388a4100510026093852f0011006e389801a80130b640938009010a092c2bf85290a7e07fc398838705a22f7c03c81fd041a193467b81d50fbe178c693420d83fe092c398820d024e15fc03c827b0c9a3dd44fa8ed9052a3a8408e8d32841b08e411e80cf01be038c1064079833607543ef867b094e0c440128b6880130214093824b0a5214fc0ff8731070e0b441bd82d705b20de40fe827b073211c443c83150622038c068823905622fa45ae800914f6196408e8b7e80131eec5018009023a10b42178a7d2259002686d842b21f2432486f800900f111c64328e3107250e662e389370e2e17ba1bcd00118622e8c18b887885b307fc1bc824a810b049c125853f03fe1cc42bf838706f2021475785e9039a2152042c6490ba617a432387df0bf22e8c15282d90456021430882ac870f4a441cc43798e620e641ca82910f2500a60148f46855711c44e641ff824e07fc91b82d523161b1c15583870e6215fc8af8e770c8a313c2a883990a5e1cc41ca873106f216f44498024870f0e1c2a58645189d0aae09381ff05aa0b0491b824b0e6214fc4a983990d961b041c086188497152c378812706f6092c1ec41ff824e0aac0ff82010c8a14fc60881d510e2099c3db447186220092155c1ff03f20804093864508e2) (q (ReplayFast.packedGroup 6 0x110c26c81f7153227b466e921519d10b0e15080090586318c1b8814b06160e0205cc2a1001202e42a842c1961a19cc5bb42a18542157c150850500310a86004801901731b2c16182c1021624442fa871b01370b3c42a400980120a8418f82cd0e96007405c810f2452042c08884cf03fe00cc1cb863d1aea0efc1a4809b0cb21b5a04dc09b142d0e5e26781ff07850c7e18f82a18246002615083970b3e04b4004874b98160c9c26781ff082a208c3a5462f942e367c3178c808e97297c5ce88b9171d002692780090aa1167e1cb82a1025a0b340858d610abf432c6028e391cad15461b8830b055e476463190e0872f0e5c2a881ff18162d140fbc83d03ee2bcc5718a8b15ae2b043698359101107de10581f70da610643e4855f1916221c64b455f85760d64475876d05c507de0fb8ca51be6167c356835902be157a2a8c397059a14160858e39180a395c29e8280872f0a84166810b10c60b521c0c029204d0c7e60386d9023a432c5ea42c995ae337418f8c8a85430b242828c050502189c1508e550aa10b2637782c902560b34403810b07ca17d438b871b0d9e0e5c5568e651e8a0e02282c50505930b242a84505911e0b32280c11f057a07e455a897d0e9633e2153c83f0cc20a9a1a7c0cd0a01008e36e802282eb05d4282410d8cee38bc08690211de60a3497b410d9c5e34a408680b31de60d3a2f8c6750b8e30dc2fa410d84de09b433b804f021909c633a88cb0be102de06380b704e1073e94781ce91ab0cfc86848cf867e23c2465cf050c8d22be15f851a80ef0b0403b48959b3a04e463f488f8a7a042a444cb5316922d443578b4a8d4b2cd459d86a5166521e66738a971e1627aa438c6df0576266a430c27d0c8e27c241ec83d15c615b4560483d8af615bc6be48138c7a4a223fdcce706762baa3f8cc89141628546648a348fdb2c445d692a314b51f3664588b91515017e08e805f19a5102e185840a8f87086c76f928a8f7719bc6b447b185aa07e478647ad8e4a316c64c8a83191e34ac64143c3978a2c541e18b8e8f5725e44aa857314d118de31b8df319de057c57943979dc2087414b83968f4f41e480881511ec11e966098b8c8aa307fc58a8ba714be15bc5d38bc314be2e745968b451a5e2dfa164c2c9180e15423cecdc71b4e22e4570472593ae1c922a8c11d1c72284a22cc5871865111e22c8550833338ec0cc84468f273ae43318efc8edb372409c8a268e3b267c25646dba21e442468b8bd2878719b44788ddd0cfa3782183c3c3060d1b5e8ca88608d7f38bc28d46598daa285c36a8da91b762a046b584631d0d194672288068c6f380c6f98dd9146e300c652462b859e29fa30fcfab009e357405884a501a23c8a042c0850661187644188ca855706fc155460f87da39522eec5dd086615e433f88128bc7357425245dd886615e457c868d15ed156e49c85790ad62b822a8ce010cda30a228bc1f30d9d0aae0da8a7085530aa415543a5874a145c0df8aec8a431a640f4851ba3d213c4707451793f20e9455544f987be48ea278c0df04722792275c89510de06a419844dd99de28dc65292471bb112fe77b861a87ab02bc1ea819e87af0f5c78644bd8a5e2692257cf8b224210ac8934399873226d223bca8708ee3e14213911c88ef10b420f8f8688e342442168f4e88b319c43348c2c85530aa433489dc88a33f5c256444d885a10bc88f438f9e9a0e3c842443581c63e62219cdb71b6910c65fb8be70cfa2f7220bc6bf0d7a0ef21fdc6cd15e10fe62e68be086af2d9c1ac8357196d0f4e1fc866f0ce22ffa1e1c3d3078636ca1fccc0f0ce635921eccc5506960d4462143c387860f246c543d3878a0f246b54225923e08944a043c799ba265c61043a5836e06d468d4399946206e44fc438f8842421a1c3ca2b13e5026e5648cd7182a35ac6d48a810136057c7d0437d98760d0457d4367987a0d0457e42b782da0ada1b2c71d03150b767c1908f02a240c215bc3671db50aae4f082a98cda19c451a42a18eda2a5433e8a7485372f2413dc1f91569092e161814e841b1c6438b80071ca612ba0e5c649039507fe2288be3153107de5798df319de400c65241eb857a363c51f8a0083cf063c0c8821f23ca08c20f1c52f22c9072e0cd81d4835f253c5e24045939601144e841998856109487641758cc619845db414d80660fca093d0991f26054481d410b925e002408583090e5e049c0948545107638d408f814d02ea080427592190c762ac20bac0090216049c18481290a8a053441d87b705220df4004810b024e1cbc18481290a8a04940a687b70b0e20ec14882d1023e38d40c581a5253a354c8af85bd02ea23544498403244505d637f874d097a4a6c253414d861220ec3db82911c6a48dc5e4918b006a3bcc5fc92e123620ac2093c00902161cbc18481270b061edc41d829102ea05341008198829b049491b814c82eb00240858309024e1edc71a811f024a06bc91b82bd1cf20adc0ba8def0c8906be00481250216049c184883b0f6e0a442c1872f029a0adc0c581a51e4a099c0cccb55049505d629f872f0dfe20ec3db85830316069494e8f250d9e099c8008516829b0c2441d87b723160b54363885b111e4b8471f4127a4c60022085ccb1001101c62f980658b96172455a4009925e0022014ca9f13a100265b481ff024e) (ReplayFast.packedGroup 6 0x4d430e867f1b5d011601c8ed4803715dc1e58cc31991002691b811d02660114085806d025204c436c86d1240621d4004867100364a8c526920310ea1b4433892a310e620a420d85f90ae639544d08c6f14a222ac0a981bd0272163c44c81b3004614ec145914a80372dd41088a548013480c43e84d900361bc40948009161605544ea8a69242a30020aad20310fa13644398829061a042c20d85f906f619bc2b987ab05ca05544d18a6114da0d0c09c858f100214dc29d850f08090556901887d09b205542c792151dd627820aac9d91a7e307a098c6d900721b44379887510fa1364098815503de4cec52b41ef940e2aec90a8d6c82ab473c6bf8b3f056504c661489dd14e6485460d406d808a01b43c880390db207dc1618339058e02d4352406d808a1e4401c8b0d03ee0ce41a08b3d016a295a022c10b0a7a0ae416182a10072480c439882910ea212c602806d008a176c1e58b8280db15dc4ad404583de07c401c82c7240621f43c48873105221d42cd884b0db2042c20d8c0503ee094c126804507820f2c4708b1f13862e3464884d709c21a2c5c0813102a605549a0806c808b1bc42eb848d0d6613547808589008a332458f829f17010b1e90188750db2432c0fb8cc51d92332452642c3960a228c58342b9a40621cc4148039057231ec5088d990826368a15cc0391aee480c43a87d100721872099c0390de2189c0998039057204a41408c05240607dc43d875105860d0452b8a55149a29642e0824d0d4e440a161d20310fa1364587868d1856277c53b921518390ae6447813380721bc43138039240621d41b08433130204ca15bc0d10aa503be05288750e8a1102050c0ef01410ace3398e5484e3038c3aa4117911a44ac71981168457001c1c58016822f045c17b41f5858e4d120f2c6ed013a08ec76080e30aa504361f2810c83a70d648a6410d8c7a35d204dc35718820ffc6254039813639140138ca100ca4c1401c844f021500e604d80270de2006401c82bd024a1e2c7228065260a047c65081290e16043431e86ed1b561e341d78bf8821b4c1432383271572244201cc09b00320af43c58027024a391403293050de2047c65081290072043431e86ed1b421e341f88df7000e4c1c1748620821b026c01380190f163914032930505fe328201cc1251c8a0194982811f0b0e02bc3bf827117f200140c5828d056a36ac0668774804f026c013811d240621d43e893051452171c2198e9f0f3a1a1401c4027813604741df8027021609f440983e1219607d2013c6f1077e026c08e80270e160afc8c581d303ca04342e3920310ea1f442198eb50a4615e4570868515b907d690188750fa2148c21941e59c8a218416c852b1a7504363858057155e3c7c61b40278de2026c02b8677004e1b0c36586bd0b8e19442e58861021e044400c8e19021a0c0439b8ef30ee20582013c6f10136391480481e50c7a24bc01388451f1a14ac00c9209126e001c064873701663c6a013c92f081638bc8b286ed0be2009c43480071de603240b041e581364024378844f0c8d026e0f28129023a026c389806503ea17cc2fa865f0cea08ac31e810b240621d43e8895b07020aca115c1e501361c4c03281f50bea19d432f85f30de204a408e82c3016a0ae415b822b059b115478042b9a40621d43e88433063e0ace74f8e551106305a0fac09b03ca0c7405a8713023e04740fa863d122226240e982b7192608ae2c485a108ce3ab493941f58de2079404d831d077e0afc3858129023a042c16689370a0e3a9c4ad409b83ca04a408e809b0b8e0e5c3c586ed03ea17d438b8675240621d43e8895b070226e20fac3bf03ca0e5c15e811f013648dc1578125025204742e982b90a0e24dc38b9271125e0acc15182511e06125c6fb847d045607240fa42b99d4e269c15c439781360e5c6ba80190c7a042a1cbc09b03ca04a408e80190216487c1df920310ea1f4c3e88b910581026e378831d03ca04a408e809b246e0e5c2c3867504e2450c032439788660e0460384311ca90e062bb82a196f619fc5be409b83ca1bc4150806504e20c742fa871b0702026c00c43818db2047418e81e505aa1bcc43a87d10fa617d438b812905821bc437789b9063f15dc099431d863e0f841df81e50252047490188750fa20c7218fc1e50252330218ecb9108650b0658f8b07166a0c745c542b99d4e2d2c5838c5d171a195c3a741e58572171c16086ed063e0e040f2927087031bc418f8548864f38cc92842b9863e0b0415e86bf063e0b0491b811d14c61b44901887505721774220431f85820af4297831f0dda171c2fa871723450c7e42282c1246e047448e831f1caa2a943468dcc863f44e434690f68587191c2f942b3800e0acc20842c185820afc16186be85c719fc3428a391c0a472c57a42c38582462c15f870b05421bc445981230256042c40388630f5d0b0615086f1023a002442280190216487c13886c30ffe38e431a8e55057340e434286648543006c00c420b8b1a3c2a0fbc6d924061bd443a82c122e24d820f2cd610e2e363a05ccc071ca9002615080b903ee00240ff83271816133c22184b105860ae40ff83271816133c22184b108920794105862f0f9a0d6417184dd141a14741e342c39532335c45c8cdc83ef02e415082c3021614f460581ff03ee1b4c31b41f79b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2546b940ab8b0e02ac1f141338032006e08e8165001204cc2e98ed5111e07b49018efb10ea21cc2e187d11052174c4af829f003631cc6b784131af10a7e63e8d9b08263692099c06d0252059400481ed240621d44258e9302650596378806d02ca3654105c0af0cf2042c398915f000a43ea0b2c06d0216059439884f51e0216241fe806d080e017e02f835903ef2cac33f8b2882cb01b4094806d016a480c43a87d302ca142c53385711e5d059603680b5240621d43e982c110ea05940af8c532065057e2b881358cfe2eb2053c105014d01b600c811d00d903be22f916e814710341fd406d80da1b64901887510ae0a8433c80a319b619fc1df810b026a16140919143025614f4077870b057e1a340fb40ef8146042c09a853d240621d433f86630da6057c0778a0f247221e20afca89232e26ca09ac06d0542028c90188750cf219fc3e8815f026a1c2c0b581cd1b4e28541058dac839b3a7c5d24135a40621d433186d30ab648e409a415f853e028e150920310fa13640368a5b0146057c15f8adf175a07342c68d971e1628720e6ca23242a37120afc06d0542296c5f780a3821619e490188750db21604398915f039a028c29e82b902be1bdc66942b99bf233846d2857909f50a8615c82a125810ae658882a182160a842e98bcd240621d43698341254649dc15c867f171a14f45d742b9a40621d42e98bcd0da61fb415085d3179a042c29e920310ea0d0493b8b8a8543296c14fc67f14b9074e46c857523cd03be07785690ade2baa077cdeb0aea2b82036c5d303a60a8400c804503da0a7c38785c10e22174c085841b03a603bc36c920322c621d443e86b30b86212c26c895d1b0231cc2ed8d6f1132163c1ae835f0b5216ac03684ca853f174c02281ed01de0ae414f884c8573174c76a429f808a07b477f822c83a7047402281ed01de1b64901876910fa1acc35a85c309b2296c14f81d31dd64b1c2c781b714390a7e901887310521b6464d8a2d1b9e477c09c87290a6d08862c78aca81df03bc1508019021614f4077804503da3b5436c91630d66170c6b38221157903be00c811d01de1b7c085866f008a07b43b486f30b8621d442585db07960a7c426853d158a0cec66982bf18d50a7e29e8ac281df042c02281ed0cde1b64901876910ea170c42585db0a7a0f2c63e4045808a002401c80ef0e22153415f86d9023a1bcc14f833f159e365c56d429f823a1b6437982bf1a0a365c6864045807203bc873829f01de00e4873803901de01146e58954853f0fb40228e5481df03bc15c800905b20cfc16140ef80120a7c15c80ef05c60af41728519067e1c441f686d924060bfc20d853d063a19fc66d83cd15aa365c1638ad8863b1b645698ae91362102217fc29f05720fb490180ef067e21d44258a5b0cfe242455942e385720bfc077c009053e0fb415c831d0f6a0af4077851905ca0b8c20d87110db2480c33f8cdb079a34246cb82c71a150c76171853d01dd0b9615c8009193a19fc8a740ef85720a7c1f6800901de0b9217fc33f053e0fb400482ff01df03bc186c67f19750bfe4518ac481df0f2c07786b119b50b964518cfe85c70a7c1f6800916ae329c1e28b46858f21cc8ac887510ae163c6cb92e7235a202c1a288910fc10ae6022829f05720fb41638e5485b333ec33f8cfc85870b0c55e42c7a1ea2932161c67f157d0ae614f90ff0cde183a159c57b10990a863188b7c853f002400c4253921a15dc2bc8a6882ab055408541f58b9e07d2126c201194108a61f48d4e802318f400842218af246920f8c337258506ce07c85b682ab1cc440d415388a610f2098c37b1455012e0cb804a81df15dc492406d81f22ada02fcb410cfe2d0a004c11d00da002402f81290072480c43a884b246e03bc495867f1da604c49508c75199a4c046b8413199aa31fc44a835910e103be09480391daa480c36881310e2203ba098cb99191a2e2a02fc129007248dc15f8ed5240621cc41488750fa2212c02f867f208e06cc950813080bf480c43a87d10db21b44077871103e1002601c806d1daa48dc02f800902a619fc01c8ed500be08b42718e54801301b402f92030216002415f871302aa048c09582210cfe08b41148def059607cc1eb8f0d081a0ef40a380e11c1e0cc41a2824d07f908a6901805f0cfe08b415f8229049b0ea42c68d971b9d08a6901887d09b20b8a110c009057e01b40aa812b02461c4c385805f240621f426c887510ae212c085923703a624ac34683bf03ef07dc6f786990596145c108c713044208d43f08f0d08be103420b41f79bb632a47038a3b178e2bda0e9ce0915f228f490a8dde82ab017c0aa867f02672eb45bd86af1715017e08581d30a7a00e476a8133240621d436c867f158608a427d805e8267480c43a884b0da2370c09981f7115a33d49508cd483ef2be49508ac683a7042c29e81d30cfe2b0c15f920310ea1f4436c81f198d6332474f8d7883df365c6cd41d3a40621d46e187a4836735a44418d7082ab1b645c68cc916f9054e901887322b221d43688d831caa1fec0a992391512074c570415399c6163443c41358db2338c37b8cd482672afc91c8ccc82631fc463f8da708263672036c11d00722ddc036920310fa136401c8131176e3bac33f858f1ba904c66ff867f1c0101b6085853d240621d43e880391aee) (ReplayFast.packedGroup 6 0x16057806516620444002917b257e0e2c7888ee501be0384106823f07e10016002820117f1001600287151662044404980cb04060f6c67c899f065a3c8408d40cb9662044404980650efe0fac403930507b600dc11a80d6800b2cc40888093019620ac37c800481af4d441b940cb81962cc4088809304060f6c67c80d71e420dca06bcb310222024c1018bf50df2032c032816d07821cca065c6bd1d4a1b04598811100ca2fe448a81fb26a2200c3c184ab06e501de3858f210f9d01961268065000a19040854065812e032c06b8e35144233e41f08502800b02bc33b8201023e09346948bf900ca17d409283e107b6042c3238037013601dc0f080051abe348a218c201205102ae33c8d030156200a1ffcd0314410ff6181923703b62f3c779839086c70d8c4468303246e2f3c1c843fb860a1bac08593490a820bc21bbc2bf06ed0f6615f84ac873f0e7c2438bd90aaa027a1e8c69b09d10f2e40392aa879333cc507411786c60c0c08b432f8cea201c95a832e878308cc11a83eb1aa6200a1d0c6e907f90d86737932e8687080401c4329860a0102171c6ed0e163eec162878c859f0fec5a94203840607ec01b428582160c2a13acb5b06962d12137c08d050a2ada098c9af026206dc68a426b955206dc1d08d18847718ec8044227985206e45f8421d816a08ea10bc3ed1099075e10b841f085a3d4a0bfc6751e090506435826b0b61049e213863880e30ca408d4015a466484c29984c1002a0502020c10b06160104038870b0d860dc400383110e0e3c5a06ac4af089a3e242148f8480e705a413780ff0ee101c6085830b00820b3c03887070e0a04a42a286e900e603540938fa91e2d049e374807301aa3c5c99484d1124d03563648e2901aa38da039c61911ca38a2038c8e503560b4c167810b0616010437487070e0a05fc3d484bd125e042c7178bdb0a8a01c40eb81270e7216e410e84b1115e01ca10ecbdb0e72042c9368cdf0cf609b425f821b9c1e21ba10bd095084e3d42093cbdb1c5e24bc08580250622464407180d101c2134421a82170b7a1c7c2c08d590166383c13a8edb25ee0f2c2188127043606d458c8b4d16922d5c2ae8b4e84371df423841d78216026c8c88025017e16e20bfc2d308d235d205fc2af0f06041c05f40718a8a042c03884b1078101c60bf8d350216089c03889ef13fa27ec46789a88137038c711404182160104497870b06e2001c22f81d701360c4a020c8e5008101ce1b8877d08ed01c65258b1b0d022d1a020c2e300e20104085830b059e04a4380909680830b8c03882d302160c2c3228129125e488c2a2885b059e06ac02084b10e02315c0128073043a033c05fc0e325fd01ce3228025092e01cc1b8847713c6312c1ab8c49024e0ffc5028c5880e749b4120817910de06146ac812700e501069118497125e04a4322810b06160b3c0d587010a8a315c42d804105264d6c10d87e308ee278c1ec8c490792049a020c497025215144978645004a16cc5c4929707a2042c15784431ab202fc1a184a306c20dc423b804113c50d86062836085c701c425e82e289631cb48af414d803a0532256c31b05220dda171c2e300e2042c1858701059e2f6c71785d123061b3a255c291063501063d384ab00810d0e1a18b528957243c1bf81511eed12a636986d5170d0106840909d20fa01047df4443855e42640938e5f1f2643c4861864b08850f064288bfb14962d7c1e08b60892f18a43198bbc85c7042c185853f0e021c140388645059e24bc2968c5723461c8432f9223004a13f47ca92d117e614840e98bef045e0d841718f14891b2c8c09c8b9280e301c4085830b091a1c143808eb100ca18aa246c07102160c2c38284698a5e078c228854488cf13c40b891e888a719fc5cc407182160c2c16984530e0e01c2229c2d3125e0b3c085830b0e0e1c042fb85f32506315c33b85cb25260abc1178521047a0dc491184771f5e312c316824288a319d48ae4443936e26f441689ce87970f2c4df443d963204e45a6443194b6291c5298a43149a391c52244179f4e29721e5c9bd138a26ec4e389cf1382270c19b850d079510467ee8f3708423f6a205d0b5098242ea112c225133910268c0810923a60be2202c6430c4e07521fec63b0e110fee586829d176d0fc63c1891487d31a7484f869f21010f8e4e789b7053a26f21ebc2010f150f3615e86eb05e2048c18f878a879715dc7e743c79c6639ac18d42218b1a08821e2cded006e080c41543c38c8239e21e0c57911e10ebe5e2867f17850ea6375872d0e110e5e8e58afc8717161c33a8f24870340e4336866116210a7e376829e86bf27445d88a5f242a2e721aec6d31f6d0c9e1b181179d86045a03ec02d06ba1bac03e42f1857a0c9c17881f90f150d7615e86eb1cf2042c31f82f086872d2c1e48b46864f0af418e82fe863f3aec4328e2705f6037c0a4431d857a1e2c092811f00f63aea17fce2f05e30bc47358e131d750bc617d82f9261e1d1a172c45109f90b8e36984a91e3212aa16cc031003a00cc1b78544858f267c1a442c386d60e52160c0511ab90ae6188846909590a862c285e319650a7e8ad810f1d75085633c82670089034e11a87e280fb0af401580d3256e402a006c6ed057a2d9451f811522b60bec10a86110c160bc4385807d001905961098eba812b)) (q (ReplayFast.packedGroup 6 0x409d800b1ec6168c85a8053002a42e403c84b501ea010c859852f00b611f4273814b103101862d785b50941016e02190b301ea00f409d85a3008e00043e091611f860eb479690b70ec61214977401580a60054859803d1e0e3f0c2978057027616cc85d907b008e078c557848f20ae42dc0bd85591355005609d907b0b6642ec0ca800100163d8c078840b00a642d403085a3008e108401f80750eb21d7c95e801508c2404c0e38749114e42c41a9927e80a742d4000813b00163d8c02380532172112c2d9845520f642cc20590bd01e217ec3d940538276106c000800b1ec6168c25a80f5008642cc22790bd0296206434d84ec808700f409d85a3008e045440291d50ca900f609d85a3008e05e40218fc3009e061483d9057031e00f48598053217203e40e187a1257a20140828f6280a700f485980431f8641ec0c29057031e04ec0bc85a3008e000476b825b1ec600fc07881c30f424af403a841b11ea132427f84a30b7100f60218fc320f6061482b818f009e05e409d8001007a127c0bb8053239a3d8a029c5a3008e3b5c07881c30f42118495e805321464bac85780dd0b71014e029849f1dae4ba412f8141215e42ac20591a8807b010c7e1907b030a415c0c781790276168c02390b901f2070c3d092bd007a390c7b1807925b100f6000805b007a3d8a02dc0431f8641ec0c29057031e04ec2d1804702f242e407c81c30f424af496c806b0756010c7e1907b030a415c0c7813b0b46011c0bc90b901f2070c230841b01d610bc85e852f0b6a458421d8b3100b5010e09d81790b46010c859809f1ec641ec07e90570126049c85c80ed083601e41d58bd7256103b607480471e5a03b43af90bb08c21a42093d07b013e3d8c0748043216604ec0bc85a3008e000476b852f089616cc2dc90bb093a06540bb83ef038642d42e985e70f4242f408e857d0bf6049a0bbc4371c4103f604c813b0b063c9a075c9271dda01e204fc0431c8642ca021c04301d641ea021c1790276168c00081772026010c12d8785010642e485a841b096a03f2021c043077e05e42d1804700023d8c3bb90b920f6027c996417780860efc09d81790b46011c000810f267e42ec0bb8f630eee42e483d81950386027e3d0879f257a4a647969373013e23d485e847d099221da076c0f9008e00ec796875b2532027c626847d01d9052e7b180470d250456000847d091202cc7e14113822a044c1d58ed7231a0c5a0a2ce4900ae052c347405b8ebe1dac078805b011611f40238001214647149758fc3215e127c43482b1028a09dc0c6414b875636245f282d4827f0c4485b413b808e165c50c90ba808f41ec000804700163d8a082c0012301040e24483ce808f01ac99b810f020a42ec08180470296052472e829f01c2415c39184cd062a42cc85b843f0ab204fc85c4047820601ac08290bb266e102c09d819d008e28fc29790b311ea00fc0d490b120ae022c0ca80f100b63b6c16a81b325224d4c11b8fc304820a0c0bd8686836700fc045819501e2491485740478352037c20590bb032a043c078805b05aa04a4023814b0a8e1bac17c404782f242c482b808b0b46160c41d818b261242bc1bf8046833b01ac184413b80d6397499b410380d64cdc15e81aa8203016c0ca84b704f24af496c40fd89121d9439d400182760002076d24b216d033625c83d08003040485c90bb0002169c83d4003888a0ecc8c84001a176000485a80031f8603f4857810320f60184076810121720674345865310321a5c07680cd24f239d43a39012833b41ec0448101217203b4066819d0eb20e2a07ec08900c2040485c80ed04fe1a7c0d9907a8007000485a90bb01fe42bc08090b901da14d483d80fd1ec6018408090b9096e03b40738815049e000a000c00105b642ec000826b1ec6040c123426b820242e425b80ed01ce0344178876308da09aa178c06b01da03341c342db9f86093e07f824784fe42ba000d0bb00023f0c07e80ff215e091c7b1805b20f6040485c84b701da039c40a80038006196c99b8e5d20ad000e02d8819102a4af40ce800300e9091e07681010a6a42e2000d07b0112040485c90bb096e03b406782db033a016c0008f63020642bc17890b701420904127824721461fe485542f180b64bc47b142db81da040485c80e701a22054135c4e709120b6a076c1012172034413580ed217a10a416d40ed84d6034407682db8f8a42ca076c2f12176040485c84b901ce10ac7b1810301fa42bc7e1907b0d3e122407685a705b50bc608090b9097209ac20d80e701a203347768311216642dc8c8842b011e11fc0198f63020603f40a4907b215e3f0c80980ed04fe01740c8933c84d7106c08090b900f242d420e804d216503b6076873f214504163c79336820309ac17890b3020e42bc13f81051ec6016c0808fc30076022483d80e7019a13140ca8e3d257a1ee485e8455071623d45f5810501a203343ae933687173d8c1c3c3091e590bc625d90b50986041c857827f020a3d8c0808fc30076022407380cd05e22fac184c747266d0bc683d819504d742ec2d99192841b1b4c334841884130d14104420386124d2408541fb8cf231920f3c2d70031057e820815f151a41020f0c6c70d760c149998409002d04c65f2802682371bac18282f081af09ac4fb40cb82620e1a032c1e70489) (q (ReplayFast.packedGroup 6 0x468cc8010820b1b146af40fd8cd61a9a079c66d04a903ae373813c81cb1c4c072400d939e03f45ac80eb14ba03cc0da800d16862e6c728853f0fca207c5c640ff81e6273a006c2c501fa03ac37583050a7e0ea400682fe81d7044c4128475020a2f1407f80fd16b204a45c689cf01d62cac2a18b690752188c5e0822f125a18ec5db4113825207345c641058252040e7c08b8c820315dc44140ff81fe03b659580fd16b203b44e740ff81fe04a45c68305178a0d1c1f680fd16b22c4c19e83811ca903fe1828bc506860c145e283ed02522e345db80ff11462df207fcbb7060a2f141f686d9102221d44258857178205d438640fd81ea2f1407e87310216273c5cd915710e620a407f83ed060648dc161883b092a1d1c1a282dd0eae162416640ff9656104c5d240fd939e03cc07ac543021503ce5e28a5d01e62e344088875109603d45db806d07da2f040ba8e9316d607b491b8b5881e72f1452e80fd176e01b41f680db10fa13645cd9215175e03cc5ac81b5067e25b45a1853d005103f65e28811004f0d0c01381fd11f221d4786803305a21a0c233829481eb29742bc8343023a440c1c086a881e72f145cd8a5d187e042a075c37b05ae2e6c00c80eb178903b60768b9a81e327fc35b8d1081db2e9428685911a2103ae0748b590a1234442c88ba481d3080c06040e78e12037618285430081036e1f6920281af1bac182831c819b003408d40758bf20302014c02905a601d43248039075d01d6014828501821c4c385807520a234ec042cf0d0a9101d6014828501821bb438986c90a9248840f9402980ea32c48c580d703b60afc01482010a3500a615f810b09d619240cd9031003200a203ac0850a9214bc15f80cd22b6191c8c580d703b632c4497851b0402066c91180750db50336658918b01ae076c02a892f019a0afc389870b02160f1c2fc86ed1a720bec7868173001a07ac6c785c7033645d43a690e91f063f8c8189109221e1b6c835827f01e602241ce81971185021606d82bf0e92021206dc2f305ea2a6a06bc2bf19621a62066c2bf0e26042c96482af26a2026c06b918b00aa099412c820103f20c6c19a83d90c92066c1b68111019a3f8c073803722320e6c06d8e0f02f204a41f7910918da19341838103104234b206dc2bf066a04448c581f900aa200c34c40d785a6042c1578713057e4d4404d828501ae03fc06d8e2d0c920c6c17482ed066a09cc0888549025204ac10a904d102d036e142810b055e0afc389870b04ba096411a80db0662044406e86491d1e191c7dd805705c60cbc09640dd857e036c19882850a92042c157809b019a1c4c15f935101ae03fc12e8259046a044406e80e9025207cc786804520a2205a074c0e90b0a2592074c0e90042200c5ed40e9986a0e9a06ec9f108622fd41e240db8216026c38982bf26a20a1406b82af04b2097417682e901b6042c04d80c10c32186c2e6919081b70afc38586491d1e177c32382b70d9d035e1b68c84819b026c9a881070f06058c8ed40b38c764a2204fc3050dd60af40268017212d01d6940864c8097427484c84211ead011e06d92568047008c2a089d08047008c0258a1f00ea28d408e81291366289436e86f310fa136443a8831008e1fd48a0934d1416120c4bc40758046287c36e804b00f21bcc43a883100ea04cc04f912b02b24c8c51240a188fa011204fc023143e1b7402580790de621f426c853d025226cc06b85751e1101e61f6813280eb04a401189eb009626cc19d8075146a01b41f6828712f101d601189eb13660cec0258575143e1b7408e86f500720804153404b804614f451740238a7a272402580230cfe1a14504921f1471008e011867f1439018669d8f0c80471b6408e86f30d1619fc5b18875106204cc16b80231445012e26f8573023a46b433f858f1439008e3fa93230b16143426d84e50096008a02dc5c90be9014e0d685a0809f3eac0588c950541011e36e811d0fea3fec26a845f2355010e97986072392200201ec7c3000100ee342867f177500561958ef2800704b402a918a800304ec00a804f00b6000485980570a5e0eac34791610b0219d415c400180a6000409d800b1ec6013c7e1803b01d2168c0238043217216cc83d90bb032a000c85b806120ae01d40e3837b007a383c0d290b106fe3c748574075808e1e8495e877880c305ec1cf4003808642e400a84c90002002c7b18061085a000c85e406180b6011c4df404380b60054000800b1ec6010c259813e80b7000401e800b1ec6013c7e1803b01d20054023841b087e111421c8075217242f48598763022a11b40664053809e3f0c00a800100163d8c023824100a642e402d841b0872181424490b280b7016c85b83110029016e02990b90482000409d803d00163d8c0278fc3007600542d184b30142010c20d842f216642f429781130289014e000813b002a3b5c264843f25fe16e2027c001027600f476b91ff016619e402785b92171013e09d8001007a02cc2c091ff002a1354027853d0a5e0572027c13b000200f4059858123fe002c7b18ed7009e42cc02184b7217616d48bc404f80a600f40278015075610e40a28c25022604ba029c13b000200f405991ff0cf200540058f63008e3b5c948825f00c242bc85585b921764a1c85c84b720f6010c08090b3085e14bc21d90bc802b) (ReplayFast.packedGroup 6 0x18e031893f0cfe24ea031c01500c602ac045808d06720c843e987e50faa11ec0d0853101a602f4072c089011a2664079894c81a716941c289510cfe253205ec08f011a199c32e86ab089102ae0538071030a034c05580bc81a70d449a740bd92460d2c49040ab811202341828fc6814f051c038c01500e20ccc045821d047a038c01a81e91a8a23b426680a723d60ccc04580ab0c0e1ca482c40aba3d6022c394906c814f416c303907280e302340458c77002a21b4157906503ae4172031c08b011202344a48b3b1226214c3ea81a101e6263200ac0a7023601c40318089011e02347e5801501563f9439b8a8e8157023c03880890236165c0e940a7802a046c0388089011e02347e580e300c6038405e4071814e046c63b8089011a398400a80ab263a0dc403889150dd60b1a055c11b0b2e069a053c015015620340a385970236022c04480a71f7102ae790801582a200540b68b30802b054400a8b30814f1ca47d9401582a24d5c08d8089011a005419587051f8d00560698015019e038c072401582de046c0a880151d12015c4014015810e05bc055870b002a161c9ab90a5091e131c53780a7020e1dfc48a8055065a466422c8f23202e267c8da814f0dd21be437e88ed061e31a492e4015a14a021c0478089011a1f647e58063046a08cc0b6801507fe3f948bb81d2834f02240468fcd0e523f220a8c11b011e022404681a71f96018c195816d1fca0544044808f0b3a074e3948ff282a3046c031816f02da034404780891f7a05242cb8fa51fe628640a8800b1e79069e9468349077246d40ee81eb03a5046e0c2811b015e07740f881a68237022c047898d12a2260c10488270b1a20d4269847b11363a5449882c51cc60cd41a2825f0a721cac08d88ec8413022c047808d12a224fc4c187d710a507ae2b981f103d625420f8c08f0112122c33f880f105e3ba20f5c08b130624c470e897483bb262c33f898c83a725840d3c67f12b901de045808f011a074c03b885b034e098c0ee818520c5077603b872d257e302439689270a8610020d3c0770e5a4afc3b7808f0112069c2a1853f07de35647f341d78d3e00320d3c0770e5a4afc6049243124d051e7908f2906e501de0478089011a1c2c06c81471cc201dc736414781b23b9438580af034e005411f800701c6051a0d3c0d923ca023c0468e7b1de2088c0d38ef483a71cb40478089011a074c06c92df1cc23bc48fb81a7124d074e0b1812910b6197c2a181d316d2232446e88e111ae0cf42bb83f483a7150c497811f10b61cb4045808f1d6247e40e984070652075c72c849920d1075e0c28e5d03ae1244988892683af023c0448fbd1e7a3f547d2815107c5074e4ca867f1321073647f86e51b7d058e0b180f511f501de794807680d301a406c416391f6042c2a088e311d2058c47041c99b56190a0e3c59718f2446a0e1c02b00661ec499041b3977619fc07f41a9866e2cd20a1c2bf2669010e0d9801b07da0b5c36c81430ce209042e981a9246e042c1819255057a07b46188207083617048b1829f000207245688ae70d6617142c78043099506ce0d981a9825206a20d9c1b3028629240a1867114aa07c452341b38352050c378930300da036c43f854f149200a40118a550482105c5f641a98352006c12085d3246e0c0c92a81ed18623afc44682bd07da057c33886d901b639548b185c110ea0ce435987d10a3e0a7c66841a98266050c0d4833d14921bc409981a9067a1ccc19c83ed0ba622249ab8b2e83530fb40af86711ca9050e0bc806d0ce2050c1a083ed03da39540bc8575246e4b445a880db10fe153c4b7800c828705e403683ed068219c44268575240621d44258e931759028605081ed035201b433783ed028606cc1a082b28367050c0d48a55014207b4337806d07da0af42b9821714c60cf436c80db0ed21acc41b8aa0828706a403681b314e2036c2b9887d09b205140a185aa836701b433780a103da15ec10b8f91067e036c43e84d913a648544f341a988fa2a4c8e781a914e62fc411382cf08fa1b441c487e5180a11020d4c67308fa473c5498e5683230da46a3406f80de2da202ed0311fc643a4847910918da446402e819104fe3af2083c10709fa19e417241a59bfe28cc7858aee833b09f43214177a03a05dc01b407f802e474c03f418f8c9a2da20c6c3a5073105ee084801682ef07740ed901b234105d62f58cb882e712c48a44163841222020aecda50ade2b120a5c1d3023a1b449018875029607640ae83411caa199c7a4415d9832308a0a5c2210b1e16340a18c2f1b89010e1448042828b05144d189d30372276a0a2c2ab041e29920a0c3ef24ba3564969413f9796006c5e8413d8cfe385209dc201266504be9158e7c825b19a40064103860a0f32025c1d70095009e0df8360801b003401380e9178903fe0138bc5001a03b608583c307f500365ac8b9b01da29745d2800d175e06e419f885910822124418854f264646bc1c2815924ce2d0a076c00d175e04a45c6815f139e06fc44187d1108221645d240278de2009c06d88750fa22e6c0068baf0d2a2e3409480fe804f2e6c59580ed0206006c5db811d02521b6401386f281db00345d7916d16b1003600680ec8023487c00840f3867a03ca093c5cf0d45046e2e3823a80e30694038411588361b6a089cd8d0451)))) (q (q (ReplayFast.packedGroup 6 0x7c3d18007060a0ea4201810f0c9d019632385eb2665015e0c68031828a010c4d6401f8a5e007a015c6c30c41007e040804d057a042c00b801f0dda456c17d8213256e0b540338031005605340ba85e507520b62018c2130dda013400b82bd00ce1524015c2bd1f76070a00fc2bd003e0bec37587a2803f0af43d186eb05fa2194999401d87da06ba003c007003e00c400e83ab00fe01340328ed1057a015c5cf401d875601fc02680651da20af4085802b003a4bec612827106020bec309830506de1522032ced1057a042c00b812f060209c40324031800e043c018401f803e001a018d2fb01c2052200fc031005a007c1d5852f07e62f943c58081860a152203fc3ab057a0204041807f022247a2041c0830756262418b408387561c4c3858ed100524ccc0ef83a3087502061d580290e260af4182813b05361ec44d2407f8e26015c01b4007857a022c017803300420ecc1da807f000e0edc43386eb062a03840408edb0a9204a40b840818116008415e802f006a0ecc03f800700660ed4433831501c608fc045803500660af401783b500420ecc03f800710ce0c54071821901c248f406880832502224c1db86eb0216020406a85490a9615fc09482d30b7a0ad49328df5008a09d2040c08b057a0ecc03f800701120eda03fc08b076a0084019802f057a0204046807f076e219c94080890c9902361d98033057a0bb417583b704624814064821f011a0a8a045c08b060a00a404740a793123c32047c08f021609c48c8408fa32203843a3808b060a15241888007062e3b4415e83010a521852032c3f706263b1c0618065054502360cb82e080cb0194170408b8e72022c04180d12321022e18b864d002e3b4415e918d0c12184408c8a1b0f36456a044c6eb0c1a191a043d18b179e1ff203bc3b307761882038d25d00d32c9c5cb8bab027227fc2c786b70151018e1308ebe802309f409480110e2646dc48f88c5130e258c1128fac802314a4091812b100e00445f2810d102d004640b83e5081a00441de40159ce22efa007c069001e018c1bd8019002a003c031837b0032022c06d88751062029a034c00f00c60dec00c80691322036c43a859301ca0d0c48b40698cfe003c031837b0032022c04780db10ea20c44c1856512e9018e0078063237e1b64007406391ae21d442b80770a7221d441880a500c6042c4c182bf001e022c04787dd237a25ac29e898c80c724fc007887500c6164c044808d068648dc0f6891b0672095c333899880c7003c1a187d3127e01a403188fe80d3022c046833906460aec498406381160234192401581b61fcc3fb400f82c6235c0318015001e22840da833f11f6022c0448069122614fc483890b0af2142428f8797030101a600a800f1142018c3f7851110924854485400f80c6003c0da889e801f018c19f88fb0116022400787ef030223a42bc8070801f12043f5800f119a431c031400f80c60cfc00a88fb001e058c0458089011a1bac006829d01e60abc0d087e907060d1418282bd0346419a00ac0150116023c0348977010e1e54417856512e1021e00a806900c625dc2b7816312920cfc0458089030206d445440718a7e2382034c8fb0e5a018c045808f011a021c42f885d0a62134c055806900e215bc2b280b3067e213c7678661132902ce0b1894480e3058c045808f011a251c4bd833f10a63b3c49a85670af604dc4ab406980c623ec396808710be1444007806902c602cc4a3807108a2255a059c06311f6021c42e84d3015611bc0b1808b011e15bc3ee85630d5a14fc4a1896b067e198420c408791f6022c0478087015619fc4c1853f0fba25aa055c08b014f023c4bf856512e5021e4178087014e19fc29c40a782c625344bf8991067e15bc1068998810f20e4298882f11f61cb4007806902c6022c0468677010e25344bf8999067e214c2b7893b12b211442bf895d12d21b54976408791f61a340434063801e22f433f88c0802b003c0b1808b011e005445a88b7104e018c41a88b108f623ec007813b11761fdc45e401582c6022c0478015067e251c413883508f6253447d81630fee1a344a58087816623b200ac57502c6022c0478089002a251c41388390a2206040db88a4802b15d447d808b011e02343f781b90f2a120441787eb104e005409d897b1d9e25fa00ac015070901de33f88f280e3022c044833f0af6060a007c8fb02c601dc007406386a2022c047882711de453200ac3511251003e00a80b500c60c14007808b011e02247ef818520d1018e0078015011e0224046837100c601c4481892106a243647f2893f053a43ac146933080e30054007806306e2022c0478089069641bc0c28fe480c7022c48289331292248c19c92d50a6222748f78944801f005404580630b12003c03889051266248c19c92d52626470a038c00f00c6162400a808b0112023403888d310a636fc3ea86e5034203cc4984071811602340e68902801f003c0318ea30dd60364043808b0112047c18282bd26663ec44cf8be522e9003e0318ea3011602340078071060a417a038c933011602341b8892306b24182007c0631d46234c2c4808b011a36fc1a586e10dca1b8c8308371035a0dd414b905f20aa0bac0078ff880c7023403180a700e202240c28fcc80c70054045808d00c6244c482890310a61f4c3f2907f1141) (ReplayFast.packedGroup 6 0xe3476d815900b6129421f84551dde005202dc2bf0e16117c4cf85610dde20cc41a860108f608446f084131959013e095858522863c34165804e80af005c008405183ce1eb200bc00b0db204cc0e0811d0de6005c3928cbd007f047415f81a51b2e19fc6eb40178b0a0f7c8a1870b0016487c3778861108a005c15f8205133e0a82019c84106bd00c61be867f06cd007e09e8e16802f04a409181310021002e0948033002e02f400f84f5002e00c4094803300ae13dc0058245024604ac22a8529007e23946d5403f8b2e189c06a88168067007c01982d307be11549414033803e11540894031802e007c27784f707be04ac0919237060600c48db8455079500c61038c31005a064491e93530721005e00f84f509ee0f7c2c28679228604a4095812304fa46042a08031246e0c0c05081ed03f2005c0f98dab08aa165c31388170152446c2e08cbc80631ccc7ca92d10489007e00f867909f2031c1ef803100d611742a0819c8063007c33c84f9015a031c2c283df22863a2490f80ab0a82165c09182bd038214a443392d7002e0a9410f81d105be0b4c68f8cbd00ce094412280db0baa05f4042887480470e5c706401f803e1614011803f0f0e180c068803100a204a405840318cea46dc1ef858502fe048430f4023803e00c42a0853d07be008c04b91990c06117407086430e8e00bc0948057048a4784786402f857a495491b830300f6456a011c01f07be1614252807f0e2e008c019805b005e11148f0405b81220182019c02300fe024400f80a6805f02440f9402387be01fc00f80310a82190c22e815b01a2034a00fc05d004600c42a0853d003e19d402d82d3025202542cb91dd029600863a38e72803f01742898021006600bc018854107be161420d801f094a117c8cc83bb08ba190c2fc86ed00ee027405182e705de1b3c96b91d105320a9405d826f0625028e00b8daa803f400402e85130a8214f41ef87170932028c3219237055e04a400f83e90019028e0108033005e028c433405d8a260084019802f006215041ef858509f200fc25387172332072422e40318a820f7c2c280c7007e129c06c8603006a00848009181019e08e41ef80c7094e180c01090450b0a116c8ce8f23233200fc03e862704860174018881681b3034400540d7857a0c0c14f40d3825247fa035c3df0b0a10fc3b34031818e034c33c853d0cea0c0c03580db10fa1e240118157025200c206ac14b2141034e22b84f8819b19a43dd409991163362014c5731dd64b1c04c819500510326375870881870c645b440c18dd21cb407340bf86aa06c2020c005008102f615e83050a82452205bc53d011102ce022816721ed02ae29e80048153190c0e340a1a46e08044c9923703f2495405080370606197c054832707fa0c0c91b82bd1a7202dc00b40a9a46e080476a83fb246e07b4181865f0f26189c32180db1e1e21d40b5884b0b2e071c88d83c90699028691b820107f60c0c32f8111024644ac76a83fd016e005c0b58546813f028454e409981f606f42d640958022001202cc20b015e19e427a8a210f7e09c404d8058811f0cdc962408d836a22e43f390c6801f0d443e587e5112e469c72780eb07063a5414480f70b2a003a045c713057e462c5728e2900aa018c2fe40898216001400c40858ade1102041ca83027e207495c408187621c7203fc3df094d019e11081d880cb073c4c7405b87ba016a01cc039000a0b4c00e404da4a63aca01fc6752069003e00787268057003c2ab4029801e478a00ec78b0b8e18f400e85ef0e2e239437687bd081a34845f24025823e00da00ec63d087200741f386ed0b8e049c3c58153002e17b46909022803b007431e86ed1d9610fc31e91190b8e186490f8473087218f488a921f0b8e49a42f79109013a1c6c23f8ed90742364a00ec5c7007218f490f841b0ba61bb430c8ecb0212103c206843f1f06446425c843924d2442404e835b007e3b642359114800f047c18f400596d203040858065003a013401285b9017e16ec169892f060a001400380670946124c228915f005600a40f2819b024e090c03e85cd0f322464042407d8dda185a033c6ed00ca007402680250b720b4c1828007057a00a403391a30a91019e08580bf0b9e17342e3867b0c92025425f8ab519be09b2012c01d05a624bc1828005000e009408586491d1e00e433b91d9055e0662032c92f0e2e00741828005000e0ab4152841f1d360752026c01d060a152a015c4650c91007e0c6803900ad0076002800700560e3c3c58055000a001c0158319002e00742088189009a007c93182c0803f1e2c0158017000a001c18c801d08220194057801e80cb01540c484fd009b16ec2dc84a113090076026801d0056005c026801f0132160c0c581291cba152406b84b102810136931801f82164b4400e8007000a00ac085801f075214fc066401d8056005c002800706321e2c2dc85e9022a0ea4765801c803f19240cd801e80574c6c3c5401fa212344c8874005803e001c15e804d00ca1bb403385c700fa0c141778e69005617ac49b83b1007200a453f852b186e001447e8ab503ca07d203ec5c70dda0af400b8937057a0ec42958c3711ca2f5a033c065057a013403386ed03960ec495840678dda013415e8305013e005c03e852715ca1b3a032c06502061e8a032c04d00ca)) (q (ReplayFast.packedGroup 6 0x14f4012802d0dda008c14f402d8196190c8474025803e04a400a82d30089002600f8129003619bc1f680db10ea212c00a800903da3a4c2ec85bf110a0fb41b1802515ea22b46784025857a0c0c37680d7004705ec367401b803e04a401286310046006c06d88751096005402281ed1d260d8c0168abd09f6332a016c02300360054012863101b621d442580b28047005400f80250c62006406d88751096008c00a802519f600ac0228abd03da0cfc23c9240805704a400f4025802a364403c920310ea212c00f801500473a4c0f681290089007e099801f01b621d43e88e9f0381007e00f801516dd007e00a80db003e0b1401181c1208e365c6ce40238382007c2b682c501b619fc0f7401f8046009400080db10ea212c1f685d30056007c91b8b8503da3a4c6dc84df1b361fd40e0402b83522d2a012c0db014a1b443ed81c08047005406680db10ea212c1f686d1008a07b4749802315861102011c015008a008c1f680db10ea212c0f68e930e2200b2011c3ed002a033406d8875109601140f68e93014a1b440e0811722ce2b1419f8cfe802b0054044800b0de200045ed800b07aa151a00ac1330062022400582bd0002036c43a88570fa2212c1f686790ba61bc401186630b8624ac74983bf03da2a8c717801502d202b401b810f0382009477b8ef3253e3a7c2194025857a043c33c8169246e002c0b080730ef6026c147929f0c86056c015401582660fb406d887510963a4c0f680010cc61b44044800b10ae24ac1df801502be11043e881c11d3e04cc1f680db10ea212c74981ed246e215c33180010b8624ac1df8aa30112002c1864015a46e19e42c084f5094a03bc00a40238112000400586f10266036c0188023057a00ba011c679015e0a6c092802300b2429c0124023860604940578033004607ea019c0af0b0e07e46f340318112002c00086790126024404b87731fa239241b2916a805f21d43e881c11d3e05740f7802d99a62b1427d8db88057151c27a845d018e067a000c02b0036036c43a884b07da00040188e92800300cc016802b0036036c43a884b07da0b5c2e986f1246e495418181ed18623afc679800100ca435c32186ed005e3ff41b58746806700b4015801b01b621d442583ed00623a4c61c403183da48da016c0430056006c06d887322b2174c044923724aa00c49908207068a0dac1b4802d09e6211c1818f010a7a2d92018c731246e0c0c1c98c3126420bdc9a99342805704cc06d887f0a9e21ec3a880350086168c024847d0112106c03c925f006600c4023925d001a451c14e868b0d1206ec27380bf102a234401540358062174c3688089006a168c09980db10ea0d74582800b02be00fa01acb03009a01e40189203069621fc2a78383009e00d4024404fa49a30b201ac0310112002c5838133025a00d40e0404d80662c02024c133016e036c43f854f10f61d4443a807900922d2c4c08b48809301e4006808908360124582914718c225bc25c80f909ce0a2c0c9881511b600aa024c03313022c1c62e8c60808f036c43f854f0696318407f403f979a1102019c13307da174c0188033179a3952019c033016a057c01f813301b621d442583ed008a059c1164033818a00ca01fc00b011100ce05b806d01b621d401f80470ce200cc5a590cb2199011e03683ed01b621d401885d304a6011c4c08a690ea63002023c3d31ca900fe01f806d01b621d43e88a431dc62c1a01fc5a300da03fc23e806d007e022420d80db10fe153c43d875107da2d2c630914712de0a2c25c80f909ce064c40a88df005500fe01885d300da0b148a4867101b621d493b806d0cfe1a140d986ed01b621fc2a782c5154e01341a28c60806b15ac30740338062146403680db10ea432c8b44031806200cc4d386d90dee0702019c0c517e500c62e98089001602dc094809e80530d0c58740238e321c5c38581691dca062a00fc01f0092096c8ce91811e0249cc0688052803f042c2a1820b003e00241d7401f803e0b4c3db401f8216150c105801f0d761b0c20280231e020b3421f861680473024115401f8b061f7c134810b0a7a062c0e0815904ce082c2a1800917722e3c5e18f1316fd005e2a08004802b476c74840119dd603f4262827f0051002e2a0800b0a7a00440998129002a07041ef85850db2007c3928017237e21d4439883122b2008c33c803110861354252845f227e026464140319676470c64c40238db246fc4398829014a21d41bc80510e4a1b440e08a910106110404c82a924ae111a00fc53d0b2e0044094800b07be46dc90f867510c2211437781fd040a3c3455682a107762fd4168814b08b60b7c36740118a7a04a400a81c100160f7c2c291ed24ba004468f8031059200cc32f867903fe008c369801e80671434019845f094a13542d4873d108232bc6528a8b09f63142019c047049206dc54540319676327c0e28dd2802f347c0998cbc802b04a429e81c10016005433a801702661b6408e8725197a00fc3794023882a11043008841004600c48e58a8b08262b5a018c67f1c15005e00a8675003e1b4c8f686790cbe00c42208032802b165c00580171a3e0054185818d2119005600b82bf0b0a015c68f91ed0b2e1c2c00583df0d320a4c0278035115e007c00a84f901023bbc377401580160a4c92e858512b207041ef91752316) (q (ReplayFast.packedGroup 6 0x497400680030012006400380050022006c5c28b1f00522e02002c13508a6220433f81f706a20052001c00f0022000c00d8013000e017c440801c8007000c59d800700220cdc5c2815f1646239c5c982bb011a220c3e8800a8007000c0088007000a310c0148cce800b00440138b80800706fc741801102be001c00b800d000a1b540df8b37066e023c3509092800300040014005800a0d5a00ec0051699006e0028b4a802f00141b84015800a2d5a009c00516a100063838000802300042a080410005003e00080dd0005001e00083050005001607480008007000400a82bd00064ccc02a81e1023e497400286eb00260c7c0b28ebb003a18fc8dd81090f0209ec280897d081a070422e8597001e0d3c01040038036005407f8017000e000c00883d709523be4334801f0cfe2d5a00fc8d5149e220452840118002005c00a82bd0dd60bfc0008015000a007400840178002005c00a401b802a03fc0098134802b006c03a80150006004c92e801f1d6e309c1b891c123161ae4739800f0381007e000820300d1006e009801b00ea000c038401b8002000c92e8203002606ac813848d087a06fc841401583820054009800e802b037c07180130b32000406f800321fa0a440678c5f06e2462c01886b90059000e000834500061cbc1ca400781da0002001c001068a000c37582bd000a0be417d8007042618fc2a080c9266628fc02a811f0f8e2ad46f7840d00f9001e0008003057a0d1437582fb0002040c0008005057a1bac00e86410a82032438d8901000e28fa001c77d00020d14009870b1db61ff48c582bf0e260024088829303b6015401b84eb0a82000c0e08185030e05b42cb8015010e46ec03182411e4a1bec38183b712fa267c1fc801b004a358c12d87608037004c2cb800f1599005600080090c8200aa009c0010a86004c00d801500121df2009c013003703d400040138002005400983710a860022009c015002500662a18000802b00042a180048027000492e81ab0a8624bc7bc400f8b2216345c94009925e0054004800106520064011800f057e1c2c00d80130e121af4955801f0a7e05ca00fc02302164b42009c0010046042c009401b80020064011810b003e004e39692d08013000400c80230026003c15f810b000a002400d801f0e5a44bc10d401f893a126c4ac401980020ca4017401580020ca4009800f002a007c887401580020ca40078015003e000419480131ef9005600083290026005400c910a805f00bc0118013125e078c061402f8002008c15f870b0216001419482d500aa13f429f85b91c5e2abc19a886f04c213c2015c24d0169008e000925d125e0afc002810b09d604a40bc8013001e0ca416e85450b46030401e80231e863df42ff8b9702722c9a011c01500de00aa009c04100020afc16a8055001e042c00281430e26008c3748315184a4a040688013031d008e3858c572652038489a904c801f000415f870705aa015438586ff00461c4c0858005125e00cc01780350d9e4634572800f01862abc2dc912f10dd00be00080330c761c1c38582bf05aa1bfc381810b000a050c38981291c521b3c01c8721005e0ddc07181048067000438382bf05aa1c0c385803302521d0c01cc5830a8900ce0198644806b1b242948d8e8067000415f870705aa015437f87030e1617a42f089590d9e14946c740238a5e05d200fc023002a007c7bf402380463e0a018c24b09d500be02a8062805b39cc92e402ba10e1d04815401b8036426c84f80151ea9006e015801b003e3d5a015cf5300324272014c58f06a203c2012cb27001a189459240238036446200fc42316d1006e2128b68803310bc5b44015884e2da2008c0bd0009003e2e3808a80170d443f2800f070900260258b6880030ebc00f8343003e000400a85a30016004423e80b5001a0224004867d14b5004600a8011001600042d180b526962942008c1c100020afc00580150022293408e9203014a46f42318a5a802300540948b6f001a137c7da400b8702005436c87350016007c1a08089243e01d4014400b80160cfc1a088c7160a204443e84d910f61d4400a811d24ba0044006400b802a15d472b4001800200641a181291c72022400580150b4604a4140811d068602e2000c01900022cf4094800114ae0054044800b16ee15cc36c8ed52631006600a800100322e1c9a58b948033006400a8b3526962cda00cc343002a006419c8b0726962c2200cc6d9068600542d1815f023a0e0437a4015802a006400d801e802b0224000800d002a2ea41a18b0b0cda00940118a5505020d0472b4023801a00540008ba906862c2c336812902be395c19c8022804b2c2c336800b02be395c1a0833914aa008e05a8b3a802b022429e811d0029007e00680011dcd00560068453001a0004773920310e620a492e80150826070200ac00d240621d43e8801502aa006c58f81011639006e006803900750056044863d0075002652c921f14990006000813307da036c43a884b002a00ac02281ed1d26029400f80090382145428986cd00361b440958177193a1f6a000c01b0cde04cc1f680db10ea212c00a802b008a07b4749801f0012144c3668001022e008c45f88ad1279008e18187b0801304cc00d866f003e00542e986f107da036c43a884b0012022415e8129008a07b42ec88850b7e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35172 : (runProg 6 (evenMask 217) (s35172,get4 s35172 0) p35172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h94 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7186,(R u1 Z3 1)⟩,⟨(R u90 Z908 90),(R (R Z4845 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1779,(R Z5259 u107 107),Z1779,Z1779⟩,⟨(R u55 Z2626 55),(R Z5840 u120 120),(R u55 Z2626 55),(R u55 Z2626 55)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3866,(R Z7442 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z4958 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1926,Z5471,Z1926,Z1926⟩,⟨(R u55 Z2828 55),Z6200,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u71 Z364 71),Z4196,(R Z7741 u28 28),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5059 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2080 u120 120),(R Z5614 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u108 Z3107 108),Z6516,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z676,(R (R Z4636 u109 109) u117 117),Z676,Z676⟩,⟨Z1620,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1620,Z1620⟩,⟨(R u126 Z2388 126),(R Z5734 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,(R Z6845 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3708,Z7241,(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4876 u76 76) u109 109),Z1023,Z1023⟩,⟨Z1822,(R Z5283 u107 107),Z1822,Z1822⟩,⟨(R Z2665 u119 119),Z5878,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z270,(R Z3983 u76 76),(R Z7486 u80 80),Z270⟩,⟨(R Z1203 u20 20),(R Z4983 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1965,(R Z5495 u117 117),Z1965,Z1965⟩,⟨Z2890,Z6264,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z473 74),Z4315,Z7774,(R u74 Z473 74)⟩,⟨(R Z1471 u61 61),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2160 u10 10) u44 44),(R Z5643 u117 117),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6632,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5761 u109 109),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3471,Z6901,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7285,(R u1 Z41 1)⟩,⟨Z1076,(R (R Z4901 u76 76) u120 120),Z1076,Z1076⟩,⟨Z1850,Z5419,Z1850,Z1850⟩,⟨Z2706,Z5980,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z309 7),(R Z4111 u120 120),Z7607,(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5010,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u7 Z1995 7),(R Z5518 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6352,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,Z4416,Z515,Z515⟩,⟨(R u62 Z1520 62),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 Z2282 108),(R (R Z5676 u107 107) u117 117),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3323,Z6729,Z3323,Z3323⟩⟩,⟨⟨Z779,(R (R (R Z4757 u20 20) u76 76) u84 84),Z779,Z779⟩,⟨Z1718,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1718,Z1718⟩,⟨(R u57 Z2509 57),(R (R Z5790 u107 107) u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6957,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,Z7334,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,Z4922,Z1109,Z1109⟩,⟨Z1876,(R Z5440 u120 120),Z1876,Z1876⟩,⟨(R u62 Z2774 62),Z6056,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4151 u20 20) u84 84),(R Z7688 u28 28),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R (R Z5033 u109 109) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2046,(R (R Z5562 u109 109) u117 117),Z2046,Z2046⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6432,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z615,(R Z4543 u120 120),Z615,Z615⟩,⟨Z1574,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1574,Z1574⟩,⟨(R Z2319 u61 61),(R Z5709 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3357,Z6804,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4781 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5232 u120 120),Z1750,Z1750⟩,⟨Z2590,(R (R Z5812 u107 107) u117 117),Z2590,Z2590⟩,⟨Z3613,(R Z6996 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7199 u80 80),(R u1 Z7 1)⟩,⟨Z917,(R (R Z4855 u76 76) u117 117),Z917,Z917⟩,⟨Z1790,(R Z5265 u120 120),Z1790,Z1790⟩,⟨Z2642,(R (R Z5847 u117 117) u120 120),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z4963 u120 120),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z1937,(R (R Z5478 u107 107) u120 120),Z1937,Z1937⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6212,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨Z387,Z4216,(R Z7746 u28 28),Z387⟩,⟨(R u90 Z1433 90),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2086 57),(R (R Z5622 u107 107) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u122 122),(R Z6548 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4658 u117 117),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5152 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2401,(R Z5740 u120 120),Z2401,Z2401⟩,⟨Z3437,Z6851,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7249 u28 28),(R u65 Z27 65)⟩,⟨Z1041,(R Z4883 u76 76),Z1041,Z1041⟩,⟨Z1830,Z5292,Z1830,Z1830⟩,⟨Z2669,Z5902,Z2669,Z2669⟩⟩,⟨⟨Z290,(R Z4023 u76 76),Z7547,Z290⟩,⟨Z1210,(R Z4988 u120 120),Z1210,Z1210⟩,⟨Z1973,(R Z5500 u120 120),Z1973,Z1973⟩,⟨(R u57 Z2933 57),Z6284,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4339 u109 109),Z7798,(R u90 (R u74 Z485 74) 90)⟩,⟨Z1485,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1485,Z1485⟩,⟨(R u108 (R u74 Z2166 74) 108),(R Z5650 u120 120),(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z6656,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4739 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R (R Z5172 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5766 u109 109),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3491,Z6915,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3764,(R Z7301 u80 80),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1082,(R (R Z4908 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1854,Z5425,Z1854,Z1854⟩,⟨(R (R Z2718 u84 84) u120 120),Z5996,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4123 u20 20) u84 84),Z7625,(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5019,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2010 71),Z5537,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z6368,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4443,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1555,(R (R Z5116 u20 20) u84 84),Z1555,Z1555⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R (R Z5684 u109 109) u120 120),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3327,Z6759,Z3327,Z3327⟩⟩,⟨⟨Z811,(R (R (R Z4761 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1726,Z5209,Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R (R Z5794 u107 107) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z6973,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3832,(R Z7356 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z4926,Z1118,Z1118⟩,⟨Z1893,(R Z5451 u120 120),Z1893,Z1893⟩,⟨(R u62 Z2783 62),Z6072,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4163 u20 20) u84 84),(R Z7695 u28 28),(R u7 Z335 7)⟩,⟨Z1372,(R Z5038 u117 117),Z1372,Z1372⟩,⟨Z2053,Z5570,Z2053,Z2053⟩,⟨(R u121 Z3046 121),(R Z6456 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z623,(R Z4575 u117 117),Z623,Z623⟩,⟨Z1584,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1584,Z1584⟩,⟨(R u62 Z2351 62),(R Z5714 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z6813,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z856 65),(R Z4820 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z5237,Z1755,Z1755⟩,⟨Z2599,(R (R Z5819 u109 109) u117 117),Z2599,Z2599⟩,⟨Z3617,Z7011,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7213,(R u1 Z13 1)⟩,⟨Z943,(R Z4862 u76 76),Z943,Z943⟩,⟨(R Z1813 u107 107),(R Z5273 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2649,Z5855,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,(R Z7453 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z4973,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1952,(R Z5483 u109 109),Z1952,Z1952⟩,⟨(R u63 (R u55 Z2839 55) 63),(R Z6236 u80 80),(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4224 u109 109),(R Z7754 u28 28),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1450,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1450,Z1450⟩,⟨Z2105,(R (R Z5629 u109 109) u120 120),Z2105,Z2105⟩,⟨(R u62 Z3193 62),Z6572,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4679 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u63 Z2413 63),(R (R Z5747 u117 117) u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,Z6858,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7255 u28 28),(R u65 Z31 65)⟩,⟨Z1049,(R Z4887 u76 76),Z1049,Z1049⟩,⟨(R Z1839 u44 44),(R Z5300 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2677,Z5930,Z2677,Z2677⟩⟩,⟨⟨Z294,Z4063,(R Z7588 u28 28),Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4998 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1977,Z5509,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6308 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z496,(R Z4359 u120 120),Z7810,Z496⟩,⟨(R Z1496 u94 94),(R (R Z5103 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2204,(R Z5659 u117 117),Z2204,Z2204⟩,⟨(R u126 Z3306 126),Z6704,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z764,(R (R Z4747 u76 76) u117 117),Z764,Z764⟩,⟨(R u65 Z1695 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,(R Z5776 u120 120),Z2482,Z2482⟩,⟨Z3503,(R Z6922 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,Z7308,(R u65 Z67 65)⟩,⟨Z1089,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1089,Z1089⟩,⟨(R u108 Z1859 108),Z5429,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2726,Z6012,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4133 u20 20) u84 84),(R Z7646 u28 28),(R u71 Z322 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5024 u107 107),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u71 Z2021 71),Z5546,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6392,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z551,(R Z4459 u120 120),Z551,Z551⟩,⟨(R u63 Z1560 63),(R (R Z5120 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2299,(R Z5695 u120 120),Z2299,Z2299⟩,⟨Z3335,(R Z6785 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1735,Z5220,Z1735,Z1735⟩,⟨(R Z2556 u117 117),(R (R Z5799 u107 107) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z6982 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7378,Z159⟩,⟨(R Z1126 u94 94),Z4930,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1898,Z5459,Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6092,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7710,(R u7 Z339 7)⟩,⟨Z1378,(R Z5044 u120 120),Z1378,Z1378⟩,⟨Z2058,(R Z5577 u117 117),Z2058,Z2058⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R Z647 u109 109),(R Z4595 u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1601 u127 127),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2360 62),(R (R Z5722 u107 107) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z6831,Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z4832 u76 76),Z883,Z883⟩,⟨Z1760,Z5241,Z1760,Z1760⟩,⟨(R Z2608 u122 122),(R (R Z5825 u109 109) u120 120),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3632,Z7020,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7228 u28 28),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5278 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2661 u119 119),(R (R Z5863 u117 117) u120 120),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z247,Z3883,(R Z7466 u80 80),Z247⟩,⟨(R Z1177 u119 119),Z4977,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z1960,Z5488,Z1960,Z1960⟩,⟨(R u55 Z2882 55),Z6248,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4240 u117 117),(R Z7761 u28 28),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5089 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2136,(R Z5635 u120 120),Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6592,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4711 u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5755 u107 107),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7267,Z35⟩,⟨(R Z1072 u117 117),(R (R Z4894 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z1846 108),(R (R Z5307 u117 117) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2690 u20 20),Z5964,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z298,(R Z4092 u109 109),(R Z7592 u28 28),Z298⟩,⟨Z1235,(R Z5004 u109 109),Z1235,Z1235⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5513 u109 109),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6324 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z503,(R Z4405 u117 117),Z7825,Z503⟩,⟨(R u62 Z1509 62),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2213 u44 44),Z5670,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3319,Z6723,Z3319,Z3319⟩⟩,⟨⟨Z774,(R (R (R Z4753 u20 20) u76 76) u84 84),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2491 108),(R (R Z5783 u117 117) u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3521,Z6929,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,Z7323,(R u65 Z71 65)⟩,⟨Z1103,(R (R Z4916 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1863,(R Z5435 u109 109),Z1863,Z1863⟩,⟨(R u55 Z2735 55),Z6040,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4140 u20 20) u84 84),Z7654,(R u71 Z327 71)⟩,⟨Z1352,(R Z5029 u109 109),Z1352,Z1352⟩,⟨Z2035,(R Z5553 u107 107),Z2035,Z2035⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6416,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z599,Z599⟩,⟨(R u63 Z1566 63),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z5700,Z2310,Z2310⟩,⟨Z3351,Z6793,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4775 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5227 u109 109),Z1741,Z1741⟩,⟨Z2582,(R Z5805 u107 107),Z2582,Z2582⟩,⟨Z3596,Z6990,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,(R Z7409 u80 80),(R Z166 u20 20)⟩,⟨(R u7 Z1132 7),(R Z4934 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5466,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6184,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4180 u20 20) u84 84) u120 120),Z7725,(R u7 Z343 7)⟩,⟨Z1389,(R (R Z5051 u117 117) u120 120),Z1389,Z1389⟩,⟨Z2071,(R Z5595 u120 120),Z2071,Z2071⟩,⟨Z3102,Z6500,Z3102,Z3102⟩⟩,⟨⟨Z652,(R Z4624 u109 109),Z652,Z652⟩,⟨(R Z1605 u127 127),(R (R Z5143 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2367 62),(R (R Z5728 u109 109) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,(R Z6839 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z895 90),(R Z4836 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1767,(R Z5250 u109 109),Z1767,Z1767⟩,⟨Z2613,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2613,Z2613⟩,⟨Z3642,Z7176,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R (R Z7192 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z909,(R (R Z4846 u76 76) u120 120),Z909,Z909⟩,⟨Z1787,(R Z5260 u109 109),Z1787,Z1787⟩,⟨(R u55 Z2630 55),Z5841,(R u55 Z2630 55),(R u55 Z2630 55)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3868,(R (R Z7444 u28 28) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z4960,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1927,(R Z5475 u107 107),Z1927,Z1927⟩,⟨(R u55 Z2829 55),Z6204,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u71 Z366 71),Z4199,(R Z7742 u28 28),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),(R (R Z5060 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2081 u120 120),(R (R Z5617 u107 107) u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u108 Z3114 108),Z6524,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4639 u109 109) u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5149 u20 20) u84 84) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R Z5735 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z6846 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3710,Z7243,(R u65 Z24 65)⟩,⟨Z1027,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1027,Z1027⟩,⟨Z1824,(R Z5285 u109 109),Z1824,Z1824⟩,⟨Z2666,Z5886,Z2666,Z2666⟩⟩,⟨⟨Z271,(R Z3984 u76 76),(R Z7491 u28 28),Z271⟩,⟨(R Z1205 u20 20),Z4985,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1966,(R Z5496 u120 120),Z1966,Z1966⟩,⟨Z2891,Z6268,Z2891,Z2891⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4319,Z7777,(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1472 u61 61),(R (R Z5095 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5644 u120 120),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u63 (R u55 Z3228 55) 63),Z6636,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4734 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z5762 u109 109),Z2454,Z2454⟩,⟨Z3472,Z6909,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7296 u80 80),(R u1 Z42 1)⟩,⟨Z1077,(R (R Z4904 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1851,Z5421,Z1851,Z1851⟩,⟨(R (R Z2714 u84 84) u120 120),Z5984,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4112 u120 120),Z7610,(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5013 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5519,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z2958 121),Z6356,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z518,Z4431,Z518,Z518⟩,⟨(R Z1521 u26 26),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u108 Z2285 108),(R (R Z5677 u107 107) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3324,(R Z6754 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z780,(R (R (R Z4758 u20 20) u76 76) u84 84),Z780,Z780⟩,⟨Z1723,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R (R Z5791 u107 107) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,Z7337,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z4923,Z1112,Z1112⟩,⟨Z1879,Z5441,Z1879,Z1879⟩,⟨(R u62 Z2777 62),Z6060,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7689 u28 28),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5034 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2047,(R (R Z5563 u109 109) u120 120),Z2047,Z2047⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6440,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨Z1580,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1580,Z1580⟩,⟨(R Z2320 u61 61),Z5710,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3359,(R Z6808 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4799 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,Z5233,Z1751,Z1751⟩,⟨Z2593,(R (R Z5814 u107 107) u120 120),Z2593,Z2593⟩,⟨Z3614,(R Z6999 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R Z7200 u80 80),(R u1 Z10 1)⟩,⟨(R Z938 u20 20),(R (R Z4856 u76 76) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5266,Z1791,Z1791⟩,⟨Z2643,(R Z5848 u117 117),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z4964,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z1948,(R Z5479 u107 107),Z1948,Z1948⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6216,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4219 u107 107),(R Z7749 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5066 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2089 57),(R Z5625 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4659 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1637,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1637,Z1637⟩,⟨Z2402,Z5741,Z2402,Z2402⟩,⟨Z3441,Z6854,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7250 u28 28),(R u65 Z28 65)⟩,⟨Z1044,(R Z4884 u76 76),Z1044,Z1044⟩,⟨Z1831,(R Z5294 u117 117),Z1831,Z1831⟩,⟨Z2671,Z5906,Z2671,Z2671⟩⟩,⟨⟨Z291,(R (R Z4051 u20 20) u84 84),(R Z7568 u28 28),Z291⟩,⟨Z1222,Z4989,Z1222,Z1222⟩,⟨Z1974,(R (R Z5503 u117 117) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2935 57),(R Z6296 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4340 u109 109),Z7801,(R u90 (R u74 Z486 74) 90)⟩,⟨Z1487,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1487,Z1487⟩,⟨(R u74 Z2171 74),Z5653,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4743 u76 76) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5770 u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3498,Z6918,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7302 u80 80),(R u65 Z64 65)⟩,⟨Z1086,(R (R Z4909 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u108 Z1855 108),Z5426,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u55 Z2722 55),Z6000,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4124 u20 20) u84 84),Z7630,(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R Z5021 u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2012 71),(R Z5538 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6372,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4447,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1557 63),(R (R Z5117 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5689 u117 117),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3328,Z6771,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5216,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z5796 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7360 u28 28),Z141⟩,⟨Z1121,Z4927,Z1121,Z1121⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R u62 Z2786 62),Z6076,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4168 u20 20) u84 84),Z7699,(R u7 Z336 7)⟩,⟨Z1373,(R Z5039 u120 120),Z1373,Z1373⟩,⟨Z2054,(R Z5573 u117 117),Z2054,Z2054⟩,⟨(R u121 Z3048 121),Z6460,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R Z4579 u120 120),Z625,Z625⟩,⟨Z1585,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1585,Z1585⟩,⟨(R u62 Z2354 62),Z5715,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z6816,Z3376,Z3376⟩⟩,⟨⟨Z859,(R (R Z4823 u76 76) u120 120),Z859,Z859⟩,⟨Z1757,(R Z5238 u107 107),Z1757,Z1757⟩,⟨Z2602,(R (R Z5820 u109 109) u120 120),Z2602,Z2602⟩,⟨Z3618,Z7014,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨Z958,(R (R Z4864 u76 76) u117 117),Z958,Z958⟩,⟨Z1814,(R Z5274 u120 120),Z1814,Z1814⟩,⟨Z2655,(R (R Z5857 u117 117) u120 120),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R Z7459 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z4974,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1953,(R (R Z5484 u109 109) u117 117),Z1953,Z1953⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6240,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4227,(R Z7756 u28 28),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1455,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1455,Z1455⟩,⟨(R u121 Z2117 121),Z5632,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6576,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4680 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2417 63),(R Z5748 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3447,Z6861,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7263,(R u65 Z32 65)⟩,⟨Z1051,(R (R Z4890 u76 76) u117 117),Z1051,Z1051⟩,⟨(R Z1843 u44 44),Z5301,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2678,Z5934,Z2678,Z2678⟩⟩,⟨⟨Z295,Z4064,(R Z7589 u28 28),Z295⟩,⟨(R Z1232 u120 120),(R Z4999 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1981 7),Z5510,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z497,Z4371,Z7815,Z497⟩,⟨(R Z1497 u94 94),(R (R Z5104 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2207,Z5661,Z2207,Z2207⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6716 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z765,(R (R Z4748 u76 76) u120 120),Z765,Z765⟩,⟨(R u65 Z1698 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2485 108),Z5777,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z6923,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,Z7309,(R u65 Z68 65)⟩,⟨Z1093,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1093,Z1093⟩,⟨Z1860,Z5431,Z1860,Z1860⟩,⟨Z2729,Z6020,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4135 u20 20) u84 84),(R Z7647 u28 28),(R u71 Z324 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5025 u107 107) u117 117),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2024 u119 119),(R Z5547 u117 117),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6404,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4500 u117 117),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u63 Z1562 63),(R (R Z5121 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2302,Z5696,Z2302,Z2302⟩,⟨Z3337,(R Z6786 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z827 1),(R Z4771 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1737,Z5222,Z1737,Z1737⟩,⟨Z2560,(R Z5800 u107 107),Z2560,Z2560⟩,⟨Z3591,Z6985,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,Z7380,(R Z162 u20 20)⟩,⟨(R Z1127 u94 94),Z4931,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1919 u109 109),(R Z5460 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2792 62),Z6172,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7713,(R u7 Z340 7)⟩,⟨Z1384,Z5045,Z1384,Z1384⟩,⟨Z2061,(R Z5578 u120 120),Z2061,Z2061⟩,⟨(R (R Z3092 u44 44) u64 64),Z6476,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4607 u107 107) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1602 u127 127),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2362 62),(R Z5723 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,Z6832,Z3384,Z3384⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4833 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1762,Z5242,Z1762,Z1762⟩,⟨(R Z2610 u122 122),(R Z5826 u109 109),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3633,Z7024,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7232,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4869 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1818,(R Z5279 u107 107),Z1818,Z1818⟩,⟨(R Z2662 u119 119),(R Z5866 u120 120),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z267,Z3885,(R Z7469 u80 80),Z267⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨Z1961,(R Z5490 u117 117),Z1961,Z1961⟩,⟨(R u55 Z2884 55),Z6252,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4243 u120 120),(R Z7766 u28 28),(R u65 Z430 65)⟩,⟨Z1464,(R (R Z5090 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2141,Z5636,Z2141,Z2141⟩,⟨(R u126 Z3201 126),Z6596,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4712 u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1659,Z1659⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5757 u107 107) u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3458,Z6872,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,Z7270,(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R (R Z4895 u76 76) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1847,(R Z5308 u117 117),Z1847,Z1847⟩,⟨Z2694,Z5968,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),Z4099,(R Z7594 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z5006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),Z5515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z6328 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z509,(R Z4407 u117 117),Z7830,Z509⟩,⟨(R u62 Z1510 62),(R (R Z5108 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2214 u44 44),(R (R Z5672 u107 107) u109 109),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,Z6724,Z3320,Z3320⟩⟩,⟨⟨Z775,(R (R (R Z4754 u20 20) u76 76) u84 84),Z775,Z775⟩,⟨(R u65 Z1704 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2497 108),(R Z5784 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3524,(R (R Z6936 u28 28) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,Z7329,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1105,Z1105⟩,⟨(R u108 Z1864 108),Z5437,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2738,(R Z6044 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4145 u20 20) u84 84),Z7665,(R u71 Z328 71)⟩,⟨Z1353,(R Z5030 u109 109),Z1353,Z1353⟩,⟨Z2038,(R (R Z5555 u107 107) u117 117),Z2038,Z2038⟩,⟨(R u57 Z3020 57),Z6420,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z605,Z4528,Z605,Z605⟩,⟨(R u63 Z1569 63),(R (R Z5125 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2313,(R Z5703 u117 117),Z2313,Z2313⟩,⟨Z3352,Z6798,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),(R Z4777 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5229,Z1744,Z1744⟩,⟨Z2586,(R (R Z5808 u107 107) u120 120),Z2586,Z2586⟩,⟨Z3603,(R Z6993 u28 28),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3862,(R (R Z7413 u28 28) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z4935,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5467,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6188,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4183 u20 20) u84 84),Z7730,(R u7 Z344 7)⟩,⟨Z1390,(R Z5052 u117 117),Z1390,Z1390⟩,⟨Z2074,(R Z5604 u117 117),Z2074,Z2074⟩,⟨(R u108 Z3103 108),Z6504,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z654,(R Z4627 u109 109),Z654,Z654⟩,⟨Z1606,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1606,Z1606⟩,⟨(R u62 Z2368 62),(R (R Z5729 u109 109) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,(R Z6840 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z897,(R Z4839 u76 76),Z897,Z897⟩,⟨Z1770,Z5252,Z1770,Z1770⟩,⟨(R u55 Z2619 55),(R (R Z5833 u109 109) u117 117),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3644,(R Z7178 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7193 u80 80),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R Z4849 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1788,Z5262,Z1788,Z1788⟩,⟨(R u55 Z2631 55),(R Z5843 u117 117),(R u55 Z2631 55),(R u55 Z2631 55)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3873,(R (R Z7445 u28 28) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z4961,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z1928,(R Z5476 u107 107),Z1928,Z1928⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6208,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4203,(R Z7743 u28 28),(R u71 Z367 71)⟩,⟨(R u90 Z1424 90),(R (R Z5062 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2082 u120 120),(R Z5619 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u108 Z3116 108),(R Z6536 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4640 u109 109) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5150 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z5736,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z6848,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,Z7246,(R u65 Z25 65)⟩,⟨Z1032,(R (R (R Z4880 u76 76) u109 109) u120 120),Z1032,Z1032⟩,⟨Z1825,(R (R Z5288 u109 109) u117 117),Z1825,Z1825⟩,⟨Z2667,(R Z5894 u80 80),Z2667,Z2667⟩⟩,⟨⟨Z287,(R Z3999 u76 76),Z7510,Z287⟩,⟨Z1206,Z4986,Z1206,Z1206⟩,⟨Z1971,Z5497,Z1971,Z1971⟩,⟨Z2897,Z6272,Z2897,Z2897⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4328,Z7780,(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1473 u61 61),(R (R Z5096 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2163 108),(R (R Z5647 u117 117) u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z6644,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4737 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2458,(R (R Z5764 u109 109) u117 117),Z2458,Z2458⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7298 u80 80),(R u1 Z45 1)⟩,⟨Z1078,(R (R Z4906 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u108 Z1852 108),(R Z5422 u107 107),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z5988,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4116,Z7613,(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z5017 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5528 u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z2959 121),Z6360,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z519,(R Z4435 u107 107),Z519,Z519⟩,⟨Z1553,(R (R Z5113 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5680 u109 109),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3325,Z6756,Z3325,Z3325⟩⟩,⟨⟨Z782,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z782,Z782⟩,⟨Z1724,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1724,Z1724⟩,⟨(R u57 Z2515 57),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3548,Z6964,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,Z7338,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z4924,Z1114,Z1114⟩,⟨Z1885,Z5448,Z1885,Z1885⟩,⟨(R u62 Z2780 62),(R Z6064 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7690 u28 28),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5036,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2050,(R Z5568 u117 117),Z2050,Z2050⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6444,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z620,(R Z4560 u109 109),Z620,Z620⟩,⟨Z1581,(R (R Z5132 u20 20) u84 84),Z1581,Z1581⟩,⟨(R Z2321 u61 61),Z5711,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),(R Z4800 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5235,Z1752,Z1752⟩,⟨Z2596,(R Z5817 u109 109),Z2596,Z2596⟩,⟨Z3615,Z7003,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,Z7207,(R u1 Z11 1)⟩,⟨(R Z940 u20 20),(R Z4857 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,(R Z5268 u107 107),Z1794,Z1794⟩,⟨Z2647,(R Z5850 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z4966,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1950,(R Z5481 u109 109),Z1950,Z1950⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6224,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4220 u107 107),(R Z7751 u28 28),(R u1 Z405 1)⟩,⟨Z1447,(R (R Z5067 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u57 Z2095 57),(R Z5626 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),(R Z6560 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,(R Z4663 u120 120),Z705,Z705⟩,⟨Z1639,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1639,Z1639⟩,⟨(R u63 Z2404 63),(R Z5743 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,Z6856,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7252 u28 28),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z4885 u76 76) u117 117),Z1046,Z1046⟩,⟨Z1834,(R Z5295 u120 120),Z1834,Z1834⟩,⟨Z2672,Z5910,Z2672,Z2672⟩⟩,⟨⟨Z292,(R (R Z4052 u20 20) u84 84),Z7572,Z292⟩,⟨(R Z1229 u84 84),Z4991,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1975,(R Z5504 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2936 57),(R Z6300 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4344,Z7803,(R (R u74 Z488 74) u76 76)⟩,⟨Z1490,(R (R Z5100 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u108 (R u74 Z2175 74) 108),(R Z5655 u109 109),(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,⟨(R u126 Z3302 126),Z6668,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4745 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5771 u120 120),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3500,Z6920,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z7304 u80 80),(R u65 Z65 65)⟩,⟨Z1087,(R (R Z4910 u20 20) u84 84),Z1087,Z1087⟩,⟨Z1857,(R Z5427 u117 117),Z1857,Z1857⟩,⟨(R u55 Z2723 55),Z6004,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4131 u20 20) u84 84),Z7641,(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5022 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),(R Z5539 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6376,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4455 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1558,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1558,Z1558⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5690 u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3331,(R (R Z6783 u28 28) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1731,(R Z5218 u117 117),Z1731,Z1731⟩,⟨(R u121 Z2547 121),(R Z5797 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z6979,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3835,Z7363,Z152⟩,⟨(R Z1123 u94 94),(R Z4928 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1895,(R Z5456 u109 109),Z1895,Z1895⟩,⟨(R u62 Z2787 62),Z6080,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4171 u20 20) u84 84),Z7705,(R u7 Z337 7)⟩,⟨Z1374,Z5040,Z1374,Z1374⟩,⟨Z2055,(R Z5574 u120 120),Z2055,Z2055⟩,⟨(R u121 Z3059 121),Z6464,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z628,Z4584,Z628,Z628⟩,⟨Z1590,(R (R Z5136 u20 20) u84 84),Z1590,Z1590⟩,⟨(R u62 Z2356 62),(R Z5719 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,Z6821,Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4824 u76 76),Z864,Z864⟩,⟨Z1758,(R Z5239 u109 109),Z1758,Z1758⟩,⟨Z2605,(R Z5821 u109 109),Z2605,Z2605⟩,⟨Z3619,Z7016,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,Z7219,(R u1 Z16 1)⟩,⟨Z961,(R (R Z4865 u76 76) u120 120),Z961,Z961⟩,⟨(R Z1815 u107 107),Z5275,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,(R Z5858 u117 117),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R Z7461 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4975 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,(R (R Z5485 u109 109) u120 120),Z1954,Z1954⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6244,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4228,(R Z7757 u28 28),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1458,(R (R Z5071 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u121 Z2119 121),Z5633,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),Z6580,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4683 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u63 Z2418 63),(R Z5750 u120 120),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3451,Z6864,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z7265,(R u65 Z33 65)⟩,⟨Z1054,(R (R Z4891 u76 76) u120 120),Z1054,Z1054⟩,⟨(R Z1844 u44 44),(R Z5303 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2680,Z5942,Z2680,Z2680⟩⟩,⟨⟨Z296,Z4071,(R Z7590 u28 28),Z296⟩,⟨(R (R Z1233 u84 84) u120 120),Z5002,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1984 7),Z5511,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6316 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,(R Z4391 u109 109),Z7818,Z499⟩,⟨(R Z1498 u94 94),(R (R Z5105 u20 20) u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2210 u44 44),Z5666,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨Z770,(R Z4749 u76 76),Z770,Z770⟩,⟨(R u65 Z1700 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2486 108),(R Z5779 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3517,Z6925,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3801,Z7320,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1100,(R (R Z4914 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u108 Z1861 108),Z5433,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u55 Z2731 55),Z6024,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4136 u20 20) u84 84),(R Z7649 u28 28),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5026 u107 107) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2030,(R Z5548 u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6408,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4516,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u63 Z1563 63),(R (R Z5122 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2304,(R Z5698 u117 117),Z2304,Z2304⟩,⟨Z3339,(R Z6788 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z828 1),(R Z4773 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1739,Z5225,Z1739,Z1739⟩,⟨Z2579,(R (R Z5803 u107 107) u117 117),Z2579,Z2579⟩,⟨Z3594,Z6986,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z163,Z3859,Z7381,Z163⟩,⟨(R Z1128 u94 94),Z4932,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1920 u117 117),(R Z5461 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6176 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7716,(R u7 Z341 7)⟩,⟨Z1387,(R Z5047 u117 117),Z1387,Z1387⟩,⟨Z2067,(R (R Z5581 u117 117) u120 120),Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),Z6484,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4611 u107 107) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1603 u127 127),(R (R Z5141 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2364 62),(R Z5725 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z6834,Z3385,Z3385⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4834 u76 76) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1764,(R Z5243 u117 117),Z1764,Z1764⟩,⟨(R Z2611 u122 122),(R (R Z5828 u109 109) u117 117),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3635,Z7029,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7239,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,(R (R Z5281 u107 107) u117 117),Z1819,Z1819⟩,⟨Z2663,(R (R Z5869 u117 117) u120 120),Z2663,Z2663⟩⟩,⟨⟨Z268,Z3886,(R Z7472 u80 80),Z268⟩,⟨Z1197,Z4980,Z1197,Z1197⟩,⟨Z1962,(R Z5491 u120 120),Z1962,Z1962⟩,⟨(R u55 Z2885 55),(R Z6256 u28 28),(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4244 u120 120),Z7769,(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),(R (R Z5091 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2157 u44 44),(R Z5639 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3202 126),Z6604,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5758 u107 107) u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3469,Z6876,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7273,(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1848,(R Z5310 u120 120),Z1848,Z1848⟩,⟨Z2695,(R Z5972 u80 80),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z305 7),(R Z4107 u117 117),(R Z7595 u28 28),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5008 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u7 Z1992 7),Z5516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6332 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,(R Z4408 u117 117),Z7834,Z512⟩,⟨(R u62 Z1515 62),(R (R Z5109 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 Z2279 108),(R Z5673 u107 107),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3321,Z6725,Z3321,Z3321⟩⟩,⟨⟨Z776,(R (R (R Z4755 u20 20) u76 76) u84 84),Z776,Z776⟩,⟨Z1706,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1706,Z1706⟩,⟨(R Z2504 u80 80),(R Z5786 u120 120),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3528,(R Z6940 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,Z7332,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R (R (R Z4918 u20 20) u84 84) u120 120),Z1106,Z1106⟩,⟨Z1867,Z5438,Z1867,Z1867⟩,⟨(R Z2744 u61 61),Z6048,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4147 u20 20) u84 84),Z7671,(R u71 Z329 71)⟩,⟨Z1358,(R Z5031 u109 109),Z1358,Z1358⟩,⟨Z2042,(R Z5557 u107 107),Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z6424,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z606,(R Z4539 u117 117),Z606,Z606⟩,⟨(R u63 Z1571 63),(R (R Z5127 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),(R Z5705 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3353,Z6799,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z4778 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5230,Z1746,Z1746⟩,⟨Z2587,(R Z5809 u107 107),Z2587,Z2587⟩,⟨Z3609,(R Z6994 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3863,(R Z7421 u80 80),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),Z4955,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z5469 u117 117),Z1924,Z1924⟩,⟨(R u55 Z2826 55),Z6192,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4184 u20 20) u84 84),(R Z7738 u28 28),(R u71 Z361 71)⟩,⟨Z1391,(R Z5054 u120 120),Z1391,Z1391⟩,⟨(R Z2077 u120 120),(R Z5605 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3104,Z6508,Z3104,Z3104⟩⟩,⟨⟨Z655,(R Z4632 u109 109),Z655,Z655⟩,⟨Z1608,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1608,Z1608⟩,⟨Z2370,(R Z5730 u109 109),Z2370,Z2370⟩,⟨Z3422,(R Z6841 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4840 u76 76) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1771,(R Z5254 u117 117),Z1771,Z1771⟩,⟨(R u55 Z2620 55),(R (R Z5835 u109 109) u120 120),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3645,Z7179,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z7197 u80 80),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z4853 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1789,(R Z5264 u117 117),Z1789,Z1789⟩,⟨(R u55 Z2632 55),(R Z5844 u120 120),(R u55 Z2632 55),(R u55 Z2632 55)⟩⟩,⟨⟨Z194,Z3874,(R (R Z7446 u28 28) u80 80),Z194⟩,⟨(R u7 Z1146 7),(R Z4962 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,(R (R Z5477 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u55 Z2831 55),Z6209,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u71 Z370 71),Z4215,(R Z7745 u28 28),(R u71 Z370 71)⟩,⟨Z1427,(R (R Z5063 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2083,(R (R Z5621 u107 107) u117 117),Z2083,Z2083⟩,⟨(R u108 Z3117 108),(R Z6544 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4644 u109 109),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5151 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5739 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z6849,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7248 u28 28),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z4881 u76 76) u109 109),Z1038,Z1038⟩,⟨Z1828,(R (R Z5289 u109 109) u120 120),Z1828,Z1828⟩,⟨Z2668,Z5898,Z2668,Z2668⟩⟩,⟨⟨Z288,(R Z4003 u76 76),Z7520,Z288⟩,⟨(R Z1207 u20 20),(R Z4987 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1972,(R Z5499 u117 117),Z1972,Z1972⟩,⟨(R Z2904 u64 64),Z6276,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u74 Z484 74),Z4332,Z7789,(R u74 Z484 74)⟩,⟨Z1484,(R (R Z5097 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u108 Z2164 108),(R Z5648 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3230 63),Z6648,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4738 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2463,(R (R Z5765 u109 109) u120 120),Z2463,Z2463⟩,⟨Z3489,Z6912,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7299 u80 80),(R u65 Z62 65)⟩,⟨Z1079,(R (R Z4907 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u108 Z1853 108),(R Z5423 u109 109),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5992 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4121 u20 20) u84 84),Z7615,(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5018 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2007 71),(R Z5529 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),(R Z6364 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4439 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1554,(R (R Z5115 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R (R Z5683 u109 109) u117 117),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3326,Z6757,Z3326,Z3326⟩⟩,⟨⟨Z783,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z783,Z783⟩,⟨Z1725,Z5208,Z1725,Z1725⟩,⟨(R u121 Z2535 121),(R (R (R Z5793 u107 107) u109 109) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z6972 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R Z7343 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z4925,Z1115,Z1115⟩,⟨Z1888,(R Z5450 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z6068,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z334,(R (R Z4161 u20 20) u84 84),(R Z7692 u28 28),Z334⟩,⟨Z1369,Z5037,Z1369,Z1369⟩,⟨Z2052,(R Z5569 u120 120),Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z6452,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,Z4564,Z621,Z621⟩,⟨Z1582,(R (R Z5133 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2348,(R Z5713 u117 117),Z2348,Z2348⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R Z4813 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,Z5236,Z1754,Z1754⟩,⟨Z2598,(R Z5818 u109 109),Z2598,Z2598⟩,⟨Z3616,Z7010,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7208,(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R Z4861 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1797,Z5271,Z1797,Z1797⟩,⟨Z2648,(R Z5854 u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R (R Z7451 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4971 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,(R Z5482 u109 109),Z1951,Z1951⟩,⟨(R u55 Z2837 55),Z6228,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4221 u109 109),(R Z7752 u28 28),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1449,(R (R Z5068 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u57 Z2097 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3192 62),(R Z6564 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R (R Z5155 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u63 Z2407 63),(R Z5744 u120 120),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3445,Z6857,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7254 u28 28),(R u65 Z30 65)⟩,⟨Z1047,(R (R Z4886 u76 76) u120 120),Z1047,Z1047⟩,⟨Z1837,(R Z5299 u117 117),Z1837,Z1837⟩,⟨Z2674,Z5918,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4056,(R Z7578 u28 28),Z293⟩,⟨(R (R Z1230 u84 84) u120 120),Z4992,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1976,(R Z5506 u120 120),Z1976,Z1976⟩,⟨(R u57 Z2939 57),(R Z6304 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4356 u117 117),Z7806,Z493⟩,⟨(R Z1495 u94 94),(R (R Z5102 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u108 (R u74 Z2177 74) 108),Z5657,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,⟨(R u126 Z3303 126),Z6680,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4746 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2481 108),(R Z5775 u117 117),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3501,Z6921,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3780,(R Z7305 u80 80),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1088,(R (R Z4911 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u108 Z1858 108),(R Z5428 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2725,Z6008,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4132 u20 20) u84 84),(R Z7645 u28 28),(R u71 Z321 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5023 u107 107),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u71 Z2018 71),(R Z5542 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6380,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4456 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1559,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1559,Z1559⟩,⟨Z2297,Z5693,Z2297,Z2297⟩,⟨Z3333,(R Z6784 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R Z5219 u120 120),Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R (R Z5798 u107 107) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z6980,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3840,Z7364,Z156⟩,⟨(R Z1124 u94 94),(R Z4929 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6084,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4173 u20 20) u84 84) u117 117),Z7707,(R u7 Z338 7)⟩,⟨Z1375,(R Z5043 u117 117),Z1375,Z1375⟩,⟨Z2057,Z5575,Z2057,Z2057⟩,⟨(R (R Z3069 u107 107) u127 127),Z6468,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z631,(R (R Z4590 u107 107) u109 109),Z631,Z631⟩,⟨Z1591,(R (R Z5138 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u62 Z2358 62),(R (R Z5721 u107 107) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,Z6827,Z3380,Z3380⟩⟩,⟨⟨Z871,(R Z4826 u76 76),Z871,Z871⟩,⟨Z1759,Z5240,Z1759,Z1759⟩,⟨(R Z2607 u122 122),(R (R Z5824 u109 109) u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,Z7017,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,Z7220,(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z4866 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1816 u107 107),(R (R Z5277 u107 107) u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2660 u119 119),(R Z5860 u120 120),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R Z7463 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4976 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,(R Z5486 u109 109),Z1957,Z1957⟩,⟨(R u63 (R u55 Z2843 55) 63),Z6245,(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4239 u117 117),(R Z7760 u28 28),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5088 u20 20) u84 84),Z1459,Z1459⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5634 u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3197 126),Z6584,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4684 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5754 u107 107),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3454,Z6867,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7266,(R u65 Z34 65)⟩,⟨Z1070,(R Z4892 u76 76),Z1070,Z1070⟩,⟨Z1845,(R Z5304 u120 120),Z1845,Z1845⟩,⟨Z2683,Z5956,Z2683,Z2683⟩⟩,⟨⟨Z297,(R Z4091 u109 109),(R Z7591 u28 28),Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5003 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1986 7),(R Z5512 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6320 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,Z4402,Z7821,Z500⟩,⟨(R u62 Z1504 62),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2212 u44 44),(R Z5669 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,(R Z6721 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z771,(R (R (R Z4751 u20 20) u76 76) u84 84),Z771,Z771⟩,⟨(R u65 Z1701 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,(R Z5780 u120 120),Z2488,Z2488⟩,⟨Z3519,Z6926,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3803,(R Z7322 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1101,(R (R Z4915 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u108 Z1862 108),(R Z5434 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u55 Z2732 55),Z6036,(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4139 u20 20) u84 84),(R Z7650 u28 28),(R u71 Z326 71)⟩,⟨Z1341,(R Z5027 u107 107),Z1341,Z1341⟩,⟨Z2033,Z5549,Z2033,Z2033⟩,⟨Z3018,(R Z6412 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4523 u109 109),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1564,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1564,Z1564⟩,⟨Z2306,(R Z5699 u120 120),Z2306,Z2306⟩,⟨Z3341,(R Z6791 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z830 1),(R Z4774 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1740,(R Z5226 u107 107),Z1740,Z1740⟩,⟨Z2581,(R (R Z5804 u107 107) u120 120),Z2581,Z2581⟩,⟨Z3595,Z6987,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z7404 u80 80),(R Z164 u20 20)⟩,⟨Z1129,(R Z4933 u117 117),Z1129,Z1129⟩,⟨(R (R Z1921 u109 109) u117 117),Z5462,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6180,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4178 u20 20) u84 84) u120 120),Z7721,(R u7 Z342 7)⟩,⟨Z1388,(R Z5048 u120 120),Z1388,Z1388⟩,⟨Z2069,(R Z5594 u117 117),Z2069,Z2069⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6496 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4623 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1604 u127 127),(R (R Z5142 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2365 62),(R Z5726 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,Z6837,Z3386,Z3386⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4835 u76 76) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1765,(R Z5244 u120 120),Z1765,Z1765⟩,⟨(R Z2612 u122 122),(R (R Z5829 u109 109) u120 120),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3641,(R Z7173 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7240,(R u65 Z22 65)⟩,⟨Z969,(R (R (R Z4873 u76 76) u107 107) u120 120),Z969,Z969⟩,⟨Z1821,(R (R Z5282 u107 107) u120 120),Z1821,Z1821⟩,⟨(R Z2664 u119 119),Z5874,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z269,(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7481 u80 80),Z269⟩,⟨Z1202,(R Z4982 u107 107),Z1202,Z1202⟩,⟨Z1963,Z5492,Z1963,Z1963⟩,⟨(R u55 Z2888 55),Z6260,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4248,Z7771,(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1470 u61 61),(R (R Z5092 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z5640 u120 120),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u126 Z3207 126),Z6620,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4724 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5759 u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3470,Z6881,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7276,(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R (R Z4899 u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u108 Z1849 108),Z5418,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2700,Z5976,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z308 7),(R Z4108 u117 117),Z7605,(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5009 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5517 u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2956 121),(R Z6340 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,(R Z4411 u120 120),Z514,Z514⟩,⟨(R u62 Z1516 62),(R (R Z5110 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 Z2280 108),(R Z5674 u107 107),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3322,Z6726,Z3322,Z3322⟩⟩,⟨⟨Z777,(R (R (R Z4756 u20 20) u76 76) u84 84),Z777,Z777⟩,⟨Z1712,(R (R Z5185 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2507,(R (R Z5789 u107 107) u109 109),Z2507,Z2507⟩,⟨Z3531,(R Z6944 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,(R Z7333 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z4919 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1871,(R Z5439 u117 117),Z1871,Z1871⟩,⟨Z2772,Z6052,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4149 u20 20) u84 84),Z7680,(R u71 Z330 71)⟩,⟨Z1360,(R (R Z5032 u109 109) u117 117),Z1360,Z1360⟩,⟨Z2044,(R Z5561 u109 109),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z6428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R Z4540 u117 117),Z609,Z609⟩,⟨(R u63 Z1572 63),(R (R Z5128 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2318 u61 61),(R Z5708 u107 107),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4780 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R Z5231 u117 117),Z1749,Z1749⟩,⟨Z2589,(R (R (R Z5811 u107 107) u117 117) u120 120),Z2589,Z2589⟩,⟨Z3610,(R Z6995 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3864,(R Z7439 u80 80),(R Z190 u84 84)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z4957 u107 107),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z1925,(R Z5470 u120 120),Z1925,Z1925⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z6196 u28 28),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4195,(R Z7739 u28 28),(R u71 Z363 71)⟩,⟨Z1392,(R (R Z5058 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2079 u120 120),(R Z5613 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u108 Z3105 108),Z6512,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z656,(R (R Z4635 u109 109) u117 117),Z656,Z656⟩,⟨Z1614,(R (R Z5146 u20 20) u84 84),Z1614,Z1614⟩,⟨(R u126 Z2386 126),Z5732,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z6843 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z907 90),(R Z4843 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1773,Z5258,Z1773,Z1773⟩,⟨Z2623,(R Z5839 u117 117),Z2623,Z2623⟩,⟨Z3647,Z7183,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35172 ok35172)
