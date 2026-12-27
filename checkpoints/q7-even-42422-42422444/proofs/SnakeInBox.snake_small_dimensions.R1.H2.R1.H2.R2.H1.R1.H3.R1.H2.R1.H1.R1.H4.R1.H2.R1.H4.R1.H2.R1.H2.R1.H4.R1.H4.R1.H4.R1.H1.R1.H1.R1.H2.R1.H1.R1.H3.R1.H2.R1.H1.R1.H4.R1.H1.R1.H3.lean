import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s35149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 162730942472230) (lf 1116987273641410604) (lf 162730942472230) (lf 162730942472230)) (node (lf 128656552321218) (lf 1053952271081750600) (lf 128656552321218) (lf 128656552321218)) (node (lf 7315742765) (lf 828739306377019400) (lf 7315742765) (lf 7315742765))) (node (node (lf 918828891648401540) (lf 85765799608348) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91880723694654925561987088) (lf 136350985551916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573217428) (lf 1080980466318393428) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023603) (lf 127555697999884) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 7822338307344378200092) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 918839882200645690) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 8855491124144743727206) (lf 6510321755) (lf 6510321755)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 954868679756480552) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 109964048269376) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 1130534358420930582) (lf 15369789637) (lf 15369789637)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 128654404575394) (lf 8265042159511796252716) (lf 128654404575394) (lf 128654404575394)) (node (lf 1062970472097464460) (lf 136352864600136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676909) (lf 7969759126551875895304) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 8264916049926136627228) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 105565330604086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716439) (lf 131955623329876) (lf 16577716439) (lf 16577716439)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237141) (lf 8855392004271011168284) (lf 1237141) (lf 1237141)) (node (lf 35738356211743) (lf 1053952271081603130) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927826794610844) (lf 1130484879457419272) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244301) (lf 130857454469230) (lf 3244301) (lf 3244301))) (node (node (lf 15101075615) (lf 1008918473160097832) (lf 15101075615) (lf 15101075615)) (node (lf 7822338331541218279556) (lf 8265105220901695832128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 1130525563401519142) (lf 16040911075) (lf 16040911075)) (lf 3162443))) (node (node (node (lf 1155205) (lf 819749693805658119) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 954857685043019820) (lf 11879686285) (lf 11879686285)) (node (lf 6510207049) (lf 117661435084876) (lf 6510207049) (lf 6510207049)) (node (lf 1080995317913796782) (lf 7969903241739952013320) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498056) (lf 131955757547606) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315055288) (lf 972878685722574886) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139145) (lf 8634085118581622439964) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028284) (lf 1008922871206674490) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (lf 3293463)) (node (node (lf 1368227) (lf 1053965465221333032) (lf 1368227) (lf 1368227)) (node (lf 126458200129730) (lf 125357211287616) (lf 126458200129730) (lf 126458200129730)) (node (lf 136905372803273) (lf 855780694075883568) (lf 136905372803273) (lf 136905372803273)) (lf 3408215))) (node (node (node (lf 352267) (lf 13690830859) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 8634085127377715462188) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 126457528238156) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 8781316788803793485836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1243008891726479364) (lf 8412580074508629049372) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 1008906378532306998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 125359358771296) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 8191210146121038413866) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1026915279751708712) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1080987063388209210) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1130494775867523092) (lf 15772459235) (lf 15772459235)) (lf 3162411)) (node (node (lf 125355869618308) (lf 7527091331768779194412) (lf 125355869618308) (lf 125355869618308)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 1130522266477199422) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 7822284272944942678060) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996941) (lf 8634085142770878251080) (lf 5167996941) (lf 5167996941)) (node (lf 7315693645) (lf 828743704423596040) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 85767947091996) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 954863182198292534) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 8855446078252865290324) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 7969903243938975268876) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 8412634117704157593628) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178124557991190806554) (lf 1008911876090232890) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 9150666053121420951658) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 1564831) (lf 1116998268757737512) (lf 1564831) (lf 1564831)) (node (lf 125908377182403) (lf 8412634137495366893632) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (lf 3309887))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 647243) (lf 8412670172889455689804) (lf 647243) (lf 647243)) (node (lf 110620845065368920025317422) (lf 855785093397463048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 8855211860285916020764) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 900819987072614454) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1080981565830021206) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 882806692369694746) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515671) (lf 8265105201110486532124) (lf 1515671) (lf 1515671)) (node (lf 11732412989545260630046) (lf 954875276826345530) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 1130496974085505032) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211535) (lf 1044953873557159998) (lf 3211535) (lf 3211535))) (node (node (lf 12953297041) (lf 963886874261880872) (lf 12953297041) (lf 12953297041)) (node (lf 8412670172896167501956) (lf 1008911876090445888) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911015) (lf 1130500274902138922) (lf 16040911015) (lf 16040911015)) (lf 3457357))) (node (node (node (lf 1613957) (lf 11543085067) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 7584096329) (lf 1080976068271882316) (lf 7584096329) (lf 7584096329)) (node (lf 1076488969238724782) (lf 5534689831825006821388) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 963856087936090140) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 954863182601158710) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384981) (lf 15033172058) (lf 14564384981) (lf 14564384981)) (node (lf 1007723) (lf 7969849215037097885734) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 125354795368476) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575609) (lf 1080980466318344250) (lf 12953575609) (lf 12953575609)) (node (lf 15101321437) (lf 792710508485935116) (lf 15101321437) (lf 15101321437)) (lf 3375389)) (node (node (lf 11476983971) (lf 1053967664244621352) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 128655746220096) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129425608) (lf 1130525564072607792) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277145))) (node (node (node (lf 42334217805837) (lf 131948912263179) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 8634103141776224976940) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 9150666036628746534988) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 7010456379322219577356) (lf 1007735) (lf 1007735))) (node (node (lf 14295408787) (lf 9150449837458353291292) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187843240136) (lf 8855491120846208843872) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105565) (lf 909828291610361904) (lf 2105565) (lf 2105565))) (node (node (lf 10537361557) (lf 11543085096) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 15435874362) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1130525562193559572) (lf 15504007363) (lf 15504007363)) (lf 3391789)) (node (node (lf 88858040197222780681601030) (lf 8264961094718503436332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 8412670170690432434248) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 1130514570298343492) (lf 131407411962027) (lf 131407411962027)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 8412580083304722071596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167947789) (lf 8855464086054305038408) (lf 5167947789) (lf 5167947789)) (node (lf 16175177963) (lf 828747002958528520) (lf 16175177963) (lf 16175177963))) (node (node (lf 647179) (lf 6715389547731715719196) (lf 647179) (lf 647179)) (node (lf 132504104607917) (lf 1053942375476838454) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856315822162) (lf 9150611997831264501844) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 991349) (lf 828753600833699860) (lf 991349) (lf 991349))) (node (node (lf 84023517546408279781031942) (lf 9150503880653881835548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 1080969471201902650) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 137998776573974) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 999910180299456586) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 109957203165224) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 7896161332227578953792) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 1130525562596212762) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 11068316686594672508940) (lf 8265060173910305767468) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 999900281473581064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 139273) (lf 7084369465202851627036) (lf 139273) (lf 139273)) (node (lf 1515699) (lf 8855337975369133785142) (lf 1515699) (lf 1515699)) (node (lf 53332287348809) (lf 8855446079352376918102) (lf 53332287348809) (lf 53332287348809)) (node (lf 1117028512710705334) (lf 1044953871141240858) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14564139159) (lf 9150548916650155622428) (lf 14564139159) (lf 14564139159)) (node (lf 105565935550638) (lf 1026932871938015290) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913148743045081579550) (lf 1130514566271811592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326223) (lf 1044953873959813188) (lf 3326223) (lf 3326223))) (node (node (lf 1843345) (lf 1080980466318344232) (lf 1843345) (lf 1843345)) (node (lf 14430101705) (lf 8412724209487914467392) (lf 14430101705) (lf 14430101705)) (node (lf 136904835916005) (lf 1130514568553513002) (lf 136904835916005) (lf 136904835916005)) (lf 3244369))) (node (node (node (lf 1122313) (lf 1080963973643681803) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 8634040091381441675308) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473472877428752) (lf 8634085144969901506636) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1657386792662171696) (lf 6493920523659648335884) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403111059) (lf 1116978477548388380) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8855392018564662329398) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 1080992560946430042) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007725) (lf 1044953871946547238) (lf 1007725) (lf 1007725))) (node (node (lf 85232590831888008332066826) (lf 131951865233436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559289) (lf 1080981565829988410) (lf 17248559289) (lf 17248559289)) (node (lf 15101305049) (lf 909804098395127820) (lf 15101305049) (lf 15101305049)) (lf 3162407)) (node (node (lf 15235113123) (lf 1080992560946429992) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 7822338331533634011208) (lf 14564270277) (lf 14564270277)) (node (lf 61030211084363) (lf 138001461477438) (lf 61030211084363) (lf 61030211084363)) (lf 3473755))) (node (node (node (lf 112710479126669) (lf 15301640199) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 8634112148975479734316) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 8412679184486756958292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007699) (lf 7453232280287582666764) (lf 1007699) (lf 1007699))) (node (node (lf 1286293) (lf 7896107269240841109532) (lf 1286293) (lf 1286293)) (node (lf 1581241) (lf 123157516910646) (lf 1581241) (lf 1581241)) (node (lf 52232909905995) (lf 136354475212896) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018081) (lf 1071957878195994672) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312397) (lf 12214255656) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 16643981370) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 1130496975025029142) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178801)) (node (node (lf 100617059360931) (lf 864785690750566444) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 116561655005256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498218) (lf 138004280197194) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 9150449846254446313516) (lf 129204361715875) (lf 129204361715875)) (node (lf 121509793849485) (lf 126457259802696) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 7969741112153366380552) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 7527046286976412385308) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880044) (lf 7822284278442500816950) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577667287) (lf 126458065109076) (lf 16577667287) (lf 16577667287)) (node (lf 8121147495) (lf 7453250300183650320406) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429708439) (lf 8265096193911231774748) (lf 14429708439) (lf 14429708439)) (node (lf 35738356244535) (lf 963880277192015930) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 138001460928574) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 127557845844056) (lf 3293449) (lf 3293449))) (node (node (lf 12953313437) (lf 1117002666804314152) (lf 12953313437) (lf 12953313437)) (node (lf 117111747289221) (lf 8634031095177303195712) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 138001058676774) (lf 16040927463) (lf 16040927463)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 10469212171) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865974057410572) (lf 8855355984270085161004) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040714443) (lf 8412679180088710447180) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 7453367386077380771848) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 7896026204447548293148) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 7896125297933001785398) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 125358687682646) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583256) (lf 828759099599880230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563844233) (lf 1053928081825939484) (lf 14563844233) (lf 14563844233)) (node (lf 105015575691422) (lf 1117004865827602490) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269340830) (lf 666609718516678668) (lf 123160269340830) (lf 123160269340830)) (lf 3162391)) (node (node (lf 2886000675) (lf 123151745499176) (lf 2886000675) (lf 2886000675)) (node (lf 15503909059) (lf 9150593972437638709312) (lf 15503909059) (lf 15503909059)) (node (lf 136904835915977) (lf 1130534359763107882) (lf 136904835915977) (lf 136904835915977)) (lf 3424597))) (node (node (node (lf 9740205152083120300038) (lf 475143) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243495) (lf 1008900880974168108) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8855464088253328293964) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363505) (lf 7453151215494289850380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8265105215404137693238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 16643981402) (lf 15101272277) (lf 15101272277)) (node (lf 893021) (lf 999900283755282474) (lf 893021) (lf 893021))) (node (node (lf 86871888846994) (lf 864785690750451752) (lf 86871888846994) (lf 86871888846994)) (node (lf 5033730115) (lf 131948912263226) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 138004279689228) (lf 7181475939) (lf 7181475939)) (lf 3309863)) (node (node (lf 1417349) (lf 16643981352) (lf 1417349) (lf 1417349)) (node (lf 14564270217) (lf 8412634141893413404744) (lf 14564270217) (lf 14564270217)) (node (lf 61030076801099) (lf 130854232694894) (lf 61030076801099) (lf 61030076801099)) (lf 3342687))) (node (node (node (lf 112711552835717) (lf 1080992560946429963) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 9150638997438796218412) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237781) (lf 117661971955796) (lf 121510599237781) (lf 121510599237781)) (node (lf 111830139851395718072385586) (lf 7453250294686092181516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1745045) (lf 8633977032190565351452) (lf 1745045) (lf 1745045)) (node (lf 34638710399019) (lf 128655075131446) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608357357961290) (lf 128658162139236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248821441) (lf 1044953872617635888) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 131948912001064) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 8265042170506912530496) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345246266892386) (lf 1130514567211335702) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3359031)) (node (node (lf 126455515504802) (lf 1026915279751823404) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206509461699) (lf 8855401035659521736776) (lf 129206509461699) (lf 129206509461699)) (node (lf 1941613) (lf 138004280361054) (lf 1941613) (lf 1941613)) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 162730472685576) (lf 11543199788) (lf 162730472685576) (lf 162730472685576)) (node (lf 128656686538946) (lf 1080973869248626760) (lf 128656686538946) (lf 128656686538946)) (node (lf 7584194661) (lf 7231754255613330292744) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828892453732493) (lf 864776894657396764) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 91882494582086001678942224) (lf 864791188308705334) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972894631594852500) (lf 14227816532) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056419) (lf 1071957875780075532) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 7896125283639350624284) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 954868679756480570) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 128658296356966) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 999903583229689918) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 105559156588584) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 7822338327135587500096) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906709733) (lf 1130494776270176282) (lf 15906709733) (lf 15906709733)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 128654538793122) (lf 8412616112101741101100) (lf 128654538793122) (lf 128654538793122)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 828759097586614280) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 8412490002516081475612) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 7527172402059630149686) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 136353669906516) (lf 14967038103) (lf 14967038103)) (node (lf 7986667575) (lf 828755800259641370) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 9150539909450900865052) (lf 10134659209) (lf 10134659209)) (node (lf 34638576148527) (lf 1080973869248479290) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7969876249829001691198) (lf 3260685) (lf 3260685))) (node (node (lf 1286289) (lf 1026932871938015272) (lf 1286289) (lf 1286289)) (node (lf 8412634141899923931268) (lf 8412679173491640680512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007335) (lf 127554489901094) (lf 15504007335) (lf 15504007335)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 819749693805658123) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 8265096202707324796972) (lf 15906250925) (lf 15906250925)) (node (lf 6510190665) (lf 1008918473160212556) (lf 6510190665) (lf 6510190665)) (node (lf 8855513644349823500462) (lf 8191327221019652587528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 864776894657544220) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 8855355989767643299894) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509781) (lf 136353804124246) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531562716496056) (lf 999900283486847014) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 972878684649324680) (lf 9150593952646429409308) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926223028272) (lf 1026937269984591930) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338137) (lf 1130494775330652172) (lf 6510338137) (lf 6510338137)) (lf 3162395)) (node (node (lf 1400995) (lf 1080987063388209192) (lf 1400995) (lf 1400995)) (node (lf 126458200178888) (lf 8634112159970596012096) (lf 126458200178888) (lf 126458200178888)) (node (lf 9150666052579048063176) (lf 1130507971886301232) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424599))) (node (node (node (lf 614411) (lf 14227767307) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 8855446056262632734764) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 8855491109851092566092) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837104) (lf 7453160222693544607756) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981046450943836164) (lf 8486367050803601473564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1026920777310224438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 8634112177562782056544) (lf 15101272265) (lf 15101272265)) (node (lf 2056429) (lf 1044953872214982698) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 1053936877918584872) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 15033172026) (lf 1663171) (lf 1663171)) (node (lf 15369789635) (lf 1130496974890811412) (lf 15369789635) (lf 15369789635)) (lf 3195179)) (node (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 7896161336625625464904) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609002) (lf 1130525565012131902) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375461)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 32438613270563) (lf 7896071249239915102252) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336231399437) (lf 9150593976835685220424) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 7969660047360073564168) (lf 7315693613) (lf 7315693613))) (node (node (lf 647185) (lf 1008892084880736284) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 100061598400566) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 8191264172823892541452) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 8486421093999130017820) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575931) (lf 1026926274868150330) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 131957099724906) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 972885284000301124) (lf 3482023) (lf 3482023))) (node (node (lf 1826975) (lf 12885426216) (lf 1826975) (lf 1826975)) (node (lf 117111747322053) (lf 8633995066380284166208) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808365607) (lf 1130507970409906202) (lf 61029808365607) (lf 61029808365607)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 7822338316140471222316) (lf 59926672416811) (lf 59926672416811)) (node (lf 778319) (lf 8486457149184428113996) (lf 778319) (lf 778319)) (node (lf 13503521126143666798638) (lf 882806691161735176) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288473613) (lf 9150359765465805717532) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 8265042165009354391606) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 14362034262) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975))) (node (node (lf 1777815) (lf 8412679153700431380508) (lf 1777815) (lf 1777815)) (node (lf 106115691372719) (lf 963882476215304250) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909938767) (lf 1130500272620437512) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 1044957172092092478) (lf 3244303) (lf 3244303))) (node (node (lf 15100780689) (lf 116554273030184) (lf 15100780689) (lf 15100780689)) (node (lf 13893181635) (lf 1026926274868363328) (lf 13893181635) (lf 13893181635)) (node (lf 16577781927) (lf 138001058709546) (lf 16577781927) (lf 16577781927)) (lf 3490125))) (node (node (node (lf 73735) (lf 100059450884103) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 6510157841) (lf 13690945612) (lf 6510157841) (lf 6510157841)) (node (lf 1974385) (lf 5682263784414951669772) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1008892084880883740) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 8265096208204882935862) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 1053967664244621402) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007707) (lf 7969876236634862157862) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 126454307012636) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575601) (lf 14227767354) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490649) (lf 1130500272888872972) (lf 141302345490649) (lf 141302345490649)) (lf 3391773)) (node (node (lf 12013854883) (lf 1080989262411497512) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 9150666030031676768320) (lf 4899512329) (lf 4899512329)) (node (lf 1117024664621465800) (lf 127555160989744) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359067))) (node (node (node (lf 80999653353768227677749252) (lf 737287) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 8855464070661142249516) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 131955086458956) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 105563585773596) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 8634085132875273601078) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189259) (lf 128657893703776) (lf 52233044189259) (lf 52233044189259)) (node (lf 1941725) (lf 972878686393663536) (lf 1941725) (lf 1941725))) (node (node (lf 10537361549) (lf 100059450884136) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 1080992560946430010) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (lf 3440941)) (node (node (lf 88859811084653856798556166) (lf 8412535047308448284716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 8634031099575349706824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 1130534361507938372) (lf 131407411765419) (lf 131407411765419)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 8486367059599694495788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315496973) (lf 9150611991234194735176) (lf 7315496973) (lf 7315496973)) (node (lf 15906726117) (lf 7969687068957837836296) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 774704901707366428) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 12214288438) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788950) (lf 125358553464916) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958565) (lf 6125012669280108625942) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 112160655638556) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 1116998268757737530) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 137999045009434) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 127556906319946) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1008916274136809512) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 8265096213702441074752) (lf 117111478853765) (lf 117111478853765)) (node (lf 1612353544697692198) (lf 1130534358689366042) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865974057410602) (lf 8412634126500250615852) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449862223) (lf 116561923440716) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 127555697967112) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 401425) (lf 7379517370382741323804) (lf 401425) (lf 401425)) (node (lf 1466517) (lf 9150485880549023481910) (lf 1466517) (lf 1466517)) (node (lf 66526963769431) (lf 9150593984532266614870) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 828755801064947750) (lf 2039929) (lf 2039929))) (node (node (lf 1220745) (lf 117658213859356) (lf 1220745) (lf 1220745)) (node (lf 105565935550622) (lf 1035940071326974010) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025162959) (lf 1130522262853320712) (lf 123710025162959) (lf 123710025162959)) (lf 3178773)) (node (node (lf 1843393) (lf 14227767336) (lf 1843393) (lf 1843393)) (node (lf 15503843529) (lf 8486511185782886891584) (lf 15503843529) (lf 15503843529)) (node (lf 128108608659657) (lf 1130522265135022122) (lf 128108608659657) (lf 128108608659657)) (lf 3342673))) (node (node (node (lf 9740061023700435124228) (lf 12214255623) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 8855401020266358947884) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473472877395984) (lf 9150593979034708475980) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 132507192107241) (lf 828743704692031500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 10469457948) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1117021358502264922) (lf 14564384969) (lf 14564384969)) (node (lf 1007709) (lf 828759099868315690) (lf 1007709) (lf 1007709))) (node (node (lf 85232590957989897477251082) (lf 136349911810076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248559281) (lf 14362001466) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564942040) (lf 909804098797781004) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211559)) (node (node (lf 1417379) (lf 15704342568) (lf 1417379) (lf 1417379)) (node (lf 15638012101) (lf 7896125307828606435400) (lf 15638012101) (lf 15638012101)) (node (lf 61030211084331) (lf 138002266783818) (lf 61030211084331) (lf 61030211084331)) (lf 3490139))) (node (node (node (lf 112711552868493) (lf 15301640203) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 8855473077860397006892) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 8634040113371674230868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 7969741114352389636108) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 900805693421453340) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 125356540198966) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 126459138850916) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 7969849220534656024624) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345237) (lf 105557411708968) (lf 14832345237) (lf 14832345237)) (node (lf 55530505183301) (lf 7527172407557188288576) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 127005875298467) (lf 900814488306401324) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 8265105225299742343240) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444023324234301610) (lf 1130534361910591562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 95669055742114) (lf 105564659515436) (lf 95669055742114) (lf 95669055742114)) (node (lf 1062970472097464516) (lf 128656283091016) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177933) (lf 8191102041038283653128) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 7822194192156302082076) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 7896071254737473241142) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384919) (lf 8855491114249139077204) (lf 14564384919) (lf 14564384919)) (node (lf 8121147479) (lf 855785094336987158) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 8412670146501176623132) (lf 14429905047) (lf 14429905047)) (node (lf 35738356244527) (lf 109957203165242) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 138002266234954) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 1071975470918910040) (lf 3326217) (lf 3326217))) (node (node (lf 15100797085) (lf 13422362664) (lf 15100797085) (lf 15100797085)) (node (lf 125907840311429) (lf 8855392024062220468288) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 1130507971215212582) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))) (node (node (node (lf 1122437) (lf 3892641803) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 9150503889449974857772) (lf 11879686315) (lf 11879686315)) (node (lf 1827023) (lf 8634040108973627719756) (lf 1827023) (lf 1827023)) (node (lf 131407411994831) (lf 7969876220142187741192) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187977) (lf 819740900128636956) (lf 1187977) (lf 1187977)) (node (lf 34638307680295) (lf 918834385582129206) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 126458199326806) (lf 66526426865737) (lf 66526426865737)) (node (lf 206716307144792) (lf 855785095410728998) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1515657) (lf 1080949679992815644) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 13690830906) (lf 1581121) (lf 1581121)) (node (lf 123160269275294) (lf 666609718919331852) (lf 123160269275294) (lf 123160269275294)) (lf 3211543)) (node (node (lf 3422871587) (lf 131948912263208) (lf 3422871587) (lf 3422871587)) (node (lf 15503909071) (lf 123158187999296) (lf 15503909071) (lf 15503909071)) (node (lf 136905372803301) (lf 101166881873968) (lf 136905372803301) (lf 136905372803301)) (lf 3473749))) (node (node (node (lf 109960827576452) (lf 475147) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 11543461932) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 7969660049559096819724) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 7896071240443822080028) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8412679167994082541622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762026697) (lf 8486529217773582450784) (lf 136903762026697) (lf 136903762026697)) (node (lf 892989) (lf 127555698245674) (lf 892989) (lf 892989))) (node (node (lf 10604478619) (lf 900814488306286632) (lf 10604478619) (lf 10604478619)) (node (lf 1614019) (lf 737338) (lf 1614019) (lf 1614019)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (lf 3326247)) (node (node (lf 1876141) (lf 819749694074175532) (lf 1876141) (lf 1876141)) (node (lf 15638012041) (lf 8633995070778330677320) (lf 15638012041) (lf 15638012041)) (node (lf 61030076801067) (lf 138004682702958) (lf 61030076801067) (lf 61030076801067)) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 16107044875) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 128654404042796) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1008922871206723668) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439))) (node (node (lf 10537312389) (lf 8855337961075482624028) (lf 10537312389) (lf 10537312389)) (node (lf 34638710399003) (lf 131953610063926) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961242) (lf 9150666049822886068324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1157561459784024256) (lf 1071984266475061296) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 4228112411) (lf 475176) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 8412616123096857378880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603345245797105732) (lf 1130522263792844822) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408183)) (node (node (lf 126456052375714) (lf 1035922479140782124) (lf 126456052375714) (lf 126456052375714)) (node (lf 113263389532354) (lf 9150548940839411433544) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584194667) (lf 1130534363252768862) (lf 7584194667) (lf 7584194667)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 162730942472200) (lf 7379562415175108132908) (lf 162730942472200) (lf 162730942472200)) (node (lf 1679437) (lf 1117002666804461640) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 7453115184498247565320) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828892453707908) (lf 900805692213231644) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91882494649641645491191824) (lf 900819985864540214) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990909030104334484) (lf 8412724220483030745172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056403) (lf 7453340366678639755276) (lf 2056403) (lf 2056403))) (node (node (lf 30238650327059) (lf 918820091930968092) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558541550600218) (lf 963875879145439290) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 131956831289446) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 127556101013566) (lf 3285391) (lf 3285391))) (node (node (lf 1302683) (lf 1008911876090232872) (lf 1302683) (lf 1302683)) (node (lf 117111747289283) (lf 7896125303430559924288) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638241477) (lf 1130496975293464602) (lf 15638241477) (lf 15638241477)) (lf 3244351))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8633977040986658373676) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 954875277229064268) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999))) (node (node (lf 113261375897744) (lf 8486276978811053899804) (lf 113261375897744) (lf 113261375897744)) (node (lf 3691405347) (lf 7822320307239519846454) (lf 3691405347) (lf 3691405347)) (node (lf 16577650839) (lf 1026938369496268886) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 1044928582373425178) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860629) (lf 116558702215196) (lf 14563860629) (lf 14563860629)) (node (lf 11732417495893935505438) (lf 1117002666804314170) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 1130488177992351752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 8191264200311683235902) (lf 3326221) (lf 3326221))) (node (node (lf 1581213) (lf 1080976068271767592) (lf 1581213) (lf 1581213)) (node (lf 8412670170696942895236) (lf 8855401031261475225664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 138004279902246) (lf 16577847527) (lf 16577847527)) (lf 3244363))) (node (node (node (lf 1220741) (lf 1080958476085461003) (lf 1220741) (lf 1220741)) (node (lf 15906218125) (lf 8412670155297269645356) (lf 15906218125) (lf 15906218125)) (node (lf 7583932489) (lf 1026932871938129996) (lf 7583932489) (lf 7583932489)) (node (lf 1080995317913600174) (lf 1044953869933281288) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1812111379) (lf 900805692213379100) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161687) (lf 112162400469046) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311441764553) (lf 1026943867054456922) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058409375531192) (lf 127555698212902) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 175926223011888) (lf 1035944469373550650) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401457348696) (lf 765688910721662988) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195163)) (node (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 126458200178882) (lf 126456722931776) (lf 126458200178882) (lf 126458200178882)) (node (lf 1117024664621465828) (lf 1130511270421233712) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490135))) (node (node (node (lf 1155085) (lf 14362001419) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 9150639015030982262860) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 6272586616372495335436) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1243039678052057092) (lf 8633941003393546321948) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 12214550582) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 8855473106447699329120) (lf 16711950553) (lf 16711950553)) (node (lf 2056413) (lf 855785096081817648) (lf 2056413) (lf 2056413))) (node (node (lf 10478164998020038606868) (lf 1080958476085461032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 1053967664244621370) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (lf 3260715)) (node (node (lf 56628540153895) (lf 7896026213243641315372) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 954873078205808712) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 138004280098878) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 864785692495446060) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241755205) (lf 123158724870216) (lf 6241755205) (lf 6241755205)) (node (lf 7315497005) (lf 7231799291609604079624) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 1026906483658653724) (lf 253963) (lf 253963)) (node (lf 132504104607919) (lf 1008906378532044854) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470487) (lf 123159530176596) (lf 52232641470487) (lf 52232641470487)) (node (lf 1728691) (lf 8781559983183671934988) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 8633995046589074866204) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094124077) (lf 1035933474257109050) (lf 4094124077) (lf 4094124077)) (node (lf 6510321693) (lf 136355146301546) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 127556503666756) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 918844280247222312) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 8855355995265201438784) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780391) (lf 1130511268944838682) (lf 65428391780391) (lf 65428391780391)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 7896125292435443646508) (lf 33538124898317) (lf 33538124898317)) (node (lf 909391) (lf 8634031101774372962380) (lf 909391) (lf 909391)) (node (lf 13503521126143398363182) (lf 909828288926007304) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 139277) (lf 94568469331996) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 8412616117599299239990) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 8412724221582542372950) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 972878684917268506) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376969) (lf 8634040082585348653084) (lf 12416376969) (lf 12416376969)) (node (lf 106115691372703) (lf 112156226453562) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393756454942) (lf 138001058430984) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 8781650082664010203198) (lf 3260687) (lf 3260687))) (node (node (lf 15101075613) (lf 1008922871206674472) (lf 15101075613) (lf 15101075613)) (node (lf 14430052547) (lf 1053947873035239488) (lf 14430052547) (lf 14430052547)) (node (lf 9076870068535266394278) (lf 1130507971483648042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178833))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 116559775957036) (lf 3288719399) (lf 3288719399)) (node (lf 12396644405983100600336) (lf 8412724216084984234060) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 62129856946225) (lf 6124985642184786214924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 1026906483658801180) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8412670160794827784246) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 15301640282) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007675) (lf 8191237165519779430438) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 8855491083462813499420) (lf 50031738707987) (lf 50031738707987)) (node (lf 17248559295) (lf 117653784674362) (lf 17248559295) (lf 17248559295)) (node (lf 15101321433) (lf 138001058463756) (lf 15101321433) (lf 15101321433)) (lf 3490077)) (node (node (lf 15235080355) (lf 15301640232) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 131954281152576) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621449416) (lf 138004279984176) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391835))) (node (node (node (lf 81000833945388945089052676) (lf 737291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 136353133035596) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 7527172387765978988572) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 8855446061760190873654) (lf 136902151184567) (lf 136902151184567)) (node (lf 52233044189211) (lf 9150666047623862812768) (lf 52233044189211) (lf 52233044189211)) (node (lf 140754267504860) (lf 999900284157935664) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86322065875085) (lf 918834384642424872) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 15704342586) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130488178931875862) (lf 15772442819) (lf 15772442819)) (lf 3457325)) (node (node (lf 88859811120685952419553286) (lf 8855256905078282829868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 8855392028460266979400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 1130522267282505802) (lf 129207851638955) (lf 129207851638955)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 8633941012189639344172) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939107644646129676) (lf 125357748158536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726093) (lf 828753600028393480) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 7084324429206577840156) (lf 647199) (lf 647199)) (node (lf 132504104607889) (lf 7379562420672666271798) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384979) (lf 8634112170965712289876) (lf 14564384979) (lf 14564384979)) (node (lf 958549) (lf 828753600967917590) (lf 958549) (lf 958549))) (node (node (lf 14429642899) (lf 7896161312436369653788) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 12885426234) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 137999850315814) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 1071967774337515594) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1035937872303685672) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 8412670166292385923136) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257891) (lf 1130496976098770982) (lf 15638257891) (lf 15638257891)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 8486421102795223040044) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695947) (lf 963882476483821644) (lf 1695947) (lf 1695947)) (node (lf 132507192090799) (lf 1071957875511640072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 7527091322972686172188) (lf 9731940489) (lf 9731940489)) (node (lf 1515669) (lf 109963377180726) (lf 1515669) (lf 1515669)) (node (lf 66526426882121) (lf 123159664394326) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583256) (lf 7453250308979743342630) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1515669) (lf 1008892084881145884) (lf 1515669) (lf 1515669)) (node (lf 105565935485086) (lf 1053954470104891450) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269340878) (lf 1130525561388253192) (lf 123160269340878) (lf 123160269340878)) (lf 3195157)) (node (node (lf 1008911880251736208) (lf 1008923970718318632) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15503909065) (lf 8634085138372831739968) (lf 15503909065) (lf 15503909065)) (node (lf 136905372803303) (lf 1130525563669954602) (lf 136905372803303) (lf 136905372803303)) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 12214255627) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 9150548925446248644652) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 7010429357724455305228) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013756563) (lf 7379562406379015110684) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 15704342618) (lf 16711885015) (lf 16711885015)) (node (lf 1007677) (lf 909828291207708714) (lf 1007677) (lf 1007677))) (node (node (lf 85232590957989897410068490) (lf 819749693805658152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231119024) (lf 123151745499194) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 15369347235) (lf 1117024657037197352) (lf 15369347235) (lf 15369347235)) (node (lf 13490495625) (lf 918844281186779208) (lf 13490495625) (lf 13490495625)) (node (lf 59930565173291) (lf 138003608961118) (lf 59930565173291) (lf 59930565173291)) (lf 3277151))) (node (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 126455380754476) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530437) (lf 8855401042256591503444) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 1044926382410612748) (lf 811059) (lf 811059))) (node (node (lf 1220741) (lf 8265042150715703230492) (lf 1220741) (lf 1220741)) (node (lf 2039993) (lf 126456051843126) (lf 2039993) (lf 2039993)) (node (lf 52232909840411) (lf 8855491123045232099428) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952545) (lf 7969876242132420296752) (lf 17248952545) (lf 17248952545))) (node (node (lf 990878240020267148) (lf 125351036928040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 7822320312737077985344) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 138001058545686) (lf 59930162520133) (lf 59930162520133)) (lf 3244337)) (node (node (lf 127005875364007) (lf 918828887084318764) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 8412679177889687191624) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224435015574619766954) (lf 1130525566756962392) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1053937981860438178) (lf 7527172396562072010796) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 990904631520952460) (lf 9150666034429723279432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177901) (lf 828755799051681800) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 7895981168451274506268) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497320592) (lf 8265006136212335362102) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967038163) (lf 9150639019429028773972) (lf 14967038163) (lf 14967038163)) (node (lf 8121147447) (lf 972878684648833046) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 8486457122796149047324) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244511) (lf 1026930672914726970) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832803997) (lf 138003608412254) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 127558248497246) (lf 3178765) (lf 3178765))) (node (node (lf 1581215) (lf 954875276826345512) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 9150539929242110165056) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1130514568285077542) (lf 16577798375) (lf 16577798375)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 327687) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 8855401037858544992332) (lf 1958095) (lf 1958095)) (node (lf 131407411994799) (lf 8191237149027105013768) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 8264961085922410414108) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 8265060179407863906358) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 8855491115348650704982) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186392) (lf 882806693175001126) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1777801) (lf 10469720092) (lf 1777801) (lf 1777801)) (node (lf 35738356260913) (lf 963886874261880890) (lf 35738356260913) (lf 35738356260913)) (node (lf 1008928926440472734) (lf 1130484879725854732) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227927)) (node (node (lf 6644097059) (lf 737320) (lf 6644097059) (lf 6644097059)) (node (lf 117661570236610) (lf 8634103152771341254720) (lf 117661570236610) (lf 117661570236610)) (node (lf 132506789388489) (lf 101166881923120) (lf 132506789388489) (lf 132506789388489)) (lf 3490133))) (node (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 125358016593996) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 8191020978444014092300) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46731190509587) (lf 864776896402423836) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 8855401025763917086774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 8634103170363527299168) (lf 14564368585) (lf 14564368585)) (node (lf 761917) (lf 1071957877793341482) (lf 761917) (lf 761917))) (node (node (lf 10470252690) (lf 918828887084204072) (lf 10470252690) (lf 10470252690)) (node (lf 13624713411) (lf 1026943867054456890) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 1130485979774369812) (lf 6913024035) (lf 6913024035)) (lf 3457321)) (node (node (lf 15369347205) (lf 7084369473998944649260) (lf 15369347205) (lf 15369347205)) (node (lf 128107668906181) (lf 8855355999663247949896) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076604459) (lf 1130511271360757822) (lf 61030076604459) (lf 61030076604459)) (lf 3440993))) (node (node (node (lf 774704907479523460) (lf 16643981323) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416572945) (lf 9150666019036560490540) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330671253) (lf 1035944469373599828) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 882806691430170636) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 9150485866255372320796) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 136351656640566) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 131956697071716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 882809992917844030) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 900825483422728232) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603345246266892356) (lf 1130525562327777302) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3522871)) (node (node (lf 126456052433063) (lf 1053936877918699564) (lf 126456052433063) (lf 126456052433063)) (node (lf 1053955576194228418) (lf 117661166649416) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7315742821) (lf 138004683096174) (lf 7315742821) (lf 7315742821)) (lf 3195245))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 13422510152) (lf 5167996997) (lf 5167996997)) (node (lf 7584194605) (lf 7969624018563054534664) (lf 7584194605) (lf 7584194605))) (node (node (lf 139275) (lf 954848888546983964) (lf 139275) (lf 139275)) (node (lf 91882494649641645491159056) (lf 918834384642457654) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 990910679573102740) (lf 8634085149367948017748) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056371) (lf 7969876222341210996748) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 8265060165114212745244) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178115550791936065562) (lf 105559156588602) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 1026926274868150312) (lf 1302679) (lf 1302679)) (node (lf 125907840311491) (lf 8265060184905422045248) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 1130500273828397082) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3277119))) (node (node (node (lf 106663500726404) (lf 3219847) (lf 106663500726404) (lf 106663500726404)) (node (lf 33538393350187) (lf 9150485875051465343020) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 7969786148149640167432) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 8633850931400998748188) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 7896107283534492270646) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571222) (lf 1053959967663145046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 855785094605422618) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237129) (lf 963856088204754972) (lf 1237129) (lf 1237129)) (node (lf 11732417495893667069982) (lf 13422362682) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034767) (lf 1130494775062216712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 8191327250706466537534) (lf 3162383) (lf 3162383))) (node (node (lf 1843357) (lf 13690830888) (lf 1843357) (lf 1843357)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 1130534359494672422) (lf 135805726941351) (lf 135805726941351)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 11543085063) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 8634031084182186917932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096333) (lf 1053954470105006156) (lf 7584096333) (lf 7584096333)) (node (lf 1080995317645164718) (lf 8781623031379431981064) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 954848888547131420) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 7896161326730020814902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043093) (lf 1053965465221333082) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056315) (lf 1071957877524906022) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442067) (lf 8634103132980131954716) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 1053958868151468090) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212121) (lf 1130496974353940492) (lf 123710025212121) (lf 123710025212121)) (lf 3244315)) (node (node (lf 1859747) (lf 15033172008) (lf 1859747) (lf 1859747)) (node (lf 1646665) (lf 8855491103254022799424) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1130514568956166192) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178841))) (node (node (node (lf 24740152582149) (lf 125351037190155) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 963886882651390098) (lf 128656551526476) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153054011597586608) (lf 828747003226963980) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1220755) (lf 8855301932278463594524) (lf 1220755) (lf 1220755)) (node (lf 1515703) (lf 8412724203990356328502) (lf 1515703) (lf 1515703)) (node (lf 16711885001) (lf 126458870415456) (lf 16711885001) (lf 16711885001)) (node (lf 2105581) (lf 882806693846089776) (lf 2105581) (lf 2105581))) (node (node (lf 10478164998020038606860) (lf 1116987273641295912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1859779) (lf 15301640250) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 1130514567077117972) (lf 15772475619) (lf 15772475619)) (lf 3309867)) (node (node (lf 56628540137507) (lf 819749696221659180) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979639883) (lf 8265096218100487585864) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 1130534361105285182) (lf 131407411962059) (lf 131407411962059)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 8265006130714777223212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315497029) (lf 8634103157169387765832) (lf 7315497029) (lf 7315497029)) (node (lf 110016382146554406048989228) (lf 7969669054559328321544) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 385035) (lf 10469310492) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 1026920777309962294) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907479) (lf 8634103163766457532500) (lf 65427317907479) (lf 65427317907479)) (node (lf 1126035161941164210) (lf 6124994653782087483412) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256777044239291965446) (lf 8855355975473992138780) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124061) (lf 1053947873035026490) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 136355548954736) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1071964475802632260) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 954873077803057192) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 112163071557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1612353545167495266) (lf 1130514567479771162) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 918828888023990316) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 8855392030659290234956) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 972878683709308936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 819740897981153308) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 8633977046484216512566) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 8634085150467459645526) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 127555698114586) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563860617) (lf 8855401011470265925660) (lf 14563860617) (lf 14563860617)) (node (lf 864796144030826654) (lf 1008918473160097850) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393488019486) (lf 1130507969201946632) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293455) (lf 7969903274725300846660) (lf 3293455) (lf 3293455))) (node (node (lf 1581201) (lf 1053958868151468072) (lf 1581201) (lf 1581201)) (node (lf 15503794371) (lf 12885639232) (lf 15503794371) (lf 15503794371)) (node (lf 132506789404901) (lf 1130511270018580522) (lf 132506789404901) (lf 132506789404901)) (lf 3211601))) (node (node (node (lf 319495) (lf 918834384642424843) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 8265105209906579554348) (lf 4228259887) (lf 4228259887)) (node (lf 12396716463577138528272) (lf 8486511192379956658252) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584210993) (lf 6272559594774731063308) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 1053928081825677340) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8486457137089800208438) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 15435874394) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 8191327237512327004198) (lf 2056427) (lf 2056427))) (node (node (lf 85231410240267290920763402) (lf 128653330300956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526449) (lf 1026938369496236090) (lf 12953526449) (lf 12953526449)) (node (lf 17248821471) (lf 1130507969470382092) (lf 17248821471) (lf 17248821471)) (lf 3391779)) (node (node (lf 12013887651) (lf 15435874344) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 136352327729216) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 1130534360165761072) (lf 1925227) (lf 1925227)) (lf 3440987))) (node (node (node (lf 81000834017446539126980612) (lf 15033171979) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 125355869110316) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007715) (lf 7231871351402665394188) (lf 1007715) (lf 1007715))) (node (node (lf 14295408787) (lf 7822320292945868685340) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 131956428636256) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018097) (lf 127555698294832) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 1026920777309929512) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692867) (lf 16107044922) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 1130494776001740822) (lf 15772442787) (lf 15772442787)) (lf 3522861)) (node (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 9150539933640156676168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498250) (lf 1130525565817438282) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 8855301941074556616748) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 8634112164368642523208) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7231871349203642138632) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 7379472334386467536924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 7527136373262611120182) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054551) (lf 8855473099850629562452) (lf 14967054551) (lf 14967054551)) (node (lf 2023543) (lf 7231871356900223533078) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 954848888949997596) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 918844280247222330) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 138000118751274) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 999917876880851032) (lf 3260681) (lf 3260681))) (node (node (lf 1302685) (lf 1080973869248479272) (lf 1302685) (lf 1302685)) (node (lf 125908377247941) (lf 8486457142587358347328) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643239) (lf 1130500274633703462) (lf 128108608643239) (lf 128108608643239)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 8633995055385167888428) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14966972619) (lf 8265105227498765598796) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 7969849198544423469064) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187981) (lf 7822239228152575868956) (lf 1187981) (lf 1187981)) (node (lf 12349489300) (lf 7822338321638029361206) (lf 12349489300) (lf 12349489300)) (node (lf 53332287332425) (lf 9150611998930776129622) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307161204) (lf 1044928583178731558) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1777813) (lf 1026906483659063324) (lf 1777813) (lf 1777813)) (node (lf 864796144030826654) (lf 1080976068271767610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 1130534357481406472) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227925)) (node (node (lf 1335331) (lf 14362001448) (lf 1335331) (lf 1335331)) (node (lf 14430101699) (lf 8855446067257749012544) (lf 14430101699) (lf 14430101699)) (node (lf 132506789404873) (lf 138004279935018) (lf 132506789404873) (lf 132506789404873)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 131948912001035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 117659287601196) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8634103159368411021388) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 7231790286609372577804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 7527136358968959959068) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 963870381855916086) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 16107044954) (lf 123709622493385) (lf 123709622493385)) (node (lf 958525) (lf 972878685991010346) (lf 958525) (lf 958525))) (node (node (lf 86871888846994) (lf 94561892663336) (lf 86871888846994) (lf 86871888846994)) (node (lf 1597507) (lf 128649974726714) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (lf 3260711)) (node (node (lf 1876131) (lf 16107044904) (lf 1876131) (lf 1876131)) (node (lf 15638143177) (lf 8265060189303468556360) (lf 15638143177) (lf 15638143177)) (node (lf 59930564976683) (lf 16846225592) (lf 59930564976683) (lf 59930564976683)) (lf 3318163))) (node (node (node (lf 112710479093893) (lf 1080992560946429959) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 8855491092258906521644) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 9150548947436481200212) (lf 121510599237829) (lf 121510599237829)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 8412616103305648078876) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 8855491097756464660534) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 9150639028225121796196) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952513) (lf 8191327243009885143088) (lf 17248952513) (lf 17248952513))) (node (node (lf 1302559) (lf 128649974464552) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 7896107289032050409536) (lf 46734143692805) (lf 46734143692805)) (node (lf 13134604257418382426180) (lf 1130507970141470742) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309873)) (node (node (lf 100067236438178) (lf 1008900880973905964) (lf 100067236438178) (lf 100067236438178)) (node (lf 129206375243971) (lf 8634040106774604464200) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444022773874507946) (lf 1130534362850115672) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 128654538801323) (lf 7822320301741961707564) (lf 128654538801323) (lf 128654538801323)) (node (lf 1062962225558880396) (lf 131954818023496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 7231889363602151653384) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 774704903854850076) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 8412580088802280210486) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134423) (lf 128657088397396) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 7453367393773962166294) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870386419851410) (lf 8634031075386093895708) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356211759) (lf 1035937872303685690) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 1071978769453793374) (lf 3195149) (lf 3195149))) (node (node (lf 1843359) (lf 112156226453544) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 116561118134336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1130522264866586662) (lf 15638257831) (lf 15638257831)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 327691) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 7896161321232462676012) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 9150548943038434689100) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317913796814) (lf 1044942874816839688) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1450129) (lf 8412535038512355262492) (lf 1450129) (lf 1450129)) (node (lf 30239992635415) (lf 8412634131997808754742) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438565960) (lf 128657222615126) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058410315186360) (lf 909828290939273254) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1777849) (lf 8412724189696705167388) (lf 1777849) (lf 1777849)) (node (lf 1441187619047702576) (lf 116554273030202) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122609909481630) (lf 1130485979237498892) (lf 122609909481630) (lf 122609909481630)) (lf 3277079)) (node (node (lf 10699552943005631823907) (lf 1026943867054456872) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 126457663258818) (lf 8855464081656258527296) (lf 126457663258818) (lf 126457663258818)) (node (lf 136904835899593) (lf 138001058758704) (lf 136904835899593) (lf 136904835899593)) (lf 3359063))) (node (node (node (lf 221195) (lf 13690830855) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 8486511174787770613804) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8634112166567665778764) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107210014896) (lf 1044916486805815308) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46731190509573) (lf 8265006121918684200988) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 9150612004428334268512) (lf 16711885013) (lf 16711885013)) (node (lf 14020074998952721350716) (lf 7453340383171314171946) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10604470418) (lf 954857684640038952) (lf 10604470418) (lf 10604470418)) (node (lf 14161584323) (lf 1053965465221333050) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130488178797658132) (lf 15504023779) (lf 15504023779)) (lf 3522857)) (node (node (lf 1876101) (lf 7379517379178834346028) (lf 1876101) (lf 1876101)) (node (lf 1044953874296242312) (lf 9150503904843137646664) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 58830516477995) (lf 1130514569895690302) (lf 58830516477995) (lf 58830516477995)) (lf 3490145))) (node (node (node (lf 918820095555379332) (lf 774704900767809564) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62126769446953) (lf 131952938975276) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573217476) (lf 1053958868151517268) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 109961632350236) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 136354743648356) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 909831590682116158) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 918839882200645672) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 9150485886046581620800) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638241507) (lf 138004279771158) (lf 15638241507) (lf 15638241507)) (lf 3359035)) (node (node (lf 26940786663433) (lf 1080958476085575724) (lf 26940786663433) (lf 26940786663433)) (node (lf 128656686547147) (lf 1026930672914874440) (lf 128656686547147) (lf 128656686547147)) (node (lf 7315742797) (lf 5460866824533992112136) (lf 7315742797) (lf 7315742797)) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p35149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84484bc097205a1d8a3b0c8250ec14036173900ca0831b3c7d28db0a03b1b3c0dc901d2082274a847c2690d9e087c1118225036e4072842c8150ea941fe0848d70a0c702bc0558d1e8e2b205438a4701809e07fc83f42cf859e3534831908f20321b8c37086cf1ade1c040bb81791b06409c0af9039014609a401190331a86198c6ca84030452193c6ce85dd14ed418e367805f00c2360c6ca818f20c51c066a68d6f210a013480c842d04a2025c39587010e7a0d2419882b9021140c63679030a12b3e946ce5093834e14ea848c04d012e4144088508f815e423609d8d26a10b03040639084a11702cc04b5089906e1dfa843c35d084942168128d82a107028419c47738ec61dcc14150818d9e2be283fc02d00a541f6343867b0312409c16f8338a0f7209c38f5001a0020a0a7afc2b9200d203e33c86df1ebe203a83cd0711aad405e2bc8679202e1f8a83bc04100f941d6030804f0372419410887538ea6209c3b1504da09a1d52839c04f20c941c621d905ca0df1c9c412871ca0db010c040506b806e01f2834c72b012d419e0db8222a0cb06e40f5506382be09a4830c0210445417e1348222a0b30ae482c8330a0bb128c29f5059869236fa81fcfa51b8d002e03082290156002a6a6d03f206640548218d4d1b5541567d28d8e9a9b415480c903f208640cc82c8d4ca0b7014c0018108850b0a1404b4777885a1dda82cc22920af1b8c37086630c9e29fa3b9c8270ee541566df904384da0b347f8503f84da07048218189207d1c163828096a0a7205439e50518e7a413640a872a8e0b1c14396503f84da02dc81f9019066a0ce4052833b05aa40e48268225209e41446df8d75009a109c3bbc2510166025c32782858e5e0a14383c7070eed41466ba81791b111bf637e8d91030235b237ec17902fa35f2005c2510d9e0a0480187710016013437e8d710ec23e9410885dd1af1413e02f80611b0941363439049056d412e6c381791ae541260b88ffaa08f209439c504580a63ffe04b8fff0e21410e16681f6a08308344bd503f8d9e0724111503d868e0b34198503785720cec81b47058e0a1cfc084501d849a013c04b90030e560cec38083310eaa0ae40f44751a03a1d4281dc179021140e60b5815aa06f0a047cf81e8a06b20943a850338dc61b3c123903184d240be0e18222a05b209c394502b8312098c1a58334a053026414b502783120d2419a5025831e057a811c73f10021d5a810c10900a6407e39c901d904a1c4280dc8270e69406680c82f11bb5406619882e71bb5405e41b880ea02b1b3c7d350138e0e1d62808c13b1a6d1fe641687f8a01f1d6404b87070e5d0b3e167900d86920cc2805c72120131c0439b80e0a00f06e40f4500581a2057a801c2812003025c3b88fff904a1c9a7fec6cf01660a043b886fd0e4e025c2148ff69ff700fc03e4ff98d9e10bc7fbcfa51be53fd604c809b06713fce1368ff1838207da7f7c26d101707040fc470b8e16202a199c43b0a7d0cc6199809f06613fb605083349fd70e2c3bec51b08fd1c3e387877c9fd3072c0e6868e9fcf16e435e470d8e1a20823c6c78d06813f9608d82de9fc71a6435a4fe1829205927decfbd0efd1c2640d87090f220cfa7efc2a7056d3f763548fdb85d21b027ecc6a90de60bb43604fbb8dde3eea7ebc1c5004d3f5613f8a6a9f93070c02081e0898f11742638fc89fa71e343bcc8370ef13f4617a82b69f9f170432e4fcd88ba13247e5c51d1f9303cc2404fc785e203e415b4fc58d4e13547e1c6f30f970bcc36047b9903a1ee23a4c7cb106e1d227e0c04503c13efe41b87ca9f7b20dc40b4fbb8b6a1af27dcc0bf052d3ede2e086bc8f7f20dc3df428d852a0a3405246538ca61bb27dac6831ec53ece134821a9f631b7c41787090fce15e27d7c26704393eb628d861f072e106a3eec81b103a1f727d5c695095a115c2374fa98036008c1d04fa7838609a410e4f8588763e127b5c3631ed53e1624b8f849f4b10d41b184029f471bc43624fa18de21bd42e64f9f8ea220943b84f9d90021cfa7cdc4351f330efc7cbc5950b3a1a3a7cac18b0a753e4e349857d1f231b7c3f3881d105d07160e281c70d1d3e3e21a83bc9f1b10dc2014f8b887e02927c4c51708413e1e33e8689094d3e160c585369f071bcc3624f818d4a1b0a7bfc42908a13df628b84249ef713843624f798c461bb27bbc09f03693dd63678b6c9ee717342e386a50d821b843474f7181ce3dbe0e980269edb09943234f6b886a0fea29ccd3109ea34d229ac539014214d27b4c46308ca3d927b3c6df067e20ac416878e9ecb077c0eb80269ec7147c3764f618a0a1b2c1f285ff09f21b7c3e58f5f906e20a27aec26b043d3d6e0e4821a9eb31a4435b85791eaf20643f2c82d0fc93d56119876d8dbe1db440688309ea7188c7a8c5170dd93d3e346867f031a063c16e4f4d8d9614141f284fc9e97140427d4f498de20bbc7a3c4e50d8132c606b815899133d1c64484af19613d1e25984b918e93d1634884bd0d751ae6348869d0d713d0e1898315142d239e473831111513d0622f8461004d3cfe36682a306320c2c1804f3d8a021b2c292845b09f13cee79d84b3096a2de279dcb77097a2e8279ccf39154e12f456c4f39896612d45554f3784f6181c1194f3583ca080235ac6910d693cce222844918a5) (ReplayFast.packedGroup 6 0x941128403200610c46f74983809609641608789015e21343c2805f030a05dc04f8a93130610cc88749838d9e3ff487e8225043d2136050809f0d9e192432285890c96267c0f6478584b206140bb809f20ce0c9e3aa88150f0a0c9a3c4c2c104b206140bb80a1009607fc4c191251b12361c1a790d9016221343c48d84a0ef0bfc549498383fe0b0404f8a9305fe44044b6834f154125b686c8daa801744e40818185013e062c84b91431b16017c00581ff1ba2370c1a79086801706148a18d8b2272040c343867b05c6027c0c590970a5625b46e8800b0d9e3e946ef84f51305002e0c28d8b00be42d40bb8099013e012c3678199069e441c057824d2132379c2199003044a087c6d6800b20ee353a84cc24d0142027c36786490c8a162432581eb133f3e7c143452b8206061404f852b0316267c83e8d8a933f017c295833b2272040c04f9097133e07fc83e908782ee026404f804b216a370c6f28297053e43641208657210e08946d68d4f1bce094c05484332131267e04f81030a56425c89c80a10dca1a1c33d86e30d9e450c171896d228a093412991071b5a088c87d80251a9e100c2108ddf081213d44cf5145a16a031c02f81770142012c36780b10856025c39387290e56209441388150e221bfc3a287a30eaa07ac2c48fa51bbe13d40a88161228a0d5c00383bf078e015a8a2c099009600641f580290056101403f8d4ea28303fc2424811905a204433c496da16a05dc025896d228207a24b6c0a1013e1b9437186cf049a094c6e18dad044643ec0128d4f080610846ef840912d9450e081809f20f945063ac87d70e8243a284bd07d1bc514ae19d913902060614343867b062e0b04171852b224a062c4b8805f04b205dc04c809f009607fc6e48df9052e0a7c86c82410cae08946da8d571bf606e417f80a9085a425c107512583163642295d0ad05822b9412c833b228206140bb809f00961b8c3678855228614942958af11f4a02c46c7809707ca1cac56288151f121d548929066a28721540c2817700961b9437186cf1f4a363c21783e5158a02c404b90910e56004c40a875503d24494210514195ca2a4c0a48197118144e60818185013e1a1c33d86cf1b0641f40c582e31b36368489c913f09ea425289fcae5227b0c645ad513b869e366289cc09f020641f46cd81851b0644e46ca82ff033a2c5289cc09f226f1b3c81751358c9219142cc8666a26716241e151319f4a4032897c7150ee93ffe7ff8058a25b0f441de50b5813e1b3c0db81b9216944ae1ad83bca25343646db5127a1b236e2892c185013e07fc1208d86a24701840319040a24309541258dc2a23f0b9c16e511da23a3e946f7511d8142027c3678431222237ea88dc5991b493586015802d1a8642946b0511984ba36e288bc6cf1f494456050809f22271b3c888c5a90c914086025905b0fae1d640f48013000a408282dc04b0e321d0482d4ff988663fe2826d04d03d9443e04b83270e5a20043c3510d8bba442e7d28ddea10f43646d680a10132027c37286e30d9e0a7c12086571bce17746ef83ff210e100a884c6cf085e3e946bc51079b860b046b950ab84c642aa882d0ad161d40b600c8097205a1bfa881c7d70ecd4406367902f1b511e260dc83270d9e1e143c488150fae1d5439781ef012e16242198ff921ff099432450fda1fa364a86cc1c321b143f617f8db88f3b20543ce50fb8d9e08f410f50f98cae1912837d06f012d43de132865ca1eb1cd407050f39b520bfc6e150f1a1960d12877c0b9052d436636790d8a1db012c054806b00aa43ae38a8720a1d3031c08450e78a02116c29284faa1cb149467050e3831e43861318334a1bf08043ae881ea1bb0c4413b8344a1a7434c3bf8687030a056c0b482e7056d436e1308296a1b3097c11150d78d9e43223c0c82d0f0143563d9878b0e49090605c8241052d434e3bf82e71b11434605c824120ed433e8158d86a197206c3c850c98392099c11150c784c207da85bc6b721631b7c40c882d10551d76406875c8eff1dfc85690b1218e42da09ac13506a942de3bf90ad21620bc46c4470d8e1a1ef2840c2611fe11f763ee85448eff1dfc7ba50578d0e415a167c2cf1b2d34662cf81fc8f9b20b43e6477f8efe1b3c5e482f10d0e42dc6e8477f8d8e0cec18583311a32374484082a306061dfc41b881721920bd486550cd84fe0cfa865c6cf1a19432634e86b68f1b1dfc41b878ca18f0614862c1a502b5206e40e881aa1871cbc04b50c19b1640146bb50bf81b60ada85ecd75217740146c447b7905a1eda85cc0f1056d42de15b909d1b1142d61118daca15b0cec8568f74a1631b3c85850b38c9e2daa858d0ad161d419e02786cf200e07a48338d84a15f0d1c6c450ad8d9e420418c8bc8a1531b3c85450ab831e0ce2854c221043e008404f815ea00b063480250a7805600b46a78d65214b032c0b6815ca09302dc82447358e6a209c3895057a13a0ada806cd850bba363a142c285203209cc82b4285a01a1a1c33d827103120ce414282df12d236640ff81271a5914e629c8d24850b09c40c48339201a405436782d50b52190432481f90c96109c21f8021204a413c37e833905aa0cd419d8d75009a36ac12580b30509428e37086e30d9e10fc3338644a14310fc29d509f816a41aa84ec0cb2049426e04c8ffaa133)) (q (ReplayFast.packedGroup 6 0xbfc0dc8212828f13b46d08df91bf610c402f817b0096097404b872d10021e1c27784f71a3a1b1c0a38dc903fe43a432682fd06520c947ba82c305760cf42ec880e85fb193402f817b04ba0bf417d81bd0b1a162c40750e984ba1b3c80090b5844a0f8e0e18220828f1ca441386ff0e4e209438e84ed00be012c367825f21f6087c1118d57044a06dc01584f300d60f8c0a380189bcf06cc5b14d19813a0a7a167c2cf1b3113b63678fa509d925ae80c8de68bb715cc0f044f3805601ba0dec0970e5e1f5c401872b102a1d5442681ed0c5a06f4161864d101d13b66fc84f509da13cc7fc817d00be012c05885db0492025c39688010f0e34646d8896b1bbe09b41318d9d1b8e346e0ff901c92d713d46f986e10dc60bfc68d826112d5346e27a90b51be534667fc805f02fa02c40258249012e1cbc3eb88031be6346c36386e10dc609a486b825f1bbe36743318dc70c9e07fc3158b6f0c5a400417e82fb0b1a162c300880e8bb713d40588df91be613b42798ff902fa017c005804b1a3244dc6d88257012e1ca4395872d104e205440087630e7a1d543c385db228e377c19c82b921d1451e6f986e10dc60bfc05280bf12d7198c6e3864f16dd176e12b800b1b3a176c6ef8339066a0ae48ac45db9b3a06e412b8d1b02fa017c36382ff041e084c19283290c020c442ed896a9a3313d40588df91be63fe40be805f0016012c04e91371b62095c04b872b0e5a205440087550f0e34648a38339066a0ae48ac8d9d059a374a8acc04b200e07fc6e983471b8d346627a8df304ae05f437086e305fe0c94194833b057242d48ac8d190cb945665b7864f053e371a85ac2ff02fa095c19484f51b3a0b048a690278252374a6fcc6cf1f4a42d46f784ef09ee3474813805f00961b1c36780b1085237e4051824904ca09bc138826b1b9236846f18db503fe06e40bd884d012e1624394872b0c7e209c40a864b0ec61d548008213200e08ac11385df12d537e621e8df89f3f07fc1438f9f200d37e63678649216a16646fc5153868e3752874c2d521d245328a8c0af0152352a85ad15104e2451c8a8826f04ca092405184ed09e613d40be902700be1b3c85a8fa522a50af615e8096a2ab20943d6844ea2a7012c36386cf1a36371c6ce80b1085606e40ff8097109a1c9c394872b0b12209441388150c7e1dc43b187550c960a0c10981e90c02089c2ad896aa16b454413590b4a2a3002c37286e10dc61b3c8a8843907fe100c05286450c92009400f835d22aa10928a8c4f50d9e10f432485991be1450e0018054a04f450c813827122a2378a813d1511bc6409c6ea5143a286454c1389146a2a71b8c367915308720ffc372840306ba109400f802500161b843228649014a455603980b90cce16bc0f05153a28613d46ef8271204e374a8a8c6cf05fe40bc6da51438d9e0bfc8179144a24b09ac11180250872100a88ec26b044540be135902e857b1cac38a8056801702c400580a1013e1b3c15e8fa52226449215ec1850016435c82781770142027c02582bd030e06240c59149223a025c394872d104e20043a287630f461f54889915302a245448a151538d9e3e948aa9153222a031c0aa82ff22af1e246ef51539b02454c6f351558d8e1b3c68b8dad208235c46da8db9018e055466a830f0919454e06382ff02a945460a88153018e0bfc6bb514f800e015288acd771af20b141f8473185fe2d6a2e9c731012d0af60c2800b21ae413c0bb80a1013e012c36781870312062c8a39149228a447417f80970e521cb441388010e8a1e1c88a8fa52296453415e80c7029d0af617f86c70a0e123c6f78d1b09e63dd419283290ba6176c18982bc891f0bfc367848ea29b35f427a8d78a29737ec27a8ff6a293452412a82572226379a8a4d0d71b5a444c88c5139a23244e288ec0a1013e1b3c8898ff922393fde3678ff6a22b445400551478d9e378c7d284f51bbd451682084f51b69450e0638d70a27336b412b8de6a263028404c86e50dc61b3c03e8083003e010c201841aa24b002c86b8185201b434c8068d9287e317741f8511984aa4462887c2b903ed442624490f9818e042a81ed03d1ba9174638a87b0891f17745b642c584aa0bfc00a801702aa0fa410942bd858a0af4407448d818e13d42ec85d102aa0544296853105fa1434247848d101d42d627a9040a133167c0fc509784f209ec4c550878e4e025a833d121049e36b2005c1870015403e7d284291bdd3ff6367842f20a935fe2cc8dcc933f267c12d825d1b35267e6d382591bcd260e86c913092d70b0c15d880e864f17745ab400b8016027c3678327205e35c2426d00f03d50c9e005818b1afa44246b78327030a35b402f81770142027c02586cf04a621346c086490b1225ac0f587590fae1cbc058809692d707fc6b987851afd2136005818b1afa06146b686cf222e35e427a87898bba33523c2c0a1013e1b3c87c452b8852025a193c09f0d9e06dc0dc82231ae1002e343867b020644e4295800b062e0b0417187890f0a21344b580a90582096404f804b0d9e2a4c17f832703d206dc11191011a8e43440cc8aa0864f05dc193496b82ee0b0412c87892041213689c852b00160b0408186870cf60c5c17187890f0a096402580af109a260c0c58dfb00be09644cf8db505fe25aa4cfc1770142027c3678223043e) (ReplayFast.packedGroup 6 0x51c0dd83cf12da1cc439688010faa1ca441387a302f6051c02f8ffe92db0f1c02f817b0096025c39688010faa1ca44138745028e0d5c00a83bd02aa122417f82c30a6225b46fa81311af906ee39488270e8a1c9c412871102f6051c02f804b12f206ec17f8789a28605520ddc6cf1f4a1cb440087d50e52209c3d1817b028e017c0dd852d180e150c86c90411b660fac1e884071b5d0bf60a3800b0d9e09943228fa50cae1e2417e8d590e6236526acc17b028e017c005804b04b2025c39488270f4637c41f584091ab202e40524da58096025c39388250e22015c002884c85fb0bf46d247898d9e087c14980a485fb05ec02f804b04b2025c39488271be21d143b182c52251005e0a3805f00961b3c0518427002e378c0be8fa5087a377c4cf896b012e1c9c3948825104e1c743d18ddd000e0bf43c48dac85fb1b3c17e821f1a9e0894204806e9bbb0fc41f58dad08120bf46a74b4d8d9e3e946ef814700be1b943718357002a0d640a88ddd02c237941e985850092434421083a2802f109c0a3805f00961b3c0bd843d133e025c394872d104e20043d187d51f4a2d3400b87311fff1b9437181bb0a5a110c1f58c4b20820bf421041bb9bde36d41f582fd0812355a00bc04b028e10f4213805f02f6267c04b8729104e1d1439688010faa1b3c7d281bb169a0f3c1e3872b102a1d541ab8015002e055417f8fff09120f042c481ef063225b41a78bae9fff05ec21382c30a6235f40958df49a2b1ca441387630e8a05ec02f8ff7224e0b147ff41bb82f6109c02f86c70d9e34546d08d9d1b4e2d6c66a852d05f6150c24681ba969b1b3c39388250f5a109c0a386e10dc625e45a68fff19aa301c1d98ccf0d3e156c3138cd7089e19742de85c10bfe33347ac8cd89fff1ca441387a30e8a05ec213809d028e017c7fb912707d60bfc20284070812054c6f58d5b02c2367e021807e969b1b3c7d2872d10021f5439488270f46051c6cf912705fe2c6c1d88b4c9b3f05ec21380a3028e017c29891371bde0fc46da49798e4e209438884f6837735bc0958d9e828f02c48a381bb028e34744b5842d12f235346e1825122bd25e60a38261205606ec8a381471a3a25ac216914922bd051e0a3800b228e14ec2a0853f091206ec37086e31ffe25ac21691612056198c8899071092e41f413490590c9e40740bc814b1ade07fc4bc501d8c9e10b402f804b012e1c9c3958825102a1eb439e845305020f3c0ff901d1b65416602f8145209635cc0639059212145864cf915f828e002c8a3853f091206ec02f804b22bb41c46bb80c702f2456e04b905102153ffe8a386e10dc61b3c8a98fff049244d27ffc1bb228e454c36791591ffe3e942148ddea2b31b8437186cf04e244d27ffc1470016451c29f81bb00be012c6cd8dc303fe41c424b8d771bc205e41e78ffea2a7002c194433d8dc21b8c367833ca29f1b3c20151478876051a889c25104b6365a884d0d91b6106ee05881baa1f70b042ee8a909be709840524d118dc21b8c367842d067a3fda0ddd117037506f61e5844c837706ec17f8147001606f42138d1120e243ec68e842d1be543ee6bc83170d0e19ec6ce82e321f30b045494d11885206f60dd825502f6051c02f800b0096025c39588150e7a34442479071087606f46bc4d118376095402f817b0096025c39588150e7a051c005843b0a7e12246fc90f90502344416190711af143e6367826f0c9243ec2cd90a29bf3002c21d853f0912012c87c8df8a1f709848894d11828e002c21d853b0a8214fc24481bb04aa017c0bd804b012e1cac40a873d0e52209c3b18727104a1eb417f86cf050206e410983e5058637e46888f750c7e192c7bf4f758096162442681ff1afd34461328d109bf341c46c042c382f6017c1614d118096025c39388250f5a002c21d853b0a8214fc3678f7f089a192c1e78645092e37da27bc04b229d13be2a08452867b09bc32286490b36199a0ddd1171eea10b47ba825d02f6051c02f800b0096025c39588150e7a06ec86b9071087606f46b841bb9eea097402f817b0096025c39588150e7a051c005903121b20a040dd9071087637e46bc41bb828e05ec12e805f0096025c39588150e7a0a0427b84ef03750a06005804b20e210ec6b781bda21214fa0ddc25d0096025c39588150eaa1cf439388250ee20c5c00586870cf61b1c3679137014614fc244907105c643a40ff81c3044208941408283067a42b4313884d03da06ec1608d11037943a60259107021e35ca81ec43b064940c612e805f02f6002c6ca9071087637e46b84f75828e13b46f984291b72435c6d38317133e05ec02f800b20e210ec6c08df98a7e031c1608489212113b621f84ed1a3b09bc88944ed801610fc0bd84ed0bb241c42c58d951b5235c43c3c1ff0c9b0b0481045d9849e09646cb458d887e14fc244817b00be41c42c58d95058635c22c5c6e10dc61b3c135913489db10fc194c265064b02fc05242c3818e0b0484841478d9e3e946fc84ed1bf637bc0a380af015237246ab902b1bc60b0c17ec25f21f5051e6fc84ed1bf637bc0a38de3206236d42ee82fd1b4240f46a642fd89da1b3c17e8dc903fe274a17ec00b04c6454c19a41479bf213b46fd814721ae0b0e2478db4828f37e42768dfb0862017c0bd804b04ba025c39488270ec636840a38db50bba))) (q (q (ReplayFast.packedGroup 6 0x1d5c07181ef08da16246f583bf07a637f26eec25f0016057c0609005002e434c02583f10f1237348208d9d1af206e41608a930212083439f89ef10020a2c3ab8afb0c4e07ba6e6c00b02be0304802801721a6012c03184310bba36546b882c102121cfc400872d012e02a481c8d468f13005c1f8800b02be0304802804b1b7237ec68b80611ff21cfc400872d0f12025a6e2c62713ad36ce86c8dae8f1302a43c44daf802e40324c1c0a309ee002c3678daf1306057c01081f91f4a435c00b90d30b3e36dc6fe85dd1be136be00b843b07e213dc4cf80b10146002c3678983200a057c01080c104463e9468ac427002e434c0258d1500c2025c39588150e7a345c2ee8d9d0f4635e268bc04b1b021e8c6d34d15884e028c02584ed1b2a35c403182c1012e414483f4983802e434c36789831b252d660bf8d811af226ee2ee8d708f470b040844789a072356a296c2591b2913de21e9152891b005c00586cf1b1612346d644ed802e002c3678d8f1b621236830815e87e305fc0c18d7d200a364200bc0b1002d0c9e09482e285fb10b480c42fb80963e7a167cdc7085e37220a9d13f175d051e11082252001005e00b814700161a1c33d86cf02a6109c216842905fa3fdc68891591f4a41c46ef8d9d09da0b8c6bc82c585fe0b0454541558d9e40fa0a9c017028e1b8437181530cc605546a69019058a193c4dd81ff059d0b1600b815302aa353480c8d150dc21b8c331805f028a002c02582c5012e05f482590711b910b1639488270f460b146d4826922010b163678fa51b8e051c02f85dd07e20fbc6688359088a37146e683d31801055600b86e10dc6054c3318147091a345c0a9815521ae44e402f804b028e005c37086e30cc61234193817b012e1ca441387a30ec61d1439388250e220514162415585f6002c0aa8153091a005c37086e30cc6051c6f28153091a005c37086e30cc6051c68b8153133e017c02580970e4e2094388848d05f63fdc6d381ff09ee015c1e383cf079637dc6f5835b077a122424d82c31b0113de02f804b012e1ca441387a30e8a051c01480070006001401583eb02a21e246ad840502c2089404242fb891a005c37086e302a6198c0a3852d21ae44e4193817b05f50c9e367896b1b5a193c7d28dee85f7017c02580970e5a20043ea8729104e1e8c3b187450e4e209438890d7002e1b8437181530cc6051c0a2843b064e0bec162cff71b7243f416284f71bb914b621d8d590d9e051c0a980170dc21b8c331848d1f4a267c051805f009614b44b58d9b1bbe193c0ff8cd120021774112821f1b5914b60a38153002e1b84371866301461b3c2968223043e06dc11287891a2e369a3c4c05f0096025c39588150eaa051c0ff9003227a07a2296c05f0096025c39488270f461d8c3a28727104a1c4400b86e10dc6054c3318147028a345c7fb8db921fa0b143c484f796b211141f5448d802e1b8437181530cc6051c02f804b0d9e370c6e78db302f63e9412e90d71b8e025c6cb872b102a1cf4246852d1b9236bc27b452d801614fc251848921d113de0bd805f0096097404b872f0fae200c39688010faa1ca441387a30e4e209438881470a5a18b4224844709ee0faa246c017040e12326d7ccd50c4e335a0a9c153002e10f48ac4153802e054c21e833c82a7002c21e815302ab05ec0bc8d5920ba35da0a9cdf9087a005c0a3805f00961b3c0aa8d9b1f4a162c0ff824d1bbe36b404b81b90e523dd441386490c7e1d143d1809b0c96400411282291a9e0104040807d080a05841f7820d02a505560a38731002e1b8437181550cce37e4127843d0b1637d42cc83c707960efc1ad8dae82ab017c0258df9049e025c39488270f461d8c3a28727104a1c4421e8017028e1b3c31f8fff05fe37740aa8b59002a004c2228f7507d642527ffc43d0d9e18fc322826b0b3236da6fcc017028e10f42c58db28f13051c02f804b0f1137d602f804b012e1cac40a87550e52209c3a28727104a1dc438881470d9e36546d681ff1b4a015c2c48003000a18fc0aa81e90c960c641434def9bbe17746684de59a2e25aa6eec14700be012c0aa8b590006004c02b8279041d36ce8798b5a9a2f193c66b4d15933e444c80c448d8146440200bc017091a109c21684291a3a3fda193c6cf1b6a37ec7d282ff064e37ba246c48d002e09840058324891b40ac246843b1ab1123600b90d7087a051c367848d1b5a25ac7d29156891b005c86b843d2272017c02580970e5a20043ea8729104e1d140a38d1505f61cc421d8db485f7435c02f86c70d9e2d6c66a852d05fe0bec2a190411a2e12346d9812b1ae135660bd817d1bc52d361468644802f40ac00b496da09a025a194c253200d06ee1608ae4802f005c213842d0852454c7fb40178376005c02f800b009610ec29f91530912267c8ae4281904e1e8a0ddc00b0376109c216842906523fda0ddc17b002e051c02f800b00961b3c0dd853f09120ca44cf80970e521cac41388150e8a1d8c3d1873d1bf20a047d29071058644544b6903092f3097c05241bb8876005e0a3805f00961b3c00b82fd0376378c0be8fa51bbe25e44cf896b012e1ca441387450f462d346ee49798d9e099432286571bc90bf6367842b201d06ee00b814700160bf44cf81bb16b60bfc6ca896d84be0c920ddc6cf1f4a017c0bd804b012e) (ReplayFast.packedGroup 6 0x5540a3400b828e005c005826d06720b3482b8147002e002c136833905aa435c17e86fd1b5e40ac19e40178d9e3e940a3800b0d9e024c0af802120be024c00583f1028e005c86982fb20320b3c81c9033050a12342ee82291aa91236005815f0182056c0b08147213a0fc417e80891ac61ce401690f485f7051c802827120f9024e1f882fd0112024c0a380170016012c3678d831b0e07fc17d901504d2088c1128335067206dc81b42fb802e0bf40448093028e002c3678daf1b0a09c419a833906760ae417d864b087a19120aac1551a990bf688b80b1028e0bf4005826d066a435c24690c5028e002c19a80170d9e36bc6c2824b1b0e10f45a6448d828e0bf4005826d066a012c246815b02be03040d480a5084e13dc04b806100c613b227bc147001609b419c82b900961cac40a873d0212051c005826d06720b3400b90bc891b051c17e800b04da0ce416680171b110bf60a386870cf60bf424690051306438c855834705bd12360578147002e433a17ec14705fa0924246900520f912360a3800b04920cd400b8d83049a42bc6c342fd891a051c17e848d084e051c1f89158891b12340a384f704d214ac03080631b6114ae00b90d307e2051c24684f704d209c416790190096025c39388250e221ce42ee8d1b1b3913de802907d028d12361f880171b0e363c6c1842903fe005c6c78063028e002c0258097211e1cac6d78d85102a09c43aa8f5f06710fc60a3801700161a1c33d8263066a0ce41a390bb05bd051e36781472216005c0a390c11b16002c0af80c1004212344c190d300c60fc46cd90d71b5a13dc2ee896b04de162c29581811bc60cf621f833c8a57012c29580968b17109c68e452b80961cac40a873d221e04221f8c063002e051c6c5800b02be032c6b2815b02c212344c190a71b861c0438988270e3e40e46a7840900d9051e3678fa5028d089e327844e82ab10e419e4147802e434c113814721ae36bc8028b59044e051c86b8daf0016057c06580c1004600842468983200a446402581551af2359c6d8802d00c20fc404b84271a210fc602587270e56209440a87110e7a01540858109078e122415c83f082ab089c0a390d71b5e002c0af80cb0182008c010848d1306401488c804b00c614ac00b90d321ae13ac02587270e56209440a87110e7a05542ee8d6320fe00b415c805502160f1c24483f183ee0aee05183bc82ab1cac40a873d0e4e2094388804b1ad600b402a810b078e12246fe859f0781051e113848d002e002c4cf814702b605541f8843b212505562468227133e051c4c1900505761e1c0aa42bb844e267c2468147200a260c005815f0042030415d86870cf60b8c2c5842921520894031800b02be03040ad81611306401402580970e4e1cac41288150e3a1cf468b85d70bbe3584035823f1a85177e031804b012e1cac40a87550e4e20943b8871d044a005c86981ff0506400c313913f109a07b41f28005058201bc11f8d3e8baf012c6b987a31b2d162e005815f01960304011815b02c240146e68ddf0f11051e00b800b1b2636bc6c38d8f1b06018c218814709e305fc1f890711ad9051e0ff80af002e434c02586cf012e1c9c3958825102a1c443aa84f11ada0b044b681e90c4e06dc0a344f183fe02bc00b84f101921c046af44f1802e012c0298029005e070c013835b1b1913ae4dd8d80859f371c6d485dd1b9d0aee36780a304463452113c48d087a0cf421e848d002e002c113900502b6057c0b080cb09e209ac15d808d02fe0fc46b98d5d1ae214fc24b802d207235ec69f8229079e43b215dc48d087a089c802800b1306057c278826b0182176402582bb0a7e12241678d951ade3674030810b0e7e2004396852a859f10f4005848d044e057c278826b0046006c01086e10dc61b3c167863f077e199c2de9039048e0782167c43d00160aec29f8489091a089c802898302be13c413580c10bb2012c2c482cf03fe13ac832806103721d647ba87d70e8210a46bc82c102210b3e2468d7e8577123421e8227200a002c0af80230576446c2c542bb891a10f411390050016260c0af84f104d6030401185d9057607fc275858b059e19346bc458b8d9e18fc33d86e10dc61a141df83c5094e0f5c33342cf8372018402585891eea419421787591afa1f5c160905a857712346e391071ae60b3c0319091057612241e244f18dc21b8c367913489d719346b842bb9b520b3c0dc8f74844f176400b800b1b0e363c6c180af03fe089c29f84a31ada05fc3264227802e162c6c281b921a6175c2ef80631b0e07fc0578d1300961b1c36783f11b223ff442680971eea1cac31f88150c961d548009007044e083435082bb16b613c4275880e8f0f36743c38d789307002c81c91508e73002c0af80cb1b52358c3808d9489ef44848338da8891b005c86986cf09ee1ce44b5910d0e72123412f8dac8e73002c4c1873904c20c9239cc6cf1f4a1ce26d9c02302bd1ce627b899f1306005c869800b00961a1c33d8db3200a056c0af832505c6058401180c10196097c6ee853f0912377c6f285dd1b3a35e46b381b9092e0b040168ded021a1ce439f882510021ccc3ab80e303de11b42c48de9077e0f4c6f84de5a00a36c46b8817f1b99377e005853f009636046b58db91b4e05fc160802d0372125c68b8df70e721cfc41288010e66)) (q (ReplayFast.packedGroup 6 0x5c80286870cf606ec16e90808377024c17390808127005c80286870cf60b8c0058093030a056c0b49039028a1dfc8028687059e0ada0a9c1bb02a5025e04b8d7485ab002c69642cf869e04ec0a9800b0dca1b8c6938d311a460b041f2842115890b0e6d585dd1bb506ee1f28ac4812f0b046cc4029812e455439340178052435c00b82c32019005e00b8dd10376005e16782fd00521a1c33d832705f604ec09382dd002e0b546ed401784de1a1c33d82dd02a607f42cd90a3002d0bee19382fd05f50c9e17e802921ae0b0c0058d2b1a621b843718d370cc60c9a16ac2d51ba50bf601482fd059e0f9c0058d31091e34da17ec00b09d600a416782fd07cf04ec1f3448d830e02921f3c6870cf6420409382dc85fb0bfc17e82610482002c1a78d2c85fb002c05f86e50dc6347c2108409165a14e40c5843f1be50b3e014800b21ae34a409d8daa858b07040f042c3887a3472014c0291b12002c09d8d24805300a41f341bb801604ec697412d84d61922033c03b00b500a600584eb00ce00a437086e30376198c0c585d902f6017c343867b025a0b14167848d05b60bf416190ad1b320f9402780b30c9e13c439388250f5a3dfc2a084f7887614ea246c00b211a00a403386e10dc6198c16282cf0276002c343867b0c9e04a41718d2305822bea167c2cf1b7d0b5636782ff05a90b161628dda825b1b840bd805f06760d54162812d059e04ec00586cf1a4e013c85a8776825b1b841aa82c50dc6198c096813b064f002c3678d2905fe177485941bb8376002c27541bb837600a40058327091a34d2193c6870cf613d417e832702a506ee370802906aa04ec17281ba87e333543138cce837704a40dd42cf801604ec69542c580164042161c64f179904b636782cf21e62db2033c06704d644da033c6870cf6019c0968d9d1b62061c17183f11af104b636780670142027c3228649013200a437086e3030e062c09682c309ee0b12161c099001634a42958db6825b00a4161812d058914ae01b84ec89ef00dc33384ed8b6e016a033c00b00ce13ae698813b1ba5123609d8dd485f71b8409d8354858736d427a82fd001604ec694420f8e5a025a033c02900ce083c09d8d98841f00a403385d902f6017c02782fb087e14ec161848d05fe06e4276822509d6083c3b387d70e5e13c6214908a89db02ec0d3906a89d704ec6df448d8bb236a4059848c858710fc29f84890a46176437286e3048e1084275842909da352c05982c320f234fa276c42905fe02b420482c313ea08a40938d7289d717646d48d4701561236214858c85f7013c2ec817b025a0bec17f81b9091a10a405d805f1b9202cc04b8729104e1d143b1820f044a41ac82481611ad203140a742fb891a36d2096c6e50dc6091c210812d05fe0bec6ab848d89ea04ec17ec6870cf61b8416d835502a50bee20489f5165a08a427a8dc8825b351c6da84f505f5019e2ec817b00be002c6938d291a56013c059842905fe06e404b8729104e1d143b1820f044a08a468f8041209202dc690807d018a05840a740298052019c6c5812d21b24032096d0d91b1e10a404f80a10d9e19242c480631b06002c6928177025a02b417e8d40825b36140dc8259009e002c69280970e56362440a8755025a07bc1608d6c80cf019c1f342fd832e00dc04c86e50dc60bf21f3c00b0125019e343867b00ce36741f382e31af20b0483b910887cf409c033c0290316019a16ac5dd2209019e343867b09da0b8c03390d905a906ee0058d271a4614e40dd42d585aa0bfc1f3848c85ab36546b882c105a912363678a91151617748a5406780521e140338df087e30b0483b4067a1b200a40c5806685fb0fc403f40678d0e19ec27682e30052028400586e50dc61a1417e848d02a614e48a2806705fe13ac20d83d506b604f425383bc891b0284367809f0c8a0664148913085fb1b9437182fd084213c417f84eb00ce0b0424644f19b2a351c8a2840905822aea276c187005113ae3678a9115160f94543448da276054a1f4c3db00b500a686c802885fb1b8c3728421229a34fc17dc40918950556837806e805300a40aa84f11b1505560bd81791ab241c46bb4029a09e002c17d8155201a0bf401480939a5e04ec6e840298d0e19ec17182ff0052367487c8d7880531a1c33d82e301260bfc24680bd005213b4160848f1b010f9e398806789ea45341608da080530bfc367884b15162a441f384f509d617741f480c71b4e37ec21d81b90a7e122416181110e7e1cf440088150e061d943a38019041e053c0148067044a058403e8d5a89db123c6d3448d80161b3c6938d2321f634da17ec155201a1a1c33d82fb05c6024c6d68db11b2a35c46dc82c108620b5421d853f09120b0c21d853b001634a405e86e50dc602b46a3803705fa0fc620d833d87aa016a17ec037017a069c03f42d5a28a2b920aac00b04ca055413282fb05aa10f481e826505fa0b16343867b05c6002c6938d231a5e14e416242fb85f60cf4806812700161b3c6978d311a6e0bfc2ee8b5720e214e219ec26500160cf40aac1551a490cf617d843d20e20994005833d05fa14e219ec26500162d6c17f8d2f05fb02f405242fb8016049c69442d584ca002c6948155817a051e21e80a48127024c12a82531b35024e2968dac802f374c27a8dd48017051c815800b002e) (q (ReplayFast.packedGroup 6 0x36ac07c8dad061e36bc5a580db0dba1b6c0ed8db70d4e2d4a6dbcdb116ce1eec3aa8db58aae15e26d8c457095611c26d7cdad061e379a6d6c6811b5236ac469868101f236a449286811b521aa4353869712660c3422b88ad1182076c15189490daf1b6c36b86d50aae405a6d5c6a50d0236ac1878da9129536ae3528b689b530bd485c4da78a2a1bb26d0c5151a85367628a847e9b371aa42dd86ef0d7d365e06581569b2b1a047e84d938c221bb26c8c363077d0ea637786ec873f0e7c00f83a89b1f010c20b8d8d86ba0e826c5c7670e51362637886ec9b0f14042a24d858f6e1f942bb867308dd360e2de85869b030e5c2424d7f8d5e0b726bec3911af711742414d798722121a6bbc6f90aa535d622e84809ae71abc08d82dc9ae31bd43764d6f8ac2177a6b6c74d0e5135ae357811b0992129a6b4c7671acf208435a4d658f7211c26b1c2690669358637b86ec9abf03f424245658aca158c0134d4f8a1a353a6aec4b908de0db42124d418a0635026add0cb068106ae0d5819b0149356685886b49aaf070c10e4d4f80be01746a6c31302cd352e36387cf8f9e206c35a4d438df21bb26a0c45909f934fe05b80a49a6f0d6c8964cb187fe100c1ae8f7c8a6f10ec0c2849d196206ac29b4d35a08e1c72699c5670bbd102e055840b00660552698c03700fd34be0c680d102ad34b631184229a5703540ab4d299f063e8c0da4d27819606140b481569a4b078415482b69a4702b4019841100dd20d630988348b4b065429e448f8ade123a2d0c5a10b4a1a3a690c51d0dd9347e1b383650d1d347628b841a8ea31d440f54d1ba046042268bc35f07410d4e1a986ec9a2b098c05f834b052d344e22c84f89a2310b478a859916b30f4c1df4b5780560f2c2088055169b43ac036465984ca0a7430d86590dd92a4630a85f495173f4c19f49bb8ac2161a4cfc265052d1d8613286570535084e12b906882f70bfc12a80930ec205ec009821282f70bfc0bd814e93070ae419b4747829e40243a3496d848617d434582b6906f065441b496b898a11747f548e78c660292426c35f0749212e21f8804906f09c47c548358ac217d2419c6110be920c621d83bc905f192c2e3482d882201b2415c51b090120a6085902303dd00667ce8018904f026c04c8334848b09143764825a1121c7a40ec35b0741205601283a290270f3c02c480f838a0782406c46d01c52016138864690071cc4315480186b60f123fec49f1f311fee244858907891fde38a80568fe710f41ad83be8f8b02bc1e787c48fdf1e1436f47e984e2051a3b9c24b0ee608423f3c6030e4d1f8613883348fbf0d6c1e983a48fb3185437647d79f2215da3eac71500b11f4e1ad83a486c31b7c3c2834086bf0d841af868e8f9305f43c447c58c9e10b422747c384e20cda3dec3db00cd0b8622c837108dd0b6616c868105c1055602e81548f67013c42647ab86c63e6a3d4c0f51ee106f605881bc8f4f017487644f380ba13ca3d1c25320e9015e025805680a7012c02940558096015202cc04b00b1179636485e48bc71b242f145e18d92178227cc6cb09f115ee349857a829f017c0a741e9809e07a2037c05d00dd0846030821082a3017c0a843ed80c60fb20f7c04f03dd07ae02781ea83db013c0f64111809a0442085c04d02150436026810c821f01340874109809a04221f5c06307d50fbe03183ee80db017403644738d2a11ca238c69508e1084e03082128d6f1a4435b43018d9a0c0227ec6cb09f913ee36584fa8f431b2c7a543098d9a0c22183c6cd060d0c16366830486071b3418146bb8d221aea237c69508dd1e7e7a188e68f370c4479b457d8d2615f22bbc6930aed15e634985788f2f20743e14795903a1f9a393c82d0e4d06fe41681be8f1720b43d34769905a1da23a5c82d0e951cde40a87368f1320948434787904a1e823c2c7970f291dbe3cb876e8ebf1e5c3af477f8fc21f7a3bbc7e10fa51dc63f087c48ecf1f843de47658fc21eaa3a6c7e10e991d8e40687f28eb320343d44755901a1fa23a7c8370fed1d1641b87ee8e871e2c402473f8f161f6239ec78b0f651ce63c5879e8e631f5c401472f90021f52396c8010f911bfe41386fe8dfb209c37e472b904e1e6a36fc8350dbd1ca641986de8e4f20ac36f471f90521b7a381c8310dbd1c0641786de8cf3204c33c460f8ff6183a37fc7fd0c1d06fe3a781be80331c0c00c46fd8dfe0062194c04f06511b8e063804d20751b1e36590e6898f147426345f78dde3eda2a6c54d1f0917c636785f08beb1b3c2fa45f38d9e17ca2f7c6cf0bed177e36785ee8bb30f8403545d78d4a3eea2c6c3631f1d162e0058d328a73002c698452d801634aa295c00b1a5113c60058d1e89d7002c697448f8ada009a1f3c6f91ea10c9e35386bc85fb1be47a942fb8c46106a167c18b0a7d0b0e374835482a70dfc20d40978e3a024e412874280d740ac00bc06b1ba6005c0358dd0802f005c802806b030a0514343867b05ba1dfc04990d702be00840fb826f0585024e00b81450d0e19ec802806b05ba1dfc370809306aa061481c86e50dc6025c210815280d7024c00b800b027634c46978063030a056c0b48161207240140058d2b1a46418c68f8d21049e01340bf8031059e01ac38f88270e5213c2167c00b044a08a48548d28837706440ad40938126) (ReplayFast.packedGroup 6 0x12ac5fb438f871e10928bccd5b0d7145de0c280a4a2eb0a4488c46df8c061b7a8b9c5fb19f545c61ba9050a2df206435a516d84d619828b5c4b118e52fee25b84b909562fea67bcd090c0633da8b4c4b31ab1429e05890a681cb00d40724dc38166370a297c42b0a5d3f4e2648fd2a29b02fc8a651418bfa4502249c69b09253f861878fe08dfb013c37e482d815a20b27c7c2631f1d459e37a8666a2cb186c3334b57815a2d5a3d3c02b0f4d409e28a9026a26b012489a43eb88520faa8b1c19102b142d628f90b4a0a317f46fc42f785ee41423e1c1950f8536c62848db087d302f41f444f3815213ca7bdc6f11ef5415602f86cf00c641528b0c15d00461b3c0ad80a10806063c00b4d6f8c2635ba883c597220d133637884cca2bf03c483b4f5b84ce3d6a8aec26b0149456e21d84971a6d456626b8552a2af206c35b47cf8d361f3c79e5155898a11fa8a9c60b1b69454613081fc81cb11b4072514d869e06d28a5c1c103f5452630185769bdb37b42f851478d1a0b7a332c1b90cc936be6d7830b061e23628a2c933061e2d4a482c5031209450e7898f210bba3b6a8a0c3791bf144fe89f91410c0a180c62b5141a27e33d43048c62a27f17ec2ff85fd18b144f652386071935124e257845709252416288850f120944ee28a84808d3f1a7c34d8d06a2731abc35683c0a26f30643138c1a8667127419948098c0615f440486509a6302d4698513584761614898c1c303c144b60c88d96a25302b421681549fc3141c7f051278d1e0d7c890c56b004d446e28484b92005446637b866287d70d6420383eaa22b166484e4faf83923eba889c0d702bd443e37782f50d7d443630a856d07ee177a885c2970c3a0a7a884c5190dea4302320c193066d18fe31f80a30c81441e33e86830d123fa413081f8a20b010c03e51018c1215da83ec6990aae41f435b50fd8c123d6287dc51b090943e60b58158a1e7140c22c846e9e3f206428184591e3d1c2638486baa1db0ae46d650eb868e0cda78fc7b708dd3c4678f8f110bba3b62874c1810211359e13d831106891dc624887711acd439e11f807c8dfb01840dc86fc85c71abc1714097806a025a871c62300f943662af8586a1af207c35d50d3841a3cfa867c70d0d75432e34d86b4a18f02bc0ff824d0f12374c388800300a543160dc87b2a0e7094c8394fd38d5e3f4a860c61d0dd9176684281ea8a73176429c4eb58a063ad285ec5590bfa15e285dc2590c9942de28d8d749b03117428d8d80a16b188c03d8424a16714748a04f9f82f23e7a857c6190b0d0bb635482ed20ad42b622b846ea15709fc1a2472b8e560dea80fc23b052d054680f810e812f02b40be816309ea20b404b8150a15324ac259893ea14f11343fbc7f70f61428e00f80251e82120a3d2c79d0f49427621e83bea12b167c4055093813a026c324508f882e42361ae83fa82a303140b18150a1173fa40fb5087809a0604861466584a607ba330c6610dce199283fc16d1b2d179e6ad86ba8997132c2a9436b8872179c1b583fca0fb20643f285768e931d240b350798d5e1a3a83ac60920e941de1738fdea0eb0dcc2bb50718312378a837c3751b09413e2af904e9b1b161c0248d8ca0d7188c03d8246a0cf0e0c1ca8026a0cb010c042506389ce171a830c7ed0ebe080282eceb31d7e177476348098f2a202282dc1e51d89416635290578de61afa828c6f309be1b023a8c75100ad1be628b86f90fb1413e2d98586a09b1344804504b8d4a1afa820c68d056d13362669008a07f1d9c237503d8a1e356233cc7670cf140ee30c86eca0730f9479e50378a3e1082818c6310cbd409e26b847ea0471a747ac501d8dd6091a261c515098635d280cc62d0e62430a80bc691216d3b7e2ac85789d6b11642384e99841a0f9476f8e9905823ad22f2c3e50bc91dee3c0877aa0231c3c411482582922094181500f8056015487584f2a01b1c3423850098d4e1b02803c70b0e0535966b287009b17362c23750038d221ad440c8fff8fca1c9c33785789ffb208c35b4ff984ce07240fc4ff7817e3fac0e090c70d5a098414b834b054e0adc09082dc9fd709844054fd38236117423f84a708762d627ddc1cf03a21a3a7dbc0610496430a5acc35b16b13e8e05f834f052d3e7e0638dd28a5f150c2974f9b880e10447424157831e055a7c7c0bf1f1706240524f85817e3dfe0c580a49eeb0f2c7854f71887a0f0a7afc25f04763d2e0e1821a9e87180c6da4f378ab23d6278ac57d1bfb3d5c35b4dfb86220d026fcc5590aed37de20484071cad37d63488df38d720c448584df1862209ec7b34def8ca21c2c40f4ded8bde18541fd4deb805610240364de989ea0faa0a7c179018e053a6f3c263052d379605884291ba5203601a880c9bc709a40524ddf9f4a3dac6eec6150be11cd61e6846d0e6a01526edc0c3018e392a39ac73501c5375606a815e9ba701348ad4dcf8092009a6e6c5691b931ab43474dc7851e188c03982469b87193c143418d831a034408f4db9892e36de21d83c29b2310d46c84dad831e09a419742a18986132c1d042998542026c14c46d78d021b5c7e84dab89ca3e8a36bcdab0d521a9c34b86811b5203e46d68db706160c3c18688d91162236c44a82a308ae076c36b88e09b6f234c1898b149b5f231c1898b029b5b36b418a830f1406))))) (q (q (q (ReplayFast.packedGroup 6 0x435e86b8578947f12cc25c8a3ea5a317f496052cf8bfa408a6a5c4b31a954b362628d74a597186c21252c98ed21e3a963c4630ad24882962c4631b99435e3aa90d6a047156481152bfa57e1aea961c60b0bfa291a960c6b5257f206476fc7e51dbd1fbe18887ef1bf54af61bc837517ad4aee3f6875f1e6947de8fb8c8ca5731e547a14fab9f5633ba95bc5090a02320a1d4c51f0751476637786a905d247622fbc6a709a217da95ac04505894ace13f8650a56313443614cf599ea17ec30085fd14d54abe2848a408753186c1d445e38ab2178a6fcc6c91f2237e23c9c793067d4ab636586c919a14aae13f8a76a553156c35086270b2307942c852a787164962952c02508cd4a8e1af83a2a39b12dc9034c57a39a315a950cd1f078946c634991b0a53f0de48799197a32e15f2797c4f7094d3a1e1b88f2f08123a1a3c9c70b0f25352e34d8d4aa53b09dc79a529b88c63d9294cc27f14094a5e13c8650a52b118c34752938892343a948c44318354a3e625928d8886301a945c2e91fbd4a267df84faa50f2e041888a2896fb111c2218b7ca50b49ec941c04302e94a0617786c2a32309ec3284fab8c4e339a6b4c69b1ad23eaa6c1c6191b0531ee34d91909887310c63d527f86e243ca93ed27d0c1a17fc523527d985a180451547a188b21e8293dc175016e0202171c11b05c53d3622c8f4c98f731ec93cc50b0a02309263dcc270a0a31ea93bc66d1b1537262af8dc8a4971b249255275a4ea17fc3008a30a4eb31443068a60a4e731541b88c0ca27b44f42fd86011491462e64684bd17e1322e13c823295df2bbc25b8ab298df31bc5c94c7784ee0cfa637c4bd16e92fee56584bb15552fce5f98bfb231631da5f9cc6f17e649ca637cc6f191612d45f34bf3895e12ec5f95273981612b46594c7798ee12c45f752718d3a1a6457a526f84be02e414d526d8a3a03cc935c48508be49a62308f649bcb018c6f252678d3a1a6c54d52658146027414d4cd38d961b246694bad8d961b245d652638a16140455d52618d361a7456c525f8e3e3efc7a6525d872e0d741fe525ba4b617fc3008a3ca4b729ec3068c66a493492430085fb14fd28de51b85ff0c0217ec51c4a7994f218042fd8a7c93db18042fd89eca4b3147407984dd090d495e30c83a8a4ab17ec3008a62a4a716b4928c43d0779464e30f9192a49f2b842828abca49b051427e524b8d9633527c0c4e71f0147ee36591fa9a131c9c3c7834494f334243038a78a493342c3038a7a98c714242808c7e946f28dc631860d14ed491e286850b121949161ae8400946f18143038a3699eb33d4303860314d1490e34e8af899eb33d43058a76a483142c2808c46a47f1434280893882cb14340b2523d88b613e291dc52515bd48e62858501188948de356856b0d1d48d601f80b900f948ce91985010a16312a919cc550a0a3322662cc4d0a0a3312918c4bd1eae15e2917c501111148b646e850111bd48ae3488d58a4531f7435a522786da37f27abcf570d69489630c855f0b5e161a911c69918c14886355868ea3df17f48f7521f89ba120290ec4390cc1486690c850b0a1a242290dd21b170e144c46f521b8a16143446b5219989a144c49f51278d5a449a90bd21718aa144c4a252178a161434489521584ee3d9a8e9c61923a5484e6418505186548462ff85fd185129065208501148545d630e9174a41f483c28085071231483e63d850d122d48368858660a417189413986629bfb17f46fe8df8a413182c393520786ea37e481fd03f0fd547fe28891fea40b472c1ff52038a0614246635201896e0dd423751ff8a06142449a51fd8a06143c62551fb88b2362a8fcc3791b09310e281850f0a12310a8fbc5030a1233228fac6ef0b821b128f9c4b915cd47c605b807ca3df180450851ed8d4e1a3a8f5c4390cb947a628b8552a3cf09cc3128660a3cb17048f1c4e70d89163e25a858ea3c3142445e458f8b1e1ad23a2c745102d163e40f87630b1d477e2ab86991eb143de87b8666a1ff43fc33351dd8d5a0b7a193c4d5064d362e34a8d8aa3b71abc08d84a6a3b316d435f51d78b6e19728eac6990d6d02160208084a3a71bbc2dd865ca3a312bc25c8caca39b17f48e651cb814602748e551cf84e6199a62bcc570c16182451b4c5794d2183462b51cd8c0217fc51951cb852e46e28e4c76d046d471e03487290eca10528e2d1c5238e24042858918a38f14342898c26a38b143c2848511120d470e020807ea3832e0c28988d8a37f17fc2fe8b88a37b17fc2fe8908a3771a6c5d351b98872198a66fc60920f932de66f84ab196d46de1b1843507f946d622c8457194924a62578928a36711648cd51b18d9215642fe8fb0a35f09c433151ad813a100a8d5c69b197d357e28d83991abd46a618c9178a2d31a6c8b451a78042008c11180a30805465604f80a12329357625c8d5d0d7542d61c690b4a34b118c01351a3a1e21ad28d0c36d2169467e34e86b6a33b065c0524d5d8a3e20643db8d5ca3371b242ad86991022463a8ccc473232f1d9c3f54155806205528cac223004a100a8c9c38d209d46462578d58a31f206435b518d8e4e206435d50d98b6243628c5c4b3097a2f8a8c4c4650d1d461e6c28818a30b02cc0144f759eea38ba8c1c5fd1e6d46061ba8faaa2ff16b42dc83bca2fb0124212517b896e) (ReplayFast.packedGroup 6 0x4d762018563070e161a9adc3fd0ac6363232dc6190cb61bb48a783ff070e10929acd2f90b1914ae051852aa6af069430c856126a73ee47f2c25f04ca17c274cc5610c3218c47af85f098df36346b7465984be086a170c51d0a323f8c17085190a3e4672170c6e90c3231bc7f2851f0cb213fc28e82e098df19640d2851f0a3a13fc37486191f7243dc2d782e1a2be0b8232cc51f0a32147437481a526a640c435d881910461edc3c28c6f0cb23a6451490dd13353f962d7866680e331bc7f28070a06318642d79030a053027c8145355862240561858a029bcf209c6f34071950231b4651807119b114ae04e8296850b405414282290a5520b6019882ca6a73d7c30c856124ba17c432b8d8ca6a30d7401342e18d220b829a7c0c3021546ce138833880d706940354fe59fca31b26acc44314510b8692d924b24e21ad440c87b705c246cc1868d58a537177410842e196962d6c59382e116754096012802102be40940508df3a29e005a5fdc36907f501ae035926d1be516065fd84bd0b0141e683c9333253531de1888c76a69b38bc77581ff1d8137ce0d38df2a5d30264974534b88ce033c15b4d7f82362ee46bf934784da07e299ac2710c91436e21d83be9be737cc03592250c32436a998d331150149e65b8831915f937ce93c81db00d648940328fe31be631ba990c691231949e60ed806b244a49ce6c8925d8ac2186499a8d6ea0f30a9c83c51fb971e2eec2218b809be7457c9948df3233b33c4877d32118d937ce18892711be61b3492d86bb2456206493c876914ce33ac1068236a1b7147c6c8841a9e3f147c1fb841a98df31bc78f4e998886363e51e90dd134d19666648c8d24e643ca2d3d09d0cc116065528aab09722aca075c60d134d01c6188860d23f501ae30c85810b5e01ac37a81db21dd01ae02185a7269a010c2c08659044a363c1ad83a100d6157c03885af1eca4cac075867f24a6467486d866081d703ac15b816b02520362035c55f0b5e18643558f652656119434786e100d6199a2d3c659044a16042af85af0c32010c25493470a3a0e5c1c4847b08ea41b404d8099013a02e441386610cce18c4370821f24ba49ec9a58027265603443478dc90d2e169c9a78afd16e234346368e9919b14d3e34886b51032492c112925b24661c9c3c5c30d06222c5232cc0430f1619649a6c38903ae462a847cf652656423a32ccd8f03b616042af85af00860d6c1d08071269a147c03582410cb2028c1309318a69b16042d7835b00860e840388661233b18e431b919ca6334be41de478b8b02157c2d7861900860db403284a9268e0e5c1c4847503b641b405c86610cce18c4370932b0d1e1a5c54086b510321e2c5338a7b147a296c1f29318a69700840af53498d5a4c9434753478b0213a4355855f1b1e010c8af8331002e0d6c24a9337a6561a3a877c66721ee43ba847c0eb056d160684782250086160405c82970102028c1c383be8b03423c11280430b0a16040eb93371b1e4adc41a8661212602041c3909ca68b08945f89287183630646068c210a121b24300869924554cde1cb838920da027405c866121260fec99b534386322db29a0c02d00a94cfe3068238a67b0d6c9954df38d22089492d8b6d15262d8c36492791be54cee4b8897b0632262a95bc61904424cbc6b751f7a56e47da99cc2df01a61a3a998cd0d041a2dc2847c04303b6423c05c8081052e105c1cb825f106a4cc2999c6af2311423e2c28661266610e484753378c32158499ac5f503864cba999c5850c32076c330804303ae1604997909301020e5c998d15f2367280c5408a7b149a296c53a89ef05461a448d9532f8bea18d410d532d81d6009a50fca210972287a995c2a90556009a994ca0314ce2a0450d925b0d9a0c2c93c869124e23562992c2ad26494c9e5138a65096e292a8cdc69123354c961578026a64719243304ee384de07e2758cee31e520bfc75850c7809e431a990c44318414c662859318a63f17fc5c3531d98aa0f94664531b861648aa93cc50924f14c6620a84430bfe306a98bc319061645e298ace331dde4c2e0ff8ec4a31714747a0802701da12026b8c5191ae1065e0ba819702bd3f8e98a8fe323154a3e9858b629fcb30841b88ca298df2e045c78371173d2ee63578fe4973b4a3c6644aef8d1a0b6a569caef15a52de65bc8b7f173a12dc5dc4b7998de12ec25c8b78a62b308465184b719e13f8e25d84b918193c7e5e78bc5173e2ebc78f8fe2a6273c0c27a8ea6a06f01ec81b531186160c1a6c4c5191b114c3e06680cf0d1d068e0d1919ca61b062419a4d2d8a3e34b2985cb2708862cea984c60524554c1e34d869919754c16132829ea07b1a44257903ca607181480b52138a32350a658d1fd24250fce7c48cb107e63e32980d227090d4bfe97f84bb095e2fda97fcbeb096a31ca97ecb75096a2e4297dc3751bf14be635585aca5ef156483a52f58d3a2bea979c35b078132a622c845719514bc635685aca5df1b2464f52e786f24b9a944d2890e3d4bb666a8503193d4bae6678fe78d4a1bc42708fe6a5d3027429f52e786ea2f7a972c51d09014b8e1888a6ea5c3180453752df896631c28b4c69122d14b762828c50a4bf1b24282925ea2431aac34785698ad2448296dc4af19694b6691b8026a5af0e1424252d580920e8c969c02503c1)) (q (ReplayFast.packedGroup 6 0x403e054900ea81b101c9c985dd28171ebc14083eca727101c9c9540981620f3c22985d100a9501e86a844ea80b1a949c4c6312711500e8a8939b044d500656a8b4b06322e7a9ffcb5315be0c645d353fd88b61242462cb8106260c2c462489786220c4c44b53fb807a016a92fc5ff24bd4fe61f280691d11488622e9220a07b1a6c81e53f788ae12bc23853f58d723ef479f4da78dea369a6bcc51509ae35e29f9c4d7227542de26480f9216d475e30d91d6a7e30bd495853ef8c463d8a6f8c6071be13426286830f0d9a34229f6cd9108414fae30f8586a7d303a408a84c902854f9e36485ff0a261c9a9f2c69b27c1231e9f288cb0a12231a9f2c50d0a222d029f1cb930a1a23629f0cf5720a14b762868509123548b649e850d19912ea6916850d0a0e2ea2920d24125ba331a91fd23f1282141c66353df8d9217ec91553dd862a143439353db8c0619429ecc1b309d14f5e061818102151f0e1a487c28feb180c78a470f8e1e1fd29eac71100a54f4e05893689bf317f46fc4d5b8d3a356a265c53309954f469a2865ca79f129c262909ca5f34be41da85cca79b185c2b385f08b231a842c84d9b85d2366a9e5c31927931b341858f66a78f125c2c644f1861a13c26c2cd8522dd205600e8814a78b1b3491553c386220cfa9e0c1db05313bd61e58ef4a77f146c1cb847ea5fb4bf40135345887e4d12893d325224d4dc60f293709ad7136424347a586b20fb43d2837c8fdf37cc1ae80168cb711746b542278ace196a008c0070162015c38d873d0e321c1c008842d0c9e370c11382bd05060c84207840d0fdd4ef628e8484a2ab11748aa53bb8c6234ca577c67f15dd3a96030805f1d494ee60548056a76f1a840f2936ca76b146c24353b38d2a1444393464584e219129d8c0c702154ebe7dd821aa75b063c0ad53ab886e42329d4c6b30b994e9e0158054a747006c9d153a585460c0a732c06100be39929d1c02307454e8639c8724a73f18842c3539d8c2e36229cdc1c904ce07da9ccc43506c60f129cbc2c526fb0a9c1728045056d18be1328d191ed90b26309937c858f10cc317401985920b1c0268018a72b324c26c8ce09b0f14946c3470d8e1a432a9c9c429089d4ac635392b0a7234cac9c88026a2b3145437a9158a723039c15b51e385ea1bbc8f14d7185ce0a9c6b88d7ea007180c34990030cd619a47d8538f81f2137424142c7858e0b240bf810aa71b10dc1fd538b8d1a1a0425353898ace16b28dcd1b90c66177a9c3c2e51fbd4e161878726a70715643aa8578a31b1a44289831323194e0602493509aff0b9c6bf42278166089a15ec04b05794dfe2cf8b58843f0604245934e83a3087c10d81d10bbd458e06891628e6b00b439a434d869a1bb29bec5610be14dee76082c11e014de60578056a6ef1c5c02a53758a161c9a9b9c5eb07f91b1e0a486c6a43f1474079921ea6e30a8c163536f8722360a7c8cf91220148a628484b92451403680686b4a6db0a8c18c82c6a6d7187437b82910cbd483e2d48ee282cb0c4c0b24dc384a2370a32dc6110cb534b603d8d2c8bc717f42f15125a3fe483a7a4c5eb224934463548f488e0b0134382496d8852344220fc23b12d9107620f86eb08394da61e5802f00a91d5e3ab871700a600140f54f9f80be3e7a904c69324114d9e9958da89fff1a4c7ff4289851e0a2405253658a0a1c029b1c7e50af94d8613f8f66a6bf03e49ab535d808e0e829adc11f05560ada9abc4d92275356e6ad86b6a68b09947c253298a1a151287fd0ff0cb94c6e7f2829aa5fb4c94999529586320cfa93cc67f0d020362939c5630712161a569c68b0cfa0b722c0c58115a501ae0ed806aa4d717fc902c50b22d147ee31886390445472e0c2815ea29f49e45e7508f8d5e4a526e6c1df211d35c60e08bb885c30a9c6e6406b85c2069c7f1806a8a5b18d47f2866289e308341194071a5fa12bc25d8b7680d7186403886f5034a01ac2788f7d1f120e1c8e5914f1ec513c68fd861900e21bd40d2806b1ae2481400b88271bce019c142c52d050a13c28fdc0710c321b3c6b8407185c201c28c5c6cb0d9a2d6a170c2e101fe49ac8c4839d03ae423c09f918aa3130e2477cc45f090936ce30686011669196e31885f0873718343008b8a80e3069432d8bcf194633c44ec86950a123be46d981a5179e2a044ec8cf105c201ac1cd80709df32a0413b831119a634345b886011ece0c648af8afc873718642128277070e0e6c99593570b0a4d7c77c4071994614240384fa98d5646226d9c5610c3216bc318925d0be23d6c9ac465b85c201ac30c865b24e636cc8fd80f10842196c6d986191f5248942c385630b4d3ea603582e102ea06147d4815ea51f424c33051fb8c3247ec90e935ca3f736342b184009b6749cc0d282e100d618642d786bb23f61614211925b251e0a9c6d9528f834a01ac9ab80f10c321614211857f02ea4a3c0c29112a3f7069435d85af24e60b8403586190b0a15fc98d82a7084a36ce8fd93291b664d1298dd357084a496c200836901e24a3e62182b7027647ec2c5868f251e1a5c366931aa4e7196c93985af0c6219829abc13f217136ce411878521ba271c22189a68cb70b840d2806b0c324d5c295865b084236cc9128fa920530d6c7b24db3a0524d6c6d9935f8a560efa9adc0f102e9196e30c865b26b6) (q (ReplayFast.packedGroup 6 0x10ec1a480d501ae36b47c78e4f1ca206e40ff81eb206a1c4429e805884c350fc724808b07b2393472982c11caa50cc6ff82610002162415c825502ee113c2d190eb1ca1168ea1f8e49286637fc13080010b1209540608023016607fc2d1843d0eae3e740858489077a0f1c3a88da48b470954059826100021624a198dff03fe4314727943f1c92022c1608e55057216ac80085a300be0ceca1a45ab8c9e39822d1c0b320020a1c00785d90ee9113e13182691ca2393c05981ff21890f66a2c800084c30004216810da8623982000c023021a0efc1e3943f1c9251441308e5d07b237fc000809502fe39547c78e511cbe0f4c72b93690e361cf42d0844f080a3dac9c945a18c96193c4258e6089df00bca2887f7089e515472c4001804604341e2943f07b237fca2884891c92030408580011f3a10b438b8e6126d2395ca178e5e87b3008c08685a284c35144011810d077e50fc7248181085600043ff8dfe8003008c08683bf078e0f14244943f1c920954060810b1ba63e740009376821b50fc72482550182109c21d84351cba39640c0806328a2374ca28943f1c920134213843b1cba060412a84351cb2018c3c487110046122424583c11cb60f441ec8e5726d237fa045c08b08763974a1f8e49084e0604a2880c104aa10d472c80630e09022e011808b077e16241de825528a213bc72e84971cb650cc6ff85a1021a0f3c72887411f3a098480987171c9a015400281ee8b43008c04583bd09de397424b8e5b04aa04343a08f9d20260f3c38b83250b423932277d4510046022c1df8589077a1194244943f1c9209540608d3d030210ac848805f1052392c72680d5051d022e2778f9d0e2e50cc6ff808b1c9a0984728832581664da472b937f1cbd0986010832504c21cba045d4331bfe13bc7ce87170e82404c1e382550b4216ac728808b064916ae72f83d327a916860ff9379000a07a2277c3c7287e39242d58e552222022404a818102f20c9472e8e4b1ca250cc06a80d71bfe1fec72681ff09de0436a1f8e490182122408644ef864a394412a802302ee34f41e285890b4207b4730875b0c9e1cf427747fb84da1fea888d43f1c92030408445aba87e3924060817f02110c96a1f8e49009a09540608023064a0984131825f1c9a3954727817f00c216aca289068864b05dc192453d878e14f23fdc177014a50fc72480211a7a06040bc8e5d1c9614dc06a828f03f11cbe2168e610b5207e22d5d053210a04443fd86648b471ffc1df45318e5e14c2147c5a30b561a3a12ac28f281650e41579111051e008c69e825d04aa398472785a90bd24ccca26540b851e092401081f6a2230a3c124802103ee0a3c8888e6104ba50e2888c43d051e0924888428f9c9a093472881770492502c12c8e55014a094c72780211f660a3c6b1540b9c9a096c21e8e609bbf0f1c2a1842b28a2376e39e945686bf36446ff85430856514472f83d31cae4da438d873d28aa06f20e6c181039750fc72441c9809610aca288dda803b0d7c69e941b1cba072c0e694211cb6150c73081c91c9e009400e9463077e4dfc1e38e571bbe10b472c939328b617741ac940aa8c73984727809d086a0ec472c85ef0bba483c02d8dfea41f0f3c60d435f804a0f149cc944d078239641af8e60a20f0704726435f887639742138e5f07ae0f6c1e98e5b1bfe395c6fb854306b206f43d7828107da070c2ee8e4e800705fc026945100060d7c3888715208e043c0848489001a51849078e6086bf514469e93691cae0d7c02a83c7079e397c72d91070b3e50841e0400382fe0134a288001000604248298feb0b523984a30c42d04ba41a2a2fc04f1c9e018438887891ca6517672a817f025239229bcc1ff26f1516ea288e59272610a4226529b84ae4a6aa2cc59f1cbd4f569b48e5682ef05dc215818b1cb9376e834871526d1061e24d8e4882ef51449ea8e4d02ee061c0c281891bb63922a28c0b128a1515e2269455880a3daaa29cb591cbd513e1eb8e5e9bb739547258ddb04b20b04a274fbb9f76088aa28d4331bfd50e6a1c8e54a89f017c38253d5813e41dc7f847b38f661e2400293d4a89b10f41e2544b817e1232a24c42906b20fb23ffc3db1cbd18b6730864f085a02cc2c48249014612241da87ff1c9201340bf94471c9a099c727862d1f6d511e0bf804d058220a48349091210a004c0f74829801a003c41447ff87721ffa8c2c64f2309511672481791c961aac0518d3d0772071401380d50a7b3e6472f44ef89de14f2a21c4a31cb9410e8218e52a883159c9a4543f8252394a6e7c35f1b9d50f61a78e52a87702c402b501f84be407aa1cc2cd1ca550de1ea93faa18b018486254359b5a392aa19c13b1ca54006126804f0f6640040db81b9044a3ecc72747518002003c3a854318b32397a326c64d1c9118b6398862c8fff097421683bd077e1224251849b0b12397472d81830c5a14bc39787fea85f0f4c88a542d8c16182451e53cf88ba4f3aa15cbb109722e52a14c4b914b9509e25c89e2a84b2f145b4831915e9508e5798bc106322d9aa10c499092a1a3aa0fca1b283b27bc18c8a02a83712742508fe8a8331ae457954178aae164aa0aca8114ce12e452641198232050aa09c51f08354e4e20884071cb11fde05887f72725504620387a4a41f10f490785a9004a0f12a07c049074d) (ReplayFast.packedGroup 6 0x5e472580d700260274a198dff000234f429b810f02fe395c277864f021a16820bfc04906b6009c0db81c503d612842c48800821f50fc72481811cba50cc6ff83cb021d05de001943f1c92060472e80a7286637fc9b48059021f395c1e7915b1cb500160088e5101ae50fc7248003014e0274a198dff00961e248349045218e1c448428005091201640f583c72265041ea1f8e490006029ca198dff00c2017c0468e4f1c9643b481040d7800650cc6ff81ff01ad004ea1f8e490006029c04e94331bfe012c72a817f020e39440bb8e4d0582004c72f4107820e50cc6ff818703fe441c08741878006029ca198dff287e392472a817f02ee42ec7264177820e0704001809b03ed043e001809b286637fc0ff81f71c99041e0838e4d0213000c04d90951cbd041e15c943f1c9239540bf8003014e0274a198dff009642ec0ff8e5f1ca2004e083878920d21c14388908500264da40f78e570b122d62083c003287e392405394331bfe01840068e4f021244d47ce8e570e2e4da2082c5850fbd035e05f8e50803b12cc25c8b90802302fc001c10f000610ec0e68e5c800750cc6ff8003003a39340ff810f020a39240bf8e5502ee060472e88371cc2193c6f18e4f0022093405980d70e221c6481a8707065241cc6e18283020e394c2c48311273220046ad8e59083a37dc17a8c3e820b00440c38003003a393412694331bfe07fc0008177023e0ae406b8711206a0ca40f481ed1c9e00142c493991002029472c8e5704d6098473040d7802250cc6ff8003003a39340ff80b304ce016472b83c722550046a198dff0006007472681ff016605dc0e48e551bc6393c008858920e640d438880d70936204c72d40d7a86637fc001801d1c9a07fc0bb81c91caa378c72780110b1241cc81a871104ce395c1da810f1c92060472e849d014a0124a2240118392395408794331bfe000c00e8e4d03fe02cc06b8e490302397424b8e5b079e016472f8b590021035e0c3801d1c9a000c05994331bfe126c2518e5b1cba0f3c2a1835f020a39643d8844d01ae37da0e4c10f02fe060c0fd410f830e000c00e8e4d049a50cc6ff81ff016605dc1698e4f021e395c01783cb04ce0af43888063001e40d472c81e9086a378c72a82c10395043e1698e4f030e000c00e8e4d049a50cc6ff81ff0166012c0bb835b021e41a40318e59086a378c0528e5504d607242c4862d0ea20f1c2c641c980c6396421a9452821f0b4c727800302ee09bc08783bf1bc602941de8e5504d618b2087c26f086a3964031810f078216240e4410f8912000c00e8e4d049a02cca198dff0096061c21a8e5900c6174c39f843b1cba14bc0878e5285a7061c001801d1c9a0934a198dff03fe02cc0258061218a3edc83485890e621c541338e5706b609bc6c8909d1cb239842ee864f0c5509bea198dff0006007472683c70209099e01783cb287507260c38003003a393412694331bfe07fc059804b0f65061e2158e5d00060074726824d016650cc6ff81ff287e022c72a842d106e3982087c13f1cb50076087801d04ce393c1378e610146000c05994331bfe397c9bf859f1cae36441698e58821f007412482671c9e018472f94331bfe167c0e4810f1cb9007672f859f003a05dc0a34003a86637fc7288e5f030e39342cf8002830f39440bb844f030e10b473082650149061e728818707b2393c1299451286637fc025853d00c241a484286650572174c39f844f1ca600040bb80a504c639541608e49023e04c424484a31cb614bc72e453d889e394c728817728ba098c052444f87b2393c0dc8253286637fc72994511ca2061c02580a3084e10ec21a843d1cba3964730844f02520604724444f8bba01842e990c30e86440c314929b0c96089414d43d99ca639441a7901e864b188c6a142d19fd642042d7939684c30f2c9c987f706b250ec31387110f0e0fb20c3d43d203e514472f943d064a39841308e4d0b120b446c88e590862018c12d94331bfe393c0dc85dd05a6395c1ad8b590782436c051852b1cba442c11285f32536483c8818e5b210e061a169c5dd086200bc1e5939306b21e94a068573105d0b461e382611c9a397ca1e83251cc2096c1e98e5705a20b4a192c65726090b4e0bb8979286637fc017945104c2393421680a504c6517c02a42d1887610d472e8e5900c607261e98e57286637fc0e681c8859b37144e942618b1250cc0018dfe83f33fa40fc425584de202a0fdd4431c91007600e9098821f000c21d8d3d1ca209541e284890946506c72483250e22411c0fd81f9057209b4087817f1ca9095612a8e5b079e5144012835706b60d8c72b8e5908523fe47718e4f1cc2193ca064255a89e36e2001d1511ca60ae416882cd05a60b2c72480031ca904160ff80b30fa9035e1ad80b308a6397c327942f1cc1004672b802f079e12a40ff80510b421fdc72c801107be3642008c71b0e7a1c643838711208e0f3c0ff824d016605dc21a8d9127322d642448e571bbe39742518e49011639542d082870676004406b8983021d035e04a84ee802300bc38890350e260f3c0ff824d0166012c69c8d3b04d209c47278e6100c20ca421687890022041437e408b9c9205fc326408986b650ba000d4331bfe00042c4808b057250fc7248255004634f41ec8e4d058239547298261011206040bc8e5d1c96)))) (q (q (ReplayFast.packedGroup 6 0x44ce2da9404a22f146c96b4285a0660a1268ec61b1a394446367939ca20f02a49d3510380564ee26bec4c51af93f3e30d8fce8ecb05c43b249bb8c2626ea876c6112775399602e8e64a1d7445c00b50c78d324c2263dc69518f50abe1579338a18b184499750c38bfa481a85dc5092399163e34d858ea1331a948bf496d884e25b2848c609253d14b6308852ca10b150495742ad855a48da7e7c6ef1f9d3be61ad8ef8a0f3163421050738bbe17d421e915ca0d302dc6cf5045886a36442c68495051e3e6498c5043808a3f5a81bc179276137fe10d873f1bfe028c98c83bea06b063c6f1502184d617ac6ab50198cfe451a809c18320311dc633e868b0d061dc2800c5171fef187c1c6841a9fd31bd48f44d858a160de425c8d849fb703e40f44fb7a30e1aea7c7c61d1a413e2e26f8fda9f031a8c2ab8f7f83ca164a7abc71f21124e92757c6a126e10a5637b82950c3216f433347dd8fba432a741c69b245139862dc90589cbf03dc1c984829acb1a546b24e5d870211fa72dc50702924a226f7cdef0d6d396628791f89caf12ec93f47cb8d4a1f2a2c8c5570b21395618a86070e01209615188249ca70c4c9b04e5186261c02727c36d244939362dc8f8083db1bdc0f64c8b8c0e322a725ccd702922542724cedd1d0608a47784e399a0e343c3138d0c9bff088410d856701460efa6fbc5fd0c1628526f4c2e727221db607a8fde84730c5403485130eda08e26efc6930d2a2fa26e2c56100d6370e1c68d829b7317d42ef8dad84d6191a6d2d3d10ccd19e622b86791b6107e616e82df04da07e26b6c6ef187d34f60a493a49a7734ec6b68d3d149a25a417a8da51b5a16e45144dad94ea192c25490090de60a646b889ef03ca452c75c4da58956295a6b6ca4d1ada34f26c9c6cd054620426b6c4ab14ae35b46b9c27f12d135b67e28a1a9a7b1504a0a4d3b896e2932019c03306f64e840364d3985de30fe26a9008930712cc96048e7984230342598bfc9067123c41948c38dee1762449c4570d364032425c5fd25f520be41788950616224a417c311061a230a414c3150626283a409c315061e2802400c4091c711ffe68f83bc8ff7011c42647f78d9a4e123efc40308391f5618c8b808e6b031439a442f885e37a23e7c045008205d2337c7010cde15da067c0cf23491c3e9b8870f0b211f0e15387b385c24b623bbc6090bfe33e23bac30f1ada3f823b2c0b7007f00fc03f447988f2146c3b284df18d91d9623c876509be137461047719a3e0f023b2c4790a2a110c26dc4df19e111e623c851b18ce145467584dd252111e623c85150a364c7426d8c4b0952132462085e18d36149422d877089b7145428d931d07ca137494644798a2a146c26d84790bc217fc92584ff09521d9460684c5196a1a6c9158515062a299c0ed92c119c11d9626d84790952137460384c90f9e2ff22f0c4dd17c111e6925851b0bc211e42fe925b03b6317223cc5150a36315423c84ff09521d9462e8559246212a434e8ac526420c4c9c38b8e8ecb146c625869109fe1d94394922b0eee19b427e814916751d9628d831503b628f22f0d24b08ee12a422185ff0a2a13fc37486eb088a33bc3ba8ce10ab20dcc83a87e30fd61d3c3b285e1082a1894034866314ce0a448c68bba8eeb14542228cef0bfe489467387750d3213fc18a922a8eeb076c53344db8a3614544a28913129e1dd428a84db12a6146c489893d07ca251426287938e5e24ca26dc51b122614544a284db0eeb110c47f475b862208e413d827713ad1d5e37a85d88ea34cac6f9868e864b19ec19247439eae15f239fc02504360884135910c8e5f12cc3e74719897248aa384ce2307963b9a37ec02100360782326c6cd061e48aa316c61b0dea3d42315c6111ed64eea2ecc6cf1b25174e35b827f21bd16ae27386a90d85168e37b861d0522199a2d0c63511cd14f61bc91008a6f0e6487d452f8cde3d62277c6150c62475c250c6e90849127615382e71ae5113e153907887b309fc38443c599920d7e34c8ccf0d3a2b9434d8cab068f046c26782d303e60ee41738329008a00ec0a14329804e039c83b42d3854e0b9c5dc42bd9e0a3b6c17f8eae85070a9c2af907884df1e4c3284267854e0b941aa8ff705b5098628888f284b710dc7bf41fb8a4a33020fbcee30be107b6148835483d711749df41e9899235d20e6c3150c1a471a0e5c3150c1a01a428991c883930e2c9da41b78722120c3448d82830f189416440e38e6e038a0bfc5cd26b105de2db936a821f12bc087415186da15f2087c45706f2143c237410d86224822084c6e90dce106a083c623206d035e345867d05b5025621581830f11022e1388f8a80273e9420e40118c7e191c21c85f4800b0fd4001c6151a65000600081091c9a093412d825904a639447308e551c9e397c72983470cae08ec14c4001a87e000c05394331bfe00040088013085610b40028e5d1cc239340458e530f863952009c0131ca250cc6ff81ff1c9a001400040138002000c04e842d1cc2397c2cc86571ed900460008095287e392400180a7013a50cc6ff82b9085a10a47308e5906c6397c2cc942f078a395c244815126d100160e0800301361cba000c0130002410c7264001802600041a48e528003004472880d70026041c00281770e221c6c81a873d000650fc72481811cba) (ReplayFast.packedGroup 6 0x182476f4e0988ae364a700ce091c2238047158e2d012e38c2861c0db270d41ce30d8d60a0070c3c801504189fe1fda81dc4572185404613f93da9f971ba43314fc78dea40ea7ddc62723213e4630b86ec9df31a642fd86271bdd3b7e36593649b0b18246c2470d895e1c3423bc51108ed337e30485571f212ce618591f8966f0c641a04b35a6f63a72590c0ff20824ef258fc6a50d812c6e37a86628f4b42fc75a46878a2a154a2edc5fd1dbd11e63d28d4088ef12bc85642f7808e4a0a161c30d061e22aa0aec15d1f8e0aac346901101f20bc416184850092009c8c48d2485870b0c0ae85e11f8e1a34340868b0d0e4044375851b08ee161c0f0801f08f22c841fd84390146086c2f842c382ba3f1c34680f905e20bdc161848485ef01242c28d2485870bc407c85e105863f7c7e3901102ba3ecc34586eb033a0ce41388b1a858705742f084dd01f23f1c346868105ee0aac34582f120220b0c2ed86592702121437581af0ec22c6e2f884788bb705742ed42c385860d5424286f70b0a17322edc5e101f23f1c34686810d161a1c26d8ef90dd62c8423c415d8bc213747e3868105ee0aac346901101f20bc40ec81db004e445c77c83630a3a176c0f685cd02b9176e375868b205606bc0ce91c320e62c6480e415d85e203e47e382ab202207640138ef90a3a05742ed8b1f0585178607c8fc70d1a120c02484810a360bc47e582ab02ba176c34082f71fbe404499c9381004e0e242f08b1a965b01246924b218bbe17d413593ae96371ba437580490d1607842e68b1b0bbe107c2fa92fb058609a48414b1b96360d5458fcf5f05792c6e58c834b20d2091a58cc2691f75178602485e103c11d0e05183388bc341a43a145db83663f1c34680f90bb6121427f8483099212a487d938f16c61a0417b8b1f0bc22c6458d87dd8a4a1f722f0c0f90906132425490fb08862cac2f08b2c8bb72d8c07c8fc70d020bdc155868d202201240138381222e176c58fcb2508862ce23a1c2910c3a168c8ba824723f617222edc2f101f240447ef8fc70d1a0aac02485db004e0d7488b838103b60db43a18a85163a2c5c34e87f51bfa337c5918b2121da2c7a3a1cb6305e203e48088fdf1f8e1a3415580490bb6009c1ae911703b60db425e93e30d3a1d0c2218b308e871ad440c87e50e861fd46fe857b0c122cdc59a855721da2cca9f1c443150d176e0248b631f8e0aac80885db004e03e47e3868d0702445c1c48b3108862c722edd0110092176a9b8c9db062a22ba99cce5f27220e0499c501185523f1a129c55704a53e2e3548f8a949f147424341b789ba06da51fc31926e240448ea44f3947e293c2578a4280b7102427940398072016a9eac5dd1dd14f4627493bb97e63c623b7c76f09e14ee621a8bfaa6f300ec9bc93b18176016a86ad0d508a139ae02e80631cd53d3e7a78d96a6f304cc9bc53a793ae29fc9bfc27717994de69bf813b26f129f613b827f14f94e86349869519212e7634d8b9ca1ab4354037539d8c3a459a9cac4d72727145424353859e82121297eccc1174e09fc4db508fa11e4bf29bcc03b26f14dfe83b914aa6f30adc9bbc3af26554dce356911ea6d74694241511f854e447a4c1c69b13054da618991b0a6c30b846f453399e824e3a1b4cf1b0c9e3baa170c36905c1244648089111206241463d4989895e12e44da496793aa259c13d8988a66710b43278452853b02fc1a5829ca65f062c2a942538eaa15ea108c6cd16e106e60dc825304214c7630b856f042e17c298cc5bf25614c2621c93728f93017c3e45305891640da695c18f1a5547a68f488d2a5f70b0c0d7808aa5b314945fe52d7897612e45105185885a4612960cfdf0661108637a85170cce108405c9104a41f18842de920f03aa419a882c421220a106a536d2c118b6183453652c18c16182451d52af8872423294fc6050e3d41d62ab9074a53713740e44f618a863d82948c6930c061fda545c31915164eda3bdd1f90ef64eda6fcc6931bf11dd636687749ca3180c728478d86321e348fc528d88ba07a426491a506b611fa944c4b91d6949fe05d8066a30f326c2ff8c2ea19f433c8c3526f91be12e446c523788720fea8d7c33504c646ba918c6050c063172907d20f0b0d48a68cf8aa0a41f07742b24105809204128f4d1e911d5481e2868360a403343c4ec827f179d47e618c93a4a3d30c6446051d79dca193c78351cda7c6144428488de965f2ca425c8b2ea39330b42fd8c2ea38f268c30189a4a1df342c2fe8cfc8bdb17b43474fbb8d021a1c3468fba81ab03540ae44db8552132426e858d077a028c928868b0d021a1c34684db0bbe185c9d785ee973b1a7456f44db973a136426e84c909be469434684db21c714dc99546a38d462bf226dc4a909b643bc2f08bfd0886310226dc4db19d632d4254868d08d211e4242836d27ca4cac1ce9394973b132426e83bd0b1a02741e0925109b2438c5ce51b98d3632aa8d2c0e901ee009a871c4df099212a43468fad0006438c87d836d19aa32ac66693e519b1449e0899126a1c7146c23d80f701e61074871841aa323181c8c84e598c12396223cc51d08f1461e284920089e31804278517f8d32505a8aec611237135362868d4ca28f101ca244e5f89ba397a3e5c6f30f950c9628b83248b570bbc2d55135847a49ba7e4c23f1f91)) (q (ReplayFast.packedGroup 6 0x2ef66fb91ef177951ae0228026a8d3180467c5467803e01f2961d247128129169618a450c02323a96ed2dd156e144c45b52dd8a22143c45a48f7a5ba23dc6425465955e18044ef4a718c1a17fc5384bc397861804509537b816e091a624c4a9181f03e428a913b231249a25edc5151fb5289628e80ff231249a42404a1d97b628742ff8a2497b718043068bda94474cb460688ff27ba28a249dd37b14461804607490f9892243c282893a9893144c2838c489c97392c5b741e98992117428d877d234a07a255dc5130a0e2aeaa31c9370a0a2422a2fc315142151762838c44a2f312f48bc545b9466142c52e545996ba142c5984b1196220c2c18889fe9623285c1868b10a8af33a45db8aed14c651445b04d8b88de362a338c5110a1e243a237c67108dd478628891e090ff0c3c186887ea8a72f0467c8a6f16ce514610693f4a89f1bdc8428354a8870ee49955085833a0a32569c6cd0d9227f252cc0c915a529068428a410a0629621c3c38727d547260f982daa30f472430291869353510c4d447df9b860e342b187dea8930e5c9f55445a7324a84a09841d013a01f2a21c5fb0c0e29c2a1ecf41287950fe0118de894e7143c62449a99a0218045394989931226a2075c0eb12d14dd61d79374a87b46949ab543b897212bc61b41f79ff207da8b6c21d04be45b2a1cc39124b150d6319908ca8671b345a54117822e0b6259ecb3d09662d02a18c6ad0c7207d42d6542f991a12cc63c401d803a2e842578b92a8374c3c0a1521da4ea12e493e4929925224623efc41d0fbe14ac90e528f80fa434494747e1831e1f82a0bd1c3048d50369c380ef1ec94e6e345867d26c947ae3ef91eb08394e0e2928ce6a703039c7b2537583ae37a29b2c2df1fde0b720f5c4c903d54d6604e80a103694b7e024881ca56b0c4418988a2a3f328441868b0a961b284c1868b0c97cf18249ba482f905e2f9c8d4c30f062a27c27b1c025003e0782614c513185139f653a830d16d1377e9cb8d2d82420b620e8c1d10be5304e282891698231844318865c850b14e41424c059e824d224d6d2df190926a64d484b31359300e18889f697ff4ad415b44218c3610825f7c51b17d2120423f838523492fa628d845f1e8246941cc848697cf0c4c4174b558a0614245aa4be58a0a30da3eec5010fb92dee3648c7a964b06c404542398c1a08e2591c0db20ed2c762888503126d2ac60769384955b1b2467c48fb865a029247bd2dd0a2224fa47ac7a920ed23be18993b291db118c89041a991ea06a447748e797aa23b447947d586f215f23c1c199184106a647a850d17cd066655a81a903322c9c0ae88ff182a1a743488bf10a2206cc7f186b50c9a20643db8c070aeb116447b43018aea364a0d4cab50332231459388ff170206a48fc878310362f920d4c149180d06663ea815d06021f540d38ab50d3a4cb45938c1517e23f8c60685090d6a206440f88e7145206640d491750b42306c2fe938291cf0c3490447d5956a1f545938b81034e4c5c7e688e68fab2ad41808b27182a2fc45c0830b0faa3f8c8d447d58a321bd4185932d0bb2306c2fe83030a06301a180cc21060205743ea8ab511f6356c5c04a858df63d8a502d39b26b10bde17b807b1cf923ee1808b27061605745c043019842281418088fb03663f8a47dcab50d3a377c47d8c14940b2814593830f11fd28160d2830091f74cb460f8bf1180e1ad430185032161209628f8d2c86034e043ea88c5104a098446287d51bbe4cb45f28819140a1e0439383010c062a145918c031a7a23ea130c261281a23ba542cab1150a22cc99c929086031f546ef8be918222dec58e8aad17fe4d941518300904b377c9968bef182630745598b25180a23f4130860310494e069c081a71fc54e063ea83310b9a3ca409f8f0497cb1adc34e8ab4940b206c40c8ddf265a2814393938117ca3b7c5e848f191e223baa06c5110a0e2f9231ec63b0c7a02923ead40b152a502c3ea8afea8172c9c18c8ab4a80b16346994f999a3e3e6295dd2bb22a54f8e28690168fbb12cc3ee474f85ce4f6a3a4c74909f9178e3f1874f0bc52f56283851317a923b628288eca7b703e47ef453781b214dc01353399166141c5544485890a472e230845f03b23dba7bbc2b703b2074c346911727212f6604d8f76940b4ce45028bd89e1313640da4e7d8a3a120423081969c0b381420484071cf9381678484111cfd200640084070822381217bc51d0902121c230845f23960bdc1d153af8d1a1ffa478c8fd095e23c25eec69b202d2816304860317b9235644b88d5062a28129c0c5030a1e2f52926c27709e140f62ff903c91eb144428488f4a2930834645503f8dba0de472c866b0cda40fc8a44d8b9b1619b491551018a1e0de46c2866b0cda40fc8804e599cb245ba696c07b1a5a05d41f0924c9f1b441403e801f1f194dee30585fd144909862818260a6cb4cb45ff8b7b14462ab428183191be105360a690bc91ef364c2ba90f28edf08343cd43038d3a405a180c30b1032208c3c0878506060c0419f8149040e09cc83588f6829b1dbc3f6414b8296053481652a580424a9299cc6050c123042996c6cb180d4b9e5f792e7182509be13f826e830f081c0c352f18c22198a3bec3850ef903ee07d932ca5071bd432e51fb83e64bc2400c8011c0538c630f83e69c23) (q (ReplayFast.packedGroup 6 0x4a1a583c6b316ea01ac2248b9a8f172dcc34e8b0d003a1ad440c86910f162e4c5d08457160e2e1c8c98bb30ab6364c5844b07960e1b2481e4b0783b627c6a3e8a0e8f172dcc34e8b0d003a1ad440c86c90d222c148c9878b173e1c6485a86011786282c70489f08f172dcc58290b50f152c165b9869d161a1b245828b070e32076ca524b078d922e449358b82960b2dcc586903903b62c140ed8e830a4a2c1c1868a0ca073076ca434bb180f63572582cb05061a282a5b9cb0d003a49b2586c69d161a3cec5b9918e975745bc5b9d25906da1f943e6905117552c365b98a250d3a1ad440c87cd01e62dcc527836d27c22eac5868bb097574a9ca1c8ba397122ec45d1903917552dce26e8bbb161b1474359926d00d61bec5b983970c3e2c34859526da96e2f025bec39724d92dce5b9844308922e325b9cb7d16e552de34e92d0a96b37e457954b38d3a1b2480b40efa77e0e5c07793b4a55717fc1815295a966291a4b1c963268631dc955833e92c7258c4e8897704f64a52a59cc7706322d1aa40d481191d2cb65908b2c930b09dc529497384f2282a4acc985130225644b99457861a1c6296bcb9b1622515a590cb21071237328e8d1d127c9220e36486911106261496b8958a41f0e249954f7f8ab63dfa4abc30b0622255a558c5bd00d503b607e80ed0ac9077628e806b241e0e440ea81dd156152c630e86ed0662508c6e854af83fe3b92596c0ff165a2c82a56c50d264152ae30085fb142d52a628385051225529e2248a30a94b18042ff8a06a8ff51fc53354578d92285ca2b86010e31511e80b93df0c02285a581c5fb0bfe2e32106cb03041a2822470ca13177a4ecc47053e5a3f2405a9d0c30b062227d2580ca07061a2c026c5c60d0a1e0dc46c542bf88ae1a7415f53338bfe2b0a96ec6c925ba1c9c8cdc6010bfe2782623c50b06052aee1898311113522eea508c46857f156c8cd8593057e124a45acabb116a3b7c45d48af86260c2c457532786260c4444848db9416236c5d092d78c024f726d9cdb313f92d563468b5483331acc0cc477b86161dea880c4b9220147ee0599332947f1a6451f46a38d361a8a297c6690a5d0b4614882d08df31b3c37c456b8ad647ea14ec26305390e1e2b183869cd7017c73551178d224e82822c45f222d35762848d5c9cb70d8c8224dff9eb637fa387c6cd1cb519be349866e8d431a8438741cd8a26073238cc5090e31461612891848a5f1b44297425984b2511a85dc4b527c935fe1538d7e925324a49934a1f8bfa42ea494ca1f25ae12f452148cf925212e42598914914f229c18a830d119d528e1878890914f27f418788a6a90f521c504830d160522c6458831513b9237e41488dea943282c18a88da961f527c50a830d161d527e188830b13f95276504831511b1235ea4e88d7062a281aa4ec31106262262472d49d142a0c54472549d86220c4c453549b968e0c2c5cc53af8cfe4ebaa4cc3130616233aa4bc61d1b4d52569209051247348e466252a383b24a8aa49d22b06063ce2813d3f3204d3226562851311812bb6644949295a32bb42848ad0a927515c2848b9b15a2326c52494511691524615a9384a5874b0c5fe84af17e1523e4a4850719995236643850d123d2c7658e8c92a58712d425d8c78a48f234c2838b5aa45b48b4280850712893ef67de830695932b24288850311752b265648507116d480e45f850715c5438e566850915cd318e9018c6296ab0aa48d290e2967f290459f9203041a2d5259fcc63041a2cfc2808b4098c7318c6434c4797224ecc46d49398f02518c9d988d2921b311c49c85051219311e2838513188d314692392c30a2631429f9c393070246947a093f2a9172e7480b54898d221c0480b87950cd61a6c34e857715b5220627f847f88fe121c22f91a490ff21fc440831512ad521e1888a4c904b0db441248cda90e233418a89f8a90f0c3418788a29617521c4668313161524fe49f83131761521e185830f11c130a628e8c28a90b23342868b5ca8e3143ca1d5463993e2d2c5cf90d3149935e61c88d79204e03be077845f1ec929ce2818a72a8bb076c51b4b5194a6434c5a8542f9492434c5a4495f92be09ec4c0537783b24dda609d46315b3144ca2e4acb98262b645654c13897212cc5634911920a51c436986dd120a304c48846718ce250baa41cae70a1a22fa65ecc3d0bfe32f2a17cc2f0a26248272ecf4109ba120426e8e5d234938262ad8e0895b312bc56c52dba85e12e496d54818c1230b2a37c61d282d2c3634286ec93f72c34188830b13f54b8e25c8b42a3f34b8c8fc51d1976214245ca4ae9a8de2ba24d6d1d11359317e3008c5ea8bf1a2c15482ab288b419c6c152cd89a65112614c0ff25992ba6614891a94274ad4a2f88e091c7326425c8ce6914b284c452831111c5284e189831514252b3e57484b9159d51fe8698b62a8a7514c57947df8fbe4a3e020928e9a570c54501418f9a56063c6cb82b6a8fb0c34584547b86322ceaa3ccc5d0a1e324a3c5c78b143551de57884b915a951d607d932b056d40563c5901514352a0e54183110616276a541ca83061a2772a39d473124a143c48954738a2251c62898c32a3834704288850f11ad47868f08acb0a1a22daa37c5110a1e24228f7c31323dd51b60eb9390a3df0c4445650138bfa29ea6fbc4332025) (ReplayFast.packedGroup 6 0x1a7400e86b710321f9444a913f09d6244449c8c2706261ac44fcc4af13f2240a49cc6c91e6e1f7a488c1a709d5232664984af1971225609884a9003a1acc30e84eb034e225446486d91221232634e86b710321e0436488c906162ce418185fd0bfe46f40a48c4491931a7435b88190d921a4449c84af11920c4c9f388ef0bfa30e24fcd141125524e634e86c92422405c1898f3712350afe34e8f37057d13ae098869d003a1adc40c84eb230622ee34890a906264f9c45d44eb82621a748c182bf8d3a237415f89ac828329346b38ca0826313ac36c86dd02822904098869d003a1adc40c86c90baa144445694511271175634e86b710321e04a3144eb8282290400e86c9105e27e41814233a4fa2aec80b414183b62904098869d028208cc28892d1129108ce34e92d11925050652082330baa050427585fd0bf633f2275c69d0d6e20643648b308283145c37a862d259e508c19894b11bc2050427545d59482175400e4b31a02e176c58545d58d3a1adc40c87810d924b3c58583030bfe46f42ea8c4502922ce2576c5fd18b929060d382328bab17f42ff8b30846704c400e82330baa076c4178a41262e231a520c69d0d92405c4fcc601262e280a2eac5d50d3a27e22eac69d0d6e206436492cf1616405c52085d5262e2d3a2eac45716ce1a7434885d494834c5c5a149f9a5a223da358c31312490e6611f841c84670e64098869d003a1adc40c87690d6627e45e186b116a22bb436c86dd14822cfc13d823296a3147c0358fa51fed1ac65e1801d02620e644fc869d0d6e20643c086c90d661a449aa901727be1804358913d13fe3cec5a846b18c3e01ac198941f23260e346e1945f0b7a1ac40ef8683259a3ca24f9d19313e52f0e00e8131073227e4a5b945293f31a74968931703b6188c5a18b5d17862d3a4fad25b202d0e66098801d0d920e644fc89f51887310c18149f58d3a1adc40c86910c0217fc93e8a2d13ea3cee22b85d5a7ea17546c949f987324d5400e439983b60e623c5cc570d921a74a5b878b27c90e6600e8399296e4c5c364945925562cc21ccc01d06161a749688b668263007409889f9073203e44fc851509b2121c1cb869d06da37f49ab86850d9218b467a81a7256a523c80b439981f2145426c8487073238b69ab845f03a650f24fcc69d01f2145426c848706da37f49ab846108be1b247b287df81f24d5c34686850cfe145426c8487034e304c3ef8b0525451f7e62b92b5202d04c607c813117461f7a451c31921991f7e00e869d02621f7c5b981db0d92228c80b86010bfe245698b89f4914704c490b87df964204fc51245378a6e180498b89f88263007471694b702624b8400e89151c5a1f7ca5b81310a6f1b2418194850d921a44a28831914ba481c451413181f2146c8228131276a12041cc84611edd04c6a5b869d0d6e03e4822851b10321e042428b551eee11d409881d30a6e393e0a28b3916cd38b648a801d0fbe32b634e86c9296e486480b85ff18b91f7e18987df1291245634e92d1122a514c17bc0f9208a2d5485c929b027e0bda48ac69d003a4b4465689150d92315c3c58302922b245400e4e1d83b23d0248ad317122932b634e801d057e1adc40c87e50d660c2c3c1891523f24bdc9d049158a3a03e434e848506da37f45b342bf8d6e20643f286c924b2487c1b68381009211846fe9495004e074c15f48f18d66245425a88f0984f1b24a3983029847309c2598c22926b1a7435b881b10321b2434885ff27ce3b7c181850b12692f4e5e984bd096a30da5e9cbd309662f5a5f6cc75096a2fb2607d193273240025face2d1c6a177470e4be98bfe4632539ca73185e14146404bc388ae2ec2581ce4f21592606609929b033212d449585071949237646e8cad097a2fd246ec4b5182922ee62684b318711e2ea2c945128b50afe62b93e4803b1a743c5801d16060afc45d86c90d6e20640ed94ab11d62e7c8d493b291b7140c46e48bb89b2303a23bc1d517d24efa15fc69d11b600745818d5d00e21ad440c878b057e48941b68b9f174e1edc23b88ea857f1a7403886b510321b2447581db057e282c30088ba857f1a7435a88170f7e207c3b186c9130214445e1922b057e22925e1c2bf1785357630c86f50b7a076c8b390f703620a5a46dcb030c32007426c889581f244ec3428da6803b007479d878b0d921a7434886b51032207c40b87630f7e2c0c6ae91cd172e236c41790170c0252ac44a8a090e1a0afc1b6922517852e5e0ed8b0293032e5c7bf89809abb03e45d48d5d0d922dcca494d5d83b652945d1c397208a49a487d4b7383b620ba441cba91e76220c3648b732925220e58587df8db64afa00ecb030f162e8c00e87df239a1a7435b881f0ec6206436481db288e076c3cf88df11064aa44529193088e235a3efd1cd0d3a1b240ed87df105e405a3efc5bd294a464c3ef4ba396062dde07c84dd0722120c851926896e717f45e04b0d8d6e20643e687e501f24a6c85e8ba28f17069c3c54b07870e3d92582d39503a64fca581c69d0d6e20642ed8bc08f172eec3c58b730d3a2c3400e86c90d662c1458385090e324f7c5818b7700d62e925bbc5f90d66115c5d8806b29552c0e34e86c90e321acc0358b02960b1e2c5b9869d161a00743598b07160a187c0358e0900f6357422b8b7708922e92704d2d70892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c434e84cf041914de1068131003a14dc0f586b90f1620bc11987df283a356a3efc69d0d6e20643c086c90c02434c46383028f1704c429b86b316a11ae60ed8537841a04c400e86c90d3a1ae43c58233105e42dc3ef90170bfa180452294290a6d1f7e46383191ab51e2e35c878b034e083435c869d0d6e20643c086c90fbe4b3c8fc871916ba434c52e47df803a3f3435c85d48f1717f497042338c3608ca35cc1310fbe0074098820d0d721a7435b88190fca42dc44b88950f161b6c2fe889da846356a3c5c69d0d6e20643f290b7112e1e2a44ac6c91b5e225480b4897a17a23da3c5c69d0d6e206436488ef06060c2c585878b119522562fe8c928d731a74267c6b710321e0428f807b0e8e03c47278174841b04c400e90b7172e083426794ab105e1b2434e90170a6722545cf44cf8d3a007409890b7172e08341f991cd105e1b2480b8601143508360d38b970d6604c444b8b512956007485b86c90d3a256435b88190ed208342678719141e2c248a48bb6899f007409890b7172e1acc44b8b510d921a74a5589590d6e207c3b18b110d721ac49548e0923262f12106ca091736521c1068c8a87e7145c267861b0dea3fa419881b10dda14cc1f994671be5225e00e8131112e2e5c85b86c90d3a1adc40c92cf11c22e5244bc1a7172e007409890b70d921a749678bbd23a1225628888da8fbf18b41988fa5002d1e2e25c92d08e8f46846fe4233899e145c7f481b11f1a0fca0bec459176104c6098801d17b605f40d3882f19621b2492d830282fb076c0be41b7a17a324a0bec17d02621b240d381b7120a08cc18187df15d908ce34e86b710321f941898747122506de00e8131034e2f6c0be86c9242206dc6588302836f0c4c967891a82fb076c119817d0f1606dc8e0478ba37e52ca119c1db036e05f434e918f0fca08cc3a390bd17111d1e8a08b0a846742f45ca41b7834e04c20bec13117b60072098c01d0d9205f41198131036e1d1c90e91c506051d1e3a384bd24ea0c0c27f8fda8e8f03e47ed84ff0606315c6be8a1c836f1a740db831306221adc4508819097a12e43f28897157603e46be90bd256906de46f84bd09722354a4e845d01f24e3c6be836d1bfa284a098c23302fa007434e8fcd0d7204c435b88190f0206dc3c587df0e8e28c23c5ca4321a62d020dbc69d0d6e20643c084b9036e28ac3a3d0d3165d04c6119817d003a3f3435c869d02611ae6a4384b90d6327c41858c02846705f400e86c90d6208cc35c91c5060617f42ff874703b631323a3c4b903b6484235cc4a901f2076c7ed8d7b09fe24d41b68df918b908ce358817d003a1a7411983130d6e20643f286b90e8e2464483914103b624fa3a3c31309724b3c0ed891a8d7312a407c81db1af60db46fe8b0a84671a7411984a901f235ec1b681db1bfa2f02358c01d02fa3f3435881db0d3a1adc40c87e50d721d1c23587df18991d1e85e8c848d7312e43a346b183b61ac4185869d0d6e20643f2801d0d721e2c44a90bd189922568a08b5c8f173f348c18c848d7305f425c869d003a3f348c18c928d6305f400e8fcd0467076c967942a836f1b242ff8c4682631b2435b8131103212e498f81b682fb0074364869d046605f4358882f0d72471492d922a8d731b2434e84c901f23f6c6bd86eb0dd213fc656922b146e468c2c291ce8d6305f4119801d0d923f343c586b1188608cc0be801d1f9a1e2c35886b90d9217fc3ef83030a16290ca288b408d631acc18583112742255c4fb84470d622c4235cc601122905f60ed817d195a05f41198313296e25220bec1db003a3f340be86b90d3a4b4462e47478d92484462146b98d921a742ff87df0606142c9688c8482fb0074119869d25a20c2c36e889518ba058435c88190f9a1edc66684591d6a43cc7a683e509f200d4062817d0e8d22567e68c928fbf1b242ff850f060508ce364869d046652943ef921b105e48aa3efc233294a0074364869d1f9a1ad440c87df245606dc5c1850b17251f7e34e82330d9200747e694a524da256435a881f0ec61acc58086b116224aa44fd83b5088a4a1a358c06b09a60ed42de89fb03ca452c768423383b649b20dbc6910e4e1c642878b8682631b245c98b830bfe142c80b401d803a04c425481b704661ac40778c0f258511ae36485fd1bfa11ac80b46b1803a04c40db82330d621f7a440ca4d095e295a3efc7df0bfa23223efc1a70d3a1adc40c86c90fbe405c44084af11de11ac6fe892a9103408c64947df8626249425789328d6308cc25486c90d3a03e489d93b50d0a0db46fe86b1034e4ad44c083030c5a33d2358c4a92276118434686850cfe4ed40e98dce846712a434e86b710461e1411981db01de13cc86e898884671a741199183135913ae2fe8f58846712a434e80f903924ed491388dc836f04c42758233036e312435886010bfe49f42578a2c8d63007409884eb036e069c1198c49184e0afe1898311157612bc44e41b789d604c434e801d0d6e20643c086c9036e13cc90e831121a60c0ca388b3c836f08cc275813109521a7436480f9144a2dcc49a8bd303ae0e440db8881146e405a119c4eb026212a434e801d0d6e20643648c57057e1ac40d387df04664b3c57447df8fca1b2447789f88d631b2407c87df0a2a4c0215fcc570d3a1adc40c82bf1e6e22ea275c1db0262) (ReplayFast.packedGroup 6 0x3ce20a8c4ff0d76054440c80f905ee1f94a41905106da12120a8c6d9257e438a098c10f003a1b2435981510aea076c54181650b02464c5678699202e18040984165803a043c0a881db150615d420286c90d661aec99088191042208c30089ed0e961dfc3c289e313ba210442189e916a222444aa9329068a0d042158183016609d43c4871d02ca276c0a489e682a31b440be801d0d9208341cd85fd02a108360be801d0d9208320b2c1650d72059a368c17d021e007436490b701f24a6c79c820da64217f4579417d821e00743598a83041a05f41cd8acb0b02460c34c83b5159d05f635d88190fca05f485e8ae682fb1aec40c87e50da205f455083130bb622fa0bec623176205f4336874715c51b4685e8acc841b043c85b86db05ee08322eac5810d32464c56741dd93da405a087c01d0baa0774087801d28ed043e00e810f0da21b2499081db23350776368810f003a1b240ee80f903b6466c80b93210cda12a4a458d7d1af60db438c8aa3097a2af238cc6c90d221c6445e89e915c20f940e647198d2212f47b08aa883bb1b2435994391f9a3ce499086010bf617fc4f081dd15851b46368810e8da7076c29b46d1803a076c541410f803a043c2ead263249d04c6a1389e8821f1b2400e8131021e4c84a3b801d021e1b240989321095203e4a458d7b06da52d229bd3271161043e087801d07e722bc550420d803a083418988b9117a260c45f420da4ce2c34441410f821e007407881310d924c84a3b932109523f34527836d2911043e00e8a83003a043c185820d15122a345479101150d0e6e8f98acc841b03c428e848506da3f3400e8b9d1bfa2bca087ca97021e2a7a0a8d477264104c62fe85ff157d043e54e910115323f3454d926709662eac9f08373152900760878151026215d400e92ec8263043c106801d034e2432087c10f003a1a7409886b710461e141f9839b11ca258a1f9c1510a6e15d434e81310d6e208c3c2820d021e00743598b5107e6303c97f8719262e27f229bc10f24b6043c00e839b11ca14da1cdc1a7041b054400e820d073631442ba846ba91a142428889408737043c00e820d11ca054434e839b02621adc40c88230f021e142ba85d506061b445af8a61063211ac79f46d18d3a1adc41187850da61b4425c8719a1ba4c5c4bb46d3966e27f2368ca4721ba26ba337c4e91d8115d607c8ba28737043c00e820d11ca1a742ba839a8bab1a7435b88230f0a1b3456990dd12ed0e6e106801d021e28541cd88e50d3a2eb480b420d803a1acc0a8810f0d3a2c3c10685d50d6e208c3c2866f248117565da85090a162e645be8b8a841b043c00e8b0f02a21acc34e820d0d6e208c3c285d50cdf2d444b145d58d3a15d635b88230f0a492c1818b371b650836087801d161e0544359869d142a2eb480b839b0c0e2d445e34151821e007434e869102621adc40c88230f021e1433788e502a2251c534820d16ca0c6479f87f708d708ac19f420d8a0e332a0a8c10f003a19bc2ba869d02621adc40c87e50baa11ac27f81510da21444106446b803a043c337846a82a303e426c8151090d19be0d385758d3a04c435b88230f0a043c00e85750cde29a486e89c888d7239434e846a8cdf239434e86b71032175491f8ffe8bab182c53d45758d3a04c435b88230f0a043c00e857516ca1c645344575821e0074098949f0d3a1adc41187850aea175436c86d30cde1b442848b5f0e330c646fd46d18d3a1adc4118785252a26ba337ca610e32291a2eac01d021e04c4a4f869d08d61b442ea457581e215d428f869d0d6e20643f2904516aa42e429785d50db215f41b6813f090d175634e86b71032043453d457598ae527c9208537a4960c0a267c6b71032206c3f2866e88d714bc80b420d803a253a087c10f003a04c4a4c93431ab507ae3db8574836f18243ea410f803a1a7409886b710321e04078810f0a3e01ec0ba814516722db2087c1a703b60074633810f1f9a007434e86b710321f940db8cdd190e18241bc81ea836f00740db860919f106de285810f1f9a007434e81b709724bbca4d9016836f142c087801d0d3a08347e6869d168e526c9e2410f83b60074633869d0d6e20643db81b7003a11ac657810f19b911ae34e820d9b0a33e20dbc1db0d3a1adc40c87cd0fca00740db8c87185a31cca408c8f18fe3cf4203857c83d715f466e41b78a3a03cc00e8c670eee12141b6869d0d6e20643f2857d19f105062578e5882632f2400ec69d0d920074098820d0d6e206429b84cf036e07ac23581410baa17ec47791ef06061ac6281893c8bab00741068537099e06dc09881eb08d6050434e86b710321b244a8924911dd050634e86b710461e140a0446b834e04c400e81b703d6133c29b869d041a1adc40c87810d92175423585fb112e1a7435b881f0ec60c2c18886b112ae4aa422489f313f511ae44a860124aa27fc25c9316836f0834267853719ea228434e86b723de06dc40c878b08d64b42450c1a7003a083434e86b7103214dc2678fcd19ea1e0436485d526aa225e38c947e912b1a7435b88190f021b24588942f0e322d848698a62899f076c26748259d6a43cc06d88248fbf0c4c18588d2899f133c29b869d041a1adc40c81b723061e2c2fd90ee8f171b2447789488d73037c03741b78262007434e86b710321f9485b81b6899f)) (q (ReplayFast.packedGroup 6 0x76c04585c90c6e45d23a1c1c1268e16bc2cd917503c106a610582f1035219367ef81b309d2067438641a9824206a2168c045038a1a3c821856303c106a606a82910c9a0b4410582f1265a06cc1a5813717e606a416c8b351566277c4598aab154e519418a91688c9b082c06a8291008a162c17881b3026e1932368c3cb1d9519365f98f748b1716141d2446b88d607fc5fa446b9da64f54778408b811645d2105c0d50b7616d4178820b08d6349400f83c080a702bc0ff8287225e014a235c0d50b7616d4105804503c200941e0420b81aa3dc48ba40d5a4fe06cc06a40dfa48648aa06ac0df01aa1b44105864c81ab1b4406a874305e217342e5846b033a162c386d35b0285162e36880d50b9a172c0ef81d701be082c2c5864288d7037c105858b054e372422a88a724964e1c06d846b1a161d1c64e913d0e191d1e2388d650ece181c53c88212196294206ac0df06761acc06a47438da21c640ed85cd0ca11c661788f830f96076c2e343a5a5a60e92369c2f105351b4636886d28e1b492c45391ab2455190e15980e70c851b4e06f833b01a91ae679883cb1c89047e2ce87fe81bf49fc17880df0d661b4c08f819583664eea08fc1950da6037c35981b317e6162c0ce86b90b96077c0eb82f12722008c08f81430566190a0cac6d301be1acc0d98bf30b161ae40ef81db035e01f42e585830b0a075c3229361032a0d32369c0df0da31acc9ec444b88963c8235cc2f101be1acc9d481b327a119460d984e917e619361788f188c8b4e1c09093728c8716742f0cd1f004d175634a87748b03301c96c8c0c8a9b3fcc692801f090e022c84c4537879639ba000c02d00560002284ce211c8e1774720444ba26e307a14dce3307963c320fdc1fb19dd052e8d282b681bf06cc06f8c21252633c209ac44318d1037e17880df1f861f2c340863f056e04cc09a8fab1e3638d460683cd25e63c3a09ac2f10de6037c7e18681056e1f2c31f8f83029617ec22491371e3637642e381db1a7604d413986511446201a09ac13520923e9c724414b85e23f0c34082b702661f2c7c18c1f05e2052c7ba85850b8d052e25b84b118e9037e06f814a832b1074290414b829625140a58951089223fa0a5c14b032a0bc482c85b1095244946068cb519c240ec646419585e24164379819506aa3d7c2cc858d0a9a3c440fd84490895065617886a5032a121c322829b0a120adc09c82d50ffd142658c858d1e22112e96c8c0683f707ec66b429b85e241642d8844919fa112c1ba8ca082970bc40a586f305e21afc2e381af03b614241aa829b01460f0a284c3c3090f028c8414195832a1d0c2d2444ba0a21f8c7df844b1952287a225cc7516921b1c64043578d26212a06acbc906ae03521b4c2650c850d5e1ab8d0d036633ac0ae8fc5193e12ac65f43579a1a0bc42738e4d05e21bcc7ee914b1d820d5c17886f30d821a0415b8fdd1e02048474e82c115f10d5e31f8d0b06960da206acbc901aa34340ae8fc50366082e1058bf717d612ac604420b841645ec2568cae841745ac64340d59a1a035426f85e081ab0bc406a82099f06415c0a5c681026e0ada06ac2f101aa1f2c7e18681056e171c2c281331eea306a06acc1b01aa1394685846b1f8a11246578c8719ba180c1ba91972301035606f80d51835037e09b938681ab139406a89410892253206ac5b109ca0bc409b82b70556076c8a58f6507c60d5c2438ce910f221dc57b8d0113a2326c53b8b6b089611040f28e911d66035406f820b041233440a58ea0890f11244e08ce315d62d7c0f280d51d4205246634333986a141c48141d5872e146c30f9189084a01049c281d500fa02742018fac846724942838c82841b226c2898a2a83bb14546ce86f522b24cbc199417d82fa144c282889e82fb22642838a2e82cb2224281888682a31a6c5f283c48263222c28389b8821f2e1c1bc8b92803b043c00e8af8821f00740b2810f041a2b22087c01d021e059409886c9041a05440ed853713da08ca0a8c1510262083400e810f0d92464c93881db0a6e07720a8c17d003a043c0a8820d02ca1b242438537046505f600e810f02a208340be86c9090e14dc80b83b524e108ce9908ad509762ad2087c10f026205f40d38165003a1a4424382330a6e4b7440c86c90d221adc938835f13de2b14460922507ca07361b681cc890f076c098417d841a059400e8ac9041a04c4364801d03b614dc0be89ed291505f600e810f0262059410681db1aba121c284817d0c0222444f2870d06da163468e417d8a6e1b242c0817d154d160629b8b7a8a132b1c4f188b715122a9434d8601096a1932243c5370d92466c2438c7b153622e455c8aa709764632243c6c915322b1c55b88b7154a12d45f4420d834e043a0bec4bb26410596098810f0d9200740d386d30aea076c5ed919b1912522a0a8c5fb266504c600e810f026205440d38ac882a313fc36c86dd0d2213645ed80f9090e0db40d3920320a21e5445a929b267242ec56b8507117104c600e813123622bca098c01d021e069c1f9410f82a204c4087801d0d6615d48f081db16a22b440b2876b10361aec2ea86b682cb05942848a9d13d21dbc546416593c62a643b78a8882a3043c00e8165003a1aec40c810f026205443b487e5217a2a7c4b789eb249a2a3a0a8c15102cb51dc85b80f92536) (q (ReplayFast.packedGroup 6 0x99c15b90d101e9099e04b80130522014c30d86f702ba48d40228d91083a162c44a40f58106107204bc01301160eec842401382ba014c178801301ea364413382b70d16020c20e80410b96452c9f593151a4a1dac7e486230f9617d404b42678b960bc48a59315008a3644133835b28da1f4a133c41d04ce076c82442678ed604dc35c40f580a60bc404583b901ea0adc34582ab0552020c9958f6503b201042e683b9077610740ce81af080618f46ff8dec81eb022c009815d05e2011415988430fa60acc02283b90f52173416281e1262a071c3b594210d71004e02982f10116004c15b908121a21a2c1558083083a0d8c6c88f65050e4be2009c05302ba004c6c890d1008a10741ad87d3077e076c932401382ba014c04586ab21a2011415980f503a6076c425884d002503d602290d10d5603d437e83a50ad210747d286150b0503d61598f6901ce0b4204bd24b224a025c4e992710f164b44915888d061e25d204bc9d508922712029c0530116025c6b840cf8c7e112a04bc08b00a60a9c9be9387258a0b4c07381c1004d014e0458fc5019e09cc02982f102ba03d42e5915105120adc7af8d910106025c0ed883524ca0da414785cb0535025e17882b70116025c0ec826726550a3e3269143182e416c5574289819e03d402985cb02ba0bc4045804505663644073828924ca025c2b294211eda220c6b7844a8513022c0e9802704cf0edc0ce828881eb033c02982f101161aac07a82b721021a2c13385ad050f10f413280bf033a0292133c2f1056e022c14385cc81eb022c07a855f008a0acc0eb880481eb057402985cd0f060e7c3694097a4ca025a067c15d00a60bc406785cb22964c5413381db0ede4714996898f1332264c25c8876819f022c17880cf056e014c0ae80f5050f077ca2140f58b9a0e7c38640cf80a6057406782f101ea172c8a5931504ce0acc073808b0aca266ca10888284cf1dbc3b540cf82ba014c178808b01ce03d41598569224220147b481c10b9a4c543b584951105014e0458fc50dee022c0298291019e1abc1a58266819f0bc4045815d019e0eec1db8287056e0aac0418f650b921c32143c13701ea039c9ae802703ae172435c8782819f421402940979ec60efa041c0492679014e37b82f101160d54029938726fa0a9c08d832b019d014e37b82f102ba0d540c4833904e2198c30c839f05e21bdc1aa81af0116121c0c4833904e2198c30c87830c2209a4a37808304da09240c7815d0c96122419d828700a604ac1fc8497236e169c058867f0a6e10ac04b8f9f1d41025e747828f1d2e025c74943f987f214ec70043f98c2246da029c8970286128c8db820b07f2000402943f98e12381c7218e411c76384c04b8e0a84170fe410542878dee198c30c81af28de020c308864b067604dc090853b0f0646dc44b8e650a1202c47ba8707050d1426384934d0a12274a384c8791251169e0008709049a014a147c3cb1d3d033e35782df0382033c84a8d1f051e169a383c89707f207fc1e48e2a850f0fe412682870e0e0f3c1e48e0d1c7a10ac8434897912e0f3c1e48e24912f3bd4713489586b61fcc1df865d24c9224618a8069267d222e1e58f2291131654a104883903a1ae243cc3c91c3e38941148e0290ef26644ca898d132e21fc863484b8d9e159c402484383ae157c40248418c22199a402cfa911da009a3f1cd91213a35ba3eac6cf0ace488235cc6b90f970f241e78e3e8f2b186c33380890cc51e2e2fe85fb13951dde0c590a08edf1dbc221844913491dbe4e1844513411dae0cc8998811706940454761983a2f7c2238c0a8117057404547478c6243b450282268e87491400b90331fea470a38ccfef1fd60d520a5d32b02951c3614d87828da31bcc58f467f9c360f2c76645ef8a6a17ba31bcf0d08223a021fcc3cf0792385a0d4c35b2721022e93f808a81ab089c16485c8811703540d4863701ce03d40458611035e06742d185a1041244c42478b0718dd06a604580d50cfe0bc437b8611035e06749ec81a9008a039c1fc83550da217242bf85a10be245746f146d18c2218c488c43f985e2184414886570412070c898897927220fe46b7467f85e21bdc30881af033a1b4409b86c10cfa19fa368c6111fa21a2c33fc5a10be23d7c88c4651a2620822326d32d110a263c4ad898d0d2a08e2008c0110be1190e2c685991add17be2c08f168b0702fc98d454d84d6086a06ac0d5032a1942104c48f0be10656179820881ab0bc406a93d90b9a077c0eb808b0b961b3c0ce86430351035606a808b05e61bcc1aa8189032a3f64360867f0d0219f4352848706723dcc40282690b0617c20cac6f301aa0bcc1aa808b0d9e06540eb81db0afe160c7d9834d0be217d421c92fa832b035404585c70ace1bcc1798355035e04dc9c38fd1090e1534838861703b2505c2fa83f72655035604580bf1ebe065406a85cc832b076c0ca40d5817e067406a81370f961c642e381958ec20b2206acfd10d1603543b0858d0bdd035630b81db0be2171c31d8288811749fc06a808b032a18de17882b70d02443c326419585e2022c0d78137033a34a40ca408ba4fe022a105c6d11c31022e10582f1036613a40ce808b03533f7c386408b84160bc40d481b309d22fcc06a86f706aa01143a1934d0116162c7ba899a81171bdc17881af06aa) (ReplayFast.packedGroup 6 0x200e1ba8802860706cc1f988d70a5e50b456289130606141c62549b1861e2cea4aecac5122651cc51e869d062a405a485ca35062a242a487c913062a28f2206cac518c216444d343f392ba10340ec89b103a618241f9846b03320dcc2be8755103e1adc22292f487e71824a3983f2881b25744d88609105e1ac44878c890d3a10324d8c95d003a1b3c37a8611136243046d384ff0c120fce35883f313c61ada1f9c69d07e5278e40c87e50afa0de46d749b192ba007430886cf1b4e2574a39882f13c5077626b81dc92bb057430489eb13621a7435b88190fca15f41bc895c93db24741878b44936327ac34e80130c12477c87e86b70ab220643f2857d06f227b448686b1114e074c4d881d908d616dc64a49eda3be004c367861112a2369c64c49eb8c12322435888c1061e2a4a4f4c37926c5279e2db85a293cb156487e41418d360502239c37908e5259e348878f0f22259c393440d881a1fd24f1c6090d61277e28986b093bb18241bc84ce8faf03e449a44cf8d22133c33586690fad1dce0f38772935f05247de499786f2265a44cc375135d0836106850f0a22226217bc1db05ed0b0e2b682c28efb117c3be47498a0e1d224edc25d1bed1c3e187870e93ab03e47bb49d18972433a4e4c2790471270e304860318d527064a287f716c525764ae89b98d3a2b524d8c29127391ac629786b0935f12ec6b4429f817e0a7a1b8c50f09760dc44cb4983930628f208ec11d03f1264e4c984af230d257e4af89b093571174264936a934b158430985f5286a0b224ccc6c9197d265e348846f10321ad4334927688df1edc2374993932617ec3028c3a932b028c7f640ed8d1203b49de4993a30e12bc65e4989931212cc25e8bfc9313262460640fd8a3a006c07e8196931312d465a41f183e200424c1c60d0c0a29fa1eec3dd0aa52606366897a92f302b486a4977833e06c42d049678cd2455a237c46f0e4d25965a58b9f193226cc51f8ad492c709fc77c495da8e62d2c619892519421b34187930292b70c3453f49598e8a27ba49fc2d3093a24fc9864803897643ca3a0c8030e81255e4ab8d2b11a51ac6358901692af0c3418788ac92ab06cc8e249038fee240a4a8c6110c6216dc941494d8b6e30424a1c88f0a0e26f248ac2c91ade086c051908c8f9724540cb80410f95246e48d896692830b7c0929076927f07c449449398a260ee23a9c6190b7a459a0dcc753037117ce6c8909d0be524d62648d7a92630c4c903491b94fa2f2c53e891a9253039ca35423584f208d2463c607118d178e2f190bc922b1f3c93d478d86161e3244fc89f2641237e46f89151395227e44f901692474dc418694a2923709e450c49158c0a471a488c2772345241e5258a5509562992321c5b30c85241617892fa8e8b467c3a292a891ef32dc64848ed840e4fd2474c609185d239618c8e5291c30de466f48df8c12471a46ec1d70ac922fe45f89650c1a26920b2c1650a0e14444d545658aca511246dc391271d23464a18923095624c2465cf4126ad1dee0a4877a8ca31bf432848c784f237ba45fc6070c0a257244dc19711364a1245cc8b911d20c3c58948bd99ee17f48b947758a0e1dd245dd2b90e0119fe33f92e691730c4c18588d0916f17c42f9856d07f5212ea21884a916b0e248d2488b80fa02e444547618b4217c229fd42d0ec1045e974853f106e045a459c60b113122c665f84af193d22be5f684af09762fe215fc6b30c720afc25794a091572e9c2578b9e8d6319ac1dc42338466144435848a189f248f422c8c70913f1a6434e8ace9137010c3e54895912a181c3058bbe912b285c3018a10911b2c5418788ea9117424c58d476198ba183453745838b0628642c1876090ef2c541518aa0909b0de48cc853c908736443f985de902747a42838baf248e0c6457247958a3e112a369c7950da50ede7b8865c83a336440e88025076d0406080846a8fd30e7490747d98c06182c45447cb832e020404c815e8f530dfc30a8f1e8f2b0c341888b128f17118c8f646d394020c2c50c45098a121b4c67d473f8ada1cfc161476f96c62eec18c8af0876f15b41db476ba7422c02110c5eb04410a261448ce6857f0afc1888761862622aa386c6cb15c90eae1b183ab1b711b4e301860918d119fe33f86d319211c261818af28e0f1854548854d0bbd1b4e1b8837518b519fe1b983751861193679987608903137c24086e90d8118e655d949c8b4f18547be4583862a0c4447445378d9a2dba284c6050c06316a235cf41204d112e36787d887f3222c71b43a5a6561cfc1d243b98d263ec20e8c3bf213a364405181d0876f184486285de874b1a2c161932a86d3328425c8cee86734394666432984360042168c30d16d90b0e1fb8a9085671b345b3428f851e181c302860314650a3e1478a6b0c1a3162147c6090c1628e2144cccf0a4a32ea142ccf119b214946614267a4e21ada04bd37905a5004e93f81a50025022e0e981d928e9004e0d982f105aa004a029c285002d004e0458fc50026014c0e9808b26fa35c415392c50651014e04580131ae2004c045937d05060b14169401380a60bc400986f70c36025c3ca83550312099c6c882890fd2198a144c0b708390a1e161881311a1099e02980130dee0bc404b83550c36062419c86390cc503d6235905c812f014c17880971b22)))) (q (q (ReplayFast.packedGroup 6 0x250e37b939713ce1c62491c013076a35c2487c69317cd242e35682271eb64e2246bc6cd1405234e291870e914b1aa437791d90d82049442c488d9fb221de273801290b30a9c9b242ad88ba0ab494648538dde170435f482b8c2a02741fa9104902718541d543a390560e8c241464d98da0de465141358c9a33b409a8c1c9023146c20d4803a876308a3efc58d21d91f5631e8ddc8ec318443b042c38c460b0c1fb823f1f11102e6c38cce870b1b3ca20414b83a60e140a5439986fe0b0c1fb8398832f180c287840a81e71474079921f0d1211840cb40fd8d9e3e4203ac07501f91926367861705c234ca2f9cee31fd6198a2c8c5a122e9108e04f80a10c910e1628d82c3070a0fdc11f8422834705542f985910a5e007408383f50faa0a2c0d147d5820e0fd4835821503451d1e2b387468be714bc00e873f0b2218540aa85730faa01dc89882270be51f562978155003a164430a8573071e194431a874b8c66068a03bc51f00ee45f21c7c51f00ee0e3a2c8c5910e1b069c0aa45918a5e007430a86cf02aa1acc542458f87ee009a297c1a502a914a61eb85ac881740fc4cb43f38c2a0fd4a0943ab875e0eaa1b4c5cd0766171218dc61b0dee3ed20cbc617032e08fc2fa85f108722fea0f5c3f318c105fe30583b882ab07ac3ef81550d26462c0bf83690d3a1adc40c88230f021e14205860306361c9a205cb6f1c962ce21b4c1eb0fbe055457d88c115ca180c28386b082ff05540f58aa10d3a05fa18dc943102643320bfcbcd11d62ebc3018507202d05560bf81eb003a1b3c20285730a5e0894316831b0c6243b4113910d07c2081c38681990fbe102c29484bd0d7620640aa87810f6e1f349fa8b5b10063cf45a5836916aa1f52294c6b315e22d8c9fa8989216e3f8a205c7df11d62ebc5dd8b1510ee26bc7a2431b83d649c435b88190fca0c6c36d8db513c50c6e93886b7103207ac00e86cf02fe14bc31685290b1e102c4118785102e1de40f5831b1022208c3c28341078e208c3c2881f0ec620643a581eb02fe10148f483210632353c4bd8859068a46142c8431b8636339a205c8230f0a20643e687b70e9608945788ae510a623041a083450fba093c56f896b15265004a3b8149063a1e846a090f31a9a149c205458f82fe07ac3498bc511d62ebc5dd855715421f349388b150d8e364c5d3845912d62592294c6b303d60074367817f0a5e18b493886b710461e1440f876310321edc11284050ae617240cc858f02aa14a4408d425068114a641187850682208c3c2881f0ec60c644bd834523ce164218dc76f138e3abc5b14155a45a208c3c288210efe20643a58af115ca25c442988c1152612f47f081492652179c1a281670a4e14a418d827d02a9163e5e2898b15422ebc7c08803174e42dc4b2452f83d60074297858f0c62089c386c5b71ebe19822c7c1eb24e21adc40c87e50b1e1b6c6da88a48b1f163c93886b7103e1d8c40c922d0e1a204453a896903ca45fa36acbc522a6286a2c7c1eb02fe235c00e452f83d600740bf852f044e163c36a882f040e243c91686b710321e043868f3f140620463058ffe8e1b1c3490489ee8dab07ac41781eb17522ebc50d890f0d9622322c7c5670c62185437a93530cc514be0bf81eb003a18540e84369a7fe2d4c69e89328607155c2c741eb82fe004c48581eb0d3a49c45ce88c112d62b240d9947713ce2a4c80192f483d7460c0ae86b7103e1d8c40c81b31216004c0f589d3129e2be463183031a164a445b64303a2ea168c31285b70b22340a0f5c90b036607ac36d86dd0d6e206436a88210efe1edc009869313820bc418187f716b62d2c94484b901b6361c15b914503b20eb4995430385e21edc00986931182234c492893d05464a2422c881101b6155c15b9377129507ae35b881903660c0c29786930c0632841b48afb19ae07ac5b7430392160a448ba83031185242e0d9890b121f19ac334869d13de2bc446089230c1614341dc490b82ba255c485452f8a5e405c8ff892527c63232485c1b3224a1adc40c86b30d26462c80b9209149a50544f78a0303d6296a46bc5170ead223630590168ba70bc40f6440d87160772098c1310a1a48ba181c633120905fe2b9830302fe2b144898b8f062651ec6ad417f82fe15cc18189b1122505fe2b9817f081a15cc18185fd18ce15cc00985d30606269c56289c30d3a05dc35b8c61103e07943b1917e8ba715cc181817f111a174c46b942d081922362b98c57242e243c35845d382ba15cc2e983030a5e2574009828f0dee25322e9c303111a05742e9488d8db6477c48545d3a4e20c0c0bf8c55285a446c619430382fe0c0c2e987df8fbe22324f1cbc50626252a2e9c609081b485c358430382fe0c0c0ae86090ba619ac35b88190fca15f41bc8ca1088e3232181c303081a278c4f2c9e70025278e30491df24e2279468145d38c1243f486b869d28ed103600988c309fe05dc30491df0d62252c1878b6887e7339c8808c9882ef18c40bb43038c1205fc90b89570d6105fe0d9801d060610341f9861703b2074c29786b3171e2b1448989a718d6270c34e831304fe405c2e991df1eb237bca3981e318c21554312846b02fe34ca206c30303660fcc00e86cf0c2e369c37a8ac5134e312c619869d0d6e206440f87b70eba1d8c4018be1129a3184206920b1e69) (ReplayFast.packedGroup 6 0x1bac31286670ea617042db81b305ce33fc8a78d070aae2bf44ec86a116e104a602786f50aa6146427f86eb0d0e3fa410e81a103660adc09086f50cce095409482d904e24c32094c6f50cce17043a9824d03a604a2126c331229e22e415b804511363d8c4bb83a71ed609aa0d0c6f50aa608743a9804f0a3213fc7f48681054e214c0d083311172453c12680491ed625dc44d826b8d123e6c77e41a1834246cc1aa424d8dea154c375821d0d021a343a985190dca203c1548fe9025108760a386f50d0e3fa432b80bf03660f7c4cf835b041701240ed83a6828f1bd42a985190dca1bac7f480bb026649fc01d813b056e067c34686810552082c87b81468417195c2de880f025308744f840ab8dea1a1c7f483c7041649fc1e3839f025202aa105c3c7009e1bd42a985190dca1a1c7f4889b24fe076c0ef84631106162c12a857f0b5e07dc22783c711063dac21e8657112e082c0098977164a04b44ec914f03fe0fe440088791475013e37a85530dca1a1c7f486b3009e0f1c93f80ab03be220c2bf83c70026114a055c3c701560e7c35c404f83663fa437a85530a320d3c3758667049a013c4f882a704aa13fc8c5882f12ee09ac7b1840f0b6e108ca2691af05c5103e60a91b1183509ae34885bd0b5e27f450e90b0843b25dc88e404f8dea3fa40e1826b040e095402786870c4a25dc10e81db05a623242f18c67197e050464f434f9fd21bd42a9851911361a1c32585410cae02fc1a7801324fe267c11281db073e06641738e811c663c7431b802b085625e21a7c0bf0cae3fa437a86870366107a027c6f50aa614647f484ff0d0e013c32b80bf0b36103c2d0834f1e31168632b841f933e076c20f835b281d107e1ef8f6b027604cc20f8fdf0039103e13286570026267c0ed839f081e18cc00e82e71e31103e009901f265a45dc98688c51d624c84798840f162d166e32b83c7002649fc4cf81d91105013e37a85530d661b943758667009e0f1c00980ab0afe114e0fb844f049b25dc00e40ab878e16642e4404f8dea3fa434380ab0ea6013c4d389cd136642444de404f8366013c05d813b02663f7c0cf85a10039013e37a85530a323fa4375866704aa226c3258541009e02c44428fe90dea154c28c889b0a82192c02780b112f9013e7138e071c86013c70c40ab8dea154c28c8fe90dd6199c12a889b0d0e192c2a0801324fe1aec40c881f0f6e1d742cd898d1c4e080c7038e43009f02ac126804f00ba10ac22987ad0f921e2470981811a5e383a4c6c6f50aa614647f4889b0c961504058898d110b07fc73d88851ded26367f486f50aa6146444d80b10c9615044bececf1ce622162158a308b374cb44c6898f110a26444be918d081e43ca12ac59b04a928c622987b1145f1c5488344638bae1fcc094c6b903ee445480486a708c604a4253468998b646c463240d98d121a2c06c421380c2084a516d037091214d2515cf4303f5289ea348a6e944b004c1984a2380260072361c4d50d85120607c89870901287e3788f469433181c94b4a17824a4d3250ac6a50b8d284617a84cc94130bd49ed49618d4a258234fc55f0b621a9492982bb1fe113ae5fe869f1832305460d8c210aae13aa502c5b5221d1d5e28c8756930f1a347e8427b84f62efc4c38279142127f635b86991831234606190e88003000402a48cf919e23421b5c6190dea197421c836b211a42ba44dc0b72385128637384a090832104991474b9de63b240ff8e368cc30c4490a4385870a457c31a46558a3a4b9452784611135194e32a86528c6b14bc00e43858cc20e143154293852645da1c2c63121da18441fb874b070a16dc31a43859abe0e123a5d0ed07ee159c31886cf121615ac03a8c048cc3068c315463588ba5012110c6f5044217641f142218dd60f8c37a8f5f0362198c0cf85a080ef070c31a82210c3601dc8988dc30b7a15848b6422187c618441109131008a006c0e1821b1ebe1f2c1358fca86730ce465c42218c6a16f40e18f5f0442198231ac9fd07c61d2c03586350c5617223a5c3e30c221d2c03b91308e9727f40354635838645b43a5863504be19823a5c1c322da27fc37b8fb90e961982500d09d0cb927fe0e1821b1ebe0f8c31a86110cbd27f64fe80130dde070c80f821b07c618d497849fd81363d2a45dc603117527ee24785de906b0e3403543f3871a15846e191930c3e36e441a809d07e6107402090e688371634979841a8393135c0e446c38d4e1b0a0fbc5991ee107c67fc81f103ed27e62148407037926164c2827f04f228224c2ca4904ee2e6a121c243053125ce4c28973174927de0518d188897145c22549f39fca0a7a4e5c61f1ea1261613f8984936326c4221844514c526c6a538a38823b3f7c02281d7023a113a123cd6321c2091a4b0c5b10d7d09ee13d82771fa909ee4b0827b13951ed664987b5236a11c23dac7b51f7e26c467048fd8a3e41ca452cb7f17be23f451382770471158e4528fde81db0e440768586823b1a2434185630d5e4c9408e802693e34deca0b44cb84760042156c2ad1fa5029626580a493d71b3c30992129383081c7aa49b1997225245b386c7199926be02091f084433d742f48221256d16ae2df85aa932f181c80392968ee31dc4979858692cb07040fb495d857616dca1845f3838217ca4a7c37f0839253631f8e391df5)) (q (ReplayFast.packedGroup 6 0x3af201fcffb1ea600fa023c0071d7a011c76181331c2a10ac08f4047805644b2003c007008e3852003c0071cda166c02bc0cd1d820f3c883871b0e7a02a401c8541089a10b42148ec71d7e121402b8eb8800f0334760802b009a3fec01f8417080a3afc21480471c2a02c41e780c70f621ebc38a828100aa016400390d1047e0fb498a808901e9011e023804d0679053e9fd8e14818f00ac026803f019a3b0401c854101620f3c06340cd807236640ab814f02d23af4023847b06b6092c3e9935d019a145c30f907927da157c7d44169829e04e470a811f085610a476193c71d7d055e01c804d00563fec09c8e151b32055c761842b023e3af423d81051d89055e2a3854b0489053e2718038823f00ac01c8541039e4f4c2e881bc805700ac0b88e6c821750dc70a40c7880a105c0ab844c805704cc08f8ebd008e058401c8169033606b4750802b0169024e70a83cf09363b02015c0c702f23854054804b00ba3b1401590470126042c21484891d7e0f4c2c6402b9c2a00ac054871d0e2237ac03691071d7e10141e383cf06ba3b04150858c812705e482380930f121b8c0a7824906460ae41978eba823f047c760813902c22d5c70a411f816a047c244848b1d8610ec167411f82c2047c391882c823f3e7481b811e817f441c0548b4c807302fc75e803904370f4c76240bf817e0df4761821b1d82048474a93051f3a1c5c9e983ef826638521bec13306f90f5e69a903686fb048474a8e1527a61c448238d27145a3a8217dd0d11d7109961ed8ec4843700e409bc3d71d8900e609b8038839f0134202803f082239b201cc0f900723f8c7604039807214d401c821b1d7a013424490090de6073c70a93d30e22411c2518e95031640dc0da811f82d23a8201cc6b3009a3b0c132811f0072385208fcec31d82150c760848904363af41e684c102421f1c74a9047023d0996760821b1d7a099470a83cd0b01099610d8ebd02463a5424583c917f9086e02380f91b321f4c1ad83a1080a086c750824b004203340648e9504ca157c7d4930f0d4a2fcc337426586b636441e083bf21b61fcc3f18ebf0912028c2138ec3206e13d439d828107de088c82e424b808e40a43e9421b81f2011c3e980cb205102ee9e9871b0e7a1c5c39684bf13f2122405d41cf809a00e208fd037017f349c75040bd883a0bec84f40bb8b1a3afa053d3d3080e0d6439587128133099421c848c80e702b4a03806c80df04ac74a4057885a10ac76393451d8500ce2088032809b013404e8099013634fc05f8e6d1d72015c11282291d66073c10d405780ae1c8404c809b013a34fc73680bb1c2a00ac0538d2300b601bc75e80731d7d015e04c809b013a34fc73680bb00ae385205bcd2f1d29013605b824b1d7a047c04e804d01363e1475c80bb1c2a02f47608453220e403c388871b044a08a43c3873d1d661f146ab8ec70b9e17ac8a38ebe8497047c04e804d01363e1475c80bb1c2a114c807822504523acc02491310b0a3b120abc4291d7d047e202804d08123afc20893ab1d7902f6026809d1b323b1424b83d7023e36da026c09d1b323b0c02685431d823b141eb80bd023e0f0a05ec3d7093212547cc40b987ae0d8c1de84950f5502d60908e9480e71014846405788a628ba026cec3009a015c75f8363016a39b405c8eb904a2092c7638eb3261201cc81040b59d86013402b8ebf016a385405e8eb904a2092c7638f491d6502d602b8ebf0856114c05380b501a3376c38d40b588a6441a02bc42b08a6015c3d887af0e2a1e74140907b016a3ae405c80bd08c639b205ac453049e09441258ebb1d8e02d473681571d7a022406885a082af0fac41684f502c24eb475040d1a616440a05ac0b51c2a3b14763845301123af4017840706b2451c2f1837c80af114c053844d0812101c7368ebd01723ae41288156809b02dc761842b08a6029c02e80571d2a01340c0862880af0174761842b08a6029c04e809b0176512c70a8eb9009600ac32b87c9012a3a8475d80d100ae429c38d84110e7a3af48fd81579d8e022476240d181a238540158eb908a6029c98591070e261c6c83d873d02ae47ec31946578056114c05387110f5a015c22691fb261618ce2088ec701123af2314c7890f5a166c226445388a63b041e785a088a7114c762459b880a10247b58ebe88a702742cd85990176114a2cdc09d1b32166c3198ebd16b20d6c69b85891112126c74a8629017e3ae2314c629016f02dc73646299d8e193c1288ec3009a10b4053809d00ba421c4ed87311d7618a42e78b1908064172319c3cb0b4302ec70a459ba2b63af41e5858b827a3852097c12f1d2915fe8988eb2890b403c112822920423aca231d1071c29055e036816102ad114e70a83cb16b23af2211c6930c061c7a20fc6cf07523712207c6ef20950fe613c92ba874f41848a9439f85e639840094355a34215da1a7d02f20d50b8e35482e90d7e418c7ee42a98d4a1af2135c3cf214d09368ca815e843b14546b5420b8a3a03fc24241a18b7a37144d289ba828f37049e440ed8b7a03b2094d0c9270e0b940e1905f1a5902ae2228a3c809f1bd42a980ab0252013c2eb8fdd00262e0428c88ff13362ad46038c190ef62c9a027c1290156013c6104129828e04a40d0865704ca3e8c1ef835b0dea3fa4343820a834304a402786f50aa6) (q (ReplayFast.packedGroup 6 0xae41a5832e806f10ec7618e95030200f470a80b10b12001c748802d0096002475f8063009a4d0401b8ebb04ba276c325844524ca44d411291291cd900de05080a306963454885823d048d00ce0038e91007a385402580091d7e018c0268ec501123b1c21880b1006e00cc8ad849b1d863a5405e80c303021cec8298de528c2084c83d824904a23aec7598eb906960a5c112823d00b639b2019c039006e00cc0048ebf1d8a0224763843106b600f470a8ec1079e011c761854317ae00c47e68042808f00f401b8007008d00e601b8033007a385405880091d7e3b140448ec70862001c748802d080a00e476083cf00aa1c6c39e844d0a863b0c023c4a3028500e601e8e150162002475f8431000e3a440258063009a456c24d8ec31d2a02f4061818120a63794a3082130492094475d8eb31d720d2c8388297020e4d6201bc0331d8a00f470a8d9925e62ff42ce8595079e3b0406384df020900ce7628007006600f401c84d900ad00ce26181048063002475f80071d2200b4058803f00aa3af438d873d089a101420490691cd900562da840e8013002400a80468057001c74880c300dd005600a8ebd001200ac38893d30b1500ae0049047092e02f476140158012022c05a8e6c8013002473680151d7a105c7b54015806e058400a80311d4200ac76180071d220314760880d00661cca01bc0091cda005401b802b1d863b040038e91009a01fc20b8ebd0792150c236806d097e122c02c406d800e3a443e38033a08e087c02c401580563b0c1f080148057001c0048e6d0066105c01e8143094600ac29a4059824e3a5201ec04d0f7a3b12019c437001239b402680330102007c1fd4033801239b402080331d7a10dc0038e9100623a8406280091cda3b04026807f02c2203439983ff0c2e173c0b084371d42013412d82151d6605ec75d8837116d00ce004808b1cd900c60048e6d00623b0c0b581ba80630024736816b0062002473683e1002a00dc76085430a46001c7488d31082e106475e93b508da24646bb8fe911b22484443827f1d720fa47624031801239b41f080151d82150c21580071d2205846988405082e3af41e48031089a1ec4829821f016d00c60048e6d02c202cc17d40159c2a02c400a400987c200cc0188ec31c2a3b04003803d1d4200240b09163028500f605480071d22058c39a80f500b23af2019c073086a019476080071d2200240b18ea1030a049c74a80331d863dac7d285a70a7500ce056842b091602ea018ce15015200567608ebf000e3a4470a802d079e150c21580d100a9002676280091d7201b470a80150092001c7488033018a3a840618e950b0a00c43d38225045215fa018ce15009236641e383cf01260d6c0828ec10782063423a9126801301b40038e910066030c74a8015007a03341128009078e024c1ad92650779002603680cd044a385400a8049000e3a4401980c31d2a0024060803d015a00c402680bf220e101420487151d7e0d749a8938d03863b0c759842b01320a747638ebb0306084a066ce15000e3a4401980c31d2a1e9c1e7812b1d8100ce00a80071d2200c4019805900da385487a910680db01cc00a4033806600540038e9100623b0475f840900da3854039c04d286d01b61e780be806702b40038e91006204f470a80331d7e402c6f54033816a00560038e9100623af45ab882d1c2a1c8439b8015079200ca00acebd105a1c8439b8b571c2a001c7488031002a00ce76080e1000e3a44061812e802b20b43908737015a11b44068015006500f605680071d2200c40668ec1007a3af41e4846d105a00cc390801501c500f60668ec10c9602b40038e91006201341ad810b1d7e1024214806d00e61c941e383cf0e7a38547628451007a13b42a190db1d85042e02c804d021603d60038e910062515405f40cd827a001c74880311c2a2d5c75e80cd017e102475f80b5816a03961e8858c819b38545ab8ebd0c9602b46cc83c700b20d6c8ad8ec51d7e25b47618deb08121c8439290530e7a11442a080bd25e616742ca85b5018f0d6c274847509b61a3a05ec0071d22122424d93d71d29022e02684171b3e0d74045906c816b0f4424480071d2201649e3849b1d863a540c0934f1f3a1c5c883858a80b30f1c02680b500b2053a05ac3c7009a3b0c05e93fb016902f67b583c70b1a122421a804d082e39b4056842b01763a549fd8092817701740038e91009a030c0c08dd3049245da05ace15078e163424480071d2200b47508f6b080a105c0498e6d015a3a540b183d700d901661e393c7079e3b0201ccec5020a00e2021c40508120e840218e6c80af0d6c10d83bd084e163475f8e150162001c748802d0a82013476083cf00aa1c6c39e844d080a10240d38d9f1cd900e601c8ebd0a82162c01f8ebf008f04dc2c6403fa7a617444fc4039800e3a4401c8e9501863af4760803f1c2a4f4c389901b01c900fe0d3826500723a5475e8ec10792001c748846d0b1a2f8c75f848b080e3b0c5e88549017900e6093802b9d7a3b041e480071d2211b42a0804d1c2a4f4c05d871b07be1cf44fc8ebf06c610d49cc848d0b3216dc763842d23f606cc0de8eb9080a097c14c93cd07f9001e05a80071d7a00ac01c804d1b32011c761854f039e04cc70a8057007e39b2023c0471d42033476093051f3a1c5c1f7800727a6) (ReplayFast.packedGroup 6 0x264c0d684af1242076c524831517b906b6020892f187a010434881db13ae294c11c81b312e506860d3819ba5b6064607c815d20ee00720c0d0170d36295a0a8d15f003903be8af81a5003901360a881a7046601340a884a901de1a6c25a8191030237f41b680f927250606486818111f1064625a850702ca2434600818181f207220b2c69b230503be02681510db206042ac89330a0e0d7c7ac404d895201340bd8165124e24ac28280ef066505960bd85130a0e30d40778ca4809b01340a884a9095e12d40cd85130a0e06441308b1d184a06cc8c980410a66059463e8963190106460c88bd51af22b620cdc19b11e624dc6bc8916833714140cd8261163a24040d99193008214cc0b2891d12c624820cdc19111ce35e4609419181de523a026c151121a060425784b50322141c4a3804d123d06466008c0f199506064968507194d05ee499851118f10546916898923ee05ec8fb92a728724964920815106da37f4662417b8a16140425e84b317fa4a9c61a41799336307c13c929882e30e7c9e0416b82921e32061cdab142a287a04cc0c3013105a634987e682c718244f4415784ee0e9a01dc2e90075053e25d8fb6806f48941e88036823b0a0c08e41438a2e20aa09ec50f08e504de15c81a2825f140c68940058c76001208bc43f022d04ae367908e824f1a4c470411f8d9a239208cc4bb1b15042e34a846e821312bc44941078d0a4eba080c5030ba903de0ef88dc81eb15b41d540ed8a1e2132071c61103a10386270801281a30bac78c40cd89aa3c02063c2f5164102fe8af81a2806f186405f92250d3e0e2401b40c585d2158a01fc7b70f9a00fa061c6ad21da18c42b386cf2266175c2da86ef1f9e1afc1658e5a818316bc3a340bf8b6a0e1c34f40bda7ee323205dc5ff0bc902de35b8819103e1da438580b58f36061c8c840b18706413a056c06b00ee0682054c1091395029e8a5804a81331bbc2da86110c6244cca01865e81270bd4240408b86ea094a044c61901d901fe2b0936e80df0e44037407d8a9a2452039c5bf27e101be2d989ba80b716c415440538b762ac2020c05b00e601f42de80530a2e01ac0ed804080a701bc03e86190b0a1bd402985510a92013c331805b0a3214542de807300fe226c93f81db0a560ffc173801d18da30846518801079e3a1a03fc06f00fa18642d785850dea014c2a88549009e198c7f5805b0a32226c03981db1a2a14ac1ff807f003a34b47ef407f9c0a31b2037c06f00f9014e0ed807d00e62ac44d785af0b7a49fc7e38d9100a501f630c86f500fa154487b807f01161bb49868088811701fc37a861900fa199c2a8834b06a602261b5801680ff1bd430c807d0cba43dc333855103b63ee40d6835321a201fc965407d8c321bd46d286190dea013c32e40738c3216ec03e85870dea474c333807f00e63694027407fa056005c21c87ee80fb16ec37a86830cfa1af4039c55124ad01be2de801280b71bd422585610c32076c92e805b0b7a4a0c9578d8280b7076c30c86f500b60742036d4af1c51016e74c90308083186c2c285af259601044454059958a111c57d4057960a074c080405581660d12026c1d5072e187c28d84d901ee1df423b842500fa46b4408404b83ca001a023c6a92501010e301804715e6180c65c80430c06012c02686d91646224a026c6031925010e02380430bf6180c36d804d20ee457c47a8cf901b6010c30186d9058626b43da404d959a2b6c54f896f284612bc1ec40478c060ae40239423009a180c5e0869d0d6a208c3c286030db643344e6404d8c062322023c60300961a7402185fb0c961b646498cf91972115c00982f1008e4032025c1b31359011e06d82b703a6076434588132721010e301860714dd00fe22c8824807b2bec57a862715f100ee7ef803b0dc20b5409c8fdc8077074c0ec8fdf01ce0a9c35485e08073452c0034037a5be4362019d25514c2181c6744009876a002416a811c80634d248454009801200b61d68f6480570bc4015400987aa002401d802b804600849c8400989a60b9c08a8465005a129c1d889bb004600841da803b005618646c190ff0dea0ad40048f2e8057076c1da89bb27e200c41788299005500c6178801c805b26ec1da93f10cfa42bc2c3862105e20074121802b92362532004c19101b2009a003c02b000e086c75e400780623b0401583c7000e3a4401e8e15005a002475f846d014d00c609b802b807a38540158ebd079600cc761803100563af401e8e15006e02f47ce871727a500de0158ebd00123afc2038031000e00ac7488ebd1d8211b401e8143022a04640048ebf00663b0c1ac8e15005a0dec3cc87390f0e1c6c21791071d4243e47364033806200f400384a3092e050a018c0091d7e00ac75e803d1c2a0f2c9e9803f0e2215043c3853507d64b64761402b800e3a4401e8e15005a0d6c0198489077a4944051842708763b1c761802b1d820f3c2a180312812192c32781a5053e3ae2015c35b006612241de925125e600ac095843b1d8600f470a80b11d8e109c2c4804b00123afc0318e95030200e401b8eb90c9e09444ed87051d760ae42434039807a38540588ec700123afc0318eb320ba095c8438731058d00de21d8ec31d2a060401e8e1501623b1c05080a30096002475f8063000e3a4401b87110e2a411ca3088d11d76))))) (q (q (q (ReplayFast.packedGroup 6 0x409403d912320be088c00b80a307fd0386070804a8497469c1264249a2c24152123c87d047b21dc02542298a6a0a2478e421f90b204947ef421b8cd6488c4f1894b0c1224e20f5c61f0d9e371454241d5802606ee1cc88f4821f15040aa81d519322f1447186bb10324e1c3db80db2512333a03ac5730d6603cc03a8783088615cc31a81eb021e05540d181bb043e42cc03a860906da498478a41eb80ea18240988155021e03cc0d181eb14420dcc83e8a5f070a26c20f5c075026203cc6ac40758262068c51e80f30ae61acc3c18155021e01d40aa80f3021e14bc0d18573037618d410f90b3043612f440a93a30c2e4d4424785df0bea1894103822906062e3c0f58b3327ea2b020f5c10f02aa147431a80fd0a5e1acc0f54229970a2cac9fa8ab8843f118422f80e900ea009a10dc10f034615cc0dd92610d6e207c3b18c37157a086c7c089a0843714bc0aa8635021e068c359851d01fa313c0f5c3850df5043e0d1810f18aa068c0878c8d01e64af48fb85730c12053c0cc410f821e440407981a317c2043c25c89d106ea1aec33988190fca15ea087c10f01e6068c0f58bd1156e086c5948a3f1339086e25e81a3156e18d4615821b089230ba10dc22711da2ca20f5c1eb01e615cc0cc41eb8c1212f41b986bb26c62062087c0f3034614bc08781eb1706110c5ba41eb834614bc8808b8e821f03cc29786b316f247dc0d18b87021e32343048fb681e707ac079821f034614bc5c7852f02822e7a079c52f03d6068c31a81550262086c0798a0e8437087c0f5852f0262086c3ee8a0c843f14bc0f481eb034618d40aa813114162e140798ba122022e420f5c13103d6087c53341eb82aa18d40f581a301e608a40aa81eb034604c411e851d048e03fc93d42478726496211ec1451a96296a114c1e9043e04c452b421f83d6086e31a81a301e6055210bc30b1e7e4db445187a283d707a40f591f703461a445ce86b710321edc10b880304361b349908ac51866310485684570601086e0d18b3a842f1824267901706f250ca0f5c1a306162e7435b881903d6084e0b18b4a83d70c2c59d41e983d2084c1da81ea842718248ef41eb8426068c0f54213985205520f4c52f03462e3c0aa8c290c6a173c0d1813123ee0ed49388ac518c2475440c881710461de43c28b3b0f021b34185831926da4edc79f816900aa1dcc19f4131826202fc0f441318262182c112815d105e48b435841e9826207542b9813101fe147411286fd0f9507563a78154826307a409881d506222e9c5cf8bbb1d0614945d741e98a5e08940ea915f12ad04c6112857303d204c415382e5272e2ee2098c13103d20754188821322be49ba109c1d504261aec40c87e50622454c1da8bc484271acc7f186bb03aa0c445c0881923ee182c8378b9e83d314bc0d181d506222eec2978b8f22022e7a0ead1f70c161ac2098c161062a182c35891f702ba0c5430586b10a1a141c09883c50d6d04c64118785026243745d441d183a218240ea81e9062a277a0f4c1d1128a1824285882f0d6107560e888ad02aa182428986b1105244043a7863883a329bc4e68bc1129209dc86e92c91121073e19588fa8393186c33141c58376074c0f441bb81f213246bd80d908ba20540dd835b074506ee00f80491355056e30e829113e1036622e80d9271d03a6012815a81b3117472f8fcd12d60e04074815d1fb614540ad81bb01b24d647ca41bb822a009a06cc4c5076a03640748617070225ac7c381ad1ed60ec410a86470bbd03661c0845d1cbe25ac0748fdb02b6009c08a83b508fa1454374815d0c2e3f34262935917b2423406c85df0eee4f3c1e98841052649e206ccf87037603620adc6170ade085c0d640e98392073c1c0839108ba397c07481c5076a0ec42b8875081d33f340e8811501d249e40c2815a83a30e0422e8e5f1edd073e0c483d50702074c22e8e5f1f9a25aca1e8e5d004e4fa444d914d20be40720e4c96b0e9e1b948aa8fcd0d9e49143a183d50a7106f69d882d4819f170c06741ad8be248dc2fa41a18aae05fa0cdc8bd03b629e20b2c6a3198504f629e86730279012e17986f30d8a012c2e08012809706cc37986c5002616fc0d0819b02ca402402589cd1e861fac3b3815d0379012e3688fd92296066c0d6804b15e106b637986c5002616fc3688fd92296066c0d686f30da23f640d0819b02ca40247a187eb014e1d9c56f8db102ba2b520dec9b7138e36c44d941ad95e6012c4e641a183421bcc36280130b7e33f20d0c15d0336155c37986c10342059434b8fd9035a06cc67741ad8d262bec5b78ca10d9a0a8c33c41a183361bcc36890091fb22b748a5804b13ad066e37986c10d020adc0cd86d101f232620cdc6f30da2402465d86d102ca066c0d98ce6833712ac6d887b70fb6102a0b2c6f30d821a0485f408b81161eea06ac5cd0b9218c406a404d832222c40d08165197e06840cd801d22be01344559369126506860c088c8833706cc0cd4181837a06840d6819b0082264c026869103b626640d982bf030224cc62092fd047106f60cd8041035a264c0d0804d095e4bbc5ee84af124a0c540ed8880835b22c40de819b181e06b42fd86c90d3612bc0d081c911e106f60de8c788393004c02680710626405a0dec19b0976303c5fe41ad833601044578c0f0336010495681a1009a) (ReplayFast.packedGroup 6 0x41d462582f513a9030e254805b199a021c65584b119920f1c32582f50185021e0258baf0132021c641405b80b6320c25b84ad19922844655405b937a12a40258baf02822b940438cab096233243788041034e016c66b893d199e09fc1898a8b16b505062548d110d520bbc0238cc90d8212dc25886e10dd2320c1568caa817f047c05f4099823e026405fccd9017e312c30483790282053c8ef8cab180e03ee1da8cce813303ec04c8c0681f703ec096c5c123c5026607d89bd023e0dd4096816d0f761d548b8857d0af63354304855718960264667416da3021354655412d8dde175c7ee8ccf024f2b940f280fd85ea00e205fc405023e03ec325886b017e24f418989bd024e33241e286f50a2e1adc8c58819276604342fe8a5b01fa3352093c00d062612e435d85e71042208c3bf8785265201541a2842b030609d4014820f113214c208fc469046604460d391f681f711a407d8cd9022208cc05f8cb08223335c07d8cd90c06047c6258111127a0c4c358411f99ae03ec66c860306f2049c267411181f602fc66c40fba316335c4de860308d2044466a80fb127a08cc18993b306ae201c60392b30c4e0bd47268cce81f7335c4de811119aa156413f80fb0c0611a408f91f70de22d6c0a68a5b1ea60d5400587ed0ebe081208fc11119aa049c8d8411199ae03ec3678615022224f46c48cc90892047c603412786162d6a08fc6150f520e3c9b3411199ae26f413f86030d2614445ad811f15ca34446848cc881f7335c62591fd01f624f41898111180e462c223812725d63322088cc4b088a335a07dcc4b19ae03ec2228c0681f70cec07d80b914b503ee66b89bd04fe312c1bc8809088e33248888fe707e102e65d789bd04ee089414c8cd70172332417a8dbd1b76017c49e80f122be4b045ad8ae506323b9202fc60727ba017a05cc9bd05ea344450f8ae50d4a023e0538cce811b26f415c808f19b20e7c04681e5199d023e15c80b9011e032e1788038811f0ae42978ccd0d3a023c00940b9857214bc666869d002626f40f28ccf011f464c1da8cab16b6076c52d8c4b0c1a075c0ef86cd061a4814664846b1962405a046c2f3073e00e2031ceeb01723ba2030ccdb137e0794573405f8f1e359a02ec30d132d008628f829122ea230c1a7400d801a008440c805d0d6e1a6443a869b0d7621943a7886309720d1c437405d801a008440c919f10a90086030885b0f02017402f8b390041018643187cd00be018c6a0886c80bb003402e86b7001a1a6c34c887510ba004c1da886480bb2174046808f10f620643e687810fca003406580fb00be017403082e5270e04a473b90a51d45032e42d800d019603ee29788728197230c27f801300be018c03082e5270e250c6968317060a0c2436d86750cee15e427e8866811f206404780fb10ae004c9be81db270e075c06540fb9032023c3e687810ed2017c031805d00c2004c9be81db270e075c0658845061a0c1c11b86770db213f443440cb8dee15942de80cb13fe3a92047c1db0f021da442d80131092017c02e8061061a0c1c11b8231054618341398851109e1bdc2de9164811b2174047800d0a5e0232047c85d10321f940468603011e03ec02f806300ba4df417282a7270e074c6da857910ea1554356868f01223aac73f816d1e9d03ee367824d04910246356930f05c2009a047c57300be0174030937d05ca4e1c8988e771d4641fc0b6909a811b20643b4887303b6212402e80610c0e023411b830d1075023602e8061046900360068839048e0234189885c811b21f402f806300ba21b43a4845908b6218c43280878d4e024a010c74f10a9003e34986de801b21f412381a7001a457c42d884910ba405402f885506324e943c0878f18ee20fa006c02102de03ec735805d00c6018473c800d1d0a209c81a400d80c603ec02e816f001e3a340c28e6b200a398c1228e8b1aa2354c0068091011a023c02f82570912131c42e885b10da2184919886304a60c64185845902224a7c92f8740801f00840b780fb1cd60914031805d0fc23a14007848900c6017473590051cc6018473c8d55010e36b409685f70bd20efc3c584d52715021e043809100c601742c485a904b239c2007c16f00ba018c07d8e6b0fc23a148028e63048a3a2c432848b1d12003c2738f70801f0174031800f001a023404785890b5239c41608d1b03dd06160b7806300ba03ec6aa83a910f6076c1228e8b1aa6095c263885d10b621b443991f706160944211402182de03ec735824500c601740308e79014602840af80210446185c02e806300c239e40518e6b0142057c0108223087a39ac802806300ba3a2c2ef825709aa3e1a07dc0fb00ba05bc0308d451a8e21bc42e885b10da3dac185850104a2076c1d48873084621ea07dc0fb0d4e1a949cc40fb81f6358c0c28dd52226092c36785ec830b05bc02f805d1cd2217442d831910aa0ba473340fb9e9205bc8ca931d1ed6147c886818501f605d212bc86510de14944364245831613da0b7c16f20aa01ec12286ef1f1e47dc02f806300ba21b443088631a821f443ac825b082a0de412b425b8c12095e0ed887284a721b4128d0891f7e017c031806109fa216c42e8677262105be0b786ef048b21bc03d8861088e21ea0b7c16f01fa0914126c06300ba018482a824d1a8e092c6aa424da0aa)) (q (ReplayFast.packedGroup 6 0x3fba047c08f1ec6004c04b882700ce0b544ca86a9008e0a9c3fe87fe812f023c35482a717fe0b6a047c01f0026366c0bc82991b7e04740098d9b0532007c0bc801f1a2214d42c08eec80e3007c60a86931276004c46a899b265a01c435888a480e3007c473404785ce0a9c15b80e7008a1d3c05086ad003e023c60f8097008e457c4cd80131bae49fc78c8e33013208940e981db0ff602fc777827f16fe15a48478070817f43447408637201d02860478097008e0b9c00f899b054e004c6b8927f013207640ed82b709d6039c247861712ca27cc98a4099853205e4777408f811e35c404b804705ce004c3a78f1901322fca047c74f05ce0a9c15b86ad012e011c0098dd71e32023c0e981db26c21fec8768f0d01424b1c49f40a197e60134316867e811f025c1738f1924fe375c15382b701ce01143a780470d5a007c4cd82a70026023c48582c5184206049638f64812f025c05082e7054e2502050c2e726f20b5405081c1054e0adc02280e712520d943e140a1812e0b9c10f4097812e0b9c15382b70d5a1aa4357867d05ce007c4cd8013027203e4092931509d20b6413180a10532090c0ed84cb019d028635686af0026026637a807e812f007c35786ad0d5219f48af82e7054e004c7f58ff905ae202c04d809f1e1213a415b8d97012e1d8402084ea812f266c60f8eef057a09fc57f408fa62a379c16d40258b9201042e5401f854e004c00f835b22720094173911f05be09b49864025804a007c047835b22720a9c173811305aa373a012c01f004a0d6c89c82a700260b9c08d912b25e626548e4408f86b6025a012c35b004a0d6c89c8013132a447a012c3bf077a07cc169401f81320d9c00f82a7004a0d8c05f8017211e008c1b287b30786027403380a11a3e1aa400982e722be0a6c04785c9008206d205fc09906ce0d9400f8023004a0a9c00982e7037a423c3d98995078502661738098817320142af81e08133026404bc067013a025c1de4099854e004c16a829b013202e47cb85950b3e2bbc80c8193093e257419a40b9817e02e42e440bfa2720a9c37791d91fba0f0424d849503f1026614d82d50132171c05cc11d0781026614d82d5054e004c7cb859f15de47740c9849f05760cd2049c2af1ec9023e354859d0b950236651895302022dc2044c1d903a64e42043d2d5126901fe1e18f71076e028c04e920c80c70fdc1f9402b812603e46ca401b803600aa02dc6ef23c9002e0058cd900c622345d7800b19b2018c354805b180e0ba4429833b0172296c0ed81271999018e4de8ae50016336402d8c0705ea3934047405189ce012a005c05b180e002c34c80fb2371002e0288cc900b6301c0058ccd026203cc52d86b7054e20643f290bd19aa1b3c0318cd70c063d0c7ac8ccf0aaa19cc356868f03a6387464191f7013212e45d790c32019018e0288ccd0262296c3f290bd19aa016c603806303b201fc625862b0c12477c667407f83a6185c0a5851b07165242031c051199a04c452d805b180e03cc641809902c62ebc0ea8c4a80170144664869100b6301c0ed8a5b0016335c031924b19aa180435b881927ba24f40448c8328ae2d6a031c05b180e16f40ed8a5b00a2332403f85611376320c8fb8dc306da269425c8c4b00ee1ad4306893d10320c54085400b83b6296c0eb81df00a233244de805b180e1adc13c88c7103e18943ae8447040a0804625800b23260e3466781e51df22b9466a82a7016e15841648d6f221a04ac4dd8baf07c20fd4a0692db05ca19640314051937a0d7c0438cd7011a2ebc13f86b710321da402881db0206296c66a84f116b5014604689bd010e335c5d7827f06be1adc40f875d040a014438588190fca1acc02d8c07199a180c05f87f51eb242f48088c8306da155466a862509ae14546ce847f07be0da422f81c31bd9040e0468baf010e335c1af81db016e296a046c103011a2b92081c103199a077c02d8c0703ae11ac64189bd010e335c0ed8a5b04f20d7c9c386b705ca036c40f875d040a002c718811d196204246554103810e335c1af86030a5e4e1c35b8f5901b620642ac87e50f6e335437c8c4b02ba04f46414087808233341af86b300b6301c0818baf017e1adc6418819081a1f946258609010d040e0208ccd06be1adc40c87e5217a021c66a86090df2312a043c05b180e36d485e8ccf12a2335202dc05b199a021c1e38013175e02fc64181030e9e2b92081c05b199a021c66c80c38572022e386807480b7021c66c808b0d3a0ae44de805b0d76207c3ae83c70026076c5d7801d14b64a7405b8ccf0182335a045cae5137a021c66c805b0d76208c3c288170f7e207c3ae88190ed20f1c00981db175e296c13b93c304020c5c0f182d305ce457c65582d9127a040c4488493189615d46414087810e1a9450280c309ca022a061c0870d4a030c17a8a1e8187021c2eb808b99ae11246644087810e022c1e385c70282030c5724141999a0bb45d7812781322824641408b810e333466786ef01862b946888d391f1647dc6558c8301164602061c9bd199e079415c80fc810f0f1c0438cd70dde18642dd83270ee1021e4de8ccf08923324688812680b7016c66c84bb097a12d46418cc917b632aa02dc9bd0952012c5d7814115ca016c66680991906021c65580c319ae175c6678f8103ca1fc40ab87e514b6) (q (ReplayFast.packedGroup 6 0x4a40ed801300be02ac02985af008220bc90b8967023204e41b88d8e8273004c09481db105e26cc0678a4c82332e3c2218bba815704cc09481d703be040436781db00261acc02f85cb01722e740558b8f088a2f32055c6b710321edc0558119194102ae05b80aa823329fc6358311023104ce09481df0202184c2b086cf03b6004c02f89bb008e363468b8299013200946b786971b9618946f78ca1179a29fc57d8a73097637d2097c60311d104b634e8aa08253022c093c0131782049c009889d15e5049e1858b66824b040c579407d835a01f410c8f4a823b111402f40f386ea017a064c0f92535010e2de86191b86464c1c683870ac24a3c25091ea805310ac014401183a64df400d802706ce00440ed80c913ca223445e913f0e9e248c02190ee8193074c00881db05ca04740948dc7019207b40e7843d22e9032644682e526fa17e415388bd0c7e17140338f211bae20641f3908f0fca14d41148f1d145603ca008c2e5270e4df40088567091e03249cd4011803617e436780110dee3584148915d120a45d2008c5f9024a074c0939347003e4df4013839905ca0cac0ed888d270e004446f85c51ebe04cc98a41278bf204940e9937d004e0cb432481af0c790496172938726fa07b4322812503e234b2092ca59091d0476094815b227d044e4598908820f05545e04103857205545e082b902aa040c4e68a3f16cd040e34e82b902aa1adc411878502062c2ca11833e82071a7415c81550d6e20643c0801d139a33cc13f8cfd044e081c79f8b668197079406540fd935a23da079ccf90c4e33f2063c53f0e4d017e07e80f300be1bc417a84e50d821a9460c405f803e004c5c0811301e61a94502810300be3054349899b156a307c13f860327962c9a02fc05f01e64cb401b80c703b6307c8fb8bf114521a54a058df080bf303419d811301e64cb447f8107182a00dc0ed8171183e28a40bc805f05ea36ea083c1070a1a266c07986a5265a0474007d0ab0f0a003a081c10323ed04765028c1e822703f460c410b8d26182c33041078626041a07ec589003e266c55a81e5003e03f4079410780262e02081c02b01e703cc0098b8106162c9a080c013003e0072079c01f1842288c0798c21003e0662059c24f016600a207dca19030e322a079c013170230844cd81db003e03cc60f8041008e16bc0678a28808f007c0098747008d03ce0ed801f14522ad434e80b6812f12ec04b40d5825e48f463a4033806612e489e40d38d96141c3934047808e00744dd85610c32210a067d27104ee033c87891d4819f306467384bd234501fe30c9273140100de01b85bb032900de06285bb0dde0c9c01b812d00fd00de01b85d6817f019c13340a5802616f42d140a18372199204cc9830c1a026204ad375003d01be03388190d22462c3934067812a019c35b869b198201bc050915f03b605ec65c8603228a1ac2050c0950d6e1a6c52b86bb00de4b0c96d8699197619a433581b322be0b9c15f817b006205fc65c406f8d76025402686b70d321a6c65d856700ce33043678697003e0a9c037868f001632e40ae86032376472c52b813106221ac428381a7126502663038c6a812f12f464640959ae20ed400f4093868e35c2033c0930366019a049c0670d761adc34c869b0126013465d8951003d024e03386b701261b3c3088097003e02546d3800b0d32010467986110dea19a43358c99034e140c4f1821b0a2e25dc0d88663014a0a2c0bf8a74812f019c37a86bb095243b42b3863101324ee47f48005012d0266318856721da1bd48ed8f6b0776025e0e4852d1f0902560cf80668127007c1da806700821adc34c8cf31a062da42fe86b70d32019c0208cf30d7612a433686690d22002c0d3821b1296234c7f440678d76019c02684a90d6e1a6434d898925b632ec2db86310c5615ac5f740678e9e019a047cce100e304c453340678d761adc34c86b31fc60ed4471400d801a025200cc00d003100ee006902c805300340144031806216cc0384031801216cc2af86ad0b5a15ac0fa8031232600ea018c5b3075e157c2d69193236e019c1e883d50061019e2d98f132326157c9cf85871e1a3ebc37384072286258463240318abe16cc2d68dd707be0e54018906701a6506a004c5b30012019c038c55f1bae1ab41d785a90125019e2af85b323260f1c2b986ad1e4216b49bc83b3075e38cc21680671e320f449cf89bb1e1a3ebc1fe802f228650447894067809a00ee7b58d6e804b4e9c84b8d731435007e173876d004a011c00f81e30076266c00980670b92076c61089fd103e1d741008a2904ee2e02033c047004a07049bc82d500ce0a9c35685970d1e3d049a586ad054e00949bc82d5003e011c0e085970d1e3d040338bfd03c600ec4cd801300e20b142d78179040230843af869b1ff901c6023802504aa019c01d801f03b6192460a8bfd18424b0c34d92d11835019e012803b008e0a9c03381db0b92074c0ec93790b2e0b5484740679fbe0094153849d008a07047f781bd01710096169915f054e011c01d8097004a477435682db0326023c0098de7132a209c6b1833500ce09c416a81071b9217347d080d5039201c204bcfdf003e00ec07c84e917e617ba047c03b008e0a9c15b81db008a17240e986ad23ba03240de85e0807700ec04b86a9008e0a9c04782df0b3e) (ReplayFast.packedGroup 6 0x54a01fc501097200fa014c0a1016a00a40458a7b0c221b3c297806710321f942b980b9270e4df46b0865101b613fc3188a75124636d452b853f0212032452640b5805214bc03385db10310286014852f00ce20643f290bd0202022c014852f00ce20643f282b90ae61acc05c937d05ca4e5c0f091311e86001c0e380a11db61714356815d021a189405a92f91dae06cc279410d9db6166476e4101811600a4297938701b6457c454815d14921444491810914a5022e01481b3026100a601481310a820402038c69d13dd00a6038808b0ae61acc34880b911ae280c086854100ea019c40c88211046243c3bf8785143628f406491f702d21c9c01485f90fb233d43678a84821b04045334071821a01c42a08131140604340388541026222b408680710a8215cc0e880b902aa019c411878510421dfc098864b0116286c014c50d078e211c6c78969068a0d04064827504fa0c745268029028904368af86350eae01d2080c1a700e301c40aa808b01720404064810d285a019c40c869101a7034c005410d817204040648573021a1824089410d8d22022c0aa80671036040405c80c90272244a080c15500ce20643f2800b231604dc080810d217a2f22086c50700ce20640458691021a404c0694137a31605540338819011608cc90488ac8203002c05c815500ce20643f2808b0ae6040409b89510da904060058507231602e40aa806710321f3440d808b0ae60434080806f140614fc53f8a4d0292145c37a84591a8213ec1f085231a3a0f742104137912a04dc5cf4141851e01ba09ccedf001504de281806e8117022c8af882e820f467c40c82b902aa01d409481371676084c26b80fe81a3232404bc1070126041c09c814f05a6052c0a08107012e167c068414f89a602e209cc10702722f64986849c829735c40834145897215120a0c10702361abc264865b08ba062c79741078272041c0d9813b82aa0492083c139020e055409480c901b204ec55f815d03a104ee0ae8102820f04e40aa8ce1027204a4269813b020e0bc400d819d02aa324c0aa84b900160564756894902922d9a09dc1550676049209cc1a7034a457c09c812903d22f0209cc1a522be04a40d381e91f9a04ec1cd869d028204e48ab879082830c2c9718b62827706948af8129034e07a4269941910461e1409c830b28460d0c198897504e63c0409d874b076a452a09cd4230681025e04b83b500bd04ce256805e814f0ae40538d06823303e471640ff81fe4b948e58654822b15242a8804f22e904063498e5081c701ec28f8bcf01e2457c0ba8afd028a1e345b840cf92a6002c5e78b7102921e3457e81bb003d023600981db19fe022404685fd07323432046c19d00360564005895316e20524009808906fe3aa40648ca308b21a54046870f08da0a142698eac818350e405cc01f001902d637e82c50ad214a2055c2a726fa0b9416291dc81530bac0e78d2c80fb184c2b0807c80ab04542528fd6808f26e435b400d825204040ed800d0182038a00cc82f01f500360948101001a1acc05585ca801b003409481d703be040436781db002626ec02387e900aa1adc4118785003202a45e690dd14fd02a602f81290026040400680470ac251244dd87e90032076c36781df03ae015435b88b5015202dc46589b08153207c38588190ed2017c50d8561289203ec222876a8033076c0ef81d713161b3c02a80dc801b003400c812902021acc05480b50b9502a60ef80a8816b04a408080ab83be075c4258642815320744dd400d815202ac0948101018202fc40c87b700821acc035864b00be002c72b800c815302ac094810101820104359806b0271006605580190252075c0ef81010d9e076c35983a500aa1adc40c87b7015201ac0608041019e04e2054c12903b6040436781df03ae0e9402a86b710321edc00c8013053202d40548eef130a257a054c6b30252076c080801903be0e9400986cf03ae017c2c285cb01724e441fb80a9012e0462055c0190026017c0968b9f09761ad440c87b7019e02aa08cc29909d2009477540cf825202d60ed810103be0e9402f84bb0f4a002a055c013025a017c0948b9f09761ad440f870b10321edc3b480ab00820462055c10103b6004c02f80ab12fe281c5c6876b01f502ae72b800a807743744f040198252076c08086cf03be075c1588055002602ac00c802500761adc40c881f102e208c3b4875d0e161efc3c280cf105e0cfc06e8201026602d46508afb253a0b0468280b909263302099ca4d13de07941608a750172124c52b40dd93ae02dc4b440cf8d66069c0f54055a4e202e45ce403ba452262c50d8bcd1032207c3b4870b202a03ea00cc4050252040400986b300be192c03580c1008249c404b86b71032207c40b882100161edc3b187790efe00344c58aa1173e23ac5e28bbb21e63ad406e81e51b0e0ddc1b785930cea157400c400da3ee017c04b80130252076c41786cb264249c435b88230f0a20643db81010b9e15cc09c90f31d6a0ddc1b7800d019e223c4e389cf107a25c406e917900aa0c7c1908441234600ec11582a50aba079c0df400da4e21adc411878510421dfc40f875d13de211c53a8969115a299c3078f3522f201549948275001902ae09481db0026017c09980ab013216bc02080bf10461e1408c8d8f0c1a110c53340ab8266)))) (q (q (ReplayFast.packedGroup 6 0x1c41da804c80e301d402c80650172464c03891f726420c34040ca3d088e299a038cb630892111c02f9193167500363648071006601948fb800d25ea02ea006c07500b2157c0198065001a370c92d83b523ee0134990407180b201948fb807501720ed402686bb10321edc038830d14fe29345818a5680e32dbc5a58b0316a50166019806523ee007403a924b00b201c40688081135203aa038c0590066019400e80750012076c9388081014229ec0388a7e8143492c93891f701422db418680bba492405a050d27123ee1804038889f061a2dba040c00d01420c6c6e14059a49600cc03291f7003a01d4004914b00b2003405285bd052a0f8c06e80bb0202180444f830d1526077c0f280811d6e08b473a4101a3ee492c9388b6d061a27d205dd24b14f647dc5018a3d0bfe227c2ad80bf102e1de440c87f9001602ec17c8eaf13dd037653a924b23ee0374075ce7d113d03765388c5e80b3492c8fb8691017e2064a2e872703b601645b1830d14cd01669388e7d00b201c41688a7a80b3342c4ad8b6f0e8a016204aca751caa252a038c0dd12b100ce8af801d00ea492c9c380db03b60194038806710321edc8fb869112ae1c9c019913d1d6a002a038c01d00ea02e400d80f6803b01d40ed80b9003a019c40c80650d22054403880c9008647dc925882f24921c9a038c15100ea076c03280710172075c00e943f01ed01c600e8a3700df20bc90b806e80cb01d402080710c3e034492480b923260e347be806503660074012806701d620643b4875b012a2f32077c2e71b7903ae53d8a7f1df229d2038c07503b6069c038409580ea2f2477c8095178901c692d800b01d652a4037800b295203ac03a925b2496010400480710d22405c34e92f511822724562407180e205f480b40eb836620ba06ec627118d03460ed8075805203bc4a48075005229bc67c80d101d611740778aad0d22002c06e808518ba3d8c03483e50172100473f84c5056a073424140dd820e037406880750192040409441078a0e002a075c0eb01710406033881b00522ab43488a270e0103ae02680dd01a201d40778f6300522ab40648c57295a0214005840119f229bc6708c5d09ae4fe206ec0d100ea03bc014815d1425034603a80ef0052233401480dd01d62ab401480d1264103ae07780291639037603a8029144d01d60778029129201d406e8c930a2203ac0268cb90d361ad440c87b727ee036c83b81b3003903ae03a8093003a00a409380e985e20eb404440dd80ea030e02b80b880eb06440148ce1192612e435d88210efe002c6c380971971002603a800916ee02e205ecf4111b5002601489cd12f602f444781db00120c344b4400983b62604004854123ee26cc4b484b926421804303860d13a6275c20f89a6817b00a40b080bd10fe0c3c0ed8974817b00a44e68009130202f44eb89b3097205842a091f7264202e40ed804301d502f64d98029139a002425c80bd0c9615048fb93210c0a030c8c980b8817b273c0048699017a4f8a061c0291346076c45f40bd8052273430381db12d10286021800c8123007435980ac801300a44e68009012200740ed89c70082262c4b8869d01b902460d989c680eb00a44e640098052273403a938701b6057403388190f6e0b9c05c81d7001235fc0d989b523ee02f203ac98b005227344e3804113ae076c03a8095139d01d634c8067103e1c2c4b480dd1f76274a023c4ff1cba47da014c0290142011c03a80c301d2024203ac0470ae601d4094921f02a903a60ae8046818703a470e4091803a01d63a78047808e02440aa80290c6a01d43679109014231ac02380a1012214bc08080c3152d04063018047012200a431a85cf01420894562869d0d6e206440b88230fca1e043bc8785167636d410b4047812214bc08380470a1e2774185812d02121ada023c107012214bc5cf830b0d22011c40d8100820f02442b9810d020e2a22086c09102121adc34e8a928213058c40c40918212024403388190142058c59d41098122019c40c87b70fca042408690c302790436014810d0d9e185c084810f0122019c40c87b7014200a4348938722be248c06d801127ee240a087c4ff1a8647da084c6cd0212019c40c80a10d22270c087830b0e4e457ca39410f821202440508573179a2e3c0cb809711550436050809100ce20643f290bd00ce20643f281b718cd02460508c3322be019c40d869101220406708800a8123028401481d303b20424097806710321f942be836d0af215546da90bd0dba36bc4f68101270e0b943678617012217d411f8e04821304248af810d021e1824033881b0d22002c6d78ede821f04340508c32821b457c03388190fca42f408480a1036e02e41e3864b00ce20643db8b8f10be319ca398913016631544a890771ae2036c9fb8c4081670c4c411878510421dfc25c932906820d14215818301650426050810900520a4419d861d00ce20643f2938705ca27943b281ed20660d340b98115002232346da810e821300a4148861d00ce20643db87e501424e1c17289e501b61d940f69033069a13fc0b993f70022248c6da8cba816b1f7c1e040a18346019c40c87e5005242f483b80db03a6028405c80c90212013440c87b7016a002a084c3b51afd04065a3891f2522326a05aceb5193d028605c80290376068a045c51707ee) (ReplayFast.packedGroup 6 0x3040128001001a00644f58033061a2d8c01a8447167500d6000800d061a1acc0568b6e80671acc000800d015a29fc000800d003227ac04040258002003400c89eb23ee1acc0568003017e207c38588190ed20014004802501f6235c04c889e804b1acc000800d015a000c0029271013214dc80b40198002069c00680010d6607ac00280010122000c93880c123ee462c04c9015202d0046014869128f2031a002d15f0003003400881df000a075c05c804708d6076c00c820d006a00cc00180010c261584367844f03e2013414c9307010a019c40c87b7105e009451e8a571102293480b90ad0822352200cc04f00060004019800d0022184c2b081db03ae07c40268067103e1c2c40c876900320022027c035006600440ed800d000600043098561000a075c0f88047009a0a640ef80b908d6019c40d86910f3e19c4380802501dd011e001800d000200cc00886130ac207c40eb81db008e01369c383290136028c05440478022076c002800100de00d60198011000a076c04c4011806600d400280010022003405886170d9e1acc37d86ed0e9e148201ac035002200cc00186b30b8a00a4002800100ce206405c869116160acc393828f0186024c17384e311923c6201ac0050052304a008c029000a0004033881b001a1a4415980110bf2185c4668c130e010046000800d26fa001400886fd1ec644c424781ac802300340008029000a019c40c86cf0022011c6d08ae90069011e01480671032486401ac0290d2225243fb8b66806700040338819001a1b3c01486910c2200d40ed8033002235844a4904116cd00ce00082e7006a011c00180b9001a184437a85f303a6000415381d9006604ac7ef861109c6039c0268b1b04760822026c117009d011e0028035000207640ed800d0c22019c40c87cd00061b3c014921900160b9c3a78d7120ee039c29083390a6a228478e83e10ca627ea01dc123142d00d601a8005007602c4000803f017100ee0068611000202e43678d6109fe00ec01fc1d7004637a201dc0050002019c40c80290d22233415980c68047008c07b8f62806b00343088005000201047b18221035a15bc6f4403381ae4e6c0c991ae800b003436780050c5a02e40028001001a00cc83b81d901ce074c2c78833125208fc4a74033800a192c05c80c9080a000403388190f9a0f1c001800d0052010c64988711292023c0598bc11ae24df400d803f226220ca00ecddf270d001605c8001001a06ec05c80c9001a185400080671036000c36780290d6600cc1f38299004a001458e85c51b960072002c00d0d9e00cc05c8005000100ce00680b90192000403388190f9a206c367869123ee002c365801d0ac20fcc22783e1006600d472a81fb01a900d6533872f14ad00ce3c98944803b00a43488cfd14de39544a440058ac2113c6074001800a076c001927101720034004801d00022bd44608aa113de475413b80b71032208c57d87690f0a010c448803a8003007400281db000649c40068009000201040128027178a29d405b8d04804f079486f91d4800300140ed801d105e000c006914b03ae077c2b0927101720f1c2e780090052011c05e802703ca4754003881f056a1d741008203004a02bc3258d83008616f48328da31cea000480b8713045e104c37f4027905e000c0048bc514ea238c488401d836600140eb81df03b6003405c800300121a44023801b05e2009c07b803900c6026400580bf0d96206440d801d03ca230457893dd13dd007604a8d04800b000c004802915e633cc0658102800700d40018005003a00343158065011d000e002801d00520164093800d00121acc0648033006a03f4a0c8819103e1f34385803f000618948768074807f47dc1f0800b0672228201ac01d00b200a40d981a70249001600e802900b2049c1e3800d0d9e001402680c905fa2d9c5798ce11926467c40c87cd006a002c01f87a10292252201ac7cd0f6e12e420285cf0052002c293803f21e64a244a48035029211e2026c00b003a00a40068059024e00140bb82b319fa2d9c62e92310a0a1c2418781a512910016002800d003a00a402c862b2846013430b85671ed6177a026c62500e1001602c8331003a00a4a11800d024e1b3c35980c902764fbc03d80050df643b41da84ef0672039407e85351e4d00160268005035501c6004802919fa2d9c5e09231061609ba02cc2a700e20074019807d00b20a3c0458097053200a413d80a080cb00a403240b18052074462e40a18052457c17381d1142648646de8c3922d2313204bc08b003a01c403e8059051e00cc01482b322be05744aa88cd135a4c82045c1b3003a0164038807d22be00a45098c130281016603e8033003a003402c89510171016635685670d9e1a3c87683e108aa019c40c87cd0052002c91c805880fb02e4064800d0c2a01c401985670d5a1b3c347801d00fa022c37e846680fb02e406491f7001a01c401985670d5a1b3c347845500ce20643e6801d0052002c952833909f20f84383407594de286467e407181720ebc47a406598ba111c67e4059867213e2026c5670136027c10a87d48067025c00ec00d0c2602e40ed9193016201f4827400d803a057403a81db0066007400681a5114d00ce03a803300b2019400680b9076a01348c991f72496496c06f400d8d92016400685fb0172)) (q (ReplayFast.packedGroup 6 0xd6018800d012a027400080b701f208741b680351bf2001201ac00101f24114064803100aa050c1de4031834e000406480350062002c008800100aa031429a800d003e0f8c198806f1dc100c6018803585ee0002018c00100aa00c406480b480631854367800d1509008e26e80fe80430004596813f01fd007600d800d012e024404e8001003a1d3c038401d801a021405b869300fa3d9a00dc00d00690046052800d82ba0006010800100a6004c0068011232600a40d980ca80230074008804d010e014a006c01d0022013400d8003000202dc00683f90141003600d80b7001a1a540268001000609e40328043010a009c186814d000a159c4e080b70c4a01940218ddd01323e4a00ec04d001a1a54000801b000609e40298043270e4df406d80210c4a008c05b913103c2071c0428027061a05340028ddd003a00a2011c62500a60b949c3801300360004325803103ae01d43098561059207c419482691a59008600d8001001a1a54026800300ca021402e8026803b143c38187010eaa1ee409e401b80fe014c013801b00120c3c042809d008606cc00c871f1f7e002c029802700261b1c0748024803706940294001809a00cc0358081003a006c0088053002600041d9944e8037007400d80010021006e00d80530dee004c1d985a50b6e008401181a5031e27fc113840300de3a8c76c8ed5005b13d4005401d803647dc029801300424e1c011802d015e457c9c088cf016e00740d78315039e02141d98076805b006c029938701b647dc0098021007e3234023804f00c600b422b80b7272e007401d8470807f003400d8053270e036c009802100060134012802d1b6202dc9cb801d00771eec196875522a6028405583b3051a00ea016c0530026008401f401b80a6004c00d802d00a600840d2808b016e004c04291f700860ed405085570771023e1d8853a810306cc029406b85e2014e0298033001a01ac00480350626010c04288ef0f1e42ac026406ba2be009c01a8111066201c4029804300d6010c04081db222d020618586cd06c101ae0408299028d019608f800c80a7009c032915f00ca002c02981db222e010c0048b230ee90196005805303b6445c021807100ca027404b8011014e0022032c05303b6445c0d3803523ee010c038808506160d82029c03500d6023c032851700821bd488b8003009a09dc00680850086176408f805280cb000c0588065006a023c8fb8043001a013434a87270f1e4372058d1f7006a023c0218003001a013434a82770162089c00582070d963d52058c00323ee00d4035808f014202c405b8085034102c600686950006010c6e280b10012034c3c740b1a1ba013203bc1a1014101ae035804d00060024014800d0d2a00d413b8085047101ae0268043005200d4001800d0a1e09dc34a806b016e00d404280cf021501ae0018085011e01ac029c06f1ea9010e02980430c1a000a021c043005101ae2b0806b00ee49746c192af059102a6304802880a7010c014860903b602da021c0d900a6008402180b70bfa001405980b080a7010c05b860b0005010e06c80530086004c00f800b006a0024008816b004d014e0ed80a9018e20d4029831b215d02a606a80d70bf207ac05488351f4a504a021c1db0085036606a803281af010401940b58e7e02d206ac603016e076c32580c681a34e0c65d408785e2000203fc6950019015603f8055038901fe02a80d1216e03e4043405581f200ac06884c31b02024c02a85850fad015607c893509920e7407c84c300fe1aac1dd8f9501f218649398d750dca117402a84a680ff03e46ba86e900fe03465bb83b5005602dc05085570192036403d845d02ba03441b6938e81a315dc3f68785009a000c86e8034819f457c03840cb888e0062063c0030c0e00ca053c149014d031600c852500490166280850500b1017e1e5805e81870f3402f40c1879e017a05fc4b100bd02f625b805e81771a4c45d40b9818a0b8a053c6cd1ead029600f8070813b041c004408d803200d449880088043004c0108005011a06742c8408d8042001446182910dee1874331809d120900860528021014e1bdc2e989e706921c642439387054e048416f83250119029e4f382910dee187433185cf266a174a052d175014a02dc312861d052206940d79417040e178a000c001014d02de0008cfe8167000407140b18002033a046c001011902be0008906815b00040b240a98002066a050c0011a0d0266000864c812f000445c40958002160a049c001026902460008508811f0004369408b80020a1a042c00104210206000891a80fb0004900407b800229b203ac0011c7101c6000914e80df0004998406780024672032c00119a5018e0008cb280b30004629404f80022712026c00113b1011e0008a64806b00045e740338002343a014c00118d9009e0008b70804b00046614019800233c2008c00115f900360008ca2801300044a9400580023432001ca81000300140ed80090052000c67991d5102e1de45b3800122be2bcc0f28eaf00720bc4a114005804a009c0148019056600140008003001a1b3c0048cf319fa2bcc5b38611147e0c345e091d50dee23f440c8d21002100960128027803200a45374025801209e400c8005000600240148cf3004e2bca00cc001001a0064012873f0f2a0d446e640258002) (q (ReplayFast.packedGroup 6 0x1aa400480b90dc24a2c02280e7000e0012004c00d0005001e0e985e0800b0004001801f0b56000400182a70d524a2c7e081c102420b7a001c0190002003c02d80010036002c0038cbb0022003c00180050012004c01584e71e020a7c2558ee5173e09fc64b40138002014400740098002006c00580110006003c028800919ca00145d9827f053e3b92003c0110006006c0fe8007001e00042fb92b11f8a001414f83db00d9004600d800b139d003e0018ff10002004400b8015144a001493f8013000e003c77e801d00da27dc895400f944a0014007401d800200544eb800524fe38a400980c11e023c140fb8d3713ee475a008c001144a001493f80111c51005e0008005144a49fc714801700230304066400b800a1624005927f144a38a40088017a5e6017c77e40118016289493f8013000616240fe8007000a00447838d911e0a00742e38d6f002e4f04036401d9ada0002008c0010b1210f46b686468017002400580110316023a008c00100163f1419880010b12002c00884d1256201cc8268fc500aa000c0fe8007000a00247838f011e060ec41ed8b59086638a477e802f0a863234030837904d601b40f2824109422af2008c0010bee000c1d886468017002429a80010b12002c9cc804b00060014008818d0c823a9c77f802d1e05004600e800b000a00447808e9b09163c0a00ec01d001214d200ec009001632d400280111e06150c78040118002012c0018189066d002e27380008007000c005400fa4fe017c71440038002028c04f809b000a002429d800f003600646e88f030042000c35386c3187e13543748f01002203c46d489870d160aac0af808300390046004801117b1008601c801b8002004401580051c9a49fc1988e2900be3bf40828f048007000c0f280d0801f00040078fc50d4e015404f809b000a1b0c61f84d50dc21ba41988f01003603c46d489870d160aac0af8105003b1ef43e78efd1c524cdc1d680c2803700040048fc517b1003e04f80a3001214ec002800f1e0600661988011847a0002002c001047a0012007d23b15e100160008005003e39340008005054e0c5c35482dd001a0b6c08d80b90dc2202c05192a0801b00042d5801e800b0004007800512c216c42af86e703ae077c0d48586800b0004007803727824cec007800d00320014008914b000e07fc2c2805f1dcd0066000803703b616fc72682990023452c98a400d800200aca00800f00121dbc93f93190b7e139c00693fe800b003c0ed8001001e00dc99d8299283e0014711400f800200aca11800f280203cc00893ff00121dbc05f91f7215a1edc3ed80bf1b0e002a008c001001e508c004876f00aa500405e80f309aa3c2c02487d2801f0004a11933b001200442dc85c1284a00649ff805523ee00e40f28a9315422bec366830b001d006600080110b7250942e0933b00121dbc01584e7280212ac8a5800703ca00647758aa104fe2bea00cc001284a4cec8a5800703ca139c12182990c5e022478d80f50079004600092b127fe00243b7802b09ce5004006c4ab1e31002600080191ef600247f3914b0b7e13848fa800d00224ceca129423000e079400d941f15062a8457d91530fda1e14855401b80020024008800d00323f9ca12933b2296001c0f28f7b0b7e508c2ab84cd27fe1bc427086c10d0219ec7a982b701b6015ca00845701da2b1200cc001001a002400884cd27fe49fc01584e5143e500435281331c5e4bcc02f8f0a801b00040088009099a139450f86a5003249fc198800c803300046d583db0002006450f86a5099a4e6200cc0011b5616fc02d8a1f0d0236a4352802b00320084005801d0035008636b8000803b140c283888680371b2c4eb89cd0176273a00cc0010032004402d8009143e1a948a586810cf61bc40038eff00da090c37682b71a4e1524989800a803300240088330802f0b344e7401181c20002006ce291e02030c9798efc80133444000400584f24dfa001c9b70a4a271a000c00300022ddc002804100ce000c2ba8000800b000400185750002000c5bb8029023a00ca001c031005202dc30480110012000c00c809d001a025c3498085004e000402a80250e3e3efc363800a80070044004800d012e027405b80310052182400d8693010a009c39483610e9a0014001806903960bfc0b34005800a000400e80110036003404b80b70d2600c40148609013a0774042915907020d8418b8017292d007600880310039004601880010046001600680210002015401a800b018a14d40188059003602dc00f80110662024c795861d0b1a07dc2e4803b1a66082c013800506da0c2c6fc40218002015401a800b018a00c402c86cb001a02dc349807b003e008405680950e0200943cb845b007e124201dc085006a004401880b70d260034054808c806b00ec01a86f50002145426c85528077000402a803b08be20c201dd35f000100d601881a7003900c60008055006a002c06285350192146c006801f01f24114018862303a6004419890eb1ef2106c2c683bd24a21bec8768f2501463cb400285dd04463b82018c00100aa032400f8031006a003405b80950006182c012803b007f02fc00c403b800201540568035001603143658031013a02dc3498727004a1f049fe4035806a188c00080c90a36015483c80790231005e00b84371be5) (ReplayFast.packedGroup 0 0x20bd40008003003e39340008003054e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35149 : (runProg 6 (evenMask 217) (s35149,get4 s35149 0) p35149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5233 u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5683 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u62 Z2781 62),(R Z6721 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4907 u84 84) u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1203,(R (R Z5312 u63 63) u127 127),Z1203,Z1203⟩,⟨(R Z2185 u122 122),(R Z5765 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2957 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z486 90),Z5002,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1469,(R Z5510 u93 93),Z1469,Z1469⟩,⟨(R u62 Z2351 62),Z5863,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3322,(R Z7737 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),(R Z5117 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R (R Z5597 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u82 Z2596 82),Z6232,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5251,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1974 u104 104),(R (R Z5707 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2816 126),Z6825,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4930,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R (R Z5442 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2232 99),(R (R Z5787 u63 63) u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5018,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1559,(R Z5528 u93 93),Z1559,Z1559⟩,⟨(R Z2396 u109 109),Z5960,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3375,(R (R Z7768 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z794 80),(R Z5141 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1760,Z5618,Z1760,Z1760⟩,⟨(R u99 Z2651 99),Z6440,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3661⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4193,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1114 82),(R Z5269 u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u40 Z2035 40),(R (R Z5724 u63 63) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2873 u127 127),Z6870,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4965 u63 63) u127 127),Z387,Z387⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨(R Z2267 u12 12),(R (R Z5815 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3120 u122 122),(R Z7593 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z5038,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5544 u93 93),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,Z3428⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5174 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5642 u63 63) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2709,Z6497,Z2709,Z2709⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5294,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2927 u104 104),Z6900,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4985,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1392,(R Z5481 u109 109),Z1392,Z1392⟩,⟨Z2285,(R (R Z5842 u63 63) u127 127),Z2285,Z2285⟩,⟨(R u126 Z3195 126),Z7657,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z652,(R Z5067 u84 84),Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5569 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6120,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3517⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5211,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1871,(R (R Z5662 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2740,Z6588,Z2740,Z2740⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,Z5237,Z1025,Z1025⟩,⟨(R u40 Z1928 40),Z5689,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 Z2789 62),(R Z6738 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4913 u84 84) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5421 u93 93),Z1210,Z1210⟩,⟨Z2189,Z5771,Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z7023,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z5006,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1473,(R Z5514 u93 93),Z1473,Z1473⟩,⟨(R u62 Z2360 62),Z5869,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,(R Z7742 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5125 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1746,Z5602,Z1746,Z1746⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,Z3611⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1079,(R (R Z5257 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5711,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2848,(R Z6839 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),Z4934,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5446 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2242,(R Z5793 u109 109),Z2242,Z2242⟩,⟨(R u121 Z3048 121),(R Z7354 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5022,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1579 u63 63),(R Z5532 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,Z5984,Z2405,Z2405⟩,⟨Z3384,(R Z7792 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z798 80),(R Z5148 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1764,(R Z5625 u109 109),Z1764,Z1764⟩,⟨(R u99 Z2658 99),Z6452,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3675⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4251 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z5274,Z1129,Z1129⟩,⟨(R u40 Z2047 40),(R Z5729 u109 109),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2877 u127 127),Z6884,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4970 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z5465 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2272 76),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7601,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,(R (R Z5046 u63 63) u127 127),Z609,Z609⟩,⟨(R u80 Z1638 80),(R Z5548 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2484 80),Z6059,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3451⟩,⟨⟨(R u65 Z849 65),(R Z5179 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1829 40),(R (R Z5649 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2716 u84 84),Z6524,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3729⟩⟩,⟨⟨⟨Z267,(R Z4639 u109 109),Z267,Z267⟩,⟨(R u71 Z1169 71),Z5299,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨(R u57 Z2938 57),Z6923,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4989,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 Z1424 90),Z5489,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2289,Z5847,Z2289,Z2289⟩,⟨(R u126 Z3202 126),(R Z7691 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3528⟩,⟨⟨Z938,Z5215,Z938,Z938⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨Z2758,Z6608,Z2758,Z2758⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,Z5241,Z1046,Z1046⟩,⟨(R u40 Z1937 40),Z5695,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z2800 126),(R Z6769 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4922,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1223,(R Z5427 u93 93),Z1223,Z1223⟩,⟨(R Z2210 u35 35),Z5777,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z519,Z5010,Z519,Z519⟩,⟨(R u62 Z1515 62),(R Z5518 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2367 62),Z5886,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3351,(R Z7756 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5130 u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5608,Z1752,Z1752⟩,⟨(R Z2635 u52 52),Z6284,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u18 18),Z5261,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z6845 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4953,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5451,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2247,Z5799,Z2247,Z2247⟩,⟨(R Z3069 u127 127),(R Z7393 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z582 76),Z5027,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5536 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2427 u63 63),Z6008,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3390,(R Z7813 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5154 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u99 Z1796 99),Z5632,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4359,Z141,Z141⟩,⟨(R u7 Z1139 7),Z5281,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2054 40),Z5734,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6890,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4977 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5470,Z1375,Z1375⟩,⟨Z2276,(R Z5832 u109 109),Z2276,Z2276⟩,⟨(R u62 Z3181 62),(R Z7628 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z621,(R (R Z5055 u63 63) u127 127),Z621,Z621⟩,⟨(R u80 Z1651 80),(R Z5556 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2493 80),Z6077,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3498⟩,⟨⟨(R u65 Z856 65),(R Z5187 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1846 99),Z5653,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2722,(R Z6536 u28 28),Z2722,Z2722⟩,Z3738⟩⟩,⟨⟨⟨Z288,(R (R Z4689 u63 63) u127 127),Z288,Z288⟩,⟨(R u71 Z1175 71),Z5303,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z5755,Z2159,Z2159⟩,⟨(R u57 Z2943 57),Z6965,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4993,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5493 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2306,(R (R Z5852 u63 63) u127 127),Z2306,Z2306⟩,⟨(R u126 Z3302 126),(R Z7696 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1723,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1723,Z1723⟩,⟨Z2556,Z6188,Z2556,Z2556⟩,Z3545⟩,⟨⟨Z954,(R Z5222 u93 93),Z954,Z954⟩,⟨Z1897,(R (R Z5671 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2767,(R Z6668 u52 52),Z2767,Z2767⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1062,Z5245,Z1062,Z1062⟩,⟨Z1959,(R (R Z5701 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u126 Z2809 126),Z6814,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4926,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),Z5433,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u99 Z2223 99),(R (R Z5782 u63 63) u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3020 57),Z7232,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z526 76),Z5014,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1554,(R Z5523 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2390 126),Z5918,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R (R Z7764 u28 28) u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z787 80),(R Z5136 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1756,Z5613,Z1756,Z1756⟩,⟨(R u99 Z2645 99),(R Z6412 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4119 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u18 18),Z5265,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2019 71),Z5719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,Z6857,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),Z4957,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5455,Z1341,Z1341⟩,⟨Z2254,(R (R Z5806 u63 63) u127 127),Z2254,Z2254⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7578 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5032 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5540 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6029,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3422⟩,⟨⟨(R u1 Z823 1),(R (R Z5165 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1805 99),Z5636,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2700,Z6492,Z2700,Z2700⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4417 u63 63) u93 93) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5285 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2913,Z6895,Z2913,Z2913⟩⟩,⟨⟨Z436,Z4981,Z436,Z436⟩,⟨Z1388,Z5474,Z1388,Z1388⟩,⟨(R u76 Z2281 76),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3191 62),(R Z7649 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5060 u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5563 u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6096 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u99 Z1853 99),Z5657,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2731,(R Z6565 u28 28),Z2731,Z2731⟩,Z3757⟩⟩,⟨⟨⟨Z292,Z4711,Z292,Z292⟩,⟨Z1195,Z5308,Z1195,Z1195⟩,⟨Z2175,(R (R Z5760 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4998,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1449,(R (R Z5505 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2316,(R (R Z5859 u63 63) u127 127),Z2316,Z2316⟩,⟨(R u126 Z3306 126),(R Z7728 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5112 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5591,Z1729,Z1729⟩,⟨(R (R Z2582 u18 18) u52 52),Z6212,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3572⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5229 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1909,Z5677,Z1909,Z1909⟩,⟨Z2772,(R Z6704 u52 52),Z2772,Z2772⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5684 u109 109),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u62 Z2783 62),Z6723,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4908 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1205,(R Z5418 u93 93),Z1205,Z1205⟩,⟨(R Z2186 u122 122),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2958 121),(R Z7000 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,Z5003,Z493,Z493⟩,⟨Z1470,(R Z5511 u93 93),Z1470,Z1470⟩,⟨(R u62 Z2354 62),(R (R Z5865 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3323,(R Z7738 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5119 u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5598,Z1741,Z1741⟩,⟨(R u82 Z2599 82),Z6244,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u69 69) u93 93),Z5252,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1975,Z5708,Z1975,Z1975⟩,⟨(R u126 Z2818 126),(R Z6829 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5443,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2233 99),(R (R Z5788 u63 63) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z3034 57),(R Z7333 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z574 76),Z5019,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1564,(R Z5529 u93 93),Z1564,Z1564⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,⟨Z3376,Z7772,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5142 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1761,Z5619,Z1761,Z1761⟩,⟨(R u99 Z2655 99),(R Z6443 u52 52),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1115 82),Z5270,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u40 Z2041 40),(R Z5725 u109 109),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2874,Z6878,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),(R Z4966 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,Z5461,Z1359,Z1359⟩,⟨Z2269,(R (R Z5816 u63 63) u127 127),Z2269,Z2269⟩,⟨(R Z3121 u122 122),(R Z7594 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z596 76),Z5040,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5545 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u40 Z2459 40),Z6052,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3441⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5175 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5643,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2713,Z6500,Z2713,Z2713⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4587 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5295,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z5747,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2928 u104 104),Z6911,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z462 u12 12),Z4986,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R Z5482 u109 109),Z1393,Z1393⟩,⟨(R u76 Z2286 76),Z5843,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3197 126),(R Z7683 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,(R Z5069 u84 84),Z657,Z657⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2541 121),Z6124,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩,⟨⟨Z917,Z5212,Z917,Z917⟩,⟨Z1876,Z5663,Z1876,Z1876⟩,⟨Z2741,Z6592,Z2741,Z2741⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1028,Z5238,Z1028,Z1028⟩,⟨Z1931,Z5691,Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6744,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4914 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,(R (R Z5423 u93 93) u109 109),Z1212,Z1212⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z7024,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z5007,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1504 62),(R Z5515 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2362 62),(R (R Z5870 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3335,(R Z7744 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1749,Z5604,Z1749,Z1749⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1080,Z5258,Z1080,Z1080⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5712,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2849 u63 63),(R Z6840 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4935,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5447,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2243,Z2243⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5023,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1584,(R Z5533 u93 93),Z1584,Z1584⟩,⟨Z2412,Z5988,Z2412,Z2412⟩,⟨Z3385,(R Z7794 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5149 u84 84) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u99 Z1792 99),(R Z5626 u109 109),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2659 99),(R Z6456 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2048 40),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2878,Z6885,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4972 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z5466,Z1369,Z1369⟩,⟨Z2273,(R Z5824 u109 109),Z2273,Z2273⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7608,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R (R Z5050 u63 63) u127 127),Z615,Z615⟩,⟨(R u80 Z1640 80),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2486,Z6060,Z2486,Z2486⟩,Z3452⟩,⟨⟨(R u65 Z851 65),(R Z5180 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1831 40),Z5650,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2717 u84 84),(R Z6527 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3733⟩⟩,⟨⟨⟨Z268,(R (R (R Z4645 u63 63) u109 109) u127 127),Z268,Z268⟩,⟨(R u71 Z1171 71),Z5300,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2147,(R (R Z5751 u63 63) u127 127),Z2147,Z2147⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4990 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1426 76),Z5490,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2297,(R (R Z5849 u63 63) u127 127),Z2297,Z2297⟩,⟨(R u126 Z3207 126),(R Z7693 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5088 u84 84) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1704 65),(R Z5581 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3530⟩,⟨⟨Z940,Z5216,Z940,Z940⟩,⟨Z1893,Z5668,Z1893,Z1893⟩,⟨Z2761,Z6628,Z2761,Z2761⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,Z5242,Z1049,Z1049⟩,⟨(R u40 Z1940 40),Z5696,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u126 Z2803 126),Z6775,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4923 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨(R Z2213 u35 35),(R (R Z5778 u63 63) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7175,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5011 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1516 62),(R Z5519 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2368 62),Z5890,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3352,(R (R Z7757 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z5131 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5610,Z1753,Z1753⟩,⟨(R (R Z2637 u35 35) u52 52),Z6292,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u18 18),Z5262,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1997 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,(R (R Z6846 u28 28) u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4954,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5452,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2248,Z5800,Z2248,Z2248⟩,⟨Z3071,(R Z7568 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5028 u63 63) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5537 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2432,Z6016,Z2432,Z2432⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u99 Z1797 99),Z5633,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2695,Z6480,Z2695,Z2695⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4365 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),Z5282,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2055 40),Z5736,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2905,(R Z6891 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5471,Z1376,Z1376⟩,⟨(R u76 Z2277 76),(R Z5833 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3182 62),(R Z7633 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z623,(R (R Z5056 u63 63) u127 127),Z623,Z623⟩,⟨(R u80 Z1652 80),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2501 u104 104),Z6079,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3500⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u99 Z1847 99),Z5654,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2723,(R Z6548 u28 28),Z2723,Z2723⟩,Z3739⟩⟩,⟨⟨⟨Z289,(R (R Z4691 u63 63) u127 127),Z289,Z289⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨Z2161,Z5757,Z2161,Z2161⟩,⟨(R u57 Z2945 57),Z6967,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4994 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 Z1433 90),(R (R Z5498 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2308,(R (R Z5856 u63 63) u127 127),Z2308,Z2308⟩,⟨(R u126 Z3303 126),Z7701,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5102 u84 84) u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1724,Z5587,Z1724,Z1724⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,Z3546⟩,⟨⟨Z958,(R Z5223 u93 93),Z958,Z958⟩,⟨Z1898,Z5673,Z1898,Z1898⟩,⟨Z2769,Z6672,Z2769,Z2769⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5246 u63 63) u127 127),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z1971 u104 104),(R (R Z5704 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2812 126),Z6815,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4927,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),Z5434,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2224 99),Z5783,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u57 Z3021 57),(R Z7248 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z529 76),Z5015,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1555,(R (R Z5524 u93 93) u109 109),Z1555,Z1555⟩,⟨(R u126 Z2391 126),Z5930,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3359,(R Z7765 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1757,Z5614,Z1757,Z1757⟩,⟨Z2646,Z6416,Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4135 u84 84) u93 93),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1103 82),Z5266,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5721,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2863,Z6859,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4958 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1352,(R Z5456 u109 109),Z1352,Z1352⟩,⟨Z2256,(R (R Z5810 u63 63) u127 127),Z2256,Z2256⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7588 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5033 u109 109),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1606,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨(R (R Z2451 u109 109) u127 127),Z6031,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3424⟩,⟨⟨(R u1 Z825 1),(R (R Z5169 u84 84) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1808 99),(R (R Z5637 u63 63) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2703,(R Z6493 u28 28),Z2703,Z2703⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2922,Z6897,Z2922,Z2922⟩⟩,⟨⟨Z440,Z4982,Z440,Z440⟩,⟨Z1389,Z5475,Z1389,Z1389⟩,⟨Z2282,Z5838,Z2282,Z2282⟩,⟨(R u62 Z3192 62),(R (R Z7650 u28 28) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z5061 u84 84),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5208 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u99 Z1854 99),Z5659,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2732,(R Z6568 u28 28),Z2732,Z2732⟩,Z3759⟩⟩,⟨⟨⟨Z293,(R (R Z4727 u63 63) u127 127),Z293,Z293⟩,⟨Z1197,(R (R Z5309 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2177,(R Z5761 u109 109),Z2177,Z2177⟩,⟨(R u121 Z2954 121),Z6988,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4999,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1450,(R (R Z5507 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2318,Z5860,Z2318,Z2318⟩,⟨(R Z3315 u127 127),(R Z7732 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z5592,Z1734,Z1734⟩,⟨(R (R Z2584 u18 18) u52 52),Z6220,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3574⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5230 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5678,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u62 Z2774 62),Z6708,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5235,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1924,(R Z5685 u109 109),Z1924,Z1924⟩,⟨(R u62 Z2786 62),Z6725,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4909 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1206,(R Z5419 u93 93),Z1206,Z1206⟩,⟨(R Z2187 u122 122),Z5768,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2959 121),Z7003,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z505,(R Z5004 u109 109),Z505,Z505⟩,⟨Z1471,(R Z5512 u93 93),Z1471,Z1471⟩,⟨(R u62 Z2356 62),(R (R Z5867 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3324,(R (R Z7739 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5120 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1743,Z5599,Z1743,Z1743⟩,⟨(R u82 Z2602 82),Z6248,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5254,Z1076,Z1076⟩,⟨(R Z1976 u104 104),(R Z5709 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2825,Z6831,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4932,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u57 Z1250 57),Z5444,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u99 Z2235 99),(R Z5790 u109 109),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z3046 121),(R Z7341 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5020 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1577 u63 63),(R Z5530 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,Z5968,Z2402,Z2402⟩,⟨Z3380,Z7784,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5145 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1762,Z5622,Z1762,Z1762⟩,⟨(R u99 Z2656 99),(R Z6444 u52 52),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3665⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4243,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1121 82),Z5271,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u40 Z2042 40),(R Z5726 u109 109),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2875 u127 127),(R Z6879 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4967 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1360,(R (R Z5463 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2270,(R Z5817 u109 109),Z2270,Z2270⟩,⟨(R Z3123 u122 122),(R (R Z7595 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z599,(R (R Z5041 u63 63) u127 127),Z599,Z599⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5546 u93 93),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6055,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3443⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5176 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5646 u63 63) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2714 u84 84),Z6504,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3722⟩⟩,⟨⟨⟨Z247,(R (R Z4619 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z5748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2929 u104 104),Z6920,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4987,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2287 76),Z5844,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3198 126),(R Z7688 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z675 u16 16),(R Z5070 u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5573 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3522⟩,⟨⟨Z926,Z5213,Z926,Z926⟩,⟨Z1879,(R Z5664 u109 109),Z1879,Z1879⟩,⟨Z2744,(R Z6596 u52 52),Z2744,Z2744⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,(R Z5239 u109 109),Z1032,Z1032⟩,⟨(R u40 Z1935 40),(R (R Z5692 u63 63) u127 127),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u62 Z2792 62),Z6756,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4915 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1217,(R Z5424 u93 93),Z1217,Z1217⟩,⟨Z2202,(R (R Z5773 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u121 Z2963 121),Z7026,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u12 12),Z5008,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1509 62),(R Z5516 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2364 62),(R (R Z5871 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,(R (R Z7746 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R Z5127 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z5605,Z1750,Z1750⟩,⟨Z2631,Z6264,Z2631,Z2631⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,Z5259,Z1084,Z1084⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5713,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2850 u63 63),(R Z6842 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4936 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1276 121),Z5448,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,Z5796,Z2244,Z2244⟩,⟨(R u121 Z3059 121),(R Z7358 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z580 76),Z5025,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1585,(R (R Z5534 u93 93) u109 109),Z1585,Z1585⟩,⟨(R Z2425 u63 63),(R Z5992 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3386,Z7795,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z800 80),(R Z5150 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u99 Z1793 99),(R Z5628 u109 109),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2661,Z6460,Z2661,Z2661⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2052 40),Z5732,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2882,Z6888,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z421 65),(R Z4973 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5467,Z1372,Z1372⟩,⟨Z2274,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2274,Z2274⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7609,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z618,Z5051,Z618,Z618⟩,⟨(R u80 Z1642 80),(R (R Z5551 u93 93) u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2487 80),(R Z6064 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3456⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5651 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2718 u84 84),(R Z6528 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3735⟩⟩,⟨⟨⟨Z269,(R (R (R Z4647 u63 63) u109 109) u127 127),Z269,Z269⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5752 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4991,Z473,Z473⟩,⟨Z1427,Z5491,Z1427,Z1427⟩,⟨Z2299,Z5850,Z2299,Z2299⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7694 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z683,(R Z5091 u84 84),Z683,Z683⟩,⟨Z1712,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6172,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩,⟨⟨Z942,Z5219,Z942,Z942⟩,⟨Z1894,Z5669,Z1894,Z1894⟩,⟨Z2764,Z6660,Z2764,Z2764⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1053,Z5243,Z1053,Z1053⟩,⟨Z1949,(R (R Z5697 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u126 Z2806 126),(R Z6808 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4924,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1228,Z5431,Z1228,Z1228⟩,⟨(R u99 Z2217 99),Z5779,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z523 76),Z5012,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1520 62),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z5902,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z7758 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),(R Z5133 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5611,Z1754,Z1754⟩,⟨(R u99 Z2642 99),Z6404,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1099 u18 18),Z5263,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5717 u109 109),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2855,(R Z6847 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z361 71),Z4955,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5453 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2250,(R (R Z5801 u63 63) u127 127),Z2250,Z2250⟩,⟨(R (R Z3092 u52 52) u64 64),Z7572,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5029 u109 109),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5538 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6020,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3413⟩,⟨⟨(R u80 Z808 80),(R Z5158 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u99 Z1799 99),Z5634,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2697,Z6484,Z2697,Z2697⟩,Z3707⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4367 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),Z5283,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R (R Z5737 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2909,Z6892,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),Z4979,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5472 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2278 76),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3183 62),(R Z7646 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z625,(R Z5058 u84 84),Z625,Z625⟩,⟨(R Z1654 u94 94),(R (R Z5559 u93 93) u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,Z3501⟩,⟨⟨(R u82 Z897 82),(R Z5190 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u99 Z1848 99),(R Z5655 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2726,(R Z6560 u28 28),Z2726,Z2726⟩,Z3754⟩⟩,⟨⟨⟨Z290,(R (R Z4707 u63 63) u127 127),Z290,Z290⟩,⟨Z1187,(R (R Z5306 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2164,Z5758,Z2164,Z2164⟩,⟨(R u57 Z2946 57),(R Z6969 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4995,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5502 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2310,Z5857,Z2310,Z2310⟩,⟨(R u126 Z3304 126),Z7708,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5109 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5588,Z1726,Z1726⟩,⟨Z2566,(R Z6196 u28 28),Z2566,Z2566⟩,Z3547⟩,⟨⟨Z961,(R Z5224 u93 93),Z961,Z961⟩,⟨Z1900,Z5674,Z1900,Z1900⟩,⟨Z2770,Z6692,Z2770,Z2770⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u69 69),Z5247,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1972 u104 104),Z5705,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2813 126),(R Z6819 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4928,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1232,Z5436,Z1232,Z1232⟩,⟨(R u99 Z2226 99),Z5784,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3022 57),(R Z7253 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z5016,Z535,Z535⟩,⟨Z1556,(R Z5526 u93 93),Z1556,Z1556⟩,⟨(R u126 Z2393 126),Z5942,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,(R (R Z7766 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5138 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1758,Z5615,Z1758,Z1758⟩,⟨(R u99 Z2647 99),Z6428,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5267 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5722,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2864,Z6860,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4959,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨Z2259,Z5811,Z2259,Z2259⟩,⟨(R Z3118 u122 122),(R Z7589 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1608,(R Z5542 u93 93),Z1608,Z1608⟩,⟨(R Z2452 u127 127),Z6032,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3425⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5639,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2704,(R Z6495 u28 28),Z2704,Z2704⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u104 104),Z6898,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z447,(R Z4983 u109 109),Z447,Z447⟩,⟨Z1390,Z5478,Z1390,Z1390⟩,⟨(R u76 Z2283 76),Z5839,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3193 62),(R Z7651 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5062 u84 84),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5566 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6104,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3512⟩,⟨⟨(R u82 Z909 82),Z5209,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1858,Z5660,Z1858,Z1858⟩,⟨Z2735,Z6572,Z2735,Z2735⟩,Z3760⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4731 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1199,Z5310,Z1199,Z1199⟩,⟨Z2180,(R Z5763 u109 109),Z2180,Z2180⟩,⟨(R u121 Z2955 121),(R Z6993 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,Z5000,Z484,Z484⟩,⟨Z1459,(R (R Z5508 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2320,(R (R Z5861 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3318,(R Z7733 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),(R Z5115 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5595,Z1735,Z1735⟩,⟨(R (R Z2586 u18 18) u52 52),Z6224,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3579⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5231 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1920 u69 69),(R (R Z5679 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 Z2777 62),(R Z6712 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5236,Z1023,Z1023⟩,⟨(R u40 Z1925 40),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 Z2787 62),Z6727,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4911 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1207,(R Z5420 u93 93),Z1207,Z1207⟩,⟨(R Z2188 u122 122),Z5770,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2960 121),Z7012,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z512,Z5005,Z512,Z512⟩,⟨Z1472,(R (R Z5513 u93 93) u109 109),Z1472,Z1472⟩,⟨(R u62 Z2358 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3326,(R Z7740 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5121 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1744,Z5601,Z1744,Z1744⟩,⟨(R Z2607 u122 122),Z6252,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3610⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3868,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1078,Z5256,Z1078,Z1078⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨Z2826,Z6835,Z2826,Z2826⟩⟩,⟨⟨Z334,Z4933,Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5445,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2238,(R Z5792 u109 109),Z2238,Z2238⟩,⟨(R u121 Z3047 121),(R Z7353 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5021 u109 109),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1578 u63 63),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2403,Z5980,Z2403,Z2403⟩,⟨Z3382,Z7791,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1763,(R (R Z5624 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2657,Z6448,Z2657,Z2657⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4249 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),Z5273,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2044 40),(R Z5728 u109 109),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2876 u127 127),Z6880,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4969 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z5464,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2271,(R Z5819 u109 109),Z2271,Z2271⟩,⟨Z3124,(R Z7596 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z606,Z5043,Z606,Z606⟩,⟨Z1637,(R Z5547 u93 93),Z1637,Z1637⟩,⟨Z2481,Z6056,Z2481,Z2481⟩,Z3445⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1818,Z5647,Z1818,Z1818⟩,⟨(R Z2715 u84 84),Z6512,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3725⟩⟩,⟨⟨⟨Z259,(R Z4627 u109 109),Z259,Z259⟩,⟨(R u71 Z1167 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u109 109),(R (R Z5749 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2930 u104 104),(R Z6922 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4988,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5488,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2288 76),(R (R Z5846 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3201 126),(R Z7689 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z676 u16 16),(R Z5071 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2544 121),Z6148,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩,⟨⟨Z932,(R Z5214 u109 109),Z932,Z932⟩,⟨Z1885,Z5665,Z1885,Z1885⟩,⟨Z2757,Z6600,Z2757,Z2757⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z5240,Z1044,Z1044⟩,⟨(R u40 Z1936 40),Z5694,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2795,Z6760,Z2795,Z2795⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R Z5425 u93 93),Z1222,Z1222⟩,⟨Z2208,Z5775,Z2208,Z2208⟩,⟨(R (R u121 Z2964 121) u122 122),Z7040,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z5009,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1510 62),(R Z5517 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2365 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3339,(R Z7747 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z5128 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R (R Z5607 u63 63) u127 127),Z1751,Z1751⟩,⟨(R (R Z2634 u35 35) u52 52),Z6272,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,(R Z5260 u109 109),Z1092,Z1092⟩,⟨(R u7 Z1992 7),Z5714,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),(R Z6844 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4952 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5450,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z5798,Z2245,Z2245⟩,⟨(R u121 Z3060 121),(R (R Z7360 u28 28) u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z581 76),Z5026,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1600 u93 93),(R Z5535 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2426 u63 63),Z5996,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3388,Z7804,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5153 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u99 Z1794 99),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2693,Z6464,Z2693,Z2693⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5278,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2053 40),Z5733,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2888 40),Z6889,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4975 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5468,Z1373,Z1373⟩,⟨(R u76 Z2275 76),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7627,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z620,(R (R Z5053 u63 63) u127 127),Z620,Z620⟩,⟨(R u80 Z1649 80),(R Z5553 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2490 80),Z6068,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3479⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1836 40),(R (R Z5652 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2719,Z6532,Z2719,Z2719⟩,Z3737⟩⟩,⟨⟨⟨Z270,(R (R Z4671 u63 63) u127 127),Z270,Z270⟩,⟨(R u71 Z1174 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z5754,Z2157,Z2157⟩,⟨(R u57 Z2942 57),Z6963,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4992,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u76 Z1430 76),Z5492,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2304,(R (R Z5851 u63 63) u127 127),Z2304,Z2304⟩,⟨(R u126 Z3301 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z687,(R Z5096 u84 84),Z687,Z687⟩,⟨Z1714,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1714,Z1714⟩,⟨(R u121 Z2551 121),Z6184,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3534⟩,⟨⟨Z943,(R (R Z5221 u63 63) u127 127),Z943,Z943⟩,⟨Z1895,Z5670,Z1895,Z1895⟩,⟨Z2766,Z6664,Z2766,Z2766⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z5244,Z1056,Z1056⟩,⟨Z1957,Z5698,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z6810,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4925,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),Z5432,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2220 99),Z5780,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3018,Z7219,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z525 76),(R Z5013 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1553,(R Z5521 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z5906,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,(R Z7763 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5135 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1755,Z5612,Z1755,Z1755⟩,⟨Z2643,Z6408,Z2643,Z2643⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u18 18),Z5264,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2018 71),Z5718,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,Z6852,Z2857,Z2857⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4956,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5454,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2253,Z5805,Z2253,Z2253⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7576 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5030 u109 109),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1604 u127 127),(R Z5539 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2449 u109 109),Z6028,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3415⟩,⟨⟨Z811,(R (R (R Z5164 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R u99 Z1802 99),Z5635,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2698,(R Z6488 u52 52),Z2698,Z2698⟩,Z3708⟩⟩,⟨⟨⟨Z164,(R Z4411 u93 93),Z164,Z164⟩,⟨(R u7 Z1145 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5739,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,Z6893,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),Z4980,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5473 u109 109),Z1385,Z1385⟩,⟨Z2279,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2279,Z2279⟩,⟨(R u62 Z3190 62),(R Z7648 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5059 u84 84) u93 93),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1659,(R (R Z5562 u93 93) u109 109),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3503⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u99 Z1852 99),Z5656,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2729,(R (R Z6564 u28 28) u52 52),Z2729,Z2729⟩,Z3756⟩⟩,⟨⟨⟨Z291,Z4709,Z291,Z291⟩,⟨Z1193,Z5307,Z1193,Z1193⟩,⟨Z2173,Z5759,Z2173,Z2173⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4996,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),Z5503,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2313,Z5858,Z2313,Z2313⟩,⟨(R u126 Z3305 126),Z7727,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z705,(R (R Z5111 u84 84) u93 93),Z705,Z705⟩,⟨Z1727,Z5589,Z1727,Z1727⟩,⟨(R Z2581 u52 52),Z6200,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3550⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5228 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1903,Z5676,Z1903,Z1903⟩,⟨Z2771,Z6700,Z2771,Z2771⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u69 69) u93 93),Z5248,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R Z1973 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2815 126),Z6821,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4929 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),Z5437,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2230 99),(R (R Z5785 u63 63) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z3032 57),Z7266,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u67 67),Z5017,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1558,(R Z5527 u93 93),Z1558,Z1558⟩,⟨(R u126 Z2394 126),Z5956,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,(R Z7767 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5140 u84 84) u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1759,(R (R Z5616 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u99 Z2649 99),Z6436,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1108 82),Z5268,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2023 71),Z5723,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2872 u127 127),(R Z6861 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4960,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨(R Z2264 u12 12),(R (R Z5813 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3119 u122 122),(R Z7591 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5036,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5543 u93 93) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6036,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3427⟩,⟨⟨(R Z833 u18 18),(R Z5172 u84 84),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5640,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2706,(R Z6496 u28 28),Z2706,Z2706⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4549 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5293,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5743,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2926,(R Z6899 u52 52),Z2926,Z2926⟩⟩,⟨⟨Z458,Z4984,Z458,Z458⟩,⟨Z1391,(R (R Z5480 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u76 Z2284 76),Z5841,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7654,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5063 u84 84),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5568 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6108,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3515⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5210,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1870 u104 104),Z5661,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2738,Z6580,Z2738,Z2738⟩,Z3762⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4904 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1200,(R (R Z5311 u63 63) u127 127),Z1200,Z1200⟩,⟨(R Z2183 u122 122),(R Z5764 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z5001 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨Z2348,(R (R Z5862 u63 63) u127 127),Z2348,Z2348⟩,⟨Z3319,(R Z7735 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R Z5116 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5596,Z1739,Z1739⟩,⟨(R u82 Z2590 82),(R Z6228 u52 52),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3589⟩,⟨⟨Z976,(R Z5232 u93 93),Z976,Z976⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5681 u109 109),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u62 Z2780 62),Z6713,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35149 ok35149)
