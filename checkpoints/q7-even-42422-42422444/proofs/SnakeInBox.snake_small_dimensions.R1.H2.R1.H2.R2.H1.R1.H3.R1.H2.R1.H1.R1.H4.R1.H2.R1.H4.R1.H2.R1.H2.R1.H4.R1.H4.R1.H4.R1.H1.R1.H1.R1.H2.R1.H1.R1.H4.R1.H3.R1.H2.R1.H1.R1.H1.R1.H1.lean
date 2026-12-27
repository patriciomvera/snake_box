import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38135 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 999900282413105174) (lf 90117)) (node (lf 2617548835) (lf 1026943869671735392) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 7822320312737077985344) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007363) (lf 7969624018563054534664) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3318163) (lf 999900283084193824) (lf 352267)) (node (lf 33538393350157) (lf 8265105201110486532124) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416017) (lf 1035944469642133588) (lf 5436416017) (lf 5436416017)) (node (lf 13355938164705535475786) (lf 7674593206973476683784) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1543675923) (lf 774704907143184412) (lf 1044936280029069354) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 119861129461846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1130525561656688652) (lf 53332287348809) (lf 53332287348809)) (node (lf 958565) (lf 765688905285664780) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 954863185889493046) (lf 111063425695814) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 8412553067204515938358) (lf 5033730115) (lf 5033730115)) (node (lf 1810589) (lf 1130514568285077542) (lf 1810589) (lf 1810589)) (node (lf 3326211) (lf 101165404733460) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138823) (lf 3350935) (lf 8191291199919214952470) (lf 1138823)) (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 8265123235300205346880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1062977070778040516) (lf 1044909887320129544) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10537246853) (lf 3441003) (lf 765702101304426532) (lf 10537246853)) (node (lf 3288719403) (lf 109962706092076) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1026940568922259546) (lf 5839151123) (lf 5839151123)) (node (lf 7449960495) (lf 7453277314084833198088) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447049751) (lf 1116978478823964700) (lf 882802288686039088) (lf 47832447049751)) (node (lf 32439015923739) (lf 15301689444) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043081) (lf 138001058545686) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 1008908580441292858) (lf 7969930296323065118788) (lf 88521223397517)) (node (lf 11953940559313576148996) (lf 9150485880549023481910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245099679) (lf 138001461411888) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260685) (lf 12752191508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 999900282681540634) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 7896026204447548293148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027366541) (lf 8043744296414825070664) (lf 14027366541) (lf 14027366541)) (node (lf 131407143526567) (lf 8559964864919107715080) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 3408249) (lf 7674638259462424887334) (lf 1187975)) (node (lf 105564995944592) (lf 136351656640566) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530437) (lf 1130491476527284232) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449976881) (lf 999903580008464392) (lf 7449976881) (lf 7449976881))) (node (node (lf 14564139159) (lf 15033491552) (lf 12752191558) (lf 14564139159)) (node (lf 4094124061) (lf 8412553061706957799468) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 137999044624410) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056411) (lf 747674508655378444) (lf 2056411) (lf 2056411))) (node (node (lf 12819112095) (lf 1026930675263766600) (lf 8781695128555888640080) (lf 12819112095)) (node (lf 47833655337027) (lf 8486511180285328752694) (lf 47833655337027) (lf 47833655337027)) (node (lf 12986944728738600517664) (lf 138001864179780) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227927) (lf 999910174259494932) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3490133) (lf 747685503771656224) (lf 319495)) (node (lf 90068884532267570048622602) (lf 864776897476165660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1117002666804592712) (lf 5302214727) (lf 5302214727)) (node (lf 66527500738633) (lf 7231844327605877866504) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957257) (lf 3383707) (lf 909818389160575014) (lf 5435957257)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 76973665845260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 7969903241739952013320) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 954857688062918700) (lf 127555697705030) (lf 50031738724379)) (node (lf 1441187618913386528) (lf 963864885371519020) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321755) (lf 1130531060557086752) (lf 6510321755) (lf 6510321755)) (node (lf 25636552798) (lf 1044936278015803404) (lf 25636552798) (lf 25636552798))) (node (node (lf 10625756967207516225552) (lf 981902375839809622) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852103) (lf 9150485882748046737466) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345375905) (lf 1130534361910591562) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178789) (lf 7674584207470803320854) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 7453367393773962166294) (lf 155659)) (node (lf 2886000675) (lf 1117015862219309152) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 8412616123096857378880) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139264581) (lf 720650709317615624) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1400971) (lf 3440993) (lf 1044939577892864032) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 8265123215508996046876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085573321) (lf 8412697199984778100822) (lf 123709085573321) (lf 123709085573321)) (node (lf 893035) (lf 8781397851398063046664) (lf 893035) (lf 893035))) (node (node (lf 1812127763) (lf 954848891969896476) (lf 909820588183830570) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 14362165334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 137999446966292) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 882782497342128140) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 981884783653765174) (lf 127556100358214) (lf 18143888236557)) (node (lf 6644392003) (lf 7896071254737473241142) (lf 6644392003) (lf 6644392003)) (node (lf 53332690001999) (lf 1130534359494672422) (lf 53332690001999) (lf 53332690001999)) (node (lf 3514795) (lf 101165807435796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3473729) (lf 855771900465643546) (lf 1204363)) (node (lf 11611185315) (lf 10469851164) (lf 11611185315) (lf 11611185315)) (node (lf 14698537163) (lf 8412724209487914467392) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070777794724) (lf 6051207670890045292552) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 253969) (lf 3408241) (lf 936849888569327652) (lf 253969)) (node (lf 7449468971) (lf 123156845821996) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 909391) (lf 882806691161735176) (lf 909391) (lf 909391))) (node (node (lf 10256777044239291965446) (lf 12214919222) (lf 936845484885590064) (lf 10256777044239291965446)) (node (lf 11584825526706189451290) (lf 16643981418) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 1130514567211335702) (lf 136904298930389) (lf 136904298930389)) (node (lf 1693419988264583272) (lf 6125039685380314759180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 990879889489084556) (lf 1116994971229945914) (lf 1044946171204288582) (lf 990879889489084556)) (node (lf 125907571876035) (lf 8412670160794827784246) (lf 125907571876035) (lf 125907571876035)) (node (lf 1008928926708908190) (lf 1130517867491098672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 130854232637460) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 7674728324857902694426) (lf 4630683653)) (node (lf 100066766635142) (lf 8486322014807327686684) (lf 100066766635142) (lf 100066766635142)) (node (lf 15906414733) (lf 963880278534307912) (lf 15906414733) (lf 15906414733)) (node (lf 1071984270166999206) (lf 855768600722751496) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695883) (lf 3506553) (lf 909828290939273254) (lf 1695883)) (node (lf 1532083) (lf 123157785346106) (lf 1532083) (lf 1532083)) (node (lf 118761551708356) (lf 138001058430984) (lf 118761551708356) (lf 118761551708356)) (node (lf 7315529777) (lf 7453367386077380771848) (lf 7315529777) (lf 7315529777))) (node (node (lf 14564139145) (lf 15435874315) (lf 122058542874718) (lf 14564139145)) (node (lf 106115691372703) (lf 8412580083304722071596) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287955625000986) (lf 1130525562596212762) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 892989) (lf 8560036924712169029644) (lf 892989) (lf 892989))) (node (node (lf 14966579355) (lf 1117002667811340360) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1116992771199942710) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212113) (lf 138003206357080) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 999917870841004052) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3490135) (lf 8560054950105794822176) (lf 1368199)) (node (lf 102266125508746) (lf 8043681221830785957916) (lf 102266125508746) (lf 102266125508746)) (node (lf 7449731143) (lf 963886875604074580) (lf 7449731143) (lf 7449731143)) (node (lf 136904835915977) (lf 8191075019440519381000) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940489) (lf 3506559) (lf 7674755353052736733222) (lf 9731940489)) (node (lf 105015777091763) (lf 123158724870216) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631447) (lf 1130491476795719692) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 8560226073697495678984) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 981879286095626284) (lf 972891881070067792) (lf 85231410240267290920763402)) (node (lf 141300197744801) (lf 981879283881033772) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321693) (lf 1130500274499485732) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 1044939576550686732) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329823) (lf 1026938371845161046) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964745) (lf 8043744288718243676218) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445746397715736690848) (lf 630578715964833800) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211559) (lf 7674593214670058078230) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 8560172038198548529174) (lf 548883)) (node (lf 12013838499) (lf 136348502524010) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 8265096213702441074752) (lf 128107132035209) (lf 128107132035209)) (node (lf 107598678076773038304280644) (lf 101164196724744) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887580933094851559428) (lf 3391845) (lf 8560172043696106668064) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 9150593984532266614870) (lf 123709085524113) (lf 123709085524113)) (node (lf 892973) (lf 765686708141637640) (lf 892973) (lf 892973))) (node (node (lf 12013756563) (lf 981870490002604060) (lf 104465954111536) (lf 12013756563)) (node (lf 12953526455) (lf 126458467762266) (lf 12953526455) (lf 12953526455)) (node (lf 12691900403601495457864) (lf 16845881364) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 974903) (lf 972854491231715340) (lf 974903) (lf 974903))) (node (node (lf 33537051025429) (lf 100064887128118) (lf 1044953873557291096) (lf 33537051025429)) (node (lf 15235326147) (lf 864791191127326774) (lf 15235326147) (lf 15235326147)) (node (lf 6376087639) (lf 1130511270018580522) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 90164651393044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457347) (lf 828753601236353050) (lf 1597587)) (node (lf 15369347237) (lf 8043555121041219354652) (lf 15369347237) (lf 15369347237)) (node (lf 14832771275) (lf 9150611986836148224064) (lf 14832771275) (lf 14832771275)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3539313) (lf 936838887815823396) (lf 385035)) (node (lf 4362477613) (lf 136350985551916) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 7449960527) (lf 972878683709308936) (lf 7449960527) (lf 7449960527))) (node (node (lf 14429905047) (lf 12886007872) (lf 7969930285327948841008) (lf 14429905047)) (node (lf 105015911211163) (lf 7822239236948668891180) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 1130491477735243802) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185305) (lf 720652910891106316) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214846491) (lf 1026926277485690944) (lf 1044953867785797702) (lf 2214846491)) (node (lf 14295834821) (lf 8265105215404137693238) (lf 14295834821) (lf 14295834821)) (node (lf 53332690051161) (lf 16845881528) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 936856480001851412) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 6272631663363885400096) (lf 13221568645)) (node (lf 1035927981061849222) (lf 8412553052910864777244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472298791052) (lf 981894677043822664) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1908841) (lf 7674539163777948139528) (lf 1908841) (lf 1908841))) (node (node (lf 927828394321723526) (lf 3375485) (lf 1044936279760633894) (lf 927828394321723526)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 909801899371872264) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657384043480219696) (lf 8560172030501967134728) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 118759605059720) (lf 868363) (lf 936856486981271620) (lf 118759605059720)) (node (lf 105565935550622) (lf 8265042159511796252716) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245066955) (lf 1130500274231050272) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056429) (lf 792710504929165324) (lf 2056429) (lf 2056429))) (node (node (lf 8191210140627843104918) (lf 981901276328181844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821732469624815622) (lf 864793390150582330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345490641) (lf 1130522266879852612) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 7231817313704694988822) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 7674638256163890004000) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 981901274113589332) (lf 16040730831) (lf 16040730831)) (node (lf 136355080093896) (lf 7453223270889304653832) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805715081) (lf 1105931) (lf 8560289140584953397286) (lf 10805715081)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1130496974353940492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 8560289124092278980616) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 94567328989228) (lf 999917876880851032) (lf 120407194837147)) (node (lf 141300197630113) (lf 1026915280154820652) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853205) (lf 1130525563267301412) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 972854491232124940) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 1117010364392734806) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 8265123232001670463546) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181475939) (lf 6124949611188743929864) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 7674638250666331865110) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 999881586957139990) (lf 1138821)) (node (lf 15235080355) (lf 102265050841116) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045320) (lf 8043744292016778559552) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 128108474425541) (lf 909801896485748744) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95118293082253) (lf 3424615) (lf 7674755349754201849888) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 9150593952646429409308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 1941677) (lf 828759097586614280) (lf 1941677) (lf 1941677))) (node (node (lf 1243008891726479364) (lf 1035913685531148316) (lf 1044936280431722544) (lf 1243008891726479364)) (node (lf 16711688377) (lf 126458870415456) (lf 16711688377) (lf 16711688377)) (node (lf 14564384981) (lf 1130493676490096662) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 828744804203675660) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521685) (lf 900822189384204346) (lf 936856480001867844) (lf 51129505521685)) (node (lf 1613893) (lf 8043681236124437119030) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 1130525563669954602) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326217) (lf 91264163037204) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3342661) (lf 792718201510559770) (lf 872488965)) (node (lf 1368103) (lf 6863008536317934354460) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 8265096218100487585864) (lf 15906463941) (lf 15906463941)) (node (lf 108203214782563847118798886) (lf 7453160220494521352200) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647199) (lf 3473779) (lf 828755801064947750) (lf 647199)) (node (lf 105564995944592) (lf 123157516910646) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958094) (lf 104462732017672) (lf 1958094) (lf 1958094))) (node (node (lf 12416458903) (lf 14228185172) (lf 8781623053369664536624) (lf 12416458903)) (node (lf 1126004372998013082) (lf 819749697295401004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885001) (lf 1130500273828397082) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315186360) (lf 6493992581253686394892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6375596059) (lf 963880280480464968) (lf 8191327260602071187536) (lf 6375596059)) (node (lf 15369674949) (lf 8412697182392592056374) (lf 15369674949) (lf 15369674949)) (node (lf 53332689952801) (lf 138002669437008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 118753161953300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882795696314450053) (lf 3342673) (lf 7674584212968361459744) (lf 882795696314450053)) (node (lf 58827831894059) (lf 7896071240443822080028) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 9150593976835685220424) (lf 5436465227) (lf 5436465227)) (node (lf 8121032807) (lf 6125039683181291503624) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473613) (lf 3473789) (lf 882796791127900198) (lf 3288473613)) (node (lf 1507506) (lf 119859653066816) (lf 1507506) (lf 1507506)) (node (lf 52232641372183) (lf 1130522262853320712) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 999873890375745544) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 819749699509993516) (lf 111063023042630) (lf 32437673631771)) (node (lf 1441187618913386528) (lf 8412670155297269645356) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9224371956933029609626) (lf 137999447277600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1941725) (lf 104465953816588) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293661) (lf 116557561544788) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890896033) (lf 138004682096710) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178785) (lf 7231844335302459260950) (lf 3178785) (lf 3178785)))) (node (node (node (lf 900799099506311300) (lf 3539291) (lf 882806692772347936) (lf 900799099506311300)) (node (lf 33538124898341) (lf 8412670146501176623132) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 1008922871877861460) (lf 1712209) (lf 1712209)) (node (lf 59930565173291) (lf 855775197792616456) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14027071633) (lf 123154362793995) (lf 101166478835754) (lf 14027071633)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 76973666254860) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 693631310173995020) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 900819990092513334) (lf 1071978769453793374) (lf 120409073868947)) (node (lf 1153027620231053472) (lf 7084387493895012302902) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1843421) (lf 138001058676774) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 882787994900283412) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 119853881704455) (lf 15100813457) (lf 15100813457)) (node (lf 57730333810761) (lf 1008908578226700346) (lf 57730333810761) (lf 57730333810761)) (node (lf 7181459523) (lf 7231754255613330292744) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 882806692101259286) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 1044936278686892054) (lf 155653)) (node (lf 2885984291) (lf 1035951068658057312) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 7896107289032050409536) (lf 128107132035269) (lf 128107132035269)) (node (lf 15504007331) (lf 8190984947447971807240) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3342687) (lf 1044936279357980704) (lf 614411)) (node (lf 59926672416781) (lf 8412679153700431380508) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 9150621005030519259220) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13355938164705535475754) (lf 7969741112153366380552) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1812111379) (lf 819740903148535836) (lf 936853187506864170) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1130534357749841932) (lf 66526963769431) (lf 66526963769431)) (node (lf 958549) (lf 792710503452540940) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 963870384875814966) (lf 114361960628294) (lf 8043618172539877081226)) (node (lf 6644342851) (lf 9150422830154240180278) (lf 6644342851) (lf 6644342851)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 104463939616788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3375425) (lf 8560226081394077073430) (lf 1204359)) (node (lf 1315075282931302404) (lf 123155772080156) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12175328519692063694858) (lf 8412697187890150195264) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1062977070778040484) (lf 1071931485487005704) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11610988677) (lf 3457387) (lf 7231916400593078714404) (lf 11610988677)) (node (lf 3288719399) (lf 116559775957036) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 9150612001129799385178) (lf 14430150867) (lf 14430150867)) (node (lf 909415) (lf 7674638242969750470664) (lf 909415) (lf 909415))) (node (node (lf 10256632915856606773254) (lf 11543085063) (lf 7674728336952530599984) (lf 10256632915856606773254)) (node (lf 1414163272303001642) (lf 136354743648356) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14564384969) (lf 138001461198870) (lf 14564384969) (lf 14564384969)) (node (lf 16577650871) (lf 828747003226963980) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 1026922978950807610) (lf 8560226106682844512324) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 7896161326730020814902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008928926708973774) (lf 1130511270421233712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293453) (lf 12348604436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 1071957876719599642) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 8043600157037493141532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832771213) (lf 8265105225299742343240) (lf 14832771213) (lf 14832771213)) (node (lf 135805726941351) (lf 5903651732698609958920) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3424633) (lf 104465954029606) (lf 1302673)) (node (lf 1466419) (lf 109963645616186) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1130494775062216712) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449944145) (lf 1044939576282251272) (lf 7449944145) (lf 7449944145))) (node (node (lf 12416458889) (lf 15301927012) (lf 111063426596938) (lf 12416458889)) (node (lf 4362575917) (lf 837764095804915756) (lf 4362575917) (lf 4362575917)) (node (lf 52232909905947) (lf 1130514567479771162) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056379) (lf 7453232280287582666764) (lf 2056379) (lf 2056379))) (node (node (lf 14966595743) (lf 1035937874518523976) (lf 8781695132953935151192) (lf 14966595743)) (node (lf 56629748359235) (lf 9150593966940080570422) (lf 56629748359235) (lf 56629748359235)) (node (lf 12986944728738332016672) (lf 16845881414) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277079) (lf 972891874627551252) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3359063) (lf 7674593220167616217120) (lf 581639)) (node (lf 90068884532267569981440010) (lf 9150449837458353291292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 8121032777) (lf 720650711867850760) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288604689) (lf 3408255) (lf 936839987327451174) (lf 3288604689)) (node (lf 65424633159703) (lf 116561655005256) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110882003) (lf 137998104690700) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 8191264170624869285896) (lf 811059) (lf 811059))) (node (node (lf 50029859659795) (lf 954857688331354156) (lf 130854232637510) (lf 50029859659795)) (node (lf 106115691389105) (lf 9150548925446248644652) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 1130534359092019232) (lf 6241869909) (lf 6241869909)) (node (lf 25636487262) (lf 1071957875780075532) (lf 25636487262) (lf 25636487262))) (node (node (lf 10625756967207516209168) (lf 1008923973335646294) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729796874311) (lf 8265096210403906191418) (lf 57729796874311) (lf 57729796874311)) (node (lf 8302034753247350751392) (lf 1130525566220091472) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195173) (lf 828753600967917590) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 7674728322658879438870) (lf 286731)) (node (lf 6644097059) (lf 125353654567012) (lf 6644097059) (lf 6644097059)) (node (lf 128106595131529) (lf 900825485704495168) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930162520133) (lf 738665108095533064) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1663115) (lf 3490145) (lf 882793492593016864) (lf 1663115)) (node (lf 97318390292645) (lf 8412697168098940895260) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 981902373625217110) (lf 15101206729) (lf 15101206729)) (node (lf 7315742821) (lf 6494019600652427411464) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403111059) (lf 954848892238331932) (lf 936842186350706730) (lf 10403111059)) (node (lf 12953526455) (lf 136353804124246) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 137999849668628) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 76970511728652) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477275) (lf 1008906381149601846) (lf 972891881472720976) (lf 33537319477275)) (node (lf 97322144410151951708749891) (lf 8265006136212335362102) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338135) (lf 1130500274902138922) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 104464342319124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506497) (lf 720660607472500762) (lf 1335435)) (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 1008911876761583680) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 3441009) (lf 1044936279626416164) (lf 385041)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 909359) (lf 101164197134344) (lf 909359) (lf 909359))) (node (node (lf 84023517546408279781031942) (lf 12214951990) (lf 972874282441424944) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 6863008545114027376684) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272277) (lf 1130517865746268182) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 6493974566855176880140) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120956816408716) (lf 1116994971498381370) (lf 972891874627551302) (lf 120956816408716)) (node (lf 14295802051) (lf 8486457137089800208438) (lf 14295802051) (lf 14295802051)) (node (lf 1008928926440472734) (lf 1130525564072607792) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 12751257620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 909811792090808346) (lf 4630814725)) (node (lf 126455045701766) (lf 9150404801462079504412) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472298791108) (lf 9150548940839411433544) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1108013067185963174) (lf 7231817306008113594376) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1302663) (lf 3539321) (lf 936849888703545382) (lf 1302663)) (node (lf 1466531) (lf 125356808634426) (lf 1466531) (lf 1466531)) (node (lf 120960574963908) (lf 138001461084168) (lf 120960574963908) (lf 120960574963908)) (node (lf 7047094321) (lf 7674728314962298044424) (lf 7047094321) (lf 7047094321))) (node (node (lf 101165808402568) (lf 15436177510) (lf 127556101013608) (lf 101165808402568)) (node (lf 864796144299327646) (lf 864785693569187884) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12765570287955624935450) (lf 1130534358689366042) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 761917) (lf 765688907164893196) (lf 761917) (lf 761917))) (node (node (lf 12819095703) (lf 1117002668079775816) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 7379562422871689527354) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179345) (lf 138003609010270) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 1044953867785797652) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3178841) (lf 828759099197227040) (lf 1122313)) (node (lf 837764100167843978) (lf 8265042150715703230492) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 9150548947436481200212) (lf 7449862223) (lf 7449862223)) (node (lf 136904835899593) (lf 8560009900915381501960) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 3539327) (lf 7969930279830390702118) (lf 10805715085)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1130493675819008012) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023651) (lf 8781587002582412951560) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 1008900883859898412) (lf 999913478834339920) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 9150566939844758159404) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820701) (lf 138001058660388) (lf 6241820701) (lf 6241820701)) (node (lf 141303889002688) (lf 882782497476739084) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15100813471) (lf 1026938372113596502) (lf 15100813471) (lf 15100813471)) (node (lf 57729259986953) (lf 8265105217603160948794) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445746396616225063072) (lf 5534653800828964536328) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227943) (lf 7674611229068567592982) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 909809593067552790) (lf 548899)) (node (lf 15235063971) (lf 136348770959466) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 8412670166292385923136) (lf 128107668906121) (lf 128107668906121)) (node (lf 107598678076773038304280612) (lf 104462731608072) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887652990688889487364) (lf 3424613) (lf 936836688792567840) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 8412724189696705167388) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 1026938369899003990) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315693613) (lf 7453250292487068925960) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 1008892087498440732) (lf 101166881488944) (lf 14161240211)) (node (lf 136902151184567) (lf 14630600794) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987481672) (lf 138003608223764) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 7986798679) (lf 999876089398591500) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069845) (lf 1116992772206690358) (lf 1071975471321563224) (lf 51129237069845)) (node (lf 14161633475) (lf 9150449851752004452406) (lf 14161633475) (lf 14161633475)) (node (lf 6376087631) (lf 138000118366250) (lf 6376087631) (lf 6376087631)) (node (lf 3227913) (lf 936838887815544852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3178821) (lf 747682205236772890) (lf 1597603)) (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513099) (lf 1035933474525855808) (lf 15906513099) (lf 15906513099)) (node (lf 61029808365639) (lf 855766401699463176) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253959) (lf 3359091) (lf 972867685371658276) (lf 253959)) (node (lf 4362477585) (lf 109963377180726) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 1117018059967381604) (lf 14698569875) (lf 14698569875)) (node (lf 7449960495) (lf 999900281473581064) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782145171) (lf 12886040640) (lf 8191291214212866113584) (lf 118209782145171)) (node (lf 102816351084699) (lf 8043600165833586163756) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930377) (lf 1130494776270176282) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185273) (lf 7674566187574735667212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846487) (lf 105562445267008) (lf 1044957166320730182) (lf 2214846487)) (node (lf 15369576645) (lf 8412679167994082541622) (lf 15369576645) (lf 15369576645)) (node (lf 53332690051105) (lf 16845832262) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 999906875724562452) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 6493992592248802672672) (lf 11074117765)) (node (lf 1400875) (lf 837755299711893532) (lf 1400875) (lf 1400875)) (node (lf 1062970471896088716) (lf 9150566955237920948296) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7047274597) (lf 7969687068957837836296) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187857) (lf 3391869) (lf 1071957877524906022) (lf 1187857)) (node (lf 12550824083) (lf 109964048269376) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 909801896486158344) (lf 974965) (lf 974965))) (node (node (lf 972878685320429704) (lf 1138794) (lf 972885284000301124) (lf 972878685320429704)) (node (lf 105015844192414) (lf 8412616112101741101100) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610245001371) (lf 101165808132128) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056413) (lf 7674638245168773726220) (lf 2056413) (lf 2056413))) (node (node (lf 1318945) (lf 1008922873824018516) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 9150449853951027707962) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025113761) (lf 138002265882694) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326235) (lf 693636810684973078) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188989885118226438) (lf 3440987) (lf 8191147090228696973344) (lf 1188989885118226438)) (node (lf 33538393350187) (lf 7896161312436369653788) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 9150566961834990714964) (lf 14966972619) (lf 14966972619)) (node (lf 136355080077512) (lf 6272640657369000624136) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879456905) (lf 105562176487435) (lf 855780697632538666) (lf 11879456905)) (node (lf 105015642841255) (lf 117661971955796) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068054) (lf 1130500272888872972) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056403) (lf 8781650052977196253192) (lf 2056403) (lf 2056403))) (node (node (lf 102814874558611) (lf 1116987274648551468) (lf 1044953873154637912) (lf 102814874558611)) (node (lf 869299194036617376) (lf 9150611975841031946284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810651) (lf 1130496976098770982) (lf 1810651) (lf 1810651)) (node (lf 3219847) (lf 1044912086343794700) (lf 3219847) (lf 3219847))) (node (node (lf 106113677893777) (lf 1008926172627337306) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 8412697184591615311930) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 7969786155846221561878) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1044917583901933590) (lf 1204357)) (node (lf 12013887651) (lf 109961632350236) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 936823494652624904) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10537279629) (lf 3457383) (lf 8191291205416773091360) (lf 10537279629)) (node (lf 1062946280693907596) (lf 1026906484061798428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933443) (lf 1008926170412744794) (lf 5704933443) (lf 5704933443)) (node (lf 1957999) (lf 855780695350837256) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 85770967531548) (lf 104465416372272) (lf 10182981046450943836164)) (node (lf 2039993) (lf 15033253984) (lf 2039993) (lf 2039993)) (node (lf 123709622509769) (lf 1130494776001740822) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 7231799293808627335180) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 954865384644313146) (lf 972885277557702724) (lf 33537050976269)) (node (lf 46734143692867) (lf 8265042165009354391606) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025195679) (lf 1130534359763107882) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 936839987327189012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 104465953931290) (lf 1409359877)) (node (lf 30239724199971) (lf 7084369465202851627036) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713357) (lf 8412670170690432434248) (lf 13624713357) (lf 13624713357)) (node (lf 131407277777123) (lf 7674521149379438624776) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647215) (lf 3506547) (lf 765703200816054310) (lf 647215)) (node (lf 12886352044) (lf 125356540198966) (lf 12886352044) (lf 12886352044)) (node (lf 102762974726248130400632900) (lf 137997836255240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040902862) (lf 909831587460890632) (lf 16040902862) (lf 16040902862))) (node (node (lf 14563942551) (lf 14362402902) (lf 8560289146082511536176) (lf 14563942551)) (node (lf 1126002723126591642) (lf 9150404810258172526636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9150593986187843240136) (lf 138001058578458) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1153058410315055288) (lf 7674584201973245181964) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596055) (lf 981894678989979720) (lf 8560262142076933308496) (lf 6375596055)) (node (lf 14295801989) (lf 981884781439172662) (lf 14295801989) (lf 14295801989)) (node (lf 53332555800609) (lf 122058139672670) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326229) (lf 122052099489812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3375445) (lf 6494001599448057430048) (lf 1105927)) (node (lf 58827831861283) (lf 8043645193033766928412) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 1026930673317609544) (lf 5436465223) (lf 5436465223)) (node (lf 7047274569) (lf 6272613635771236352008) (lf 7047274569) (lf 7047274569))) (node (node (lf 5435957261) (lf 3506557) (lf 7674728331454972461094) (lf 5435957261)) (node (lf 1458340) (lf 125357211287616) (lf 1458340) (lf 1458340)) (node (lf 65427317907479) (lf 1130525561388253192) (lf 65427317907479) (lf 65427317907479)) (node (lf 974947) (lf 1044909887320539144) (lf 974947) (lf 974947))) (node (node (lf 50029859676187) (lf 837764098019508268) (lf 114361557975110) (lf 50029859676187)) (node (lf 175926223011888) (lf 954857686116761644) (lf 175926223011888) (lf 175926223011888)) (node (lf 9224362949183415074970) (lf 1130514567882424352) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140754267504860) (lf 101164465569804) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 53330676293649) (lf 1117009264881107028) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 8265042167208377647162) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 1130517869235929162) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211553) (lf 720658408449245206) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3178845) (lf 101165807747104) (lf 1138699)) (node (lf 24741897609229) (lf 8486457122796149047324) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 9150593983432754987092) (lf 53331750412361) (lf 53331750412361)) (node (lf 59930564976683) (lf 7231871349203642138632) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027202705) (lf 136348502523915) (lf 909828291207708714) (lf 14027202705)) (node (lf 135802505322647) (lf 126458065109076) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 137998105100300) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 720652908340871180) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 900819985864507403) (lf 1071984267011932264) (lf 6862900449933387776138)) (node (lf 1153027619828400288) (lf 7379535399074901999670) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101304989) (lf 138001461329958) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 82468069883924) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 119856096428122) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852041) (lf 9150593969139103825978) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504023779) (lf 630578719320277000) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 101165136658454) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 1044939577221775382) (lf 286725)) (node (lf 3422855203) (lf 123154631311456) (lf 3422855203) (lf 3422855203)) (node (lf 114912455598217) (lf 8043681241621995257920) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 675614712372822024) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3375457) (lf 1071957877122252832) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 963856089278496796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448521) (lf 1117009263874359380) (lf 14027448521) (lf 14027448521)) (node (lf 13355929156955920744490) (lf 8191102041038283653128) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 3422724115) (lf 819740903416971292) (lf 999903582290165802) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 125358687682646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 137998775795732) (lf 66526426882121) (lf 66526426882121)) (node (lf 991351) (lf 101164465160204) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 963870385144250422) (lf 118760007204934) (lf 1286173)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 1130522264866586662) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 936833390257324052) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3408193) (lf 6051252716781923729434) (lf 1335431)) (node (lf 10773348923200854310916) (lf 125354795368476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 981890278997311552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1044961022799544484) (lf 5682272789415183171592) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 11611119757) (lf 3285391) (lf 7674638258362913259556) (lf 11611119757)) (node (lf 7449485359) (lf 117659287601196) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1035947768177016922) (lf 14698586323) (lf 14698586323)) (node (lf 7449927759) (lf 7969786148149640167432) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777031044682629126) (lf 11543830572) (lf 7969876242132420296752) (lf 10256777031044682629126)) (node (lf 1414163272303001626) (lf 15435907174) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 16711885015) (lf 1130511268676403222) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 855768600991186956) (lf 2039929) (lf 2039929))) (node (node (lf 87971467575436) (lf 1035930178205564986) (lf 8191327254005001420868) (lf 87971467575436)) (node (lf 11953940565910847266820) (lf 8043735279319965663286) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8265145767599913156766) (lf 138000521019440) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326221) (lf 114361557975060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 1044939577490210842) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 8264961085922410414108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906513037) (lf 8412679177889687191624) (lf 15906513037) (lf 15906513037)) (node (lf 1108016365787996386) (lf 6125012661583527231496) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1695889) (lf 3449251) (lf 882806693175001126) (lf 1695889)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 1130496974085505032) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7449944113) (lf 1071961174046523400) (lf 7449944113) (lf 7449944113))) (node (node (lf 14563942537) (lf 15301959780) (lf 114361961480272) (lf 14563942537)) (node (lf 4362575901) (lf 9150422824656682041388) (lf 4362575901) (lf 4362575901)) (node (lf 52232909840411) (lf 1130517866014703642) (lf 52232909840411) (lf 52232909840411)) (node (lf 958557) (lf 7674593209172499939340) (lf 958557) (lf 958557))) (node (node (lf 10671579287) (lf 1035937874786959432) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 1026920777712959542) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944727638820388896) (lf 138002266832970) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293463) (lf 999913472794427412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3408215) (lf 8560036935707285307424) (lf 1122439)) (node (lf 102815948431523) (lf 7822320292945868685340) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 8412679184486756958292) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 7453205256490795139080) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3441023) (lf 972868784883286054) (lf 5436088337)) (node (lf 1396180759362289702) (lf 117661166649416) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135804653084887) (lf 1130485979237498892) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 7969930263337716285448) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 963864887317676076) (lf 936859785516154954) (lf 50031738740763)) (node (lf 106115691389089) (lf 8412697176895033917484) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869853) (lf 1130494776941264932) (lf 6241869853) (lf 6241869853)) (node (lf 17249018081) (lf 104463000453132) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829789) (lf 1008923970718318603) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 954865382698156090) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746397716005191840) (lf 1130534362313244752) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227941) (lf 7231871356900223533078) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 7969876227838769135638) (lf 548875)) (node (lf 11208532131) (lf 1117018061242564708) (lf 11208532131) (lf 11208532131)) (node (lf 128107668971721) (lf 9150485886046581620800) (lf 128107668971721) (lf 128107668971721)) (node (lf 59930430971973) (lf 747672307484491784) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1155085) (lf 3514795) (lf 7674728328156437577760) (lf 1155085)) (node (lf 97318390292621) (lf 8486484144393913319452) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 8412724221582542372950) (lf 14027399313) (lf 14027399313)) (node (lf 7315742765) (lf 855777396815904776) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013723795) (lf 963856091224653852) (lf 972870983906541610) (lf 12013723795)) (node (lf 1515703) (lf 123159932829786) (lf 1515703) (lf 1515703)) (node (lf 66526963769417) (lf 138000118136852) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 909804095509004300) (lf 974951) (lf 974951))) (node (node (lf 51129505521691) (lf 1008906381418037302) (lf 999913479236993104) (lf 51129505521691)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 138001058709546) (lf 6510338127) (lf 6510338127)) (node (lf 3383707) (lf 936836688792256532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3522881) (lf 8560009910810986151962) (lf 1597579)) (node (lf 15369281699) (lf 6715389547731715719196) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 9150593972437638709312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61029942616135) (lf 6272568599774962565128) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 3457393) (lf 104464611065892) (lf 647185)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1035951066711900256) (lf 14430134467) (lf 14430134467)) (node (lf 7449960551) (lf 909828288926007304) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429642899) (lf 12483354682) (lf 1044931877553094704) (lf 14429642899)) (node (lf 105015911276715) (lf 7084369473998944649260) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 1130525562327777302) (lf 136903762026697) (lf 136903762026697)) (node (lf 1693419988130267224) (lf 828750301761896460) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120957017759884) (lf 954868683179196480) (lf 1044949469739221062) (lf 120957017759884)) (node (lf 15369543875) (lf 9150539923744552026166) (lf 15369543875) (lf 15369543875)) (node (lf 1004422578034032798) (lf 1130531061630828592) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260687) (lf 127556100358164) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 936833390257684506) (lf 9463472261)) (node (lf 1035927981061849222) (lf 7379535384781250838556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990906280788394124) (lf 8265123239698251857992) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1108016365787996326) (lf 693629114103578632) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1695879) (lf 3187075) (lf 972878685722574886) (lf 1695879)) (node (lf 1466515) (lf 126456320278586) (lf 1466515) (lf 1466515)) (node (lf 120960776315076) (lf 74774642999304) (lf 120960776315076) (lf 120960776315076)) (node (lf 1657385143260479568) (lf 7969876220142187741192) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118757994446984) (lf 868359) (lf 130854635896942) (lf 118757994446984)) (node (lf 105565935583414) (lf 9150449846254446313516) (lf 105565935583414) (lf 105565935583414)) (node (lf 12765561280206010400794) (lf 1130494776672829472) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1711431637323710524) (lf 828759097855049740) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14966579351) (lf 963886877550231636) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 8043645209526441345082) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490649) (lf 138004280098920) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 1044957166320730132) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 7231916398394055458848) (lf 1188959098322862084)) (node (lf 102266058326154) (lf 8412616103305648078876) (lf 102266058326154) (lf 102266058326154)) (node (lf 14027448523) (lf 8265123246295321624660) (lf 14027448523) (lf 14027448523)) (node (lf 1117020816129425608) (lf 8781370829800298774536) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 85771235328007) (lf 8191291208715307974694) (lf 11879456909)) (node (lf 105015777091735) (lf 126457259802696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568621101266) (lf 747674511809495052) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023635) (lf 8191327221019652587528) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 1026915282100977708) (lf 1044949475108126800) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 1008900881645305900) (lf 141300197695665) (lf 141300197695665)) (node (lf 12839366271999406669852) (lf 138001461313572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 1035945571099918422) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 963872581952913466) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7231916392896497319958) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 936831191234428950) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 94568469331996) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211803272) (lf 954868681233039424) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 107598678076771388835266596) (lf 882780298318872584) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652997286160605194) (lf 3457381) (lf 999887084515278880) (lf 9887652997286160605194)) (node (lf 130303739076749) (lf 8486511165991677591580) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9150611998930776129622) (lf 1728595) (lf 1728595)) (node (lf 1941733) (lf 7674611221371986198536) (lf 1941733) (lf 1941733))) (node (node (lf 945853788618670227) (lf 1026906486007955484) (lf 936849889374634032) (lf 945853788618670227)) (node (lf 16711622839) (lf 136354072559706) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509781) (lf 1130488178931875862) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 1044912086343385100) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 1116992772475125814) (lf 1044957172092174430) (lf 18143888187405)) (node (lf 15235375299) (lf 7822320307239519846454) (lf 15235375299) (lf 15235375299)) (node (lf 6376087583) (lf 1130514568553513002) (lf 6376087583) (lf 6376087583)) (node (lf 3260681) (lf 999889283538255892) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 828755800259641370) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 774704904928591900) (lf 15369281669) (lf 15369281669)) (node (lf 14027415693) (lf 7896161336625625464904) (lf 14027415693) (lf 14027415693)) (node (lf 61029808136231) (lf 7231799291609604079624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 3391859) (lf 7969930278730879074340) (lf 385031)) (node (lf 11215908654132681342992) (lf 116560447045686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1117019159479009382) (lf 1744981) (lf 1744981)) (node (lf 1958118) (lf 1044936277747367944) (lf 1958118) (lf 1958118))) (node (node (lf 7896026205551422750854) (lf 13422878792) (lf 8560226095687728234544) (lf 7896026205551422750854)) (node (lf 1126004372998078634) (lf 8264961094718503436332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 765696606900404250) (lf 15101272265) (lf 15101272265)) (node (lf 136904835801273) (lf 8191075021639542636556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375612447) (lf 954873081225707592) (lf 1071984262045827142) (lf 6375612447)) (node (lf 125908377215173) (lf 9150548930943806783542) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 138002266783818) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 111055641034772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 855774099891585056) (lf 13221601413)) (node (lf 58826892337187) (lf 9150422815860589019164) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062970472298741900) (lf 8412724213885960978504) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 66527500755045) (lf 8781343808202534502408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 3416479) (lf 104464745283622) (lf 1140957193)) (node (lf 12416606373) (lf 116561118134336) (lf 12416606373) (lf 12416606373)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 936823494653034504) (lf 958563) (lf 958563))) (node (node (lf 118759605141640) (lf 16644104312) (lf 999906881764573252) (lf 118759605141640)) (node (lf 1581121) (lf 900814490588217388) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675210) (lf 138001058627616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105581) (lf 8191147079233580695564) (lf 2105581) (lf 2105581))) (node (node (lf 35736342749213) (lf 1008922874092453972) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 7822320309438543102010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490593) (lf 138002668585030) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391773) (lf 7674539171474529533974) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9731907717) (lf 3473755) (lf 8560081971703559094304) (lf 9731907717)) (node (lf 26941055131661) (lf 8043735265026314502172) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 61030211084331) (lf 6494001586253917896712) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14026940553) (lf 109960223064075) (lf 792726997603581994) (lf 14026940553)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568621101206) (lf 138001058463756) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056371) (lf 8781695088973470040072) (lf 2056371) (lf 2056371))) (node (node (lf 120407060603027) (lf 1116987274916986924) (lf 1071975470918910040) (lf 120407060603027)) (node (lf 1153027620231119024) (lf 1035922479409578028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853149) (lf 1130500274633703462) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 8191291194421656813580) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454621) (lf 1026940571136852058) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 981886980462428218) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913024067) (lf 828739306377019400) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 8560081966206000955414) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 7674755344256643710998) (lf 1335429)) (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 58829174300739) (lf 8412679173491640680512) (lf 58829174300739) (lf 58829174300739)) (node (lf 130307766132901) (lf 972852292208459784) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11611021453) (lf 3359083) (lf 8560226086891635212320) (lf 11611021453)) (node (lf 1062944631225090188) (lf 1035913683316555804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 7449960551) (lf 7231916385199915925512) (lf 7449960551) (lf 7449960551))) (node (node (lf 1243039678052057092) (lf 85771235967004) (lf 972881984928546864) (lf 1243039678052057092)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 1130496975025029142) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 675616914617319436) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280076) (lf 963872583899070522) (lf 999906875724578884) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 8412616117599299239990) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162911) (lf 138001058758704) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195149) (lf 96761721258004) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 101165405093914) (lf 2483101701)) (node (lf 56628540137507) (lf 7379517370382741323804) (lf 56628540137507) (lf 56628540137507)) (node (lf 14832771269) (lf 954873079279550536) (lf 14832771269) (lf 14832771269)) (node (lf 135805726957799) (lf 7969669054559328321544) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 11879678096) (lf 126456051843126) (lf 11879678096) (lf 11879678096)) (node (lf 102762974726248130400632852) (lf 1130485978969063432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040902862) (lf 936853185225162760) (lf 16040902862) (lf 16040902862))) (node (node (lf 12416376969) (lf 14362435670) (lf 8781650074967428808752) (lf 12416376969)) (node (lf 4362575931) (lf 7379535393577343860780) (lf 4362575931) (lf 4362575931)) (node (lf 1794139) (lf 138001461231642) (lf 1794139) (lf 1794139)) (node (lf 1121531562716496056) (lf 828753600296828940) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805829787) (lf 981894679258415176) (lf 8781623070961850581072) (lf 10805829787)) (node (lf 15369543813) (lf 9150566945342316298294) (lf 15369543813) (lf 15369543813)) (node (lf 53332287299617) (lf 138003608961118) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 127550328717332) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3391829) (lf 828753601639006240) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8265006121918684200988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 9150611991234194735176) (lf 6376005711) (lf 6376005711)) (node (lf 8121032805) (lf 6493974564656153624584) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731785) (lf 3539325) (lf 8191237165519779430438) (lf 2214731785)) (node (lf 1507492) (lf 126456722931776) (lf 1507492) (lf 1507492)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 974931) (lf 1071931485487415304) (lf 974931) (lf 974931))) (node (node (lf 32437539397651) (lf 864785695783780396) (lf 118759604551750) (lf 32437539397651)) (node (lf 175926223011872) (lf 9150539918246993887276) (lf 175926223011872) (lf 175926223011872)) (node (lf 9224371956382669815962) (lf 1130517866417356832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 210014640652382) (lf 936849886958714892) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10625612834976808796176) (lf 1117009265149542484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 8412616119798322495546) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709622460577) (lf 1130522267282505802) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 7674566193072293806102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106507) (lf 3211615) (lf 936849888300892192) (lf 106507)) (node (lf 33538393350181) (lf 954848890023739420) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465225) (lf 1026937270387376212) (lf 5436465225) (lf 5436465225)) (node (lf 61030076604459) (lf 747672309632122888) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 10470088732) (lf 936849888971980842) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 14227947604) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 1130514566540247052) (lf 48934106603593) (lf 48934106603593)) (node (lf 1126035161941164210) (lf 738667307118788620) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 8043492070650799079562) (lf 900819990360948790) (lf 107764890779716) (lf 8043492070650799079562)) (node (lf 1597507) (lf 7822257256844736544822) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 3293443) (lf 936831191234035732) (lf 3293443) (lf 3293443))) (node (node (lf 8265006124671624773776) (lf 1117012562409111559) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874249) (lf 1026922976736215098) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 936849887629803542) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 882787995034877974) (lf 548869)) (node (lf 6644080675) (lf 1117015861950873696) (lf 6644080675) (lf 6644080675)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930430972003) (lf 693629111150739464) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1269899) (lf 3408225) (lf 104464342630432) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 9150548916650155622428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206735) (lf 8265123247394833252438) (lf 15101206735) (lf 15101206735)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 900805696441352220) (lf 1071961176328224810) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 126458199326806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 137999044263956) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147495) (lf 104463000043532) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 981884783385329718) (lf 122058542137414) (lf 18143888236565)) (node (lf 5570650179) (lf 7822284278442500816950) (lf 5570650179) (lf 5570650179)) (node (lf 6510338139) (lf 1130525563401519142) (lf 6510338139) (lf 6510338139)) (node (lf 3482023) (lf 999883785980035092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3440961) (lf 828750302701420570) (lf 1597575)) (node (lf 1315106069256880132) (lf 126454307012636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198019) (lf 9150566950839874437184) (lf 13893198019) (lf 13893198019)) (node (lf 1062975421309026468) (lf 5903633718300100444168) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 101166076182564) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 119858310889516) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1117012562409242714) (lf 14295916739) (lf 14295916739)) (node (lf 7449927727) (lf 104465953783816) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777044238822162438) (lf 11543863340) (lf 8191237171017337569328) (lf 10256777044238822162438)) (node (lf 1414163272302936090) (lf 136354877866086) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 123709622493385) (lf 137998776188950) (lf 123709622493385) (lf 123709622493385)) (node (lf 13872496543863466164312) (lf 693631313126834188) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120957017759898) (lf 102263910383674) (lf 972888576092618822) (lf 120957017759898)) (node (lf 13490495683) (lf 8265096208204882935862) (lf 13490495683) (lf 13490495683)) (node (lf 1008928926708973726) (lf 1130514568956166192) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 127555697704980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 882790194058133530) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832672909) (lf 8486466154184659615816) (lf 14832672909) (lf 14832672909)) (node (lf 9076870068535266394278) (lf 6272586614173472079880) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3473785) (lf 101166210400294) (lf 1302667)) (node (lf 1499315) (lf 119859250413626) (lf 1499315) (lf 1499315)) (node (lf 120960776315090) (lf 1130500272620437512) (lf 120960776315090) (lf 120960776315090)) (node (lf 7449747505) (lf 882780298453483528) (lf 7449747505) (lf 7449747505))) (node (node (lf 14564139169) (lf 15436144742) (lf 118760007991384) (lf 14564139169)) (node (lf 4094009373) (lf 7379562415175108132908) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625001034) (lf 999883787524096026) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 893021) (lf 8191102043237306908684) (lf 893021) (lf 893021))) (node (node (lf 12819095707) (lf 109960491778120) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 9150611981338590085174) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025212121) (lf 138002669486160) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 1044949469739221012) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3424599) (lf 765699902281170976) (lf 1237127)) (node (lf 94569476931722) (lf 7896107269240841109532) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 8486466160781729382484) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659657) (lf 7674566185375712411656) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 3473791) (lf 1044926379994955814) (lf 5436219409)) (node (lf 1396180759362289686) (lf 119860189937736) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610110881943) (lf 1130488178260787212) (lf 122610110881943) (lf 122610110881943)) (node (lf 13651122103079349665842) (lf 8191291192222633558024) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50031738707987) (lf 963864887586111532) (lf 1044946176573243466) (lf 50031738707987)) (node (lf 106115691323553) (lf 8486484153190006341676) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 1130496975964553252) (lf 6510321749) (lf 6510321749)) (node (lf 17249018049) (lf 999903580276899852) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677910173) (lf 1008923973604081750) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 9150539925943575281722) (lf 57730333745223) (lf 57730333745223)) (node (lf 9445746397716005126304) (lf 1130534363252768862) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162407) (lf 747680006213517334) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 8191237156723686408214) (lf 286739)) (node (lf 11476967587) (lf 126453166194790) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 7896161332227578953792) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731139018789) (lf 792708304429285384) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 8191237162221244547104) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 981870487788011548) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1008923971389489238) (lf 15101206673) (lf 15101206673)) (node (lf 893029) (lf 7231889363602151653384) (lf 893029) (lf 893029))) (node (node (lf 14161207443) (lf 963856091493089308) (lf 8560226092389193351210) (lf 14161207443)) (node (lf 16711622839) (lf 125358956118106) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565960) (lf 138000520839188) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 974935) (lf 936825693675880460) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 1035927978913873974) (lf 1044949475510779984) (lf 15944730714125)) (node (lf 14161584323) (lf 8486367065097252634678) (lf 14161584323) (lf 14161584323)) (node (lf 6510338079) (lf 138001461362730) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 999887084514967572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3547567) (lf 738675005982015514) (lf 1335443)) (node (lf 11611185285) (lf 7379472334386467536924) (lf 11611185285) (lf 11611185285)) (node (lf 14027415749) (lf 1026926275271098432) (lf 14027415749) (lf 14027415749)) (node (lf 61029942616103) (lf 6493929528659879837704) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253963) (lf 3482023) (lf 7674728330355460833316) (lf 253963)) (node (lf 4362477615) (lf 11543593004) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 1117015860944126048) (lf 14430134419) (lf 14430134419)) (node (lf 61030076833839) (lf 936849886690279432) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429708439) (lf 12483387450) (lf 7674755358550294872112) (lf 14429708439)) (node (lf 105015911276699) (lf 7379517379178834346028) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 1130534358420930582) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 855771899526119436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302559) (lf 963875882433953856) (lf 999917870841004102) (lf 1302559)) (node (lf 125908377182403) (lf 8043744286519220420662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 1130534360165761072) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 107756837699604) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 6125057710773940551712) (lf 11074084997)) (node (lf 126456052375686) (lf 8043618171436002656284) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062963874826322060) (lf 8412697192288196706376) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1108016365720846502) (lf 7453178234893030866952) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 3219847) (lf 999900283486847014) (lf 1695903)) (node (lf 12550856883) (lf 12483117114) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 137997836664840) (lf 1761367) (lf 1761367)) (node (lf 1657385143260479536) (lf 8191237149027105013768) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 118759605141654) (lf 1106026) (lf 107764488126532) (lf 118759605141654)) (node (lf 105565935583390) (lf 7822320301741961707564) (lf 105565935583390) (lf 105565935583390)) (node (lf 12765570287405265141786) (lf 1130496975696117792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105595) (lf 7231916387398939181068) (lf 2105595) (lf 2105595))) (node (node (lf 14966841503) (lf 963886877818667092) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8412580091001303466042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179297) (lf 138004682752110) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 828747003898052630) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 792721500045443104) (lf 9740205138888510980100)) (node (lf 1417261) (lf 900805694495195164) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 8412697198885266473044) (lf 14966989007) (lf 14966989007)) (node (lf 128108541542600) (lf 828752500516749320) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940557) (lf 85770966892555) (lf 8560226090190170095654) (lf 14026940557)) (node (lf 135802505339063) (lf 13422641224) (lf 135802505339063) (lf 135802505339063)) (node (lf 999917878962176150) (lf 1130494775330652172) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023603) (lf 8560262102494514708488) (lf 2023603) (lf 2023603))) (node (node (lf 102815008792731) (lf 1035922481624170540) (lf 1071971072872398928) (lf 102815008792731)) (node (lf 141300197695649) (lf 9150593961442522431532) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305051) (lf 1130514568150859812) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 936825693676290060) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 117657073172566) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 9150548933142830039098) (lf 57729796874309) (lf 57729796874309)) (node (lf 6913040483) (lf 5903588682303826657288) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 792716002487304214) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 972859988790263830) (lf 1106053)) (node (lf 12013854883) (lf 100066027552796) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 9150539929242110165056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 107598678076773038304034852) (lf 74771488473096) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 9887652997285959254020) (lf 3506533) (lf 1044923081460072480) (lf 9887652997285959254020)) (node (lf 792728653582860428) (lf 1008892085552283676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 8191120055436793167880) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509587) (lf 1035913685262712860) (lf 972878686393663536) (lf 46731190509587)) (node (lf 1581241) (lf 125359358771296) (lf 1581241) (lf 1581241)) (node (lf 136903762043093) (lf 1130491477466808342) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 1071933684510261260) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477269) (lf 864793392365174842) (lf 1071978769856446558) (lf 33537319477269)) (node (lf 1017928978064244931) (lf 7896107283534492270646) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 105784551419033653416149022) (lf 1130517867088445482) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 101166210138132) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3227973) (lf 7969759136447480545306) (lf 1089541)) (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832722117) (lf 8043735289215570313288) (lf 14832722117) (lf 14832722117)) (node (lf 108203214782563847118798918) (lf 675614715594063880) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385055) (lf 3424627) (lf 8560226089090658467876) (lf 385055)) (node (lf 106114751766673) (lf 119858981978166) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 16845881461) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040902862) (lf 882809989696618504) (lf 16040902862) (lf 16040902862))) (node (node (lf 10805764233) (lf 13422911560) (lf 8560262124484747264048) (lf 10805764233)) (node (lf 1126004372998078618) (lf 8412535047308448284716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711950553) (lf 1130496975293464602) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315186392) (lf 6125057699778824273932) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2080595991) (lf 954873081494143048) (lf 8560226109981379395658) (lf 2080595991)) (node (lf 125907571875973) (lf 8265123229802647207990) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690018337) (lf 114361558278224) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 114354578571284) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3260753) (lf 738678304516898848) (lf 13221798021)) (node (lf 58827831877675) (lf 7379562406379015110684) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1008916274808094792) (lf 1695823) (lf 1695823)) (node (lf 57731273498697) (lf 6051252706886319079432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 3441021) (lf 999903582021730342) (lf 2214731789)) (node (lf 12349489316) (lf 117660629778496) (lf 12349489316) (lf 12349489316)) (node (lf 47834326425623) (lf 972852294155173896) (lf 47834326425623) (lf 47834326425623)) (node (lf 958547) (lf 972852292208869384) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 16644137080) (lf 1044942878038360132) (lf 1269787)) (node (lf 35738221944865) (lf 9150485875051465343020) (lf 35738221944865) (lf 35738221944865)) (node (lf 9224371956933029675162) (lf 138001461280800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105565) (lf 8560081960708442816524) (lf 2105565) (lf 2105565))) (node (node (lf 53330676293663) (lf 1026937272601968724) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646665) (lf 7896107285733515526202) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 138003608223814) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 6493974572352735019030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13490004101) (lf 3490139) (lf 104465953980448) (lf 13490004101)) (node (lf 59926672416811) (lf 8265096193911231774748) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 8486511196778003169364) (lf 16040845519) (lf 16040845519)) (node (lf 59930565173323) (lf 828753600028393480) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 11879587985) (lf 117656804573195) (lf 104465954062378) (lf 11879587985)) (node (lf 100617327796375) (lf 123159530176596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 138001461116940) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 675616911396077580) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 900819985864507399) (lf 1044957171689521246) (lf 120409073885339)) (node (lf 1153027620231119008) (lf 1116987273641803820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305045) (lf 101166210785318) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 8560226075896518934540) (lf 3252619) (lf 3252619))) (node (node (lf 12953329809) (lf 1035947770391609434) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 9150566947541339553850) (lf 57729259970569) (lf 57729259970569)) (node (lf 6913024035) (lf 855760904141242376) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 104465953898518) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7969930271034297679894) (lf 1597573)) (node (lf 8338730055520019054755) (lf 117658213859356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 963875880487796800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108474179749) (lf 999873890375335944) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95118293049477) (lf 3391851) (lf 828753601907441700) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 102266124582956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151171) (lf 8486529214475047567450) (lf 5839151171) (lf 5839151171)) (node (lf 909419) (lf 792708305905909768) (lf 909419) (lf 909419))) (node (node (lf 1237015) (lf 1116978478555529244) (lf 999903582692818992) (lf 1237015)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 1130500273559961622) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 7674521151578461880332) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663780156267462668) (lf 981886982677020730) (lf 1044942872669372484) (lf 85837127663780156267462668)) (node (lf 11953868501719538221060) (lf 900819988146356278) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 122610245099727) (lf 104465416757296) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 936845484885409812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 936849887898239002) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 7822239228152575868956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906513093) (lf 9150539933640156676168) (lf 15906513093) (lf 15906513093)) (node (lf 131407277777063) (lf 8191029983444245594120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3375481) (lf 792724798580326438) (lf 1187979)) (node (lf 12886352016) (lf 12214681654) (lf 12886352016) (lf 12886352016)) (node (lf 102762974726248130400518164) (lf 1130488177992351752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449976913) (lf 972881982244192264) (lf 7449976913) (lf 7449976913))) (node (node (lf 14563860617) (lf 14630871130) (lf 107764891713604) (lf 14563860617)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189211) (lf 1130511268944838682) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058409375531192) (lf 7231871351402665394188) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805829783) (lf 1008916276754251848) (lf 8560289163674697580624) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 8412724203990356328502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 138004682702958) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211543) (lf 936859778536783892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3424597) (lf 7231871362397781671968) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8412580074508629049372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1035937872572366920) (lf 7449747535) (lf 7449747535)) (node (lf 7047258185) (lf 855771899257683976) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473609) (lf 3359103) (lf 8560172046994641551398) (lf 3288473609)) (node (lf 1499191) (lf 12885770304) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1130534357481406472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 7674755336560062316552) (lf 974899) (lf 974899))) (node (node (lf 50029725442067) (lf 900814492802809900) (lf 122058139484230) (lf 50029725442067)) (node (lf 175926222913568) (lf 8412679162496524402732) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810525) (lf 1130525562998865952) (lf 1810525) (lf 1810525)) (node (lf 25636552814) (lf 972878683977744396) (lf 25636552814) (lf 25636552814))) (node (node (lf 10625756950164884652048) (lf 981902375571374166) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 900822187169611834) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345441441) (lf 1130525565817438282) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277089) (lf 738672806958759958) (lf 3277089) (lf 3277089)))) (node (node (node (lf 221195) (lf 3277151) (lf 972878685319921696) (lf 221195)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 9150611997831264501844) (lf 6510223433) (lf 6510223433)) (node (lf 58830516477995) (lf 7453232278088559411208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 10470121500) (lf 972878685991010346) (lf 1204243)) (node (lf 7010591510958326464662) (lf 136353669906516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1130517865075179532) (lf 66526426882133) (lf 66526426882133)) (node (lf 991349) (lf 747674506507747340) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 954863185621057590) (lf 999906882167226436) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 8264979114614571089974) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 137999849930790) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 972859988789870612) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1035930175990972474) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369789603) (lf 7674476113383164837896) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 972878684648833046) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p38135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc60ff826ca65f0824120532d8e9e1d0c37a86e9060a0dec1a6532b870a13641ea5329a4f24c9e017826ca64b01843a1823f252a07fc1368d8aa6474b9c6a8532188d2369298fc67d070a15142125293810e4a4a984c08104ea0364984531d81fe042495f8d36a50304243bd427b9b7e4a0413d92e4a63701b40018122a5f7013c90b4d1981161dce23680d084f74b7c95680690ea61d0c3a082eb258a0d4c12480c7019e06bc0e781c7006607fc10681a9085a34643b98d511a7233cc6b48d8b1b56369c0c4854504f628c23b9c05f260e4bec98d877304e209d4675531b854a356c67e8d431bbe038c0c4846b25854bee3a981a90e8233c46b38d371a9e36546cc827f031215145184d198396031c9568d191a394a060349281041a4bec9725319a62202f23bdc77b01794c5e45e87c0a62b136469053138d3e2b7a988c7c1261f22f43d5477b8ef61eb2405c77f10154c360db81b91a594c2e00383cea6130a94948805f00c6349a983c07f010234da97cc8cd0f794a0694080690dea4be412452c380be4b0a982c05f007a0374981c06d260302f4947d28f0f1d4bfe26c812aa5fb01a497dc2eb04914a063a8808525ea0a643a9801d005e4afc94080c30382069c05347cf914a1f3a3b9c2a901021d04232867d16d2097c3fa87730f5202f40718d310a8a357a940c751010a4bd414c874f0e860d3c1a982eb25020dec0f780a69a3300bc95f80330e82033c0e781cb085a347c68c8d151a5234b4138867d0a8a2da297cc2eb05ad4a063a78743018603ac94052f78e86095c3568acca5eb1d0c10a826ca5e718ac1ea52f18e860d8c175834ca5df0b7c1aa92328ef71dec3e18122a5db0a8c0308743017a4a443d583550eee0d343f582df047d4bae1aa82df06994ade95b87e6a5d306dc09152e783424b2a972c6f505b148ce15a9233047d4b8e46687e6a5c3233c3e552df8ea21d0c14d829f25bb0224107826ca5b7233441d52d983821d0c96bc367069d4b563b792d38fb2077a960c10900be4b02968c743069e03441aa8457259f077405e92cda51e1f62965c7430e824b26043817ea5171bd4374806700d20c1494552c78ede1e3c03652c58e8607041b2834ea587042405e92c18f4e1ea43d5876f0ee61ddc3ec87cb0f82077c0b5858502494afe0e39278a533038c94c806103ba1f643ee876f0eee1e9c3f38793017a090403983c71bb14af63e188a50fd94aee091806d25731ef495bc8cd0f1d4ad618b834ca56704643ed92b1919e1ed26dfd2b1062e36fa958c743069a0c346df52af91c222ca956c743255702241345229811648a2954c77f0fdd4a9e19e874ca54b238c951c8d5113d4a863f780bd0efe1eba949c7430e824a4a94fc74305da0d941a6529d8f3e4a6e3bb87b702314a660d787430e8206c40d98d4b1a5e4a5e0439292816702dc0599295841208fa949c10b03054a4615a80bd100a4a3e46687a6a51b119c6ec528b8e86032c1a9528981860d4a943c069250b08341245283861e1ce2456c6cf0f0f1e1c456528186f60d3a93fc7050ebe476c393527d80a247f293dc479089549e63a1874124ef021c0c151df8e0a477a409c3b10afa13123c5c78b102549d628b873a8433085c10c86fca4e719a439b47898f122322938c82306b949be0988304a4db1c143b0526b83da06b23c2c8c30f0a209c1ad5269858e0b62933c78d1045217e2e08703092e222442f84bca4cb1c443b0526386ba0b9c411880d91c22032930c1cf06a1497e164925d86360b6292dc4a30a3249662bf84c6a4af0c5c16c525585920b62395c6ff0e55494e2b9875aa4a31c6c2928767249f0c6439d48b7916e1b9a42fc8c510bd207643b888d103921be470886e90c72384431524d8e860cdc19c82d104cd492e2be86950772112a924c5290eca1cda923c75d0d9a237c47088a6a48b230c4628888a48718843ac84c4a4831c44172523f8e0613f424b84baa47b0cec91dc089041e099a91bd2371dca0f8c76b52398eca1cfa91bc3f91dd20f9c76a52358eca19ca919c7e7119a201219dc74306750fe61fc83e11db548c6420922f914a1f0a916c1c30b5148ae3a68893118a235a109c21104261bf2914c4730859489e23b80d0a44b15e4228522388de48860e185a4a43f1d9c39f521d8e321cf290dc57908a9486606080cb03f9485e032841100f1485634c875aa427174c908c46f0925483e339866f0e321cec3a786fca41b01940798078a41701942058078a41303dc903c36b057d48161e684831076480e466885089eb13d437684eea40317842ec875a8b9317442e4875aa3ff11bc24980c30b51169e669854519b5168e2d380cf0b4547f603280f5080a01e28fdc1c30ba611bc2d451f98e9a0d6c46988d5104947de11a822d006947d62c0875aa3e71d3443791f191c223428f7c6ff0e52184c8f6c8c11123235444851eb8de647a634c91e78af21d6a8f2c6fb05b1478e2b08548a3c3122424880d0a3bf1ca48eec75f23b722fc8ecc8e111bd475e3b2831523ab14dc39d51d3822605f28e8c6f70dda092432551cf8dfe1c2c3955197894e12a401a5187858a0cf419150d7a32e461c31a90d6a39b085412851cb8ac2161424e8546a39347242818505180d4726601850d1835471e8e38b970a1a2ec28e3c5030a0a2e6a8e2c2b10d220a12393c6ff0e4d) (ReplayFast.packedGroup 6 0x4cc46a752bb80ba4c6c44087ef047e003c00292baa63701743cb87c526354a36235928ca61f4c3c12252cd8b7202f496681e0a7fb030c15f53fb84de0ae2672d3ed19c94fe62338d26a7ef06f40e3805d2732355c06e806d0f1e23343de81c70392372c0d7805d1a22040409284d91b854fd63a1939ca7e74c5c3e647f991021fe26b4c7431ad24b746c553e3841e4f8a41bc8bd106d4fc63d883d3108b208442253ef86c60afa9f6c0850e860a34134534fa69e02f29f5c7a90179480e24192030f4d4fa63da8118a7cf022497a53e5830a06249e28cf4a7c71d0c044828b04d54f8696781dca5fb083497e53df80ba0354047806f27bb4a7c3cf53db8212048a9ecc561093a16142a453d78e864f560e3834e84bb020412e53ad8dfe4eb29e9c33d06b54f46949814aa79f238c9e6c8d5102d4f2e02e80dd0366077409193170fb912263a987410e9e168c2d684890bd54f2642c88210f494f1e3fc88810f454f1604280ed05224d6a9e1d2d91a714f064618826a77f088416d53bd91021df29ddc72927731d3446088d511a54ede27b813b09d94a3e05e928f00dd4ed600d804d276706b40c047898f1221829d8d2450b810b06076829105814ebe3a1836306994eb63828728a7530c5c16b527191c621c646a8870929b0c5c9724309a62e1fda0bfc743159e0c240e9817f15be0cf44a68abf102b4e5c40a88e124e125363a18309159e05fc56f833d2752047c0e986f50dd24eb44a68302a75b1d0c18493ad037a05fc1a7494d86ba209446a881712994eb63a1817f061234f40e0834e82ff0c240bf8d3d06ca34ea0bfc3090e82254c3a181bd03de05fa461c8c511854ea69d48950a7571ebc05e53a9a56a4a9e69e92931a452546690885da52634ea2c9c869111a23a22a7c8d510b90c2618492b525c90c263a78309055a153c56f831706ed153e69e92930e862b3c37a86e9067a153c9cb8abf129a0c0a2a7c743159e0cf493343099aae1d3c1bc8da115be0ac46d08db106ae038c69e92931a4606cc3a08b1312a20c246c782a11a2204044a6881f0a9e20bc4758592929b1d0c5679397061a2afa2c9c75f0ec61c4426d859326f90c2669e92930e862b3c4a986f50dd2094c193881f105e23ac2a7875f0e224bd41848abe8a9f207c41788eb10f2205447088d10e822c4c4a6846b08ca1d8436e854e929b0a945578cb70e862b3c3a08b1312a2253405e87a70d822334953879b0aca28a404a80a519ed4e9e1368d8ea74b0d8c69d526786b6499c40a53a38e1e162c3b053a19b8a11946e7539f810e1d0c134539d838e0d4a9cdc65523dd4a4e0e29292a73300ec6885397858a0c929c9c4710d711ed63da88cf0f21248e4918dbf0d3e2aba9c7cd370cfa350a2d3c5a7197d248e95693930dd21bd43a18353256a4e3c1829293260e4e2c1a783550e822a7c55389230d72115c23a847108ee165494880e71bc6376c2a28d448b2b05942ca8d48a71f1d0c9c98353256a0be49c7939588ee1ae29c7c741154e1ba437984f7271e2a929c9d2b50e821ba437981cb039e13dc6de8aa70b222a929c8c10926f94e3e2c88dbca71b11c4068538b85420a8c6b9531d88ee16a297fc05f1b32364c98e81bb25fd4e262338d7ea70f03a49a64d099a124e1c671818719cd4e1e0ca81891a0d34266848d31031e33a29c1c74327054e166ad81b31a514e0e9c18352a6e34dc468a81b11a2d4dbe0d78d4f036206cc69b92931a391fce46687f2a56b1d0c18692b49acf359c9b78cf0a7070c2c1a7477780c20a9405e87ab0eee1fac351932ea5db02243a1826904da09bc0ff92eca6e74dcc9c0c03901214dfe05e937ba61e4a529b6c8bd0fd5359e13f82751acd4ca63a181cb05da0d4a967c7dd253f22f43c94d0b80c24db23b7cdbf054a09ec3a1937f26f601ec3b781cb25260bb494f8d33069a35341aa81b1027a330c685805d030e4b3a3b7c27b00f64dec6df87411a361dbc0d981bb1a9a361c8fd86c71b0501ee3a1807b00fe02046998d73038e4ca29bdc0e326f635323b7c27b1a364afc02f8dbf26fe0a943a180bd0f4e1eac3b787770fb21f049c08d4d06ca0d3416f8122a7034afc02f87430e82048c09282df099e0d341aa81e10b5e168c2c58d86a6ff11a46bf537d80be02f4988812aa6f7037c0a18cc2a57f03fc08492bea6f3039c05e537791c2205295fd2bf1a654dd60678352a6e733ec21a8dd49983038c06f8cc098671a8c6195371836606dc698536f84e233aa9b6c03b00d94dae3a186f50dd20704962830506a54da66c086351ba54d9e467879ca6cb0b7c94a53639a6618d46a051f18dce1d348f888b2a6c31d849afc74d23e2237a3c6c78d11be1d829aed1d9111d4abe37392af111d4d6e02980a68fd302040308209265e097c3f49359919e1fd2987d30f0fd54d5e0fa837aa6ab01849975353836206249a8c0bd01224d3e3d388cd0f354d36042804d014d4d2e3a1869f17fd4d263a9804d03554c2e23284691ba51e0e42280bd0f061ec23bfc7e70fde1dbc3bf878f10864c2a9a3c777268b1eac05e53438d8e365a9a0c0bd0f4e1eac3b787770f1e20fc985d30b00e14cfe1bf933d817a0f3c3d5933b917a20fa99cc7ef1102210a99bc06100c635fa99ac2a50d8e1d046c18dd5265e11a43f7877f10860f3c1e98385099e376c999c4730b59)) (q (ReplayFast.packedGroup 6 0x9b468e40738d4a01cc6ab807b023e0e2412183591b62079c1c3876f1b9d0e1e9988d3d00fe4e9c0d7805d0e820aac235877d1b420e1c12087ef11021ebc42180bd0fa203546e28cf70a8a4fb4a028c248efb0aac02e80df017a1eac45e87eb04821a743158c3283cf4cc469e807f035e030c063805d0e86079c1b58da101be0a8c3b78dcf08d64a4413782691b1e4c241388cf726b635b23b7c0cf0d711a9608f80730712090c03d933126d634c43b793311a6201fc0d780cf1aaa0d8c6a880df25e6354423592ed0eee353a1acc073023e4cc41c483591a7a4dac69843898386073c6ab4359823e01cc121835500f6033c3b78793274e01fc0d780cf00ba0d646e380e108ba02f43d588bd0fd60e2412043598d4a0b8c17093a7021201743be82410fde220442187d11b8a118c2a283588fa3033c0638741085a370c1be84d908ce0f523bec0cf071318ac35e8dcf070f18d46e14359996e01fc0d7805d0f5e1df43e880bd02d6037c1a2942506b20054412838707121f1646a88b50dcd1a969d381af00ba1f14352823e8f8b033c3c9c2ab28151dbe03d8073023e033c3a1936b069a0b7c3b782ab25e51dbe02e81af26361a963f788810f8a4f6a121cdcb26d6357a03dc073023e35349b58d7a80e701cca0882430d4a01ec16f93af1af101ee35280732822090c0e78d8727124afc03d93311a6603740d780cf00ba4f6c9e587c30312229467787ad27da02f46b982a90d723622352d41100e6090c0e9811f019e35d499686b90edd090e0e780dd00ba090c67a87dd0fbe22f445287930f821fac3d6880900da06bc02e8003024a1a946d584d91b491a9601c8005000200dc06e81af019e01741518d03017a09040c286a50d724a6267ac243039e03740d7805d03c207740c28cf50f7a1f0c46688a50f1e20143d687ed00da00dc0008005007200fc6818dab0b72341a681c1af019e030c06382a3056a02f4120826f0d4a029c35c8d029a0f33cc6d184411b5133d60d780dd03ba07840e7933100ba33d46a4858b024a04046834cf5839e06bc0848187024a162c689424384860b7c0e780dd266206bc02e93af1a7636f40848cf51ad6506c3c788cd0f7a049426c8db299eb4cc469d807f01ba06bc02e93e327ca36340ee92c1054e1f7c05e88a508ba118c23387a126e636d2121d331035e505c67a8d391a760d8c1214cf5835e505c06e805d00fe04249ed93cb0f7a1f0c0c28189119a2294121878f0f5a1fb4a0d932106c633d2a0dc05d283533d667a93c51ad5504603980dd266206bc02e94111af6505c69e8da102124f6c9e587bd030a0624466942719ee1e3c03793c5007a35b2a08c073282235ea403d29f100d504e084807f283e05a2a08c1d3266203740d7805d0ea61d3c69e807f021250440c281a9284607741bc87dd0fbe4fb445e88a51b1e1e4c3e087ad054e049405e941300de0f146e15413818600f46b68291057950469988d3d00fe4e9c06e81af0186031c02e94272852371ca158037007200f401f8cf71ada370405393c504de10ec6d08dc505461164948407381ba4cc40d7805d0e860d54a0882df069a504c69e807f2846509c9d394291b8e50ac01c803d007e33dc6b68dc1278a10ec6d08dc5054611649808072a8574cc469e810900fe037406780c700ba1d04037878f119a1db400a837d085a37141c28dc2a853509c9988d3d021201fc0e9811f03a203740d780cf018e01743a0942500de1e3c466876d0f7a0054092837d099e10b42d18dc50b5e50a2a12c039007e509467b5429a66234f403f80dd035e0174037878f0f26233445e876d0fba00540ef8381285637029d3c0c70e8607fc10493a6a84f50a46e394271b820f7c6e15427a66234f4084807f03a6047c0e880dd035e0174a1381250f7a23343cd942b08824e0467b542b8312110467b54278e82133ca1585a2a8474cc43a182df069a34f408481d3023e074406e81af00ba1d040c2942703be1f7445e87930f82508c09284cf0b4650a46e3942b8b96372426a8dc2a8530f946e154278ea6074c99881a90e860b7c1a68d3d0212047c0e881af00ba1d042d785a3099e04943de88cd0f1e508c6e183df07ca37042208dc6a84b11046e0542381ba508602e8072a83f1d043e687cb117a233c3e087db024a50760ef9419899e16bc2d1541386aa1d0ca0882df069a35eaa08c35501ba4cc40d7805d2826090c699807f27b61ef43e188cd114a1e3c3d69411017a50646b2941b807a01b2a0cc0dd0186031c02e806d006e00e467793c5014e35d4147938aa8234e24a084243a66206bc061941704860afc69c4243835e505c12180dd00ba4f6c3de88cd0f1e4ff4679803900d9505e06e82a32575505631586bc848706bc02e941527b61ef43e188cd114a1e3c3f68242a64306bc0678d6904120a9c05e8247264218ac35e8dae848703740d780cf00ba4aec03682a3054e0aac002803d1ad2090c9f6862b0d7a366aa0ac0dd266206bc95d82a3054e34e49f68d36a827074c3a99331034d50466c381cf1af5503e2338dc2a81b0a846d0540b8d72373aa04c5b909b22faaa03c4611bad4bce35c8d6284a3033c06580c70e8237142168dc300660df426c92f304a1501633e8d8ea80718ac125540186aa0afa9ffc0cf27ef18fc35e5331838e4a4c9fb8d22a637031c3a19295047e) (q (ReplayFast.packedGroup 6 0x4bce2a281b90d7201fc0ab87530e86032422b84751b8a376c6ca80e125ea36049768da727da4b6467e8d5b0352062450c42518e86022413680250ea21d0c044826904da03441078250a583161c2414da382c2059c6d192c11a5a01cc3a18dcb06a60d3c16f83552796357c9628dbca58f009c06852c19b2215146d1816702c201cc3a184231b8a0d4c1a782df06aa4f2c6ad92c51b69368e6d18dcb25334ca46de4dcf9bc601fc22c8dcf1b320a9c9bf4dcf9bc6116420d807f0ea61d449768dab27da11426d1c54519ce364623a86b899cf37149948db484a303bc14f407b8e86022413680330e8211d42164073819e4cc412880d501c201cc6738d45086a1ae494c407380f607040398dc29a971774249407380f6070c0e081bf04a2038406a807327ce1dbc6a58d8f1ad71bcc37484f70e82372c6918dcf1b8e33dc26c84351b22322a6a5c07b0386070412880e101aa1e4a680cd01086a378a3c9cdcb1b8e33dc2a287929a4b36646788d970a8a10d46ca407b84a2037c06e80731aa201ec9788d5480f701ec1284bf5a5e236323e5d3e71b190e263d880bc84a309441c481c11b85108e69685451a510e261c481cf04a2370a1c4c389084601cc99881d125e209446d9438984a2072c6e14251a66201cc9f39307035e01743b78d6b04a2352c69b92c1055202f2128c76f00e64f9c3a087430f9609441c48bf51a4a073c6c78dcf2626364633e8dc49a4b1d043e582510e860e245fa931b0ede4cc40e88d138d3e36fa1c4c7cb04a24c6c0d7805d1a2634940e783892826348a692c7cb263635ac3b7933100e64f9c98381af00ba07446df8d25017a0aa46c881091a39349668987cb1a49344e3e5931b1ad61dbc0af92c7039e364497947cba6361dbc03993e70e821ba437981d30382070c6ac8d8f1b9e4c4c69184f709b2371433e854519150946128931b1ad61dbc998807327ce4c1c0d7805d1b461f2c05e931f0e821ba437984f703a24c246df47cba636108c998807327ce4c1c0d787a9119e1f2c0b581091a26348a6d1c251263635ac3b7933100e64f9c98381af00ba059c6d180bd1b224c7e0e792eb9b1e0aa46e74d9180e64f9c99881af019e031c02e874103a236fc1548d1d1b3213642a292bf1b2a1f0c21688a506fa0e3442083cd07be36426d1c1af0e821e9c3d588cd117a1f643e08d250b06073c1c481e7283a4afa692c7ab117a1f043d388cd0fb24c6c2118073266206bc02e874303a24bc46aa8d2503ba4bac9ed4d25a63635ac03980cf0196031c3a08d2d0a8a34a42168da3071a349298dcd6b0ede4cc403993e7260e06bc02e811f0396079c6c78dcf055202f43d488cf10924c4c98f8dc4a6274cc403993e7260e35ac0d7805d0ede373c6c782a9017a033c06580c70e824c2e2168da3071a3702128c76f266201cc9f3930700ba1d0437486f302c2057498581d3037e07040e18d591a4613dc6c78dcf09b20aa4645867d04a14c2e96381cf0ede4b1c6df81cb00e64f9c3a086e90de613dc9799309855234746cc84d90d66322a979d2c70396108c03992f11ad64cc49f39307035e017405e87ab117a1f0469092bf09b236f2963cd57030e3442960cd6b0ede01cc99880cf0196031c3a09299085a368c1c68d3ea57f017409252a189b234a294cc07327ce4cc4940c17f271e352a6d6c67d0849368e3d588bd107e0df4019805d07be500c1e74d8985be09226b5c76f08d235866df8dce9ab30e246e581c11abd34be9788dbc9a274bc46904d07a53e2152211c073266206bc067805d084634e46d081cb039e09ec68f8dab0d7a4ffc084862b1b5a36941f5846709b2049491883d29a0b0fac672c05d2681108e2118073019e1af431593ff19ca4cc49f39307035e01741c48d051a9e355c6b08d591abe0a840e583eb08ce345c05e84d927e134166728389084601cc06786bd0c564ffc99893e7260e06bc02e81bf0382348c3be8dcd1b86372c1f584d908ce1e0c1e9442399ca4cc403993e7260e06bc02e827b0efa108a681c3ad0c4d108e1c48d571a7a373c6c78dcb037e503c69180bd02121ea44678849084609460d7940f017a1eac45e883f04a20b7c6e18cf589b24df2672c07327ce033c06387410e9e1d440e986b904f60de43be8ce51b9e363c6d88cf50066083421682991b8a19f45574cf580e64cc469e93e7260e06bc065805d04920b7c1788dc31a4611a49404ce5819e1ae415893131b9d30ce9858dd908c237820f3c1e71b9520269f38d8e8fa31e9c05e4793886a37123bed40d1b1d1a969838d3704120e1a121d2c70f4d01ce06786b900e6072c12183599b9e0aac6bd424380e6072c6e780730396090c6e5835900e6072c3528d7b0efa072c9d3477d88d606bc02e807f0d460e1a352c07303964cc469e44238a8a19f4211435980e606fc0e5807b81ba355a039c24300e64cc40d7805d1a2a346c696807f00f64fe41ac8d1d0ede34bc15586a5070e037c06a8ce51a3d1a9631a8d26870f4a84120435980e6033c1ac86b91a5d0d660398d1b054e090c69693f92662345403f81af00ba0d6469485450cfa348c9b58d1701ba02f43d488cf1092108a1acc07b2662345403f80cf018e01743a0842d1a4e0df41c686351a4a00fc1ef83cf107a233c3b8801502063412121c073039e079e0e68d2280f7031c3a181ff0412) (ReplayFast.packedGroup 6 0x90e0b1815f08e601cc3a182430b2a37141a783631b6916560b184770dd21bc43278d6100e61d0c33e8bff0c6a4c6a121c16308ee35840af82a908e6115c03f807300ba1d0c0b280bd0f5622f441f87eb2642082431a87c3048e4c7c6e2415f82c611dc0af824327ce09ec6c7424382c611dc237815f1ac2115c37886e90c9e090c2ca816519df4d2c674c6350d8e35d22cac59517eb0a941558d7484874d0c6c5415f82be4f9c5fa8d8e82bf058c23b8d6108e611bc22b807f00ba1bc4374864f19de37746ef815f27da363c6b992d90556090c9b7878282bf33dc0af92d9036233a26efc7530ea202342284ddda6d24d2a677c16308ae01fc039874302ca05846ee8cfb02be4fb46c7834f06c636320afc16308ee3584239845719e2057c6774ddd82c611dc6b0847308ae36546c0815f8556057a67dc039070a02443cf879d117a233c41f885319f537462378dd49ac701a40684ce78e8233fc8fd8ce899cb1d0437886e90e861ae43278ce723f6356c6b18d4d0cfa3392673cddb1bca19f46734dcf8e8235448fd8da89b371d046cd91fb1a9e4fb46744d9b99fe4fb46cb4ce78de21ba43a18ce71b0536161f483df1ba135c61f884829adf022c3a0842d071a009c3a892c101a203b490d4d2fa59e0782692c3e907ca37742e58dda913f227c46a8d0191c61d7267dc05d0e820f941e6941909051e4e35187c28b2b01fc02e80bd0b2a1e4a675cd850b96360a3c9c0890f4e23343f0874304d209b413781ff041e359401e82228b2b022402e87430c6a09b40ff838682bf022403f805d017a1d0c9f193ed04d209b413781ff02be1e9c466879b00fe378467d415f80fe017405e87a9119e1dc43d388cd0f36165401e87931b0233bc1c2815e8f27017469245958f52233c3b887a7119a1e6c03f805d1ade33ac1c2803902bf057c047424380e601743a083850c6a0f543e184cf1b2e11bc2d6416382c6090c2ca8dd70f2634046e58dcf0eef379c3bb82a908d201fc02e82091a4b18d41c34d0181aa0384680479382c6090c6f38dd708d2366469287931b95349669285958486165406e80df1abe36ac96c8dca99cf193c672c63517fd16560b182431bce377c2328dcb0f26366433e85950eef361c697827a8b2b058c1218de70f26366403f81570e8620146d587770b2a2b3a402c0730e8635c41a7479380fe01cc02e874301124bd49568d8704da0d4c1a7826f055607fc16f8355047e1fbc3f38881119a1ebc40280bd056a06c46d592d91abd057e0af80148487058c039824319ce339406e80d501c21e4c963827a99cb33940b18ce71ac20aa494681b900fe017405e87a7119a1e6c428934704f636846e18d9b265a1e4a9a3c163251a01fc0dc8ce50486339c6b082a900ba02f43d388cd10a201cc96093471b8e4bc46dc532d84ea3782984c0c5057d339e121807319ce037406f80d501c21e4c98492c7a5824b646ae4ce799ca058c6b082a904864a340dc807f00ba02f43d387ab119a22f4428932d26b61fac154808b0e82366c963842f08da10b41be86a319cd4d6e6b08d7f0eee3692996c163251a01fc0dc8ce51ac20aa402e80bd0f5622f43f587a7119a2144121807325824cb49a3c0730e86366c9a0cdc326630d3c1b18db2a65b4b1c6ea532180e61d0c98dcd7b26360d3a98fc2df06a54b06045874125814b1e154807300ba1d0c6c18dc7041218d41a982df048d4b0623680fb258e10b26cdc3e5258133961218163251a06e403f80730dd21d0c3798d6119ca4f9c6c98d8f06a60d3c13d8d2505be0be41aa92d91a3a13dc6a7810909b24f2c9be81610d662fb2672cd9b02c6358412180730e8634946728359054a0aac1a78d7526370d8c6bc4ce58e82022c3a1826d006610b4236826904de1ba4378864f251a06e403f805d017a1e9c466879b1bc23394052869f0d464d2c0b08a9c9b37090c0b1928d037201fc02e8d9b1ae6363c1558d25268e1f04039874306a60b7c97f8d1d26523632984ccf3086a36a2692c08b00e61d0c06980df01aa0384692826d004a03442368da927da33fa6f0c0390125339667f8cef19f60f9431a8ce48847037406f93091ab5090e0b185451bc2090c6ca82a9251a06e403f805d084602f406e80df1ab6369c96c8dc48847058c2a28de10486365415481b900e601743a187ab117a1f043f58dc506a60b7c98984231b01090e0b185451bc24a340dc807f0486037c06a8da727da33f2121c05d0e860224121531380ba4a52121d2f504da360410782ab1ade02f401e824282c736440b152f3a53e1fda0b1d39302c54a6606f84611a09058e0b186b88f87116402e83850f852fae02e87c387ca0f3a0b1cbeb1bbe378c0648dd7070a0f946e581631b321f0c6e7d2992619368e94a8d7d0efd1f0e3a1807306a60f945f58ddf070a116402e87c3079e35f631586b49ae30d8c6de47c385be377c22c80e100fe017441f8841117a22943d587c3017a0a9c6c3842385f24f6c211416380e61d0c1a982df1bc6038403f805d25ea09b46c381ff041e35c401e80710f1e23343b6801502c6373a679c0df01aa33ca673c05d107e1fac1e783df265e35f25f5d3930d72368c9798545037201fc03987530dd21d3c3a186f308ae11d46e98dc519ce376c1a984f70846038416f810909b2161c9be8beb0542179c984d2d91b4d)))) (q (q (ReplayFast.packedGroup 6 0xbc4124824f005e18ac09a84cf07a5353623b8d9b1a9a370a6cdc1b91b95344e23c87530e9e074c2dc85e71a2535366d8847508ee03146a692071aad353623c859527ce056c03f805d0ea61d3c0e985e7100a02f468985b91b95344e3a0874317e2326c12c8d8e900b35f43d588bd107e1f0c6e2459580e6366c2ca8457100a1ae46df84691baa4b04619480588ae11e422d8dd1266916566cd874300e60d3c1b1928b02b61d042ca88051a26360c07d92c10d7203446c08dbf011227ec33e8d729a27366c3a18073069e0d8c6d988050b2a366c3a18073069e0d8c945815b0e821bc437486b91b7e193c31a8db913ee03ec06848058b2a366c03992d902b61d4c3a0874f08f237442f388051a9a361c2dc8c9b0d72344a402d2d926b6201498852cd8dfe477a2cac5951b361d0c0399330900b4da40398743069e0d549668804a6d301cc3a1834f06c64b646aa52cd80fe017415592cc8b2b366c0398743069e0d8c96c8595036235522cac5951b3636fc3a18073069e0d8c6bc80731b361d0c1a982df00fe01741558635261d16560398d9b0e860d3c1b184710b2a36e2987d30f017916566cd874300e60d3c1b185951b654d6e0dc81b11abd36d615392948b2b366c23a874300e60d3c1b18d7d1b6a0e143e1815b00fe16526cdc15b1b361ae46e1931f9ac24c6c6bd4d9b9b36371c6bd815b0e821bc43748471263e370a9a5c0fb26814c6e3a086f10dd24c6a9a3c83d2687233c42453418112034299ac45d1bad4ca602e80bd0f4e23343c78071000a0e1a6cdcdc302b61d0437886e91b361ae432793219af6373c6b04d9b82b61d0437886e91af6366c98fcd612637193c6e7c6350d3e32926cdc45b02b601fc23a8dc5070a1654673cd7d0f85165641e8167919e212420f416399ee4fb46c7415f80ba16520adc0730e86058c0ad80d301ba037c06a80e119de373c67392d9069e02146ae836308de33aa0adcd9b02b61d040b1807302be16a42d681671baa172c37486f309e64ca46d953118d7235826f3c0730e860d3c3a0874f23f64e0c1bd4d9b82be366c35c8de704f6059a6f3c15f02c61d0403985ad02b6366c35c8d6108be4f9c267807f0e86059c1a992d905be0be49028d931a4e0aa49c84d9b88f2056c0b1807302be366c6b081670f2637463a085a90b5a1d4c37a86e90e9e1d0c96c834f06a617ac1b184e70609059e0ad8dc282cb02f4988812482b7058c3a0807302be16b426785a900fe01740ad816702ca1ae46b0827b08d236846e88cef054a0fa40d880bd0f4e1eac46688bd0f1e20fc2cac06f000e0f320b2c16702b6057c0b1807f00ba1d0437886e90e86366c6b0864f08d216545fa883f117a1eac05e81b102ca379c8fd8d4d0c6a2b326f3c6e90de2193c6c18635269533be3a08cee9ba3371c2e58dc89b37057c35c4cef9b8e47ec6ab416782b6057c0b386b90487090c6b0416787ca116c0ad874102c601cc0af85a90b5e01fc02e86b91ac22fd40b381651ba202f20b3c6e90de2193c677415b8e82058c039815f0b5216b403f805d0dd21d0c379815b1ade059c67286b91ac230cc6ee82a9240a02f46f38dc51b36376a6f3c67d1bcd48160ab874303624dc46ab920385f20d4a6f3c3850f52233c42484209bbb4f9c3a085a90b5a1ba43a186f31b2e363c6cdc5cb06a60be4279416782b601cc3a0816302be16a46b793e70b5a133c03f874308b61ae46b081671b8a365496c83530552356c16f82f903624e44694416780ba057c0b1874100e616b426785a90b5e0f9422d83852409056e0af816300fe01cc02e86b91ac211a40b38ddd0b2a20fc45e87ab017a06c40ad8ce51ab64b1c6ab4ce58e8247ec96c8dc682b7057c35c8d6108d201fc03981671bba01740b18595107e22f43d580bd02b605940d8883b119a1e6c20d8ce52702366a692d1fb03511656234874100e616b426785a900ba16541be83851bca4da469283d29bcb1d046efc08b085937763a182a905560d641a78d731b060d8c04480fb19d74a2c068459588d21d0403985ad099e16a402e83cd07aa0fa431a8cea82cf057c35c8d6108d21d040b180730b5216bc03f805d07ca16546e881670c6a37746bd82a925b202f40d88d4c82cf01740af81630e8201cc2d485af0d7235841f28dd108d21ba4378864f00fe059c9a54ddd8e821d0c9b48635011610b46b9803304d93746234920299d32144241459587ca057c35c8d6108d21ba4378864f0e82058c03985ad099e01fc02e8385079a20fc45e87ab0b2a059e0b280bd05564c820afc16308ee35840af8dd102ce1e4e3638da482cf01cc3a1934102bf058c23b8d6108de1bc4374815f1b8e059c13d8d830c9e18d4130c69f1649059e039874302c611bc0af8dc7069e0d8c6dc415f82c611dc6b0816702be090e13d86c71b41057e0b1847708de059c6b0815f05520f94239845700fe017437886e90c9e098412180bd02ca1656351934a84c301cc02e8da726d24cd2121c7ab117a20fc67487c282cf058c239824302ce37149788db482cf059c0b184771ac2057c15480c500fe1d0c33e82610d462ffa130c62b0f8620f415e88cf04de1fd413041678486058c23980730e8605840b385951b8a0d4c1a792d905be0be41aa8d5b279634a22cac45700fe058c23b8d6102be0aa402e8165017a1eac45e883f0f25) (ReplayFast.packedGroup 6 0x33ec08481b719e91ebe2ca8809054201cc0ac874306a60b7c121807f00ba4a543f788810f5e02f40dc8cfb0d7120262ca824302b24e4c039874306a60b7c1a7835500ba365c04492f5255a09b46c1826f03fe0a8c91941599b8620246738243190e01fc02e859502b220ec9f3877d017a1ea446788490f4e23343cd815b1b8e35846d68dc5086a4cb467b4809901220ea673c243190e01fc0ac883b27ce1df46e384710d7a18ac31f8dc31a0a373241dcdc30dd220ec378864f02b61d049904c87836233bc6cd4be9a82a4cba41dd3930f27090c6e3459582b2165495a8d9c8eef09ec6ba931b1b5d090e121845708b6117c35c8dd88487090c0ac883b0eee1e4c6df483b848601cc3a1877706a620ec1758db2907705646d286b900e61d0c1a982df00fe017423b8d7f1bae0a8c0dc92ed017a4dec6c947779b86090e0ac815b0e821bc437482430eee09ec6df864f0d8e373c6ba477782b220ec121c2430d7116560ac8da0848705643bb8595048520ee6d086c71ac116563bb80730e8611dc2ca8d9b24064c322cac47508ee1ddc9f383e502b2056c039805d0e821ba43a186f30b2a0d4c16f82eb05f213dc643883b0542339c645825917d120ee1f2807f00ba02f43d588bd107e1f0498a8dbd10764a82673cdab09b2347a643cd991b2a34741c292ff09b21f1c5fac8450799165623a815900fe01742ca88090eef0f940ac8777100a35843638da100ba35d464386350efd20161ac8bf51b7d1dde1f2815900e601743a184770eee02dc0dc8d9b1b0e36ac1a7835306aa0b7c1348da31b3109a6064874304da09a40ff826f24651dde0ac880504a61ddc672d38b054e35d23bbc80500e61d0c3bb835305be11d403f805d017a1eac45e87eb10764c4c6c0483b80fe017405e87ab117a20fc67348058e861ddc23a80c907ca056403f805d100a09b40ff820f19ca33c41518d811aca00f4038878f119a20ec6734cf182b201fc02e8da71ad20e1401e80710f1e23343b680150206343a672c0c90e860f94039834f06aa2014134826f00ba02f43d588bd0fd64a44643c0730e860d4c16f80c9264a35d2402cd8b1ae60a8c6be93288eef03241f2815900fe01743a187771b1e09b41078d7b1b4235b4151803d251d1dde23a815900fe01742cad40d100a02f20acc15b00e61d042ca806902b2115c3bb86b9251a35842328c8701f6034435889fa990f1d046f18ddb1ade16a23bbc4570e82116c22c93350b5235bc6e941598b2a01cc0ac8777240a4b646728d9a8eef05642ca93e700d2056c03f815700e601743a987410e861ddc69392d9069e0d4c1aa82df05f2321c35c8dbf19e20aa405e87ab117a1f0469480fb2582034404289fb035219f44888d5b031233f2678c0731b2e353c68e80fb021203449e58085031233c2643c07f00ba364c64382a9017a1eac45e87c11a4134a602e93db1a55349e3bb8dc2990f37643e5c4711ba91dde0ac859527ce056c03f80730e821d0c3e5835305be0be464386b91b7e34a40848d270eee16b46ee84cf05524df2643c7cb0b2a01cc3a1835305f20b7c96c815927ce056c03f805d190e36fc6948d270eee11bc2398d971bb60aa46a64d278dd21bcc2c184f71a4d34a63e5859500e61d0c1a982f902b24f9c0ad807f00ba34ac68e92c1055234a46a6c0bd1b5a4d0c3d44d2780fe1d0408484d919161acc9be4c8780fe1d4c3a086e90e9e1bcc23b847119f6179c27b8d971a564cc408484d9191609649be47cb82b216549f3815b00fe01cc02e87cb0d72321a67dc47708e2378a3e5c1590b2a4f9c0ad807f00e601743e58c87a5d602f43d488cf1092363c6e38d61258236b46e247cb88e2371a0b3c0bd02ce1ea20acc59500d2056c03f80730e821d0c3e58c87240a4b6407b8d9b01a20214045899f1b8633dc6e2815919f5321e693859500e61d0c1a982f905be4bc43e593e7190e4c42693cdc30f9616549f3806902b601fc02e87411a4e4bac05e87a9119e21246c78d611b5a3714045930a9a4f1ae43e5c5951a9a4bc43e58db29a434f6c6934c8780fe01746c682a9017a1eac45e87c127b634823e5cd4d0b2a01cc3a1835305f20b7c1a7835525b2481497893e702b601fc02e874107ca37446df8c870eee11cc3e582a9017a1e9c3d487ab119a233c45e87d9109220fc3e09315099e168c2d78dad03c2356a6d6c3851b594c561e68011070a04ac69447cb8b2a4bc43e547778eee3662643c3e502b601fc02e86e90de6160c64384f7055202f43d588bd107e4c54903c741240d37466a6859525e211dc6de86f31a9a1654039874306a60be4374847709ee11e496c874f0ea6179c90293e702b601fc02e8741190e374405e933104b2326c2c58c8aa6631d043a18bf10b162fa26e8c4751a9a1654039874306a60be496c920500ba1eac45e87c11ba234a4084928b89b204926e8c7a9119e21240ad807f2661321e37986e909ee11e43a787530bce1d046a78d1d0b7213646434d4d9b8616540ad807f00e601741f28d4d036e366c69184731b8a0e1420f884b117a20fc6e84d4d8b2a4f9c6a692eb02b601fc02e80bd25161ea446788491b9611cc6e29331870a107a945c3e51a9a16540ad807f00e6017405e87ab117a20fc6b0928b1ba337446d8528b8b061d0437486f309ee348c26c920799161ab41e94dd180d2)) (q (ReplayFast.packedGroup 6 0x4f4665407180f601c4039874306a60bac972407180f601cc3a087430166022c0389293030600c42168473069e0d4c9b5835505be090a038c0b30116056c03880a9016e01ec0ac80730e821d0c6998d3904f634dc1a7835304da0d5416f803304d210b213dc15b02b234cc0598d4100e202e405480b700f605fc02e86f10dd236446df864f26c64bdc556932f25be1dfc21a83e51a8902ce03987410e8602cc0438183005e09b405980732526056c03d815902fe09ec6df8cf308464b9c96f89230d4a19f413a8cfc8d4b1d043a1808700e6060c07f92cb030a01c40548d0d19d600ec9f44595914a1ee2211c07102b205fc9b7867d270909ee03d807325261d0c1a7835326d60d5416f939504871d043a1808700e6060c07f92cb030a4a4c0388243279606ec6af42439a2e06d469640b382b601c405480b700f60564039805d0e8634cc69c80b301124ab4136826f069e0d4c0ff92ee816705646a1807100f601cc3a18ce71a6e0d4c16f80b30fde1ae435a888108e218ac4218d450f863502038c07b0486108c03885951b2209ea2cac07b0486108c03880730e860d4c17c82df069e0d549f3808b0e824b642ca92cb03061ef4643818501fe11d441d82a91b7d1656039824300f6108c3ce8070884701ec03980dd01c21ac49638cf080e3090c04580730e821d0c0ad8071030600c4216845708ea20143d740718486056c03d815900ba1bc43748d331a8234e415180711b7e193c23486350d4a2524976424380f605640bf80730e821d0c2ca93e7069e0d4c1aa82df05f2090c45884230d62021c965818319e2061407f92d9272620ec33e8dbe848701ec2ca80730e860d4c17c82eb069e4f9c3a782430f824b2c42e81ef06f521763e0807b00d64b649e847c180f605640bf8ce71a6e0a8412c8d3925b24e4c35c8d451a6234543a986e90e9e1d0c37984771a9213dc2f394091a81090e03d859500e61d0c1a982eb069e01a402e87410e9e217404392cb030603fc3de837b03e6034422b87c1017a020404182428f8301ec039874306a60b7c02e87ab117a1f04091807b00e61d0c1a982eb02b225423dec7410e86021c039818301fe00bc965818500f60d4c17c82df069e0d549f3806900ba4b64643883b018a115c04092d1017a1ef468b485d80f61654039879d8e860d4c17581591a75165603d86f50dd21654358929319e24f5c9fa836306091ac606f80dd00f605649e18d308b2b01ec03987410dea1ba43a18595069e0d4c1aa82df0d62021c94992cb03064dac1828185005e03fc1b1826d19ca20ea358c74300f601cc1a781591a660a8c9d28d388b2b1e7403d815902fe16543588dbe8b2b16543cec79d0f5f1d043a1808700e6060c07f802f25960614949807b00ba0d3c1a9936b04da0d5416f883b010202f43d387ab119a22f43ec87c103ba048c68b479d82b601ec0ac8d391a8634cc3ce846308b235246f38d448f3b05646a1808300f601cc02e8743017a4bb43d58d37117a1fac9b2835282b701ec0ac80730dea1ba43a1834f06a60d8c42e830480f70564039805d0e821d0c3d78d3d1b424a9c0439293030633c4017803101fe1e746e2842d1b86115c23a846d08e6056c13692eb1ac2372c04081bb00f602f23cec159254e34f43a08743010e01cc0c180ff004600bc3d78cf102fe020c3ce8d7b27ce363c3be867d1ac21f9c67a81bb272a372a67ac05d0f7a02f23f3c4611b851ef602e87ab117a1f046c481228f3b020c0ac92a71a7a01cc68892cb030a1ebc67893991a161e44467879d0f7a06cc6ab92e7012233da3dec7af1b4205649538d3d0e821d0c0438073030634446788d0b0f1e23343de87a70546020c07f805d017a049422b8463099e16b46e5407b80ba1eac45e87c10d8e34ac9458de280e30564039805d08ea01ec6f28031071a49e469f8d391a8234cc69b803f07be037c038878f119a1f9c5f44cf39b4e362c33e8dae99e301cc06e80df264633ca675cd0d1a1635ca3d7c15902fe01cc02e87410e861ebc69e92a71ac2021c0c193990062056c04082a90cfa37142168dc308ae11b423988b11b8e372c1f281bb251d321e3a987410e86321a673c159250120ee68e93cb1a9d1ebe0ac80730ea61d043a19393116234f46e380872596060c011883b02b24a9c9cc805d08ae11d423b8dc51b96370c1c287ae990f021c9658183004620ee41d80d09163056403980dd01aa03846ae8cff25ce351241dc0ed01ee06b23d7c3e509b201bc1e68777a5b61e3a0adc15900e61d043a18d3d1b1e021c0ad424382b201cc3a087431a8636540add32703050566039815b02b2034c06e80df01c2090c3d78cf31aa236a4042883b0eee369241dc471258a33aa3d7c24302b203749b4424382b2037c6d087af00e6056c0ac80e10486371c3a092c11ac2371433e8b12901335ec6b087410de21ba43278dc30c6a32923e5c8b1105e20b41b047af82b2037c6d0815901aa058a121d39304851e4e970883c848705640708dc682b3056c12187af02b2165622b86b88487370c3c9815908ae090c0ad815700e61d4c3a0846108ce372c6e285a919de47ec21a842f0b96122c0d48cf71b0a0624534415982b605642ca87af9b7e1d0434f8b1284d30174134459582b2090c039874306a6165440482a10f5e4e4c16f807f1b060be435c8d2b0f96) (q (ReplayFast.packedGroup 6 0x2016027920c900303d497d47f580d247323f7c07119b51fae0388cd88fcf01c466a47c980e2334a3e0c071199d1ef60388cc68f7301c466147b180e232f23d7c07119751eb60388cb88f5701c465f47a980e233723d3c7dd03b91e7634a875a8efb4f84036475380fe040c0c381688ea300ec06f93e91a151bc645788008d63037c68546a5888a480233fc76923cd19ee290871b0e6d15b63b491e889131a6422543218ba6488a13dc5a90b5612ac2ad42439042213a0e8c26900e61d0c1b193fd069d02f646687c880e701cc6d8407b802a4ef43f7407380e2074403d807302ae01c412193e70efa4a9c6658dc51aae368402f81b30106038c68881010292372405e81c91b9619ec2b640bd80e6055c9538d5700f636840718dc5010601c466583210366017c9f3877d00d2021c3a992cb030a06b413d80e91b8e01e48fe83d7091237046e180bd070213545fa87b08cf7118ca03448980d2115c068424380f601cc949815700e2090c9538ccb1b8a35ec6ab8da103660c8404180e30546344408081491b92122496581c91b96503c2b6c4d302c912263a986f3098e37246ab8d111af60a8c0388ccb00ca06cc12186f10dd206140d680e900f209ec6e391fd082237046e68dc30c9613cc25c863109aa319a13dc0e3010609ec2de92d50f4d060e080812280f701ec0398dc51b62055c0388ccb00d203cc9f38d8f030605fc124867d005e35843b7927883070c4415f40b3810e0724211407b80e6021c3a0874300f606f40c1802f01661d0c13640b380e601ec0de92e702ae05fc37a80b305b109a60388cc88167050c03887530ea2334c662867d04d2337a03dc0731b8a021c3a987410e8601ec9f6826d005e4eca03dc07119960c8403280f300f20f5c0418d5702ae4a9c0d99293048605fc03d8d8f0cfa35849c98dc70166116405e87a7119a21446d8845900e2332c0a48dc906f316f42414321810e1d4c3a087432769090e02f80611a3501ce69e8db106f201ca0f3c1bf01a101ce03993e7260e01a4038875103ce332c6e28da11b1e090c6b0867d064203d42448079009e01349a482991ace342451a44899ac236840388ccb08221222190cdc500e64f9c98381e70642090e3f38d570362368407193e70efa370c03180bd0f52233c42483850d7211dc6e58545083d079e03980710cf6332c0f38071199619fc12141e781e64f9c3a78751057e0af41bb81e70ada0a7233fc0f30ea61d04374874f0de60afc1bb813d029217ac27985a28cf74e54121c07327ce4c1c03480710e821ba43798d9b199637146c78d571b9603cc23185450cf63584975867d13f2090c23c8dc31b5a212c42488bd119e20fc3d480bd01ae33dc6b5804d00f204fc1eb8dc909da1344903467b9b96118c0388ccb1aae4f9c9c98dc70166370c68985b900c602f43d688a510fe165c26c84d11a4604fc6e4456d81e601a437886e9009a01e418884110c8a093a0f3c06906224a12039cd3d03ce01ca1bcc07103a3050c665407380e6371403f8d57036207449d0856d1b42355c0718d7b00c20a8c05e87a9119e1fd46b080711996019419080f5082219ec03c8d8f00320de233dc2a300e2332c3a982090cfa097c137827519ee069c9a6456d9ac23684244c6c51b990de607a80650ea21d0c20892fb00f20074026829f04d50c866b08da10d8e371a0e8cdb11af64e540e8425180ca013c03c41d19aae06c40388ccb00fe372c231832108e20de4128813d03a10de62388da101c6018415180bd0f5622f43f58d8f054601845f443219aae06c403f8da101c601841518dcb08c602f43d688a510fe1e9c466887b0a8a1a6c3a78379196e1d4c3a087431b8e179c12185b918422fc42cb83570e1e1d7c46f88e311c223544688817116a0c848c3830d176d0c8633d867f06421d34373818d092e15b2216c5af03c10d663d680bc84f711649bc407380e634f20f3c0711996050c6d8416381ae4d4a0acc5350bd501ce03f8073035e033c99b86b918660d646e28d7b1ac2370c9d383850c6a0564691810903ce19f46c7816327c635b402180150ee2233c3d4883d017a4cac06b8d5883cf1ba46bd80cf0d7235846e186350de2193c3a9874310122ffc2a281611b962a740e181a682b335ec06786b91ac2370c31a86e90de2193c3a98741023e06fc0f38d570a8a202433e8d8f02c64fb40c481a9151901ce69e807304a6058c9f18d6d008635ec030827b274235846e2807f06b21d0c044826d03fe370c1c2863502b2348c08481b7002a1dc446787a9107a02f499580db01ae33bc6e5415980e2332c0398743011209b401293ed0ea61d440ac8451084703ec180c46f01a109ee03993ed0ea61d44134d39308a1056601780250dea1ba4379813d0602056409a415ba69e024a039cd8f02b64a04374807300e21bc43a186f30c9e332c6e28d7b1b86358403280f30c6a19f44048bff0a8a05846e58db1153a4d2403c8149028613cc244415b9a7a01cc37487410de64e5427b8dc51b86372c69184d90a8a2c02039cd8f00e6056c94042439b96355c3a987410e9e179c6e385b91935056e0ad81370dd21bc432787530e8637146bd8dc31ac24c7c31a867d17fe05840d38a9c80e701cc09b815b80e2332a039c0730d71056609f84ec8167371c0728d5680f7363c1538d7a80e74c243a7837700e2) (ReplayFast.packedGroup 6 0x379e18d83769bc71d9c3ad4de18956155a6eec69f0ebd376e377925c898b131437b86209bb30ec42664dd7894a204a6eac4a50989228644688a09ba71be43134dd190c222ca6e5c7650eb537262b085c09b8f15c425284c69b8b153c44886110dc212ea6e1c4a50995370611882da9b7b08c46dac2c905b536ce18b82dc9b6315cc052817703550c0e39183029b5f0ed42664dad90f622743424dab8946131a6d4c3b90c4d369e3b4874323cd36963b481f506ed368e2ba8d9a9b43221c2df4d9b82ee155a6ccd2450e55365e1da92429b2b17fc01a4d9391921caa6c7c5091b1b1c143958d8b8e0a1e363c688be9b131c143954d878bfe17f401a4d858a1212ec1cc81ad08aa074c23c85c49b0712942aa4d6f8ac635ba6c0d3c106b935fe343875a9afb4ee43934d7b85920cd26bac8c3114106761a281d9033921ce9ec88731ae7230c3954d718ed21d6a6b7c4990a9935b6198939c9ad70184421933b255235a69a2800b0481359e04184650fa1359604280eb01a135862b9855a8fb707743ed808e9a1703e46854d5fa6ce20f26aec38507d635226adc1c301f20c02095c05f09b222f4918812a9ab3010402f80d71aa2060c6abd2f90f3535460ca808e9a9f15ec0d64d4d807e0f7c6a4c3cf1a8b1ddc0374d439a8644ac1fa91209a870f7c1f491249a830d8c68d46b788e21ada2cfc59f0956155269fc1c5021605ea69ec69908a534ee06286b88bd314d42f1c5e90eae178a69cc08f0fb6077a44cc111059205ea2fac0f3093701449054263854e082402e808100761ac4080878f0f221db497187f32562213c9aa825f04c61c5417085f504e60c9408e88190936226269bc4ab0ade16642aa4d33846e0b2c16c4d3181b60114049411382f64b2408985549a5b013c209807880f701ec1204d2b8bb61d6a694c1cf0b55349e04281aa9a470dc43ad436d86da1d6a690c4990a8d347e100941b256e08fa68ec2c705ad346e07d82be9a2f11743e84d1580720fc46874d13a5f24b4a688c413029d079e03381e69a1f33540374d0d8a7a05b2685c5d303f9342616f83509a0b0d3c1a88cff859e0cea67ed29b0f9933ee0e7842299ef073c9134cf58946204a679c37f079933c60e58067271933be0ef80910fb74d9c3ed4ceb871e0efa418c4770d750e2e1c5883099cf1edc3cf4ce5a562046a66fcd070905337696781de99b71e7c0484cd9824632e665c811899ab1e449b3809099a70b7c1a54ccf81ea485a665c57d098d332601c806c998f0efc34a9224998b049495e8246998704949178778860f03ac1834cbf852a1d6a65ed377110132ee0928cb9a5f21eca65bc7d125a5321e25c811a98cf4acc0ef4c33824a4fcc0b54bff85920cea5fac2df26f91e8e3fc87a311492fc618f834a97d70c7c0b44be9a53e01ba5dbc68f108d27e6915861492a3187c1df492390d21b9a470c7b30231237e08481b10f3e1e6c3d09317017a1f7c091816903ba0b7c46ec31f06aa0d2a46dd29d011d23663a68391905a0d721c7c391071e1bf246bc26f014d1a9603692b910910c1e352849285ff0bfc377830691ab4ce41e748d383724b0a0adc07d02b50e1e030838691a3018498748cf81064a623bfc0630efd23360d99304918b03846b848bd88c64caa45dc07d27bd22e63289236916f03dc15f41838366060a45ac1b3257d22c60d99416915f116c5f548a580fa37823f4c2a70fd1169e03885a687f30fec1fc406d80ba01b2037c05d00dd1856380861482d301fc0b4423f80c208fa049c07d0125025e03e809684bf020412f416b80fe05aa0b6c07f02d90f4603183d0879f018c1e7408f80fa023a210c08308410f3603183cc87ab018c1ea43d380c60f4a123c061048d09060308240848b0184122412b80be04aa092c05f0249049e02f81268253017c094412380be048a20fc083083d024603e8090812b01f404a44bf8e0612fa25ec7030979098e0408262884b020c21247298dfe1ca2396c6ff0e5912ee38184ba91470d0c8e246178e02185a308c7010c21184e38086129133231445b4893918a2262433c8c510cd20464628810911b2314449484791aa22c23fec8d50ff91f5646a87d48eeb22f43ba47e5917a1f923dbc8bd0f6d1f4646687d08edb23343b6482f919a211a416c82f1059207e417881e900720bc40147d7905e1f5a445c88d111521de446887690d322344344861911a21821c5c8af0715227645788a2913722bc44d4895915e22523c0c8e10f01220e470889c9043208444148599042216241cc821107121fe452887e90db229443647df914a1f7a3b8c8cf0ee120d646788348fc7233c3f1474d91ba1d32459c8db0e9922c6469874c910323443a6487b91b21d3242ec8d70e991b9e45d86e6906322e4373478191661b9a1c5c831071500563c080148ef31de400a47758eea00523b8c77100291db63b680148efb037402e877c909f01846da48498212017c974475383621d4a41fc71b24e920ee02b920a902f03e4909424980d20922126c0690499092e034824a849f01a4127426d811209b2133c08904cd09ae044826a866f1d0c19b45578e82155a2acc7410ab1156e3a0855a8aab1d042aa413580ce04d2053c085014d01e6032807886731d0c19c43358e860cd2404c08723a505f6043817c82f7021c0bd4181810e06022aec7410ab9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c0638353266d265638c87389313133c18b80c9018e26242d28353132a45224f9c161208126562c5859113e5264601582489313133c3b38317271e26164ac87390e7615cc0458085130a1034203844c930b032405f808b010a00b400c8985077e124c2264985819202fc04580850d2a4d8a4acc0c9018e022c04386ed0b561572482c677062e022c043899512b226444c68d4713124e3c4c09251130a24142c191e50ab924169b2833f0ace1c0c4598861010a021c27d84971f02074c25e81a5120a061c9b84f81a56617026a3cd47266224126a3c1611f0626342b0853d12b24d9419f80c9018e021c2d2898527b2161443b8d471165264633b8995062e3e040d4890502c226444ac4f898a3a4cba7c0c767062e0324063808b010e26242b78d370ab2156c1a986ed0e764c7c1bb49918112021c4c890348cf307ec1bd46778cee031c33c835312170324044890a8cf319e45028769062e031c1a98cf583f60dda4bed1d90ebd242e35c91068dcf1be411b82d68d0f1b9c43084ba8cf319dc04280870cf2242c343857f27211a1e33b86790d0e242c9c789110ac233d2485c97d121535fe2c0845092171a1c485856719eb0b1437f937f123925f6042808726911a1e04280872692241233cc677067e1bfc04480870ad219e43439365130222049c7886f131205849ec8985094625f428c90371323095c4c8497d89f21434409897c9257074c0a74687862e19dc33c86ff0ad20cfc34386930e9a207c162870b030a24ac9c7896326f60c924b1c2c526fd24ae19f86931102022c04389d904ae17c4194878102c212546b089d08d0f1c2c2b485af067e1bfc343884711821cac286850312560b142b4937e925713e499c89ef19ea271a343c08b010a1a1c346892b13b215f41dc8452925716bc06480c7010e275c9c789f50b5205842c390408cf319e433b4901908e230439646798ad2142419f86ff0cf2211c46091cf125519e634689528cef0c5c9cc89592766258c99889010ad60d04162870b0cee25ac3b4867892cf3e247c081891e0919e64b5856b06821c2c37f85791afe4ebc423816111824cac39584ff12cd19de37f808b0112142439588c1108e4ed43e289710cee19e487d53b58116021c24a84991ac225a29d9c317010a021c9c789690afa4ecc063808702c20d4c81d53b3835624029d7c6ff26f34de43a64f8b810a022434b8f8aa74f0214043857f035506a6042808703514b662bb92d88faf1bfc9bf419f8e9a1f5c0cf53a59ae621729a9c0c9018e022c04393530b5615629d0c5f10c254e66063808b06a601ca9bdd37b123906a62bd81f503514e4e24c84bca71f022c0438571271d4e460f781a8a71f12942ad538b9022047c17353898956358269ac58324c932f643d87870d990ca60448087065234d465e481b913a206a456c8ad10f54e1614d80bf057d35762308d5c9f1708c414e48ffa6623e2c47f5381a6be1d7a9bfc33f264d3e2e06383531f154dee0b089faa657022c4b48d3712d540a637c82da9f431a2434889709f173cbc09c8fa094171a3c3448a0a9e5f02140438f259e5e3c923c5c70b0f153cbe9958f8b031e3cba792cf2520514de640f9396a6e70e1494a5371810a021c8138f23032a3e023c5c2e70e561e2c465536f900a0dea9b4c161197a0c929b2c68d13214d8e2498450a6b7161c2a453538116021c9a7c4ab0ab54d3601c806f27ba22929a4c1ef03494ce64ec850914094cde0f78376a66b0214043857b03e206a2998c085010e16040d5532f8e361cea996c0bf057937466e884ba9afb1bfc6be4f838e3614943b3873a9e4b3e0c0ca8f24a657061c0c48f06933f161c4cf4fa1810a021c81d8f59031e3e82994c21504954c9e346825711024ddc191421d8436087437e53258dfa087419d532381020a849d55321841a092a98fc5cf0b554c6e03082010ed94c6607b836b05714c5623283850c6a0f52989c63507a54c460848164a61f020c23187d0a61b03640718deea61708041115305838e0cc40bd52ff8e1a1d7a97dc0f725ef070c06852f585164bce107826aa5e307041a552ef9ec201047d352ed8d1e474a975c65d0c2e4ba68f68728a5cf0d0c1ae52e580ce13d26cdc4ab1b354b7e2bd92d98a2a36aa96ac5f10c294b4e8e7834327714b461a182b123f14b2e3678787118d4b1e6a283cca58b49c42a452c381f203ac78752c188b60f946a283d2a57f082404793c704b94af633e8420a56f1f3c3d0809082d306dc084816890f320b443c52b5a7ba023a959c88b11654ab606a80391a16061404852a781c211640b24c878092321a3dac3f509721ed403752a1865e0d3294dc10102123be23dac7b502354a660889276a52b1dc43c8416580be0592946c101031e06dc0b493f302494a2e979825ca50b09d4940c20904b949d602b8034a4871c8437e52378542080c138825ea46711a431683cea44707140858134a42f06cc98c8128a427071c198834aa41b0cc413544bf8ace16fc44388890a9e230c25f84bd07ba1b74393520b90ee23a443a889d0d3e1a0436d875ca20f095c34f91068f1b1e348e752078b0202940d651fba3f60dea902c4fb228d480e29b9238a3fb15e42f251fb99f617aa8f3c74b09f6217a8e9c5ef0c25473624b84fb097947161bb837b06a6030c15e51258b164e8c2e0888b11d1) (ReplayFast.packedGroup 6 0x517e2498e1aa8bb210499d922f268a0024092545b87ba3b2aa2cc5f10d16184aa2bc5fb0c45515637b86eb09e5514e33986710bf6189aa28c0c10ce61a5c15e540580fe058a3bec067203e42d40d9803d0efa0d541ad806921d6019c80f88b10c9b0b7ca0244bf88fe0f5c06680c1097e19341f5942f89263f1a326c47f07ae0334060942e8c9319343758648897f11fc1eb80cd018212fca17c4931f6d455e2be8daa897f11fc1eb823d07be4f047d8942f07d208f425f514fa29e0fdc1ef9160a29f453c1f59156a89f456ca26c3df22a150f601e943ca8970f5c9e04951804e005c4a844bf92aa12fc49c5449899e14eaa23c61f052208daa22c0390122510e3cf902ba53e01b2673c19519cd3c9e793902b031e3cc2793c195030e3c9aa20c0cd00ce019428c9417029a371c916543f888e1d6aa1ec20128361e443f18226a87723c43e854398e0a1d72a1bc4cf0b5550d62a985a8a8671a640528454a86318ac338542f877219caa15c08302cf0e140b354198afe132aa09c385083d500e0db9310a7cb032c01191f502f937b66f68def031e390a6f6c195030e37b2673c09119ce046a800c06500fa020c6fa843b1d5908f69f2940b047a1cd480089410a620f5c0328027002e504c75594032845504e1eb8065004e005c1f283d91d52500ea0983bea7e3508c7555001a81614e449a4ef180ca3aac1f18eb49a93019471083e31c2d280e2b385c0937f004c0028d4891eb16ac734485f80ce019472083e31c6d0bfe0328e6b07c6398a11ec23d28160334065831b05fe0d4429285ab22910f2e0e9814a847b0c64a0585310ece502c9f2823d0e721c64a018ef10796457c0349419219d0f2e29c89c2847b502c29c823d28164f9401380170796509c1df86650a4a11fc4f18a0307923e8a1e5c23d281613e40338065137e26d4292814b0ace26e40e9885e847b4fc4a05853927ca009c00b823d0cca0efca118934847b502c9f8803b2856019c292853927ca038402d942d22be40041f2810111ea01bc4dc89c30f1e0f2c3b6823d278e25e2a16c0cd019616aaa15d40b0a4a033406580690b56433aa14c1b30fa14fc6a0580cd0196019429293f0a84f509c1f283f11f5d509e0328e1707b23852a12c56126c1508e1f283f1229d507e6af80908c37009c00b861b077d50763478f80a83318c48bb43138e3a0c4c48e4ef180ca3bc48d983fd1db13bc61f283e31de1505e0328eed07ca46baa09c66b08fe24d2a08c4970975503e18c940d8ece1cec3779256a817019c032831b02a14f1e38e830f278d35361bf8d4ca81301a403283e107f639f2a03d40709f6141c4dc5407937e13f44f1540581960d448c553fd819a03049fe5403819a032c38d85aaa7ff18d44a353fd8cd6124a9fcc835073d4fd635c864ca7cb0c6c9f293f522e2457c033900109aa13d449d53f5819a032c03385ab0b521c6c25584f2a7e316ac75953ed80ca3b029f3d15f0c6a45e29f2d3e50e6a033406585390a4a16ac06680c1092645aa9f2c31b05fe032c06685250b564f8c1a89148a7c7376c48e42ff819601a403382ff0e3a0c1448e82cf069d4f8693293df86b64f6e41688eaa7af15d40bb81a6a7a304040b253cb81820afa6e9cdd305ad4f1e0348067058e0c129e1c5fb0c954f0606680c10925057e3ca884107ca057a9dec2a3070d1dfe3bf8240a4c706dc931421f8dee1bec10f53b98aea06b29dac37f07b60f329d9c2ab04812fa62418be910a94ebe081818f02d54e4610c8248a6ff15140b6537b81d606840535371895a0e5437e4247854e091a9b2c53d030a0c7c0b092c91ca1167e2b984290b3d30ce0db8109030e30ca9a4c0e900f14ce643d889d0d0121d644e8874a66f055c192533180ce01940fd814ca65f01a4125802b01a14cae3a1875a902714b440952b38be21842905c30d24d143ee0e09340913f1a242c390fb0dc21b7444f8680a1f7161c344920b206943de34785670a0e197c1ce8dc4931317ec4c45041859a0b6a81ac5610b0e151a7c1c69d0be61a026a3c699014a0a6a1d4c3a9076e00d2663c52b1b8d27ce18b80c9018e252c1a986bd0d4645324f7ce77218a0f7c86349e1a172432433e90d29157223445549dd8d3e45324bac65d1f1625124b8c719123b1d9c39c49058ece14c439d483f8dfe14342b493a48cef44047b0827522310ca6497831706521da433b883f0a6e1cec4b880c9018e1c644b786bd06a61ab48a6483f862e06a40638089120a247412b883e920b0c5c3b48f890192031c04389050a7a05842d6904112ea095c2c889ee92eb0224043903492c7022c042802d0032331c22649218d2a0efa482c3170ed2241412b808b010e27ec2b7855b0dda4752482c0c7011220fe1a990f68cef19dc06480c7011225d41a986b9220e284a194c677107e241416289631412284c9c789ff0ac225d434682570afa4e3c4ff833f010a021c1948161035624824b1c677107e25d4504890512c627724c4c6670c41258e50985670e06258a4c2c6230df20b5a41fcd4721f6262418b8767130a4e3c41f89e1121d26164c48317130a3e0c4874985a1f6262418b89851f06278606480c7010e27842d289f2930b0c5c3b39251130943ee04580870b0643ec2b98558a1f7262418b92b31f0643ea959cf8313c143ee2c389e6a06f14849974d47862e)) (q (ReplayFast.packedGroup 6 0x12fc76b81471cc63b5437485b912811ba603284cf019a032c2d58ed8897f134c2808505047a281a1e3c0cd097e03041eb8493078e382c3744f8780ca398473383d91cc53dfe0328f7f1d8e3b541f78eda9eff386c76883d91dd13df61ec8e809d3b37fc1ec8df89c2f3a741ec8ea2897f382c03284bf1c2d38862ed84450eb53856060806500b6009434c843304ce3b4c7488463054e056c13a82bd1d3d12fe7bf83c71c163df425f83d700ca38541ee8e210a6e387a7c2c0690e3e192a745c1d300ca016c7458389261a035c6f94e8b85463a2a336c467019a019442283d50c5618d433686bb1de93df62eb86e89ef3019c0328e3507b238ea70dc3e328b512fe1e38e0b1efe12fc2d3875b0bb61ba603294271c35169e2c180cd0196019c032802700461bcc37487410f62379493c84f709b2169c4ef4e8b854e3a2a336c6950cd939061eb806700ca1ec471a83d907ba38ec72085d70bb63e3a706c06500d21ee47c34e0b80d2382c7cc8f7f1ef238347be85db0bae3f327bec0cd1c1a03041eb84929c1b38341f88e0b1f6d337666e806c9ef338341fb8e0b1efe0f5c7bc8fbd1ef71cd470f4f799c1a00fc1f88e0b078e3dfc25f83d70182019c02d8025289e3fec2198e110376456483d8699088a118c06e82671eb643e4153815b04ea0af48894e2384fe024a708c5dd2781383670583c71f5d058e15181629c1712fc1eb8f7f078e0f7c1f28e0d1c164f047d84e0d80ce3de23d7c5dd20f1120603480651d02039472c43c79efe12fc7bd8481078e1ebc705c4d90a3e24ea6a4d4511c311ebe2bc80650f5e019c7d18f7c878f12047bd83d7097e019c1e384d927823df21e3c48100ca1ebc25f8f7b08ce38441eb8f7f00d2019c70583eb1c1a4f047be8f9b03760f1c7878447087611247df8e191f3e020c02d943c878f01943d783d727821cd41e38f9f28a2352470cc36d2795352606580230b0215cc0a3817d1f1a35247c243c781aa00e40348f9b00b6005c01282a3078e056c7c9826f1c1f187c11b4e0d819a0304a174e0b80ca4f0470d4481897e3dec2338e1100ca0f941f18e211f220194707861f1c1612047064e0f80fa020c6f4843b1c31383603280691c1a080470780671c0a06ec1c380cd00ca18ac35186bb1c453e467bd83e51c220f8c0328e211efe1cd41eb86729ef738447bf84bf28123edc0328e1707fa3ef47ce873500ce3dec0dd845d01c201a47cc83d700b63ed49a287e50ce6181430f8f91007a08041134f9d80d23e641518f9d1f5651161b193ca9f6b01f40418f0b08763ed231bc6a30c6d510e35192fea8133dfca2585d700ca1f047d14d4981ba3522708ce1107ae502403282691efe4f047d1c43f1a5538467d28fa300ca0f947085409a88650247d1544380ca3842a04c06504d21d641eb8f7f09861d5c2b993e5086e10f425f858300ce0f941f58ffd22ca40fc8b684d90a8a254416b89df27df1bec37784f69f731c2439547898f1212ea7bfc06727de3ee41f48f7f097e3ee426c858325ca24ea7dcc0671f723dea886c27522193ee625f858325ca50247dc544181961da41a8543d81be0a8c3e881650f1e000c036540989a624ea9f7c4bf0b064b9403380651c2e38149c9c4d912753ac6758939307d20f948b45393a2ba0fec8ad531180ca477c45c931107c23ba28d8d1b123360ffc8cf51b187ea0fdc8d851df87d2477a988c06511723bba8efc3e507d646ea8bfc209070d45561539354a24f10fc7e650b3856224c284dc2b11359425613f944311493f36038875a9f970d4416f8d1e9f931b1c8ef4fc79b164eb2758c0651d563ac41f08eae878f0a8c100827f02b6024c1e3879f26da09023dec06503a21ef27e2c06900ca0a8c1508e7292cb26bc15889649f871d6c0e8c0cd00ca009c6f281d09f83158c9c94921804e005c4904fbba0fa0f9483d4fb3a1160f948464f95a2fe35048934f8f8e6a3e1e3ad8e1f8d2a19ca3cec027002e1e741df4e1da1360f9484a4e13a2a2172c8aa461b80d24394a0490e28c3342cc1fd90b08b8f171c1fd83fd2361171e8d583ff235912fe25f89410b8e019470b86191f6e0ff47de83fb1f720384a1380691f320f5c01380170a5625441df8e131f21186603285c71f76019c30c944a8b8f0f5c06680c10b8e0f941f583e90c363f2c7e38fcd1c0f172c249461b897e25041eb85c707be0fa41f28069004e005c703861b1f363ec47e185cf1f1a03742958951077e3e4c709c605287938266e385ac9c0f01943d78fc91f8a3ecc2ee85d70bb63e3c06e843f085e381c7e08f8708c20e149f2853d0aaa107c260884b12a24a7ca0d8f949c0f03742208f131a930624a22461b80ca019c30cc5cb0ba605322e3c5c700ca387c1eb80cd0182186c30c8d4928bd186625f80651c3e171c30d88f9099e019c7028e110f5e0f5c065805b004e005c70793c11c36509c22d83e1288238740a383bf09c6139470486190dfa06cc07292172622384c16f8e07065e0d4a30dc06700ca186c28f814c9c1f01940348e0d01820a8c70993ef1c1d186e2e785d31c3a0f8470d45c780ca387c0338e051c2212fc2e38e09028e38741f084d51c36174c4f145c780ca387c03387af07ae074c0a694610b8e172c2e6852b1c36509c6a4861b0eb55186032942d1c3d12fe1eb80cd018201942d7847f097e) (q (ReplayFast.packedGroup 6 0x438c7b7904d014e05ec137831f04c64f1414690b12216506c10082a72515098e01180cb02f60c7c03490e322523dec358878f23061fcc9829281221507561e38195030a068c06e80650f820f5c060806900ce016c00b83f107f60ff473182631ff63f9c78e9007202e406c05384470e6a10ec1378d4920263fbc7bd808308b21ac43c787970fa2202c0ea82b484c7008c0c280cb078e068c1f883fd1cc605ec0be819507360f5c0608069002e04040d982630c36431c7a090d921ce029c21d844905c60cc486a42e380d2438404180650f8215cc3ad87351a9242fc06680cb21760a6415089510c3e4a9c2609235099e16ac2aa426383660f1c08080cb030a008c0d183f107fa398c0be83fb030e065406e803b00ca1f041eb805b08fa33e47ad8f731ee21cd42b98d491ea23dec35888b10f1e1e4417182e11eca4be498288b51e9602041318e090fa2127c20e85f907153dae2b9845088fb032c011817d03460f1c0608017014e1a6423e93c505ba15cc03287c11c3111f623e8f7b0182005c05386990196008c0be857307e201943e0843b0aa644848ce875b116216e422e82df1ed645f4a2088f888fb3dec065802302f63e3c23e8f6a9f1f02040419109066246027bdc02305460a9c88d930521e93dae0d980dd0076016c9814e9f8f1e01b2731c18701ba01943e0806900ce016c7939033207a3f4c82381b3088e10ec224904b1c32020c22c90390d620a8c9804d93854e2332434c4f90a56147c29b8909121a247c24b870909be21a46c9491388fe244a71bc06700ca052a669ccd323050e6e1cd81b300ce06d480c8065289638862e5814c87370f5c06680c10736124a70ad3dd0d6121960ca929d19750e6e432839a9bf7175c710486583460f1c06e803b20561f7223dc0c106da0ae21cdc5af034603740ef80cb030a008c1e381a307363c9c0be856f032a3d6c1eb847b087e3dac1fa83f71ee23dec7b9447b80ce01943e0875b0bb605321cdc0650f8215e403380651c4205320d1c0650f820f1c0338eab1c6e04041cd81a31dae219473181b3024a4c5c3ee847b1c2a3b542eb8e9f01ae37ea74fc5d70b5e01940338e3703661f040ef81951bf738846fd4e158b5e01940338e370366040409293170fba1f1c41087c101960304011801701ca077c0c28195030e37ec72680a702fa15e434c853d0eb6173476c845d0b2d11ee03280671c6e0f1c755839b10ca398c0d98101024a4c5c3ee83d727823b54072847f03be06140ca8dfb01ca01940338e3703660404092922f00d239f4060805b002e029c137847b1d220a3423f847d1d3e23e4151835888f7039403280671c6e06cc0808125262e1f743df935900d239f4065802301020a9c104816504ba11ec18f81df02f6061c7264cbb832a32ea704c08104121dc2666c0411977035c048486580ca068c0a38ed6834701941eb80cb018213e40d184b50a0e12e42858ec710ca32ec666857903fa0c745034ccd924201943e0875b06de48642ea876525ca27c2432c3d7034612d403284b91d8e2484285850700ce38dc080858110ca06b427c80650f821d6c666858325ca07c4a034ccd80ca3b642ea940b140d21961eb80170b02248403480651cfa019c71b87c1087611040528ed31daa020c22c8e191d3e0a8c0738165036606dc731937b1c99068e032806709f2032c01186e910ca37ec0d18e4d02fa06840a641a380ca019c71b86e910ca37ec27c81010f8203340608017036e04943df92e10346029c34c8cbb199a382470a89cd13be13340b0843b1da64dfc3ad8ed90baa488270ac69900ce13d43ad836f0baa4862704c0650886111c76a83ed1d8d33364869157121132ee032806709f205320d1c06500ce38dc08081b7024a1efc95892e110ca37ec27c8185023605ac0248ec708763b4c2a28ed9029a112403287c1019a032c0d1875b0baa16a2432c06500ce38dc08088651c9a06dc65d8ccc90cb010403280671c6e0404065802302fa49dc0c2811b0f661edc97c879f024a3ae405481b30662023c7318e9104de09d498c8e9e8dd313e40338dc7139a13d42c18599047a136e4e9850d13b50e6e03280671c6e0f5c26786e91c2a3b541cd8ed709a60fb476c8ec709b62192666c041031e046a47dc7b70f9921962bc80650f820334065875b1c12248226dc06700ca17540a6439b89f201943748eab0a5614dc0a384db0af20e6a26dc3c700ca3aac3748e15028e3b5473180e500ce38dc0d985af00b6173476c84db10ca077c3ee931703060b7c47d48658dd21da40328e151daa33341e380c10332065c43282bf1d3d23eea208eb890cb1b24363938087370f1c03286e91cc638543e083d70182005c2f3875b0b063e3c49086511d8e0e6c0c281951bf61a64053439b878e01240328e151daa03940338e3703661ba42d7810100d239f4666805b03be1f743db93170236060c24b839b05c20b8c26f886510d21f14464820b0e5a23ec3ba4f99832a33ba7c7c0651db6198c4aa4e1580ca019c3748f8f1cc638540a64ce78082035c6734e15878e019475580650b963b642ed857900ce38dc0d980691cfa1f0475c8d411d3e038c710875b1bf6010470a4f9380ca3e46033814c9f1f01940338e370ba6177476c84d31dad1ba61eb80cd0182124c3744f8d8c42382e37b84ca8dd3019475580671c6e) (ReplayFast.packedGroup 6 0x4fec049475180ca019c71881010196030425a811b030a14ac0fe83671d4d186e0d18065001e127c75783d920023aa230cc06500ce38c40348e770546039c80081648b1338dc0d18065001e127c75783e30b123ac22fcce3703460194007849f1d5e0f8c75883c700ce38c408082270b133acc2e7837188fe08f47e38a068477010403e8101036632ec06b879f0f364c5c3ba87d10476048a149d3170249068e0d180dd01be035400783e500ca09a41eb8293222a3d34183906a8527068c06e80d5001e0f7c1f483d7019a0304149849306e211043d7915286e33cb42ee8f5e8527003c1f2944f034603547ae80dd1f76019413480c1057e0af41b88293287d068e1e3803b034601b21ffc43f019a030468d8493087a35c20d1c00f07d60f941e3803b00d2019c02d80250f224d9c0d1914f21a2400c8b68101085e11048b38f61070a024c704826f04ce44020d1c78f25f21e4400783e5078e019c0d18e37093e3ac47fe8101228a16241ff85cf044e45aa1ffc3c7001e0f949b3803b0196008c21c843708763d740488185031e486481f836907fd16261e3800f07ca019c7fe810100d2432c3c892b10f1e00ec1eb916501060e1498d84bf2151127e71b83d7019a03046a5847d80ca019c0a8439b8bb6175c3ad42278376075626c812483471e3c97c800f07ca0f7c1f483c700ce454c8a88ff90202068c2ee8e1320f2136445a41a3801e0f7c1f2944b22a1003e1eb80cd0182068c00781d5044e0e6ca11847c8737089c0d181d5001e0f5c06680c1073645841fe847d9a96456a1ffd32b02f50e6e11383c700ce07547fd81010346003c01d83d71c22456c070839b0f1e1ecca0d84bf214d0e6e0ea81a300ce3fec1eb800f044e38448ad80e10736173c8af81bb08ba450423e83ff222511f603490c700b60a8ca1d43ff81820d9c15f439b83aa0f5c00782271c22456c131c47f1281089e03381d500ca05420eac00f03460f5c1b5826308fa075489583fb073644a20eac47d07ae098c00783c7034600ec03287c1004e005c24f810107fe0754183861b05461ac43c7879125c64ac43f184bf0c320804120862b0b120efc30282268b130ee433743ff893e037c065806900b617e42e38751085e1e2c1ff90e723520a8c358878f0f224d9c8c48365255a16248d9478b81be032c034805b21ca46148d382a30d620d943c7879126ce4ab42c491ae8ea33dcc1ff8f708bf3127c08080df00760f5c1cd861b0d621e449b392b1097e17e47b783fb1ee10e6e21f839a8bf300940488093031e388c1378275215a40bc90690a08b1306ec98744bf92a212d408e449f81be00ec03287c107ae019c00b8025202e0fec1ff901500da406c3c89367060e3c74049826f04fe383c7ef4307819a0c1a23ec147001d0fde13f808e84c7003c0d18263028e46c2131c00f03460fdc0a3826287ef0dac1eb8025028e350ca2585d90ba6133497283f7088a1a5434c826708fa259424f896d12c20e7427e919a893f426c27e910d1ee111f618c8e1e87ef0f5c1cdc0cd0182124c03287c124010dae1b593ca85c70b8c1f883f723590b8e8cc83fd233d098e13183fb07ea4662131d19b07e246aa0eac5c7088246c2007c1a3078e003c83d81d520de098c1c5829300ca1f0470c8443088e0b8a1c5c0c10579098e01d8f3101aa098c1cd879f011e09bc060838a87373cc406a803b20550b8e84583f12125098e79881851e4e421c01180cb02f60c7c0608363260a419c9fd806920c2082415380d50f4609720eac3c7001e01a483081a30196008c35882a30f1e1fcc84381d5030a098c7988f27260a05ec833831f2509098e1e381a3001e41ec0ea818500d24184358878f210e1e5c40592e30546037c1eb80c1002e029c13782b506aa098c84b83fd07ee424c220908a84c701a4830806500ce098c82b828f20ce05349aa87352861098e0658fca83ab019c7ed810100d21d44830400f878e068c01d83d700d2019c06e839b03aa0b8c13180b703663fec7f390151fde0fc41fd83fd08fe1ac4803901720361e3c3c887950e6a4b8c95887e30fbe078c23e84b50236003c082823f0f1614ac503447d80ce01a47f38027002e25441df8fdf0c0a0804158822484c7068c1e380dd00760f5c034806708fa438c80a912902021ac4151878f19ba4be42d788b5097e46ac478826288fb068c1e380dd007611fc66e42e39c6e11f423f81a307fa0fec17181d5078e037401d83d7093e04040d98c66893f01943e08067202e406c39a85811a9111f6171839b22b617e4060920705710b8e0ea839b03460f1c033806502960534171847d202a413424f8169063e16242fcc3632305162603390150076032c02d85890f1e4be466981828b13019c80a80dd01960304a0d90b105720a441378f6f011e237c8c1449f820200ec67e447d83460f1c06e803b122616bc43481b519b90b8e0d183c707ae0b8c1fe80cb004605f4a2280650f8246242b9841d8e6a3522171c023019605ec18f88ef00d2438c17182a723064c1488542e380ce405403490e301ba00ec0608263283642c4171838b862e0ae2171c26f05220a2c7b792bf2215098e0d9810101ba00ec02d878f0f221e5497c87d125621f7c45a811b03be133c25a85af0b1208f429d41d58736068c1e380dd019603040348023002e06140ca818703aa)))) (q (q (ReplayFast.packedGroup 6 0xfac03885d52346112489a829108f51df60d980dd02021ac4151878f253e4be497188b507920f146b445d5836603741eb83df07ca01c4080805b0e6a17546a491230d620a8c3c7929f11e24d1497c83c51169175606e83d70076040425f85950ba9179e1eb83df07ca0fac01d8071020201a43be85e71eda3d147bb84bf0e6a16543ca8d490d623d4a2f3c0dd0076179c036477d81ba0fac1f2803b020201a402d87890efa43bc1e190b68f1303741f280cd01963ceca0d878f25f2089c45a94371ee91df639a80dd07ae00ec080819500da1e3c3c892f9256222d408d84cf0e6712d429d464d9a9242922f3c195007604049f443c380fa0f0a261c3d707be0f941f5803b020201a402d8fb320c642742618f3300fa03542f09059078708041e1941b07824a522f0c0d50076005c012861f097e08dc3db826f0f3e2292261c06920c600ec03884c320b212fc22485951c321e543589070898701a4831803b00e2016c10084490876386484c907101060e1494a86b08787080403e80d528361e3c97c92e3263604941e180b704810dae1e3800f03460c1c16083eb07ca0f7c01d814702020f5c034805b06d63ecc831909d0986111c4a88f3320b210dc03e80d5283608049b9909886d7003c18383c702020f5c1b584c30bc2089c45a823d2891178606e803b245e17563ca806c86d7157c00783eb07ca0f7c18384f903460f1c1eb80cb0046468c39a85810ae615f40be853b2092133c6198187123e242439684990f110b062bc85370a5616bc1eb83df07ca0fac038814706d60c5c2ea82c10bb2468a160c3e507d601c40608069002e1764877909d0bc206140ca8f770876029c16091b7051a42dc04184611b26443a2f0c1b301ba00ec66e45d987ae35222eac03b018201a4013801720e244d489190c101ba06cc1df89510c0a4294a0d820119ba1e440c281950fc63d4c46b822486d7037c29583eb07ca0f7c01d807102020f5c036878f25f2089c1b591a3237e127e49084da86d7037c01d806d0f224ac43c7851f0a560f941ef814702020f5c034805b06d612fc478893b21b642341e282a328510dae06f803b00da1e3c97192f9020201a41b583e507be436c84690af0546127a1b5c10101be00ec036878f25f2089c1f2807107ae01a4490836b09b643b21b5c22707ca01c41b584db8b9a1d6a24fc8b504020f24120436b8bce38748c688b105be5102183c3c70202068c00783d700d2019c032830707d200ec1ef83e5093e136c98890eb23420534998836b2262037c35882a30f224ac425f90b50c9a347a26dc06700ca053426d849f0ba64b94183800f07be0fa49c991a489b7127c2ec85e1224e0c1a24fc00f0346127c2ea858309b24b9426d45d5893e08f44aa449f87ae03340608493093d16261138fc6893f0c1c00783eb07ca0f7c1f483d700ce4c448d0849f09ea160c2e1895112821cb446488cb111620b42c445c380ce13d406680cb0e65127e007830707ca0fa41ef91a126220fac1eb80cd0196127c26c84dd23721c9c2d288c91196371c445882d12a225042c4c5c30b7e1d2c2b4877c893f0f1c183800f07d60f9401d83e90202019c03289e30e5a053446481d31116170c2e282270ace15a467287be860f003c18384d50b12127c4f1850d0ba91cce6e385a88bab136c0d14589801e0c1c1ed83e100ca1624765931109aa0f5c39985d5127601a40328e81019a009c00b92d9077e199435d93ff1dd517562bc80650fce019c4f8814d09ea4b642ea879c8e67003c18383db07c201942c48ecb0af20f1c1f384d500ce142c374873309ea1d462c18fc68e67032c060806700ca008c00b89cd13be05340f884c7121a05f49b28e51251a37fc21d80a71dbe15148f585d51dcd1626183800f07ce13540d18f9303a616242e9933103e24b944d7890d068a0c6c4f8861b86ba209c2fcc8c32759162624f89e30a1a136e18d89f0893f019c27a91570b0608f426d85070a16281a183c06700ca05340d1800f078e01941838ee507b2116c76687510bf2162424f810100ca016c3bd807d0106380421d8ee08b130194073861a893f0f5c032800f060e3b941ec8ecd0f1615e406680cb0376505c2c4849e8bf301940d185f901961cca3c5c0cb00ca068c75f85f91a12068c18380651dca11fc186898a8ea301a40328e830546186e9048ea48bf301941b28ebe860f068c18b80c1078e003c2fc80650202032c0fe8185060e3804020861b099e1d443df9367012e024413780d905723a923a8c0650196049c399cd091d7d186e032800f019603041e385f903fa03341838e01030a186c2d58eec8c370f1c0208101001e32e41134619911620aa183c0650fd60f5c18345f98202032c03280230b5e174c9728eed0376119c26c82270f8e07c4410890d0b2e14f40be8e53031e151470084351dc116264908dc71b5616b224fc00f00ca3b9445c931119ae1fac0d1875b1c321ccc2ea8ea525ca3bb426c8fc913e1068e00783c700ce019400b8025034638c4080849f1d5e0f6422d8ef11d5216240dd84d90c323a642fc8041008e37d4a238e6e8bf3186c03281a307ae0f1c0338e310202127c7588eaf001e116c1ec8ea90b1206ec26c86191d3217e43df92b126ce38dc77880691cee09a4060805b0ea224844a88e6f04021dc41c28ead086e10ec6918df501b6) (q (ReplayFast.packedGroup 6 0x56c0dd81b71cd2390c2a981ad02f9056e020806500d23964151810107ae016c160815b256209fc25f8e56871705a421d8307085e08140d18147078e040400780cb00d2019402d80230366060c6ff8df11be6116c072847f054611141ff84d903be380c0c28ded05d3154c0be4183836608141e38101001e01a4032805b0082065406b8ccd1f324d9c23f82c11d020a8c7514169860e060c174816886d713dc29d42e987ae10cc01380cd1bca03041cd849282d3003c183820503060ba41c581a3028e0f1c0b4836b08c2019472f80651d3601a40328e790202033406582a3088a133c26c93ed08f7172c2d5436b80ca3aea0b4c00f060e08140c182e90716068c0a383c7020201a4032805b004a0dac7328e7f1d923a840d9837f0092038c15182c125c24d9c3b88e0904023a4c738847b241a09ac727831f030e05a223dc26f051e35446fe44458366038c0b2436b801e068c1e28307040a060c1c583c707ae0334060836b09260f14174814700ca175c2e585db0a6e11140d981bb1cd111163ad838508c20f5c03280251a7a099c22283dd08f6387c735447b80d2019423d8e0d1d0d11ee1c2846100ca016c11d8e8b1c061364336444580d2019402d8e7b1cc208ec6fc43c581964e0c03942e9819a0194013808305d237943e442e985d20dae1eb80cd018237ec24942e9810601f41eb80cd018201943d68dfd086210cc695849285831efc1e293ea8307003c10282c100ca0e2c70b82a3060e068c0a38f8701c606cc1e3810100b6060c174847f03c20ffc18b88f285d30b0415181471f0e038c0328ecb00920dfc7bf81471f0e0b0475e831703660404032805b11e60ffc0f081dd0b5e11ec1748e951c124faa0c1c065040a003c066818308d2116c35c8eea83070194102838b001e385c18381a3028e3e1c1aa84451d3a0b0415180e303660f1c06580c100b6008c00b836b07b211fc75b818303be06140c380a71c9609bc0bd9305063e3a3c104825d0ff24c8a0c1c1b30202019402d87dd07fe4c5c040807f03063a3c72584c385be484a1b5c1471f0e0b0415180e31efe1cd40d9810107ae019402d8ecb1d7a0dfc02488f107fe4fac7048e9508f6077c2d7836a88f701940118185030e4c14728436b820205943e884cf0f660daa222c00f040a0b04032838b1c2e0a8c18381a3028e3e1c07181b31efe0f1c080805b00fa06541ff81df03ba16bc23f83551d963af41bf823b05d301943f380cd019611a42338eeb1dce20c41a8863d0c760ba42d584e30df90ffe3ee87d9262e1f441e2c3c502490e2e10283070346051c00783c707ae01941038f871efe06cc39a945107164f2ca29826f06aa0a4474e80410787065406b87da86db0d8c1a842c180d201947be8e7a840f0f5c06680c109260e2c2eb85db0d323f0a0e8c1d1019a03041b64205860e068c0a3800f078e0f5c06680c100e20f7c1608205078611041ff906d088a081c70c43ff80d2110482f8101019a0304358878f25f2089c703908e87870814160800f07d60f7c1e3803b00e20c1c0d1814702020f5c03483c320ca417c79485e101aa413c1ff909520b50f0e10282c1001e0fac1ef8071060e068c0a383d7019a03041e1847b21220db639a8d1b28a2124c2eb836c88f701c421f843d1c310f0e10282c1060e068c0a3800f078e11ec1e180d501be3caa1e1c3d7028e040406680c107861ac43c792f9044e130c7038f3489871ac43c893670076130c04943c387d600ec08083d700b63cac83a83c30bc2414a261c26f02021ac43c892b126ce0fac01d83d700b6008c01283c3012209d40c2818f098612fc8169089241a41a2261d05520a24c14812447b840a003c1f583df078e0c1c0d181470202424483687350d621e3c97c858912a90816160830707ae03340608205040f175c24942058582003c1f583df078e0c1c0d183d7019a030402d82050efa124c0d980dd007604042d785cb0bb614ac23d82071f32130c1138f671a823d52261c0dd01824c5c91787dd0f2a0784a0d8355057e3d5c4a88f38840f06cc0808207262e1f740ef81e1032a0d5468d8f4e88f716bc0d980dd00e2030400b8441040e4c5c91787dd0f2a077c0f0941b030a0d5405382bf197e428a103c2271f2908160d980dd0582003c1f583df078e00ec183810107ae01a49e085cb0bb614ac28f8537040a081c113844121b9081e2d780dd00e203040348017262e1f740ef8185014e111422090df197e514a102c3070b9616bc0d983c70202003c03482051e7e43740ca8d13044d081618385cb0b5e06cc27c83c70202003c1eb806900b610bc23d84c312a23e646768f431e8e3cdc230838509b2089c4f887bf0f8e1cb49a18771108a230420f8207040a22f42a087070f89130e0808f4921e232ec6ab822688f701f40418f4286d71ccc08d42c1801e0f1c01d83070346051c160836b098603742f3847b00da0f941ef806921b6040406680cb0f1e4be44178227116a43b426783c1078a10ec2d290e90a7a107a23dc0dd07ae0f7c1f2807100b61df423d85d50e6a19343c48d4922451936038941b0c991e2602d877d07ca00ec03881010f1e4be445a83c1089210ec70c912f214a020c98d45d581ba0fac1f283df0076040402d91a3216e01b4100878f0f224be421d88b5236e0f04041877088f7016c3be83df07ca) (ReplayFast.packedGroup 6 0x18c26881b90f064ed20b1c16313a6140c4e641638a1213fc4f140158c6a4eca007c0cd0182019c1eb800f002a058c0c183e907ca407c2498163002a003c0338065029a060c1f4806707ca407c1ef900d087e01943d892008307019c03287b11c7a0f841ed8e3b1c6a10bc21f8e39289615e40c192e51c7e13440d18dcb13e1068e03380651c7a032c011850b0dd2277c0a6854503e205f4712418380ce01943d885c882c7019c03280150346003c0f181630306051c713418387ae0334060849307ca019c0a38fdc82c7078c0338065002a1ec40d1800f078e0f5c034826300760f7c1f283eb0582058c9e08fe920463c7c39a8d49197638547f8416387ae019c03287b100d2016c3ac87570ae64f940c1843d08623f948088f1b1fa240240e8807d08c2058c7f641838afa0f5c034806704163fa48118f1f1faa10dc4a8807d1976040c80e81831fc10b0616084470886082a160c3d7019a030424980dd07ca019c03287b1019a032c034805b04163fa4224843b1c3240747f8808308c20e1415186b10f1e20bc3e8841f036a14f42d49020850f16040d6426380ca005403381e32896098c71d423b832a0fda0f1c015001e0f1c0f1823b07be00ec2eb85cb0bb617742d7806700ca1ec43ad8dfb087e3f648078f1b01ba06d47cc423b83c6019c03280150f62068c007839b087e39020f1c3c7001e068c00a820b0476019c0328e3b10be1cd41eb85790b5e019c03287b1004e005c0a3852b0a3e389c1df89510c0a38a40f185d91c5d078e032806700d238ac10082a3050e019403380691c56080402380e50182005c3cd87d90fc232ec1128deb04de0ac4053818503c50a1e9718241079224ea11dc3d7001e0054105857900ce01943d881a3078e01a40138017004a00ec1f283eb20463fa439a81471fba037429583bf12a218147f0820128361e443f1822504de35247f8827104ce3faa105c0671ef20f7c1f2900a840f15f42654205824a1efc958811c8333158c24c84ba82d301047cc415b84024ef203dc7350ce5005618383c70346003c0328147040a05a40ad83c5040e0054046807b0eb21d5c2bc857327ca16046f6891283071e6c1c2931a80f70f1c00783070346051c102815b02d2081c00a807b011a01f423c83c507ae107410581830331082e490845083330f1c00781a3060e08140b4815b040e14ac28c838a80f70f8c034806500b60bfc11d8e86802b003c1e381a3060e08140b4815b040e0f8c22d8479078a0f5c0a3806900ca00542408e7f1be23a1c23f8083088e1cd403d8d491ce901ee0328069028e39640d98101004601ec0928165262e3f143ee8e7903be06140c393051c8901ee1eb844700ca01a406680cb099e136474284390b5500561e3800f03460c1c102816902b6081c1e283d7028e0404032805b06e214ac2bc89210332399417f801501060e144a88e190792395c72e804704020a8c03d419987ae05a418383710a560f1c00781a3040a056c10389210af214dc28f85af07c6116c1e284f90202019425f83c90782136426e84d7050e15040cc808309b63b8a0ccc0e50366116c080806500b64eac16083ff0ef64aa49a181e103be0b8436486c706ae061c0cc93bd26aa082c2c48cd123e1162620f84210a9221d43414541878e003c0d18307040a05a40ad820701ca06cc22d83c50202016c2a0808305820ffc9a181e103be107c1a2818703320d6c43c85488a83019470c8ea0850f003c1e38101060e13e40d1820502d2056c103845b07c60dc428f853707ae14ac25f84d709ba24842bc8399028e0a8c15582a7001e0f8c0d183c5078e15044ed82870d122842143c6cf11521ff42a7923f0e960664143891f240e25ca2a0c7271182231c465854f0f0e20b436787490e8e0d6c25d8d71135912fe07281b30b5e23dc4f884bf02490dc600783c703460c1c102816902b6081c1f1845b028e13e40808371099e146429280150366039423f812511f2281c25fd31702ca1f7415181e103be0d1424fc7850e5900561eb845b02020334032805b1cca0bfc041838512a2395c0238201002a211498a83d5282a39b21c5c47f060e068c0a38205001e019406680cb13c6136447a4371878e003c0d18307040a05a40ad820708fe278c26c800f078e068c183820502d2056c10383e306e1081e0a3806900ca016c1c582071d0208ec73342078716051c1038041020201a4032849f10ca396224fc08d07ae019402d823b1cba399498682a3070a127c0dd8e690b964f0224fc05b04760104046807d0202019401182c126ce382472f80911cb606149828dec8477010403e81010366035c11d8cba8717051c08080cd019601a4032805b071611046fe8def1be2020c23083850366081c6f980e30546111416084cf09b24d0c701841f0b9614f42d2438b878a0f5c0a3810100d2019476f8e811cce37fc23083850366111c1c58ea3093e04943e3884507aa18c420e8ee8893f01941e284cf09b23b9ca168447087314ac24f438b87ae111c0d980651dbe118404180691d02040402d80e3054611143bd84cf09b20b7c7738ebd285a14aca20879c82b705a401380cd1bca068c21b84391c32056a11dc79f26ce4c5c160812501760f0411d415b91e205a421d8437060e10bc10281a3028e003c1e380cb00ca008c1c58e671cba37bc22d82ff01ce))) (q (ReplayFast.packedGroup 6 0x18e273cc1571cf13c763b68833074118962fd862493c71c244f14f1b8932478a778c5fb24853bbe24c935a9ddb1c2c3838baa97872f0c2838ba0993b159c2b18c9c982330442868c009dcf2e9c2858b9a9d1f01340a54c91818e3a3a631c4730b552596042808b017e03249b14879810e008475e450198c621e44b2850098c7318c7738c909dd715846394c6398c631ec2828c389dcf13fc2858c4299fb158467e4c9198b213f4648450198d6140461f4cfda7b2161467e4ee18dfe4e9276fc1c1034d3b2607682bc9d7f1bec92b4ebd866e0ce404482d09d6f021c044833885a30b4416980349a4f021c69341ed83da06b4074814c97232e443368b8e97131c2c3848b889d67031415e4d399a72114a758c69f28713a962c28cfd23953a8e35692fe9d431a243488b689cdf1a247374e9d8afe14bc2664e998e0a1a8c32c92469d2b4f7c3af4e8f839e49324c4c69513113a2e34a8e188a9b055c2a64e878d3e1a04740c6db0ebd39e60e981a69ceb14e490e4e71a70e105a737c69116ed39b62b3856118e139ae32e866318b539a6348868f16e1399e2c393609ccb15a42b08a8e9cc72a6c3498a349cc3161c9324e5f994615846554e5d8b22161c6484e5b84ce0cea72cc51909d9395e5df85611771394e330850d1c82184a728c5611441297652d856114b9393e9d8872a9c870e642654e41a3da1c9a71ec265053938ee38f86fc9c6b1a2c3468a329c1f1a2c7074e2f86ba4f6c9324e2ba39e23e445f85b312a131b63568f83254a4bfa53aca750ac2159453b4a7598da15a453a4e2986a20cd2672cce509d9389e34592e92565388e3498846951315ac5444e1f8492193a304c60923e138762b1856719352a262b185671511386e124864a9c331d0c8fa4e1780ae0efa70ac70506864e92709c343116538462848bbe9c1f1a345a44e0d803a0922704c58b0eb9380e2b38a449c0317bc383939a9b2b18a431183bd1b2937fe0ec83609bfb4f7c66b4dfb8b164d826e8c7031ba136b63838dac9bf31a6c66b4df583f617922ecc5750bb137ce27f8509191937c60ec88d89bdf0ab414c4deda3da1cb26d6c6550e51368629184ec9b370e444754d938be21a2c6c2d22b0c2535d62f8868b267135a638c864e9aaf1c7c3274d519936140c6454d4982c229b26a1c70f0b224d8269ccddf08da1152695c0cf06a1348e2e092450e4d347e32e865f18c134562be83bb0995342e3828d729a1314342828c8e9393003c4e447fd8e121ff267ec8711b41274e34789d299f31424669872c99db4f3c3b04ce58dee191266ec39908f21dfa66bc7110ebd334e2c088c11192153c4458d8499a31c7c276489790c2225a666d1f31add175638385d50cd9262e32c898b198317e44724cbf895e00d265dc5090a16315a633c6f70dd613b24c4c3b3131130d6351865924fd30ce0e2810b02f92fd6328872c942303e424949e389fe4e924efc8c10e51274e32e8900937f19942fd8972935f4a8c4d6c8a90d99262e38686a30eb925ce38c864492db07a46f349658a06143461a4963893240d21e2c4af0df90f061e083c492c332bc2c38ca692b3161c86b4951a3b24992490c5912291247e3458c2892271714922872c92130e7491f49078d3e49fa482c50709f6312247ccd81239d08ce1de82330c4d23de42388c1275923d602f921691e71a3c3a648d79142184a45ec5070a12317245dc14f0812052a45cc00f120d22ae00789b4914b1404634489f842a09b243cc5070a1213ec6254875837a07f2434c69f2599217e34585f11b5920ae38293a490431a3c65947fd8a064e923fcc0e117d11e36388878c8fdf035c69c411d809204720c1c467030508ee071823a82d3035c0b446378e1a18da0afc0e102bd1fae06e81de8fcf0384960412b837604aa20ec47908390c1e04283068087010c71147e180c238223edc3eb1c351f6634f889e8f9315e44b147bd83724dfa3dcc03d26151ec623493128f5f036c04847ad83864c7a3d5c0fb05791e8e0208d508f3b036c68a478b80c622f23c4c03911750bde22c82f68417072410542e983920ba22e1d2d90b851e0e0208cba8eff1604a19477d8e362562399c68b25a91ba618e89048cdb1a247c1464d8ca64bb231ec567239918ee2ba8d9a8c07070c68545a781aa2292013c743004a09b401180cb24f24c1c03380650f621eac08487c1004e1d040668ddf0f9211843de80690f720a8c2d387ef0b5a133c0db807326d633045fa83528bcf1d947c4404d809a4d222f0c7432731177631a84be8bb305dc2ab86fb0675175e29184f4823b12e408e45d59aea1caa2e3c6f90c95162606f84be860b1bec1824541820200ec45a92b900dd1376164833689b70dfc1e844d788ea1af225fc9bf0efd12ee23b81cf0b51091e10482468903459c8bd867d2201110e2bb84c6887303ec07b85e28717197c1c544378cbe196c3318cb0883b0f9417143ff95e20fe632c8aec87830f0445c43f781e60afa1e3c33b051648f21e2c3c11dd20fe477743c1a3be171a1cacaeb0717198c59142c180720b021b8c68f0c2e22ac367430780ca03a491342ff894a155a17ec60300690bde1c0841e85c30cec1a942c181aa4ad4036426385da35b2105c4732869078e18d873883a3022c03382fd05ee086437e83950069068e0e5835082db4fcc0b6418380fe) (q (ReplayFast.packedGroup 6 0x3fd426c912c9b97003c49a4d8b8e0a3d2a6bfc061287935468a285bd20ed342e82082db059600d2616c33d11f107960d681ab03ca49da60bc72324dd2f0e0528d7e975b2f0c5d64c119822303460b850718593046608850b0a12301a660c1f10bc532c62a7923e994715ec6e546b38e0a1aca64ac6650e32192a649c1c30b5532462c08d3c98cb1d5c0d34c638aea1552618c10d09e5304e6609438981f30042828c0e979312642b18760978f488c0d34bb58af63762342c2530d090b0613f82c08d0b106c3424b6581860d425afc5f10d012d66164925724160b2416d923d02de3ccc1078e2896131a7c965872c935b1c044e9485f912226b23fec4990ac615ec0ab85491ade160c20d85e3034211323b0cf3511011b5e34f82b11d291ace3878711176918ee38c87650a6649ca247c0c50b5909ce34f8272890f4d7ca21415989160562177c48f090e0342144c8bf23b2377213ec27d1d162c5c13e8e8b05120bbc31d8ca124be32cc16482db247a055c439925b192518ee2bf84a502ee2c242ad42ef9d16497c13e8289196631f47a78d8f19410a26164925705920bbc144925b04fa3a2c31d8f6685130a2492d82ee85130bbc144827d1d1618ec3b0868d24161acc36b8c628ec32d646c78b648daf1c2c37f93a50a12217a31dc74302ee12ac31d8e5b06761c8c10e42efa4160bba359cc311eae0d0c6c78b5885df0a2413e8e8b0d660bbc36b874b1cae15846118bc919111b5e35982ef051209f474582db247a055c5e386d70d1a2d7c3b08b648daf1ff464486d717651ace144827d1d163194359874b0ace304c7158ba88d673a2c13e82890d661a345ac8d8f1ea62d92359ce8b04fa0a2463286ff1ea6318c385872b274a22fc3598f5698cb37cc2818c6498c72ea46c78bb89863304c6c78c228ffb1bfc3fe4bc79eae21cc60e834316bd0a2613e925f1d160b2416d923d02ee397c651815716e61a3414483430dae482c5e346d78b0e1c4493288e326c221c436b91e284fb0b2413e4bc98a0638aa584c57f099610ec0d5488d8e3e1bf417ec60105f90bbe252817705de223213ec27d16122c6a5dec177066d2c262f8868b16121c1416d82210cba47ba5ddc5911b152e4e1d584ca85df48f419b8c910c760bbc16b4b6b806608da584d25f04fa2c722c9c59309c12a96372854893fb37b430949518ace2bd2470d3a31a16239231dc1770c761684795488d894a318a13ec88d04fa238492b8950911b0b6418b89fd05b648f40ab8b6b10e6161c2b082210afe496c552888d16112b5e3458f7e911b1a4c4468ad696d727f416d923d02ee0884380920b24b62dac5b48c251776354434983431c564b4a439c50310e52dae92d8b6b0e121c2c5d74b6b8be21a2c7298e9d15cd27f616c831716d6497c16d8b2924be48f40ab85610e02496c4fe8ab0911b1c041a18e1310ba21dc44685490e6612547214b6b85b648f40bb925f162927f65708f5b161525467a98d8f13fa2da4349895093fb1a2c7a98d8f154e25462b385091ea6363c37f8e1515b1238692b8f531f0e09f456a8aa30686217c2b08af490bf1c1437f8e6715e9200e3b688e084fb0b2413e4289a4ae30c213ec28924be3a2c655827d1e8230c213ecc7f0e0632cc5b9868d0ace0d0c42388e31d4632c44018ca30d3e09f2401c17727463254255871f19210a2692f8b1d0592495c14446b38b0e25422c7c4ad0c0238ea144d25f0b1a482c144458d8d261a2c5bb428985923e3c92f8f4f05122dac59d858d1f310a2692f8f8f1e9e159c164870105122e4c5e48bbd1c2621dc777858d82ae3d32144cb291e9e159c38081851f3613746bd815704a61c447ca8343108e1d3443d885f26c236d47cc88e310062254041858f0b1a08844fe8cd705120a1439986b31f393e562f88c270b0e3e527cec0d9008a4d427cdc2c91b6a48f40b783509f33159c2c38eef24e249927c7cf411f1d3e5634f875d254a1a0a7c7d25f18f62d7460b83431f0e1c047a78c730ac2161c42388e324ca482c5d64d93a792120a13cc86f1e3509ce349870104e6211c4408d931152220c36782711ee109ce13988a911224a8c9d082791ee13e2641c839e9f0f1a4c3458b5a9eff1c9c8f693a09efb22449df93a09ef70d0c598497d92fa229a6fec69f1bf93de61ac887f0b2d1d86387849d0b224b143b04f778b224992050c0a1050d3dbe2b08f6e84fb1c0c13e48d784420b5a44dc5210e7909f62c38561113509ce2f886cf04e609f446b8f709cd31a247344f758a62131a7b9c69f056244f27b8c5f10d0532463a193251cb5318e2ba81771b46156c6488c629edf1c3c6fd4f6da4564aca7b3c5670ac231ba3e5c7cb0da13d9687b89ac9eb74f6443b8e129d3b0ec474e4f5798460d0c5b24f558e02364a44bc8970c2d3d4e0bb8f4c9ea303142d54e138d1a384a7a7c17705923d3691e82da9e97477439548298f0e20a2439c70910e53d2623b85a49e8f106c93d4f4585622b627a1cd8b0e593a2e7458f418592495a745d25f0ed63a2a79fc41b1add363e2c38d8e9e77106c1cc844a9e734ac441e48ad856222b279bc30f24d13cd643785489e67099c1a88d7a863b14e418e921e9e631a7c66b4f2b86a20cda794c2b10d9d3c9e0a381a69e3f0834325475d8d3e1c443ae4d01908e340244dc84711c61d8a31cc8c71136) (ReplayFast.packedGroup 6 0x22c769867d215e3b7218ec0871c9a0224748808b1da61f0406480c70ca21c6418d8ed8862b19444a589572162251432b80c7126e0c5475c831d06a142d613d85730b5142c60438e4d01123a440458ed30f820324063865121623b6639c87570eca1ae413d85591dba3b6433e89faa1630324015871d0d7a093473ecedd0c5e39f2857c0c90d71365634a8d94a15b1bbc16b4e0b8d2a18826d4c57d0772382c6d450a98cc21c248544839806212c46b088390aa942a67208fe094bb15a42b38a788bff29742b48565184108ae2ff822b1b5139967328a970aca326a853c6891dc142961a38569108d428e1469386a1431a3c6be509d8aa64882093c101024d426e34792ea90d74b6c43550998eee402a84bc1f50bc942569578610a127036ca0f900a9fab03847ea4f6d8d163db26c0c70b1b014246026814ca0030124800508f8e220d049c0508d9bba4d74a2c4def8c021bf22a8c33d230e0d6c1298dee87270cf48fc4299855a0a62179c3930aa2377a142c33f0509086637e864f04320bcc124508b8d2e08c4a2b508788ee4bea19bc1c9066d201e403941a8b27125c38793a30b1613ec2c950278a561332791c2c506453c8679090271e4541e634a86289f9302247e44f21832a3c8a743c195030e3c8236ad1410c62430a2eec4690bb91b4e06a806e8d031a24369889d0d023a1c36a935e8da7239c43d86d30ebd41d69339186a0e715f426650718e0615ac4234f2d88d23cb2837cf091dfe3c2c23482011e5b0dfc1ed88d49e473cb40c38f22a04f063c813506da0d22c8c3298b26a0d3197432c8b1e9d33271474c89ca932326440685067807a01ba832c039011d418608481248227071c19881129db33b642a28ed2a0bf085431f824aa0b708741354807900e0ad282cc7250ce5415e3ef81e0a0ab0e1423083cea0a71a443478b52a0a31c2c3848b96907307240bd47a590721e92827ca6b0b0e29a2826c7650bd5188e2fd86650c45412e10a8248a09335ac1e79047801a004c1c35041a6121aea1bcc3e106f137262c28dc88a3b1d9428e489b8e36226a470c50311c1361616486fc8db7197434787011afa1b6c6c2503d868a0d7281cc6fb0dde13c281ac59702d64b8443e50338d461964966485f8d3e217ca2c464da8864d74326502f8a6a3302816c30b24d140ae2b290298682211a812c30b1a390a662f88895113a0a6430950238e82494a4d7c9af0d0140863b285330e6d207640e8548a03f2bb434e8aee8b130a8c2c44773837a021c07c8772a03b06f40bd501b870a11840318083036e0e249f5824326b24d9c20f825d02c20252025c38100961de280cc1c125ad405e02e928ea02b495413550138076040c0c380dd02d63edc03750118376134c7a5500f88ce4ed2806c45b09aa4ed2180c0f500ca073c180500b88c20e141e65009820606c40b5500782160ba23dac03b0f690da61b4875aa0030dfc1ed84b9073d3f5e839906f09b23f5a17fc57105fd3d9623f868f1ec93fe6420922f02493f9e2b394111fce17127fac0671306175c4bc4fef858a4cda7f6c1d30299128608084a109c13fae8a6863522813fa6967806e9fcf0e6423c84149fcb0f7c8d14f75801e393e2c589b8992b159c2848e4e95130b141724299951208841298298940f17ec0348c9482c7133c0b189db09f6281a4b6c76712d908ee020823a82bf116c0af451d8e3614727abc5751ead32460528c9096bf1a2c5af4f718afe3dd2544c68b1ee129d65448a7484671a641194fe18d164aca6d4c6951b510c1e0e783068087036402147a381ae1e8a7cec56f1f393ece34b8fb29bab15c46ea4fdf8e3a475a7eec70128391dee02f877a9fb706c493148d380fe234a227c05f28b9113622787590899235631a88d500293f660d98f4a9fab0fc401f806e8fdb1fb43ca806d000a09027e9c15f07ca48bc45a801100064b1a711c7011c453f4638088469f9b0adc068451d8a3a1cda7e5c135059a0b627e4c0f927193f1611086169f8714ac2214d819b021ca27dfc1d90ad2170265dccbb187a143463c4fbd84da0a727ddc0850116114a682c4630a8a504a43cc0870112031c68288789f570b4401a8173095e3eaa391c72309e53ede97087909f6b07d46a74e578e42192a5d6ce5717593ece2ff822b0c453ec601a81731d793ebe25683969f5704b408a42cf859e305a7d1c23517f53e7e30f8396850b095c1424c0f981e13fc2858c029f3b16646f04f9b84e20d6a752c5611d493e661d784a709950f1638f83c49f2b43fc88b82751ebd2f8e0458be2866f073c19b4f8f82e606aa7b3c46f0b553d6e2b385c49eaf05d40d54f538dda192a7a7c27b0ab13a561a18e948f5f01143d74f4d838e49da5f1c38d006913962728bdb0a162f8a272c50909c93d2e08081249dcf19f412f4de59bca01ca72bcee70a1a395a79ac6f70ab5123e061848e8a874f343e2854306493cce0d081549ddf1364a0149018dfe2402745c33d06b9399e19e93969cbf10ac225417182e2155a72bcb95173614245d04bfb9c260b625f7cbfb0b162fba729c03b00dd38ee0d9816489cb14345ea44e3821e1bf21fec3e307fa3aaa109c4e309ca084a715d0290c4538565a88509169d384e16582cd006920ae37f882a96bb2d5c5b7850716b937ce6f9814b025e49da6f9c12d029537b62558c629bb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d3c2f085c90a2a13fc32e89ea8b93021c04585730ab2160c0428f8b0d2a3e847b584790ba61744307444d80422744226850b0cb226f44c489f6862b021c0458d610dee15643a087930ca20c5470582b907661a542e487c8862b0c7419e83148b5b16b4010460f810e022c2ad86f70dda008439280c90ca2056435c86450cc63a622f0c5e109fe14244f345e1939e140c4ea45c78cc600822d6c65d1401147624b84ff097913de34a84f68a2b008432e89d689ef15f41dc8fba889b008432e89f4867315dc2938dae863b008432e89b0862b008432e89a2862725d401042e3928a197401042e18a32455a14dc31b113509ee3808d7484b71a648fa42478d224b42038c65107d60b8a010c24712ae01c41708021018e096c1a7402185c201c438e8651061e008439c40718636031c170865106a2008439c871b063a031c06485ad06a224fc490893c804301c406480c7004202fc0458085005a006404480870eaa1d5c3b286b91d7a09ec15f8559053602fc15f8933125e1b9c49342e18ca20c4c3c9831712e227ca12cc0d52699091e12c82470ca2255c38e82e10eca4a0a170c6510e3a0ae43ab928285731a544b283b31f75096e044808719fd0966328831504b2096c7c5824684b702fc15c879313e5096612c825b0f26031c4f9834a84b7096401586510492031c04480870b8e0b8212cc247011602140448087089a0ce45098eb711fe26ac75c8e491d1a37dc75d8e9b1c66096412b825b01b2406a19cc247089a13dc28a80c90d7a00ac12683391cf9145606486bd141e1a7c76244f781921ae44df43398c620ce2226c9570c1e194428a877d0bc203240638021017e021400c808700f2264433d8539089a1cdc39f90af0a3a1c640a181a51e5e13dc48789110b22435a3bec5e10192031c0458085011200ac04387550eae1d9414d827b0d7215644df824d0dce25ac4b7895912d11b9e04482b1220e447c502858713f514563078eb70bc20324063808b010a022404389a70a2a1d543ab8765053609ec4d086b912b615644cf8f728a2b194428a460f9d6e183c4cb860f1f16257448589b28a2b02fc00c85148c1f02140448eb706521a5c14d4315817e008406380c913221ae43244247848e0c544ab45c78dde171a28ac0790a720c6c39f44f7810a021c0d28f251231114677e860f1e110c5605f801900f214e418d8314889b0324063808b010e0c7481087370eae3d3a18ec08b010e1bb43be856f0ab50c5604580850ca248e439f87550eae11447dd840512c9091e123894b0f260c7412383150ca218b44ab8313018e0d3c06486bb1d890c761238315067218c45078793018e0d4c18e433981921af4015824d011639fc044844d1d1218b4507431d8192022435e833906391136739867d1d110ce6746867d1d890c760458eba848f031c04480870672091c377872105c1091e28a844d048e047c19c862b062a031c0458089010e194485786450dee1be427b82e105be254c18e8ee309b224f218ec087063a19f477989731ca90c760448087063a391a28ac0c90116021c32885150aba1bb437b86b90c89145628a87410192031c045808717fd145604580870ca215bc2ad86ed0dee42bc32242478192031c04580870ca2091c22685150b5615bc2ad86ed0dee4e5432245158116021c9c4444d889a0c5406480c7005a006432885a90b5a147438f8515109a146c2e583bf0fb6272a28ac4a30a2a13ca226c3390192031c328844d09d2139c37385a90a3a21364268a0c93ff06240ef484d8ca2197c4e5884389161062373c08b010e3582226c0c9018e022c0148087026a16ac2d682f90ade3cd472b42478672022c04480870ca2091c7238e931c5a3a5c2a286e6848f113432883390dce031c04580290112021c1238ee310860d44170813524a21bec37784ed0b0e147c504484381160bb475646e7818e022c0148089010e1b9c1a882e1026a494437d855d13fd1b9e0648de4848f0c541c28461067218ac06380290dce210c20f884b26764db41ea83cf099e0f7409a82df05f2091c73d4843870a118431580c70052021c3288843026a21343f88845079e0f7472585451d9d210e1c284610c56031c044802b010e133c38f83d510864aa442682e10df2386a373c315070a118419c862b018e00a404480870dce37ac1eb83cf10864aa442682e1026a1bec3778da09bd70ce43158315018e00b401480190112021c1df8deb10864aa442682e1026a1bec3778e589bd70e14230862b0192031c014865107aa133c09a8de58e420be49fa484d85be0be41238e450a8a3a12373c38508c2031c01680290032107c425933b26da0f541e784cf07ae0f9c09a83bf05be0be49c782471d0614c44ff444d862a022c04280871c4a37ac71f8e390a8a119c0dc8385083e21343e793af1c090ce618a89570dce0ce42264bff8ae609ea28ec0c9018e16a428e85ac889b18ac04580871d7639242268e3312e63b0219cc089010e0ce447f444d8116021438c802d003219445ff87650c76492439b83bf0b9611325ffc08b019200b46f280c7010e42d24b9c1b7021213647fc878a8dcf1c6406480bf010a0064044802b0ca20c4c18787390eaa1ae415f897305361b9a3c9c089010e2ffa32bc78b0f261ef218ec10902563a5a18ac315063a195c50947c18916489232bc0891d22) (ReplayFast.packedGroup 6 0x37a446a8efb0c823bfc6718d1b1e060a8c07181ae9a37104406780c3057a346c2b6c56d092506be6a08f131a8a35d40d74d73839a3bda6a2c4671e1506be0e58de90c823bfc03081af06b248bc3788ef71a8a38146b9929a9c0b072c6f481af024a134c42641cb9e163c1c0e38ef900fe070477d80dd039e3c4c0e58ef72536190477f81af08ce13641138d7f1dde48bc78182a70f2a3c04a0d8efd05161eaa6fbc33d20e935d603f8d74843b08741364deb8f1e5082686cddf063e34326f2c0e301be1cfe77d88d51bd107560d781cb038e073c77b929b03aa3c4a320c641042f24fc10b46418c823bdc39f8da08c831f243204da19df6284e0e08f068e7f37a4509803d0e7d284e06e8a130d4a35d677c8d73838e3c1a320c21711aa19040a74d619dee072c7834d5d857a3c0a39fcefd0e7e3c126a5c4d91a8b3c4c6a0c1cf1e0d33fe26d8f08998b15dc2654bff881a352a509c2df042f085c12448f5889e23d4040800d1e020f543159328941f482c9434849a5f22122506d41b1df9282e16f824894130e1c500c7d1000a3a7a4fdc7c91bd102de1548f1705423c0c05b89f4934b072c09a48dd8c86412a466c8dd1e0d1f9e8258f00824713540918f110366051c77d46439e0a19061758f06801703dc0f340098012002c66244e383660bc205bc63f1e2a031406180bf016e37a407a89bf085b3c3c112c6cb1e0502de10182211e1618fc78a862b01a600f41f5806f1aba1e3c3c88f0d016e1f8c7818271044a1144365842f1e1d02de07d8f0f134a03dc77d80fb1e1e034c06280c325f24b6c01e862b0102338c78583e50fce22bc4ac84cf00221e543ef88cd016e0aa47838f170c82190c2718ef709b2048c78982df24c216ac1aa842c89c70be409a810d09c5233602e88cd0fa23bdc0d88ef91e0e0be491149f78d863c524fac0fb1e1e269478580f71df603cc6f481b30102017407d8f0f01a60f947e984d920ce3c4c3c787d1055220c478b49eb86aa2d9246ec36324c1201e1508271100e237412e4965899e13644b249e7837606d477b8efb026e25bc6f449d7a5b624bc3fa8f0b0c5618fc1e983eb1e29275678292fd1df9274667d8f06939f3c1478189cb9a823c1a4e2c019011602fc0108f0d1e2a01e42088f0f12ea3c2a4dfc06501e603424dec06b13450c0618089ab134626de09c8f049357050478249a785460a9c781934b1e0111ee238847a86033c1c1808f0a934b116c78549a382aa26861768f0693330e3c93a42f19e0a0bc477b4975932225d44cc8f0292eb03941c2845900ca03cc4ba8f13134206cc0d88f071dee3be409f80871e2233dc1bc8f1710aa4cec80583cf099e18d491182f91dfd2686079884d01ca11642de837910ae1f7c4cfd40103c125d607284590b72120c42a933b12e926664cc81b30de23bda4ccc99700c6020c22c80e50fa221443e480e508b20de4788499785420a8c1528f011dfe417c78b477d8546116c03180e708ee11d47898f0d01061df477d81b5268a4cec4ba899187c221324bad00b09b2134477b894b827e3c423bec08308b6018c4ab894b26764d140dd877c92e70f3c3188f1492df255c78180e7007a01bc3c792db12d23c5c23b84751e263c3480584d909a23bdc4b5c13b1e2125a63638f0292cf1b1c78b4965826a3bda14bc215041a0a5c4afc0f312bb3c1415f83631e0d085e106821705b5256e7808efd1e060a5c1388aaa8603119c1808f129297402c3be84d512952566070806e92af0f941f08de912970514788493f85e23c1249ece0d00f124ce9438efc925f0bac7824927913e0cc4424c8491df12486040917e92333c049098ef8922306bc0da81b31e263bdc23785cb09ce16aa487c08101063c04786846d2681242e12288d125c6000474f48d582863c12441c8010d8a3c52426cf110f93052478247c181ce0aac1f285dc8603118422d8f0d1e1e022c180477d826e3bda39fd2fd1e0d13ae78284e9827a05046f483e91e21098e39f81b1036a3be47898f07244613a42758ce304c64e4477f4263a446098c7808f0b027a37a40a08f1107d2133c04380670efa3c5c69d8cf68efb1df43d880071a891df6234820911a91cfe09c8efa8de304f478246e78c6a0dfc23483d4813302640d646bd8d7a3b341f291a08d7b0f641ef8ee48cf71424598460f9e42259a2f0c0dd03b905c62ba81708ba3160422545c986fe48ca2e3c509162d16b60b2844f0a2b00441e643358676071c19a41eb83d6178a226c5670ad2287218ec11102f50c4e1a2833d14990b8e5a7856b145d0ae61f283d91da10a16028807880430b8c0108285063a198c4c489c6850b3e2c7d084f7062600843318659089a0ae41428793133226244d242858ca2008433186590a2a088437f833f04ae220443d88830de20a1436286830dc64c9a28ac69520f2515c1d989c48573022c042855f0ac60ae434a87c1136d113601086590cc625bc4c4895e863b008432c8a0e86270c4c9c7893e862b0c3468e43138f26008406480c70116021c2268313127e15cc9a783150ab2160c2e485150b8e0c7450589370ba216b42458535069e1ae48c586c32325174637f85671f0221740ec8d731a4e1c2448745c98ae6172415c4313862624fc04580870ae615649a9858303f61da47d0860f02b211e43e4444d8042022c043844d0ae6)) (q (ReplayFast.packedGroup 6 0x8c014810f03663bec46a8d5b1bd21f04787405f80123c4c0958f0b00163bdc26a8f11099e08fc77f80091e26005477c80ff004600a402f81b302423bec46a85cf0b4a37a41b68f171e1a18d41c28d5b1e1e22bc420922f02463c1202fc4cf0c86002c77b865705be3c1c78584d51e22017c0589345253e1ef411f8eff002a3be40058ef700be02c40178921070e3c041008331241a484c77e92f504de0d549488f028f7b0f24a1089fa8caf133c0058ef7016203fc3bd864380123c4c00a8ef9004600a400f80831e1a11cc2a9848f01a1169623b87ac86db11cc84e412b804600a400f80d3039603442378f0e801300bc0048eff1416002477f8f0700163bdc0dd8f0b09b2005477c80b101fe04ac9be80811e020d66198889e825700bc095862b0495002600483591e0d002678585a51e2e18d40058ef70376136405880ff025600249be435986b23c0c00f82df06da3c122d2c00b1dee06ec78584d9016203fc3e9816505db005477c8031005e02040418f0105da3c321acc00b1dee06ec78584d9016203fc6f28165005e0204780835904d90f1e31a810e86b3005477c83311e0d0bb623a826d02f2377a087cd6b208e0f5200ac2ed1e06379408780150d723c5a176c0151e2e002c77b81b700fe3c2c05880ff004600a400f87d3021e034407d8f0f08b63c14777877b1e260b7c466410f802a3c5c0058ef7036e01fc785805f0162115c23a847708e20e247868f131e1e21141c284d905560f3200acf0b047e3bfc31a800b1dee03fc0118029003e0bb400a80d3039637940688f0f1e0611bc2368f071e0a3c4c786836317e2195a00acf0b08d208fc77f800b1dee06dc03f805f01624eac95483591e06043c00a8a011bd10d667828f07127a0bb67858469047e3bfc31a800b1dee06dc03f80b101fe0b7c3bd812b9e16002c77b80ff004600a400f80d303960344787846f08da3c4c0958f0c84c711bc2e585a4847f00bc783892f049107461988f0082cf01bc002823e82b70b7c126410f9bca18d40ad8efd0d8e220c787400b8052008c00f810f01a2059c77d92c304c63c5c005896882cf098c78b81d102163be40d882631e2e1a8c1e38eff00c2042c77c807f016200a4011801f021e034406983590f9e059c7868f0701fe00c446882df1a1a0d4a0b3cf0b04c63c5c1e38eff0c6a059a131c10f0d71059e0148023003e043c06880d3078e3bfc0858ef9016211840b381b11df623549618957097e37a20b3c4eb2091043e78582ed1e1e0f1c77f810f04c63c0422b806102163be403f80b10c863c5c23b84751e263c340dc854502cd190e104845702163be405880150c6a1fc44908845037221fc789838508e63c32176c10f04c63c0422b80c51e0e0f1c77f810b1df202c40148cf108de3c2c78b8f130c6a06e4490410f878e042c08781cb0fa63c3c237846d0aba0bb46f480df139d0bb677c81cb1e1e11b4786846f1e26151478b88d51df6038c78182ed07ee1922176ceff1b9e3c2a131cf070c863c1417682628c87115c1e38eff00c2042c77c807f01620d649d593450f9e4aa499d86431e2e1ef42368f0b1e1e18d443f8013002921fe22b83cf115e0f844a58de88f7b042c77c807f0162115c1e38eff00c20d643e786431e2e4d1499d8f0d1e1618d41c284eb079d190e07f802f08ee11d47898f0d0c861ef23e9c0230052007c06981cb0e7f03442388f0e878f24fc1e34643863e09b21e3c02f049102c6058802f0492190c05842ab87ca26446f440b19dfe0aac78b86b91dfe0a9c780802f04da0aac78b84751e1a3c2c1c284771e26008c39f8f0f054e3c041518f031e0e02ec05a80b101fe00c400d8029063e0b441988ef90a8a1ef43e687d32676090c17b8f09078e3bf41008775007a37a42fa899112e51cfe1558f17003e11c44d342f39342098a0e8c4691e15060e35185b9036a074c2c18f0b06fe116c1eb81cb08f2007c1e7884110fe1b0c78a84131e22178c26885970d5614f439f81831e0e02044f28ef91e0213d4198929680b3022c00f8473137e022c2398d411e2e3c2c784801f19c637a46a5862b0c6a3bfc9908d631dfa0164994824f04963c0401789f505e6074477b4d4b88b6072c6a64d419e163c2400f8473137e37a422d81cb106218ac6a64d1b8d963c52509c459090524f600f836c87ef235477d80fb003e01944e2938d1e2e17d478488011dfa0fdc77f82011e160fcc7898f2d002a3c443f8813f108a3bdc26c86e687ef03ec20883f7127a0c4478249d181ba01ba4e5c9cb1e091cfe0e5806311aa17d477d8f09036a0f6499f464185523b9a1f9c84d07e6019423780f5003e3c5401080d087e7235477d806507e63c0c4e289d087e749f407a846f00ca007c1f98f0d01160342202c44f07990fce7858f0907b6265c46a8efb01c6020c2308f05027a3bdc0d984d50b59075600f82a5137e3c0a0e5c0e101ca1cfa00fcf0b003e3582063c3d919e5007e6a5801f1e1e284c77d845b01ca3f4c6f4884d1b42007c78783e108b603942de80c7035f1f1c42c8482803f007c3e38f0b018f0754783401f908a007c0d78f15039637a43208eff07ae103c2028f111e163c2431884db09a213546b98f12803f072c6f480c300f2007c00d8251035e3c5493e84511e12033c06580c70926365457583f3071614dc78841af8396) (q (ReplayFast.packedGroup 6 0x3c5c02c8de91e0e02c46f5422583aa379402c8de9003e008406884711e2e18b415288cf047e3c120eec1d5055a07741128f1483bb07540ee863f12cd077678581d5055a007c4b4824b03ba4cba11fc2f303763bda0eac95d1e05072e1f28958830706d40dd8efb02763bda0b3c2f112c9056e1f584be80b3060c31581d500b2072c781405983aa059c78b80591e2a0084032801f02b61cfa0c1c0591e2a060c78580591e2a08fc77f863102ce3c5c0108065003e072c78186cb0e7d072e78581671e2e016478a802111aa3bec032801f0046080415f8f0f01a23c341aa81cb08b60f8c23b83851e260f3c0da85b920ae210211fc1671e2e016478a802100ca007c12581d501a211c478782970d9635720eac0591e2a060e07980f50859059e02c8f1502ce18b4785416782ce3c3c93e87c91e22060c0ea906f1df907560b38f0f1106257c781418383aa2524785846900b23c540b38f0f24fa3c241ee837f079e211407a806311aa3bec9948f010552093c27183891bca3c0c990824b03063ecc15e41d580b23c5434d802100ca002432481d5009e083401a86010c8a1c8494341d58d36016432481671e1e49f431288dd0307016478a81671e1e49f42288efd1e1611a478483dd06fe0f3c41e935901ea008400f8f0112b6080c6b1846d1e1a0af4137864082cf01644fb415b9a36016678580591e06265c3788ef702b63c3c46a8efb0396213422d81b307c213540b3800d0b59059e1f0816680b3235477d89c503063c5c02c8f048307056c78788d51df6007c1008f0b12ea3c3202cc5f51e12235477d89c500b2052411f8f0b02b63c3c78883ed099e117c0e588d51df61bc477b81b312ea0dfc20281d509e901662fa8f0902b63c3c46a8efb1e16060c4ba8f1300b23c3211fc5f51e121bc477b81491e2208fc26a8f0a847f056c7878f1107da235477d85bd08be072c3788ef70366310c2f18f0b12ea0dfc20281d59e1a11cc0ea415b82b60fdc781415b932e379432880151e2e1bc477b88d51df60fcc789846b03663c2c66784d9003a01442278f090dce0dfc77f83d50c56056c47a420188ea26fa0b3c1b309aa101207fcf0b1dfe03fc77e820112cd03fe15180630396115c0628009003e1b1c78b847508ee3c347898083070a0aac07f904927561f449a2863125521e3c99d8f15079a259426882df1e22059c6968de881ff06d40dd8efb1dee235407f8de9047e402a100c2a3055a11d478684771e260aac04181cb08ae1df46f4803d12de405c0f3c1b51df507761568f1708ea3c3423b8f1305560e1404180630396115c004801f041a085477e8f010542279c9a2933b079a259426c82f082db1e3c3f98f0726423bf4069801f05d609343fa81ff100e3c02095c009003e133c26a8ef705f204d200ac01501ea37a44e58f031e2a11c4782812b27ee3bfc1518de50d6e18ac785816d1e22103439a867303ba12fc1ef8f090c3e3bf4100824125c61e3ca0d41dd9a8a3c4c00582ec82db3c54785862b002a03d46f489cb1e0611c4782812b27ee3bfc1518efb1bca1a6c23c8ce103ce50843f685890f1e1e5c3ef80b91a8a4b8c40581dd1e2609141aa82df24c23c1a00ac4711e2a007c0b689cb1e060a8c78a8f0502563bec6f28471002a3c442068735092619c42e5862b1e263c2c6a281b5021e1364176c1411ded005678a8f0513963c0c1768de9054601840958efb1bca11c400f84f903ce0d9c2018f09007e3e440688015010e06c477c401588e2007c068890f002a4c0a0eec2b503c2077434883470b7632f21b3c471003e24dc6e580d085db0524208849b1e2204f47848ef707e63c2c27a83db09aa2b920b6ceff0c7e4cba095c2ef1e223794238812b05da3c043c7816d27ee3bfa177c0f908e22ffa176c8d51bd250840f3c3e91e1505b6971941522a904ae46a8de901f211c400f80891f92079c0078ef71e16051c78884d528421ddc8058f0d09ae048e315842f19fd04862bc849281ff13444b540b3828e3c12058c0b31e0202c478540b3a5f2412c16f82f9124e3bda058c385105e119495e405f836a4c3a011c0fb2719002e77d8de90046002c4e74023802a007c2118022802b022c00a400b815a02e4004801f00d23bfc78588b108c2003c16f8f071e1a5084930879506aa002c1a987df25363be418f81e10b5e017a011cf031e0e3bec6f480231dfe02c4059820b002902ce00f929b1df2017c18f892f06a502c608f8e20804702b405c80bb003e22c416f8f0724c20d4c1aa831f00464a6c77c805f0b5e078441887df0c561fb202fc0b908ae16ac25d84cf0a7a05b445a40238012002c00acf0d08c23c2a005c20b1f6a0ba2004c01f0052008c78580151df20024233846108b63c4c7868f0f05de082a004c0151df2002c77b80b101fe008c014801f00123c4c02f81211e2e0bb423b80d102463c3c96180b31df6111478141238256048c77d423f908a1e64a10412b9e1608fc77f89570052008c0908f1700123c4c8438f0311aa37a42c4862b1061048e0908f1705da0024789812b00be002c77b80b101fe38ea090c0091e2604ac02f80151df23c2c0058ef7016203fc0118029003e048478180b31e1e048c77d81b31fa637a44df84731e1a020c0b2412382423c0c7838367116d0486785823f1dfe18d40048f130256017c0058ef70162) (ReplayFast.packedGroup 6 0x41e2181d26d11c64f344388aa506490c061a38341168905ee0bd818103921552002c46500090be623385b709a20f34435850e815b20f43c883cd015a01ba179c4630b6e165a178c1030f690bb6341881b06450bae6c3823101fd0aae29184f2852f0a5c329865b15d50a5e576865f163d016602c86611c8109362848d7c849719749664245808a035c0c492b702d500be017801b046d09061a08ee0847f08d46da42258eae1152099c2c705ae0c0c11781330069085e163830d182d08561178db483f307e42f441e7868a0cf452741d58ad629a20e8c08b08e64bda0cfc48b2435060e0c191bf0d8a44ca0c1c6c30d8e44ea0b6c6bd07e23b5a0b3d3951b7d056e1538920825703ec9084123859a3702087c3b120e503fe34b862681fb0b9c269926481771bbc376941905b602de1cc8fc48163088439940af98ca0dea02cc6610c2d007e1148e3c802b00d48cb83ab2831004e64e8eeb18f500363818bc880171a645e140098eae06b2003c0e51a2d00161c092bc8003001416f800b1dfe003477b8001000e4a1c77e80b70fcd00160058eff001a3bdc02c8de9000a000400380d30012007c0578f0301fa0a941508f171e023c1c7858015042a0faca10801310921e3a057c00b1dfe00040068ef7000e3c1c0578f01016e2752057cf0700163bfc0068ef700b237a4002800701a6002400f821500263be4352803d1dfa4bf4145901480270cc4982920d24ee15d404c400b9e0a01646f4800701a6002c77e941b0f221f8c0008f0705463c0c1b182bb04de1ee2005c0011e0e0a8c7818363054e3c0414582ba800b000400380f71e063c1c1508f01054a3c5c1518eff0176003477b80591bd23c2c002878f13ae133c09584d91e2216947894005821e001a000c0011e16003477b800700b2116c23484671e1e4b0c78b800b1e2500060068ef7015e02c478380011dfe00140098f03000e4b0c00386c71a763c5a057cf0700023bfc002800d1dee001c06980591bd201749818003007a1dec77e82df250d0016040807f1e020d6477c40019e0e003477b800701a601646f4805d19c203fc78180af06aa00043c787950f2e056c3ef880b1df60ad40d985e103c21a443e88569068e01fc0cf4001800e034c02c8de900da048c000800482b70d9478240af9e0e003477b801f015e00140db81bb1df23c4c091878f25c6498416f834f109e0742091c007001a3bdc0d98efb021f4b0c06980591bd250844ab8f0a800b03fc781800d1dee001c06980591bd201743e89345260635fc3c7936d000a508412083c91e1502be0068ef7000e034c02c8de9010201fc0578f011df2130c95d40ff9e0e003477b800701a601646f480f71df606cc95d8f0505be0d8c009808100fe2462009c00d1dee001c07b8efb036603ec78780d300b237a402e87d10f1e004a059c5cf06d9003600682171dfd003678580b325b6001c00680fb1e1e03fc26780591bd20f9422d87b120160f4c78b8f0d0c56135a059c78f000e003407d8f0f01a601646f480139e160f94a10400d9e163c0c0878eff054603fc26781230f1e4b6c971800d0166059c120801307a102ce02c80b3000d0036091878f1e06043c77f82a301fe133c02c8de907ca0fa47878f1102ce139c0068f12824701646f4800701a613aca10410f9e1603fc098800701a601646f4810f0f1e506c499410f81fe04c478184cf000e034c02c8de925b63c1409c84e9250e03f48058efd1e1a506c091816c801b119c96d800701a601646f4805d07a60f541f2800d2586079c3e840ff9356002400f8135000e016407f92c3134503fe08780ff1e05043e02c8de90012007c09a800701ee26f207fc05908f2001c15680b3936e03f2003c0071e1502c60d98efa800f002400f80070172056c08784cf060204d2003c0b11dfe03fc787816703aa0a8c02c8de91bca002400f84bf07d23c440c1800705be02cc77b813509ce04ec0f38f128167060c02c8de903aa02c477f82a301fe3c3c0b38de5097e0fa478881b301663bea003c0b11dfe03fc787816700b237a40ea82a3048a4b8c3c787f1108a060c6f284bf07d23c44036800712220f5477d84cf02763bdc0dd8f1303bb11bc3d6418381623bfc07f8f0f02ce075415180591bd23794004801f02b6043c267813505be242a0b3c6350305043e0ad8067021e11840b38f0c821f03fc78781d501623bfc1518de5021e0f1c0c1c631002a3c5a0b3c0ff1e1e007c68c415b81fe3c3c0ea80b11dfe0a8c02c8de91bca007c77b8f0502ce18ac0c18f17002a11c4328802102b6119c789800b0ba63c1c67b85ab028e51547c2418380b237a40ea80b11dfe3bdc07f8f0f0546379400f85dd08d20f1c1f484cf09b23c4478985cb1ecd059e0ea80b11dfe0a8c02c8de91bca01740b38f170c6a11a44a48a0882cf03fc78781d501623bfc15180591bd2005431888cf09ae3c3207fc0b11dfe01646f481d50546116c6f283e5097e18ac3e08f1701fe1aea058c069003e07747878d191e1a3c2c0ee8f0f00d2007c0588f1308de4d040688f010042005478b867d12a502c60ee8f0f03aa01646f480b107d60fa400a8f111e2e060c152838508c2020c6f280591bd20174004801f268a4cec112878b02ce0f52112c2a51bca01646f4805d1ace1e3c3159321141902c60ee8f0f00d207546f28225002a)))) (q (q (ReplayFast.packedGroup 6 0x23562bf84cc91a31bac376852d1b2d22864508b5e83d7147c0f548cf8d861b2c89c48cda70e15e4244480b9cd6347c65943958a7614048b9438b872a0e2c578411d823a2d72401c69528ad0ad62dc82b48d031a7c34047f38e021c0c63f47e388b2120c9e480928fc3465c26547b386fe1eca3ddd3f910791ece031846926791e5e25c82f8874712e402483a28ef313447fd43878e120e1a341c7410dfa12ce259868285570aac2568cbe8d6307c42bd81a68d0712c401a450f8a1e41aa261c31706e50a9e1a288d882cf2ac41588ae080e7059c03942718e52230495184c304e21a0a104c209054e097a036c6e71f6e01b22cad13309b244a21eec6ff27750df60bc84b302290c760638d5f1a610ad622c80e500be33a214ac1c7065e0c7212ec5910fc5084606180cf0925064e8e791db19ad0476285850916a104468de86c5226103661a682d11e5501fe7d287bb24aa044469f903f00ce49a416e82d911fe084416680d9222a4f1497a92871eba43f48658041031e0824030807f06fa00d402b915106fe456a03fc10300fe200a06cc2d905ba044492a926911fe1eec69f903f00ce3e9406c822f250e384c865837d04ba047406f80e303263aba12ecfa50076012475791510f660e9c03c411d80c209bc081807f023a3d7414790fd04121f843bc87910b2a1ac408c8eaf052a064e09b907c823b040c0c788da81b30b6408886ef0df60b747d287bb24aa34fc81f81031b72233c82d8f5d21fa01040c780d904ea236a088c7bb24aa3e947fe8101119a074c088808511a2445493482dd05b2014c467826f051e060408e90fd207e45a41ee8eaf01be00ec1508db7250e432c10486b10f1e1e443cb87f32562202c12e825f02320ad41a0868903262362088c2dd1f4a3d7402088cd1ffa04043dd9255022209bc16c82cd203a40fc0c788d1222a036446d48d1919a49544684111919a4954088911511a340648a24111a4aa4bcc7ae8fa5119a1eec92a90fd11a2063c81f901d02220b62468c27501b23e940208ffd0202236a467c7bb00a61ecc05348cd9f4a3ff483e82dd10ca3d7408e916907ba052a432c10100822192457c1190f6e336a44fc89f03491eee8a288af05b20b3416e925511661eec45848b3834a06b42ba8f4c91634954934834c8f7718fc934925503de0dec3ab939d034d1ece92a80c324d20d4c8a24181863a060406585730efa384a1eec04d01d202140a2907d052a34b48b68065020210248a8915b009204643d992db25f20f74113916f22d633dc8a2429580ca49540298085030a061c9c3903f052a0b645fd804d03020e9c324411d8202014c04288b100ca01341eb8bfb06fa0e9c8a88049023a12e47c487ba916313e408f815080db00ec06e806c915f49a492a81ef25e2451244fd3b90d79020604082a12689221e07d849291072ae45608509156921fe3b09347201521e66cd944290d7029434c8d388b1b16345b9868d1965213e297810e909b14bc6eb484981b2059241cc7010d1e40a240ec7011ed91b969e68871064a1b948f1481b8cbe3d92403c56518991fd607882508fe3161c6c647ed801e38bc4bc43958cba0e523f3c68b09751f8e2b58161093220749cb430382c2159418147d380fe15142318f788f9f035466447c98ad237c23dec1d920791ee69e68fee8f6b247c61544ef8956378469f84ee843b1bbc37a86fb04391ec632e866317ba0d0453647a7821a26920c0c111030119060d886408f4b1a4479442ab8e3e0aaa3c5c1b1202511ee0e7847a825306cc09443e38e1e382215cc3e305711df621588388ef71bdc7a947778a4e2ed20cec56903391d862309412892303ec211445f8ece117a232c76908c907e624881f8818f116c063473f8d32408a39ac28d1d91080604582008e4315f45c946d380721b4a378c4d1201d1b9e0c390088cc300b433046d18ae2360a35ec1c5252d1a9638189e28d0f1c0c3434661803221e232bc33d064919262b98e5e82b315e40ac46459882162c62646438b6a4512320c0d713fd06de0db90608c7f0a44764462583d20dca2e4c27520c90f761ee85c8860b1bb4182416d82da1af41f483e107b63b2a0b6c16d0c4a0fd41f68ed48c4b46641fd8ec682db05b48cd4601a7e2456a2fbc5790d2a122c1d9844a87e31d9c1f845e1a77e185a1abc3571225174e15684790da116b62d0827c8b4b162c22845a18d3238622cbc5ef0bee3c722c4d3d903163722294c4970e1214242b3872b192a230445f88c90a9e218c445851d2822138425085bf009206cc08c80e50f6e1e9a287c6c7210913ae334897089d31a6c609445183b21142271c7690af647ec6d244d78aca05843b044c3a5961ca225fc71f19c912ee37f88f688cb15ec84b445f8e32493a22bc2c526d111561a2885c88a349949ed903c82db05b48d5444f8cd239d2222c689161110b634f86a31969108e238849288231a2c3498b4a82e316840b844058e021c0c61d440392fa1b321fbcd51228d0cee8258d7b0676071c1a843f3861e34721f8c31907a70b5c377873a87a314a491c43c78e621d6a0cbc87710e222cc44381970b810e7e16287c4808b01141cf87a501210e264158d891b1a232c2d9882d1d150e1e2818f7e86db140c7dc436386c606b21b3c45b1fa50d960d981de86c715d42bd84ba86b31d9c6f3434f8766) (q (ReplayFast.packedGroup 6 0xe0c2cb81db1285171638589288b874574866863522e916563b493568ae3160c232435786ae0b6a1a5c2db0df65062188c2db0df6131a182c06727dd01a6060806900ce0c44182834a897b12f418b80c089d30304033806503de052a25ac5370182019c03281fb02a5058e0b1941087231bec221436d8ae2370a1afc45b07990d5e37d84ca83b7251c3338934819b0d0c7cd918681830334186800f126a213c060893881971c2c1ee40c186da030430480cb00ce36d416d86fb0dde076c27c84ff09e624ea0edc70b0e56232c41688c1279a24c4859892d124a1a642a840cb86da182438580c10196076c4a085090ace088449882b1124a08c44a1865d0db6426c66e835683b7171406541d7814a1a6414f40c18196033449880c103ae0c6c4aa82bf09fe076c0a3835f0686481c492435f92621e147dc41db819a0c6c25a893100ce01940a681d303e225040b1912b1fe61364501861906bd075e30481d70a4624ea0ebc36d019624ec385806700ca175c2e1858300ce01944a08fed1929032e1b680670c120e4406581d7121a148c2eb94550b0613a44c5891683af01940eb84f912621c2c1a281db06c2209c46187290ca21064033814d0c06175c49d41db89f2019c0328fec83af24c41a28785239d032e1c889310c120db427f91cf119620b4065894103ae0d146ff41d7a4320194033893109fe473c460854f128205342b394110732232444588bf10c6231c3c384970e16003c47793cb0e4619442068595192a137c0ed81d712361a24367869d0d421eca2cac0670b063f5c2dc85951fe11c8e4a0806700ca105c23c85bf1bb2197432c89151312245a065c60909fe0e4429a93cb01960d4488e43918c120db4033806511fa0e447f6836d0c1224c447e83450c360d7441191d90d8a335a1c8c931068a0e42304c0cd06362552054c0a900dd0e4627c8535239e250446581d907210ec6465882d0f790db60668609001e1f042c18ff506da14d4032872307611f061b6853500ca1c8c3e089830fda264c1d8c8430e12240c3288729091623042a78065082a0e6445583b112fd22ae2b588f68fdb0c6c06647c186da14d4066860900ce5154274898b131d1c8e1b685c58a6a019403385c383e205321b6c9311282171426785c309f214e4297899312fe0db43848567092e1c8c46088bf1192153c431888b282201243e088ab09c23efc25081d719b11f062c589408b87170c7c947238b8a250406684fb0c7a21844648fb90c1117162e1806700ca260c291814c8b872504066800f00ce074c0a385c513063fd4a2a85c30b0625fc11e8993192a14243838a03131e22247c288c317e91716066814703a625042e286098636264a2e2c06506da140c46088c90a9e222c6e489871b8e3f9c4bf436b8c1237421a5c0670a461c8a066c34b126203343e087ed06d6019c032814b128227341b688cb105a074c92a8e8b13350dae2e2836a8fdb0f2c1b540cd86960dac06689db079714bc23e434b86d612f449880cd07960dac065806700ca2504905814b02a249540e984f90a4626a41a589f1067a3fdc8a0835d09b21fb21e5c3cb12821f061b584bd8a6a11f21e5d20b0a1224c41b583cb097a171446d872b119620b492a8e8b13391716291847c897b074c71b43cb80ce01941e584970ace14247dc88c10a9e12f4a0880491192222c26785af019603040338065115617143e08fd50f224ac40a581fd030a1e7408c810102063c640d08fce9157236c64a47c180ce019471884d91d551b567f481de8bbb0b245de436b86d638da28cd1e528310dae905851903a603344e4800f126225e41b581f111720d1447c84f90bb90dae06689c90e16146445581d300ce250464a858305b211f437d86ef06d514660e987c1073203344e4800f121e25e423e84f90a5614648e7894113721b5446484a5111637244dd490f8f820e640348067060a331436ac0cb01821b523e0d20b0f811fb630c8a028f831f0423e45dd8bba4b942c187ec8f83003c06689c912f21c2c27c872b117e47643e0852b0a3225049d189b88f8338dc0e980cd1392003c4bc870b09f21cac460854f11561f0429d89b903e250442b588b88f8303344e4800f12f21c2c49884f90e56232c41688c91116032c03480650a3e25041a885671b1617148a08ea721861f041af46d5a83207f22eec5dd0a1614144e645dd937213fc4da40cda78e372c49886d50cd2032c1a880cd0d76030415f83d700d20194888914d22823a9c86182af0566177236ac6d500ce019429c81508dab032c1a8800f121e01a44e08a0722961b544e1490f921e003c4e186532295243e06680690e324fd231cc5ef0c71242e3458f7c91ff1a2434e86cc91ef13fca0844e980d23e146ab865109d115262f786530c21151e05285810a7a160c3a585470a92106c0ab8d2500150cce37e833320b5236e384870b13051cde19f8341146d1ba646d86e924ae0b3437d87371b660c5c2be84cb00ae00d47cc8d3285730ae47748fe52359236e3749257059a1bec39b8db3045e236a47ac6f90dde1bd437d93910c951ba646e852f24ae1bbc37486f90dea1bec18b926924aa0ca49c889f31f1619cc32548dda4ae1bec665441d80ae34ca15cc41d05723b6a46dc72100691cde16592568a5b1a541dc857d1f19131633583b50a5a1cdc3aa87570989) (ReplayFast.packedGroup 6 0x12640cc89010732065c82941f5880a2e742ed89d2815f13e40f782dd02aa053c40286bd015d06a60fa81a909c611922a3c1530ea230fc5d08be118a61c4419f82c509322d5c48688e311ca21c445c881105ce047c2a388bc921b1c44481cddd18c122e661f849918ba1d2c3a488711b8a22ae1cc81968fdb00945d64751a75a22fc40681530fda22ac38588b9058a0b9c08f8751117b13e423285012072495a45cc4f90ae21392455c4f9175a15c62b88fc68fdb4eb445f91d90fda2304455870b117222f447ecddd18a122f638593ad117e476445e88db9bba30f245ec405275a2304385833f0e961d246e2849907320e7c2f888c110e22d540cbc581032d22e66ee8bde915721c43a58749172a2dec5cc8dc5067e12642c08399032e2cba3f6c705060b377462d41538716054a12ecd49189d054e12e831308ae06441898405275a2304423868f02a506460c888db14c9054e2028c3b18122f745ce8c4f060a0b140a94457880a30fc62e8ba117c2314c53881910d1e115a2a0c68f120109761a6825d0a8213e41c588a318222bc49d68fc70c3616dc1c1454189f20e2c33988a30fd909761a6838b0ce6097426791910a82452a3f6c76b1b9a096c08b4541828e05040a49089200a3b0c7d680dd0a811b5608490348d930ac41ad45db972a158c5cc425d8ce60e2c36a83130bb61dcc364825d17411b2627c8313069a303c3828729119620b41ae85df83a63eb40ca81871ed241140268d3f0299176e339838b0daa0c4c1a68dcd080a22e4455919111b6097429d88bd0fda16bc82988cb0af2485441685cd0bb6177c8ca918f211206d4072845d0906215c3ef81e10d920d6a36ac34d0daa4644451850084bb30fc5f08c5304ba312a47bcc531a86312a478cb991a862e5a3b9c77314c923be5d0861b1709236e2b58565186d22f6440884723b223043f68c531eee312a455cba1173222ac5cb48b994e229a453388ab8b223d0a451c57b03e2353c0d3804d0d7a053236ac185069a14ec2d7857b03e2353c0d3804d0d7a3b0c7d690052112037401d81b30da922361cc909a90d70c4c6048a6d18aa07643c24115822a345401a44cb947a15945cc43f189960d5c25484a7045e08a401a431386260fc45e5486394ae2f2c8158c0490c33a9c12c8f5890b71a3c3448c5a905315fc6e384c70952079200ac57f014a06ac0b98d27042a36d411480148ba7174c3bf4383919620b446093cd17b6301c1c18b9a8fdb414439347e197ba0cf460447c184ae37da08bc11717960d0c59e47b385aa107214ec29d17c11e1662e8c091b022e720e3c1c71dbd1dce53884ff14cd003e00787e08d07003c34144b3801e12ca155c00f05551ba600786e881b3003c06c44e3801e138a175c00f05d5074600781d08267003c09942fd801e0bf2391c00f11191b6e0078d188d43003c4cc4023801e008a00ac00f00291a1e0078d868cff003c7e6463d801e1dca30cc00f17f518360078fb08c13003c7d54607801e2f8a301c00f1f4517660078e128b8b003c68542d1801e0b422dfc00f1b290ea600783a88b2f003c87d454d801e4bea291c00f268113a60078d64897b003c67b44b5801e33ea24ac00f23ed034600780d088fb003c8f04035801e00d222fc00f232d106600791d0848f091c5504417859208546758c9126e221aa1f8c33d0682295a1b5c709092e0b141f8836b0c0e183434343f18e12125c6be87271182153c1cf860b28210f2e05285731182334c4488dc5092a1b841cc85550c261dfc2148221110e0a7a1c1d18706b6094c15682b11a8e2d42192cdd10dba3b8218ec6991bc509e62728be083ab22f462a4197814a32440d5841b0a9906462b181d4831716140c88fc123ce216c0c58278832306440cb8f1a860b313c6048b530ac6091a14ec65d17b90a6634c80a5053909963c3868f05321b3a11ec2571145076e32e8ba082db197460641638ac6274a0a9c33d1182232c9e6882d064a0c8c1ad816104a60ab46a38a6c822f0cfc19e8b46818308846da406985622a82032c21500c9019e97388290f49019600785d91b460994259405b8d2a486a00bc4d90639003e0608017001e0c6425a400f802e003c02d80c10a720fc2007c00f002e030418c805b05ae08f42c183051c9e250202dc0c1002e0c6400b84b500b614e40609251002e08f47ba894080b7005c25a823d12820304928921f00ca162c02d4065802e08f44a0806527fa19ac30f816d1c9d016e060801708be49444f682210c9a27a2013c2310d2e2612012c3170ed233d200bcdcb01820c5c00b8955004a250423c84e90796113449c850908fa148c49d87091b32162c2df4025897a372a00bc0651b96016c00b85350831005e02d80171286030401386950cfd005e4aa805b0ca203043b48027002e0094302868f0af21d6c4a786990be2249411b90250b8a47bc34f827080b701946e58117083219444a0895507ae03040338163127214242b3831702a6016c0e985d700d2160c2e28d2282c72374060411781820c5c6e58523127625543848dcb022e0e6427c894109d214bc226893902c621844648727076619744a1411789f225546e583d700ca105c297852300b7030418b84e90ca2250437f805b11e224e449d88fd089a1c2424b87271182153c31e81630092045c8169255125224b4814839f0c16))) (q (ReplayFast.packedGroup 6 0x426c05d91ef073217b437188d52832490403d84a30472192c623425f871600dc12e81db15a64eb445f91d90e163774628870b117e47646ee94430d1e4994730859104be032c2b18ae284bf0d0c5aa874318ae317c2bd8c490e3e105a12ec38b259a1a7c62d41f596b201960bb82c90bba01940e78f2a83b72e740ed81f484970d04730858702c21b9447141d58e8215bc6b84197868e388a0a9d36d22a902be32285870b22310a04cc0a5034900de04c803718ba2e845f087010d1e054c5388341015e314c0c888810ad2331c62c4191a3b24ddc932858303224e5a0a9c0990dd2054a0adc5872849054e01b8c0d01322f840a9857f18ba1a3c3808ba10e22056c2529419032e074c0d681a70876055c36893970b0633b20cbce2f102a160c0c8c15705fd056e629925b11ee158462c852b1145054e19e86e9181900de1c580990dd200da057c1610aca4de201bc0af032200dc04c815309f2056c34784f91b8e065c7e384bb0b62201c82741978aee110c26686fb07321c2c9df909a82b70d3453687850ce6177a0a9c0af0e1606440ad803701321c9c46093cd272e055c0cb8f430b060bfc37f868f186a054c431419790d6331c12e40af8322056c01b8099173a1a3c0ed80af09f228f437f8dc71732132c181858711e24b645cd4191871602643748197013200dc0ad81910afe075427c8dc7098e235441486f30892228c111c76b23e90756385857f0e4e23049e6939702ae069c0e988f91e861a3c2c1890105fe14fc6024197813200dc0ad819103b6075434786e9032d07562bf84f91b8e36ac45191c6832f1cb4465882d24fe1aac3548f43170a25ec4bb818511de0e249e981b5056632da0c8c38b0afe1ba45ce8785275a074c46087b9034d056e5ee824b0d3e2f7a01bc099006e1ba41894121814a20a201bc0990afe056c38587490322048419f803709f2065a01bc2c5274e1974396927f1e86241c46088bf0d56160c44893cd23b2075462884a505fe1b44a0c8157071a0e6419586170bc2080c12f85d90fee00dc3f2822283ab39842c88c5725be3122090c09902b60644385829d03aa13e409041d58afe065e18888d5044222320c8c6e90fc1056e04c8b7b067a1ba45c240fd8ed219e2057c907173d026620280af013203f462e8ba117c230fc3888191103e056a0c8c8eb1205056e388939702ae056c2b38c591f3a312c6308163892e37742f8839f11c5056e347888123b2240a07ec38b01fa0264057840502c61c140cb815b18762e54532868f0322075440f88eb11b507565328f2303aa15a461c8769187a1cfc12b82e283ab423c34f8c3c83232e546008d81019606340ea939682b702bc07e809902c6065c382840509fe056c0c887050d1e0b9440f88eb0e9a37742b58a6e85cb14249cb815705ca15ac25d42e58ee63e74535419189f22eb45cb856f0321056e04c815b11c60c120cbc4f917aa139427f856f17ae06462cc84ee82c71c1439688c1117e47640ad88db0e5a22fc8ec88c10e0a1a3c6ee907114dd056e61d8a6d10b641c207ec38b01f9054e16287050326473c47c88c1117e232c3c681b5279a2034416846b1e460b949e980e302b503f60578575032e13e407e81ef062e06b4026815481fb065c0b18185013202bc29e81530e0a06445ca8c01058a1a3c6c080cb259a4eb47e385bb036a11ac46088bf279a4764406939701fa1b541734191815e065c27f81910a1202640b181d5272e055c1e5838327590f2e2ba81f1034d07562fc8818832313e45d68191172d054e27c8c3b0f0a075427f8fc703a631142c18152832f058c0578099032e1cb445f91d911824f342ba81f5272e49940ab85831d7e155a0fac869173d065e0b180990e5a241c61a88c1117e232c9e6880d105a1c146058b9f1e460d6c54482b10fd1058e0578bd5053a065a04cc09902c62f841a08a7082c702643d88099062602bc0fa834114ca058c27c87730a1229ac2b787690b3237d2132c69f04c9026604c8be1067e2d5c19e8c0d023b07bc9034099871602bc2ba8439067a0cfc1e584f908ae15c40f783171b6606b40d38f33013204745a740998132094222bc4f9181e064460843cb88ae0f2c4838c3c87973d0c2c187490e5a1d2c19f833d0e82241c6058b5504b61a643b483cb18ad115e4838c5a88732f540cbc12109f213fc2728bd7032307c42cc81539a6e353c21a85e28243241c5ef40af815e04845f08a710682115a090c38b08ca02bc0c88153080a065c271812108721c140c8868f110247649bb8ddd272e31440b08a6e887313e461d8c4f14da075418187690b0607ec8fe412182a602bc23281970322138c27c8405172a2eb45ce8b99147a1fb43b4868f09320c5c0fd84d706f6160c1a984390bca178c067812089c72f7434784ba832f06440cb870b09c635f439688c1279a4e5c347825c89c742845ee4465815e1ec405781f5068221a453741f590d22f7a0b1d27f0d3e29ba057c38b080a151c0578c3f18ba2e845f08c530e221a3c16284990ac622043c085f118c102be2a3815302c60c5c0574197973a176c2a04163880a07d43858727032e058c385872711824f34202939708ca30dc3c6853f13a51196162870b0e4e22fc8ec84050f1a23f439388c10a9e06642b185430c1612ea0b1cbd502c62f620cbc8c110e2153c61d8c4f0ac6) (q (ReplayFast.packedGroup 6 0x20c02545df8d1e217a2e3c60305b916c634786891789150614c8685192114be2978347067e294a297cb43068228d2296ca3b068e2cb2272cb79068228ea26bca8527462a5a254c46516960cfc5e8446586860cf45a1445788ae2d2c1a38a6088af0d0c1a28a3488ab0d1419e8a52889335f406591c688731bfc2f88e27096e1e021dbcc790ad229f21dac2211c86185a19cc3390ad6158c5214339974a159451f43138df61c840fa431194be15a4614428f948e15945dc41939c3a064a0facd150bb1064e7368c7880f7238c6ee40778196009e0c9828f00ee194418b802680ef0a3c0c9807700f60c440fa83470872177a188c5b103250bae2a08a19068e2a7a147c19300f60a3c34b80210ca208c431483b705d50a3e0c9807700f6262422b834303eb19645564111919e04420c9c3110cba064c905872520da0c4c56581f50c160b249058db50d6207c46a7816f051e38a20fac65d24161c94836807715560d0c0fa4313a4161974392906d00ee0cf40fa43118cba0c4c03b41f58c162b6a0c9c1f50e4a41b432e8077241600843288b210672182c56d8311067a2b2c16482151b6a08a41da85c703250ed63a1871f0c1210646f743398cba0c4e5128341068a2b2c7a08ada849309245288345179d0c4613e831284930cf41a08a5e80ef482c32c8077157a01ec4c4807703eb19749058aba827b1a7c1f1407780ee213c03d4077827a01dc2968077027a19741248af90cba159c58b4077862207d409e865d24162be4590860b09fe01dc56d4311827a197459081938d3e064a124c13d0e1619748538b2083eb41a409ec07b131204f20edc24907f104f603d813d076a14bc3ac8dae827b01ec32c81db027a1c2c18841db8d122624592413d83b601ec19c870b0cb201ec0108651027a15ec0f8843903ea2624592845705d61b5c55642eb9f66048c1d482ea827b04f42ef846520e2238c22a8cd6862311241888ee08873194418b925703de36cc01382cb059a08d421c87550eb20dec76481ac86970d2ca0c8235095107d61db84e520f1076e03d86511312135c118834e827b01ec4c4920b03ea182c32e8b2115f2289455d81db15b615ac3528077960a191455580770279191638586d68c170c5c2eb82d8827b194490588f505b101de328920b00f623d429a80210c1601dc09e82ab04520b6a305c651108601ea0fac07b131207d22ebc65111e907d60fa920b0cba2c5c5908af9157614242eb45f983b20d722f5cc310df9177e32c8a268bbb1664668432b8bba0cac5d345dd8a12140c5d141f580f617744c4865d03e9177632c85dd0ace15ac54a45dd98ee15a453d45db83f605522ebc70b214d171e5828503162d14b632e85c715f113765d484ff17650cde26e816f01a10cae27f8bb0825f04bc19b85d6862714b418942478656091c52f45bb971e2eac0b68a4886fb2f042848baa85a70b4c1be45b3852a0b622d8c98900f515c62b88343067a2caa2b8cb79067e2cb22a1ca3b0ad62e1a29fc543174e15a451f44e389c62cdc3458b3889c71a343498bc4882310447078c2e899338d4731444d9e3e10621fcc71f278507d652e81f518e909e62b8844d15ed01ee03d83f8822f00c430c407b8cc6045c90587250ca209e403d44a9845a117a1fec4a909290fbe44091d924ca16dc46c407180e21f6c76383ef1da90e0e1fe8eaf07d6456a13cc5fb09c5091e1a38b48822f194429f908b022e198c57141178a7e17ec33185b3048e16c413c8116864b15ec24a81f1035a069c026810b029909e62bd82bb241600843288e0b0a5212540f881ad034e11040b992f309920d3488186cb21e5045e905865104f209f408b85911c160e0c1cc85670649091e33185b3143615ac37f824715a516ce29f8db3046a0c5c2fd80210ca214a430c45b18ca2200c29f459b8ede0d4a13cc725175a32ec6088e1504fa0ac43e08278870709f45cd8383239d1646344869116a915c62b585671445151e18b86188a8715ac701424b96362b3c514824b162515061a0833f142914fe392838a8a5b0cf41a18b4085fb0bf43234529875a382a26bc65909ad139602981ac89c70ee470544b38966155226bc6890d222dd2264c66315422bbc12b8ac288ab1a7c22a44658cb22bea188c65906222c6222bc65915b9115632c8b2488931964221cb190ace2bea1fcc66307f1108e69d84228873008432883a90d0e18821dac3b50a5e194431086f70991105e374853a8797162c7df43498ca214b20fec0c5019e07f2195c343068a28ca189cb49067e2f3a188c50915f505c62558170860b030c7a843038afa117c1dd84cc85ff0a140a642e5839e0342171c58b0a5105663b481fb02b10ace2b785eb0bca166c23e429d8ad6158c545425f867a3624465882d1b161b141ad425d91c2307211cc34901a107d652e856b1525076e3448b2082db0d1483840bb895a1c8a057c2c9275101ee01b82c924ae076c385807b181205b4057407b871601ec12e93ad1f8e4b3446188c10dfe1a3c34f80bb0e96186c2d981f50472331c62b423994de159462841f58e9629bc8388ae28177115453740afa75a22fc8ec8ddd181501ee01b866103ea0e2c01b93ad117e4764164825f05b6088492a825d03b61c2c932909b00f60e6426788d50a5602ba03dd3ad117e20348ec88c111220884385868f2886) (ReplayFast.packedGroup 6 0x57605d85cd032609f4232870b004e1ca4465882d11824f342c0817f02ba1d1c0d58afd0ace2fe47338e7925cd06ae0138b6d049a2d6a0aec5cd0176064c0bf827d08ca1c2c0a086931f0e2db4284815c8283009c0a0417f8b02349c13e870b004e1ca446093cd11221c941708e9d094e00dc0fa8d0905b20b6c110815d0e8e185c1cc84cd1e4e055c7338ace82bb09f423289ac82831ca44618628817708cc2e680bb0282064c0ae817e81c71c2c2e680270e52232c41688bf101a476446093cd14a60b1473391871d164b3493293d305ce0a84071846b11a505fe5148afd16421c2c013872911821a3c0b6415d8d3205740448085270905762958fc302ba0074181415d8a563f0c25383110605050605d826f0b9a064c0a0845503560acc169870b004e1ca4465882d117e2034460854f279a05fc63c8bf9058a399c8c38a8905ce0d747ed815d0412061c3fb851d05250ace22a870b004e1ca445f880d11824f3437f8a9b14fa2a5c52985090ace0b14733918715120dac1738fdb02120824184812483571c2c0138729119620b445f880d11824f3417081ab02fe129c2be8699140a2fe41f881f5058a399c2a883bb05ce055c114811f08be04520d5c70b004e1ca445f91d909ad05060c985cd017605040d582b305a715ac2b48c7885670d140bf8ca90d1e088e01384ba83572a6c3478a7d152e0b2410a87930e16009c39488bf23b236d411082291c0247bc54e85ed03561a0c6c78a8e83571c7c26b4141859208543c9870b0b9a009c0c98729017615f417092551b6a129c114845f006a131c0a0811505a6055c0d582b3191e2eec64d41ab952e2a144398a8e8327173456f417f8e16009c11140bb8b9a1c2c01383fd0e5223049e68581014a481c0d581d302ae05fc73380bb0e92360205dc233002a481c0f881d31192222c4608891004e064c2ee80bb17fa2fe428485670a0633746e240bb8466481c0f881d30b0202940d58d27004e08540b98db50592088411486a9006a11e405d85031952474c65645038a123d6a0c9d20703a6160405281ab0d3223244458503032636c45f685d117f1064e11980a50d32230443888911186009c0c985e10762126445585d28bc3326c2e88c8a8a0731a463c85e10a0637222eed25b18fa17745f245e197ca05dc63845dda4b627643a18db505920854110822923a618243428c808ba732a431485e1067a0b245fc43fd8dc617342e9925b182a1c2c0138c2b0a12159c39388c1118e1e1c34c80a50c8a1b841fe8233185d0ff6448868f1b8a0ff430945d38b9a307c2e986e31855174e2e6870b004e140c3938699014a005460a85d1892e19122e6c70b004e1ca445f91d91e6116260f885810142069c693851f0e860b240b986090b3a02ec338848b1a6a3302017c39b005d066645581988a8307646c04449809a39da0f5c68b077900be451848b03d64a6493b802f05b508ce118869905b608cc37c8d02846708c47c582db0b8a1be4119441191320b621dec72911824a8c44883bc87fb0e642e943bd8be2389c2a094588763126432341db8cce076a1cdc51f1a6e166421a8cc081ff08c428f86791b6a0b6c07f867111461bec2ee436d8e4619c217fc1f11a9e069c91182ff2121048e072848281b31a542bd874301b20e6c1d685d0813f08c40918dc1013e17346da86790d0e1bbc16592990ce21dbc70f42b38e16088e1d8872883db1d0411141478d2a0b6c37c82cd0596189c1d683bd0069036630680d9006904862bb81f1178e07b200ad3a7094e07d416c8015240e051c090419f8d2a14d41d9848b033e4e1c20a41f983f20acc24743578be222443e294590586235a188c2290b8909762f8909484930ee41b64207877236a425383fd040d091e8e480270622092420883dd06ae091a124c0270492472460d8c03183a29643458357107d092601383112392092412e43118bfe0db41cc8e2706210976013825d0891092639388c9111623044388357185226c452f82490b1249546da8215184608a46e3814105a6129c01a43578e9217c471389fd073208842be835684bb1a2c12e87b482eb05d42ce85e90c3e19222f4c69505b6514c1d685d88b3b14a424a859c8b9b1d042bd8697046237043ad809f0b8a19e4a2986fb0b9a0e3463142ff8af607c40d385f7091617a42a981c9266507b62bd81f10a5623540f682fe8dc707c490346498d2a1d040ba839b0c921252225c57b034e055c3a193d70736112c20d8d6f15b1174e11085d281ff3e2c11881231b821be416583a901fd191e052864686970ee41a546d7819a2b3a364c6c916851b563648aae8d631a3c59046ab875a192220ec1c708391a9655a816d142d146655c86a5142d0ebe45b81d6838f14649d383af0b8d03660b981c701b11aa63bf86070015107616e841d0a311a962b489008ba7174c0eb4685806202ea33cc6971c55150611083990a8119861a2833d147117261a28343145907d637d81f48b7f03542e4437981ca0de21b3c0dd06cd167629485be86974e9c1a543f98cce0fe22a4c68f0a9107ae2ce81ea8cb319ac46845fd8ae61df2294c5fd0a510cb637f87f2843b0cb410e464b85ea1e9a253c4a70e41191e2b38cf88c8b159c66946298e022172126c5670499182e34489ae85e706d41794007836a001a301c50521510de622d83788097))))) (q (q (q (ReplayFast.packedGroup 6 0x53419282d5025a4a4c256836d0a5103360608077016e027c05d8027019a147c24583390b32178c0e985430e96186a066c0b70e0a122c013902f0b061ca445f91d91d61030603b802f004e033405b809f0a3e00bc39281f101420a1c99a81470736030419288a3006212b4294874305920db2060c09f016e1c9401780ff03e20a1c1cd857b034e01dc344851f0176009c4c483b30bee122c382841b07ba1ca40b588c110e24a8c3fe816d1721027e04f802f016e02ec03b80d9004e08cc0cf854301c62cc40a980c0813f03642af802f016e01dc013872503e20bfc0d681a7266a13e429a809f02ba158c050817516663d14222415d804e03642af802f016e0bfc27c81f10a6a06b40d38725266a027c05d8077170e03045984153974614145ca40d981b200bc03b8027019b054c06686890975054e6de870502a6057206cc0bb005e02dc03b80270e4a07c42bd82ff034e06b499a84f90a6a055c04f868912021cb42b888c1047e36d40bb817310e208b424a869501b20eb420d816b089635bc0b6c343166505ae7bd8b8681c715ac50b40c18562111205dc109005f009c03b80b701760304071802f0a861d1c0b541398e0a04e2017c51f0abe07c40d381ad0dc62d64017416b8e0a1ca435288c082731ca4463869904c9038e03b80b70176030401380e31766137438482890e4d038e05d80b700ee030401385f10e8e1c1439491ef117e088416d82c308722ad2060c55f0a56331c96c84cd07320304147884f0996180c5d785651481030696c8777024102ee03b8027017616c425d40bb816e01dc05d8b8d068a0d0c52386e3166d02ee3a480b700ee009c2f880bb02a60b2438293bf23dd02ee3718b590ae102de05d80b70abe01dc0138725021214fc1198d27028e09f411080c10ffe230c396816b0e510306060856717162cd411e8b7e81832cc45c3823d16f902ee060807701761c9444140c180ee02dc06080cb956a159c55c40c1804e01dc39688c1016e1d1c3a58519094e22449d381f505b60884a2c8aba81770b8442791c6816f01dc0138725016e042411980bb01822eb44c4837d0e0e0f7434680e2818301dc01380b7046602ec3448900816f01dc01387250182032c05b84e31106240205bc0cb018201dc01381390fce02da09cc0c100ee009c396890111961a2c4168b8d177e04e42fc8a4682732e34465882d240e074c1ae40cb818201dc01382e1109e471c396890111921a2c271888b171a2efc5d980150796291a060c077004e1c943a480bb0196030405b832b175a05b42848b8b131a0d1419e8a4516fe481c1de82151b6a495409c870704520aac1be416d8e922e1c4c08345067a28fc5be9207077a08546da925502723bb411482aa81831cb4460889102da2e2c5df833d28b203045bf416d8e5a2304448816d02fe054c164818d068a242c523418d8592242c5c6417f8d32191c1d886dd03d62e345dc833d1b622e020b6cb8717520cf4a2c80c116f902ee05d80cc81970b843a48015019505ae5d6870713120df20aec68907b9054e33084e481c719ec59a40cd8b9214b2065c077004e032c33083451b6a29045228a4704420e1a065cb89109e091a05dc27d0ae102de7088ba880ef1c2c03b802703261ca4465882d0e9602ec2e686d480ef02ec2e680b708ae2abc3488076816f02dc08480cd0af21c2c0c980270e52232c41688bf23b2230443893cd0176173439281f1034e349c050814702ae08b473380e306862bf436493d70b120bfc06580d91e7e3a82071c70b004e1ca446093cd03e215e40d381571cce22fc8ec872516864f5c2c48b6917762d82066c0b70b9a0334071810902830edc2b3856b152d038e05d85cd019a115c05b870b004e038c39488c111964f3441681090282032c0ae8bf916da054c8c3415d95fa142451481d9185a2b3a0a0cb1b05921c2c0138729119620b446087d51b6a48f40ab814100ee28a40ec819d05060d820a0c0270a8228d2084c4f7040d038e05b80bb0b9a033422b870b004e26cc5a58c2b040e3054348824c819b173405b80bb0e16009c13e84a9019a038c615856706963052066c0bb0b9a09f4254870b004e0334071c729119620b436a40cd8176173413e84a90e16009c5a5869107b902de05d85cd019a042422b80b715360504071415384ee0d6a0a0c56b0aca31f46638ca081c739a403b40b78176173408480cd0e16064c0138729119620b446093cd112202dc73481410abe054c0ae8afd0ad6038a0aec52b099a0e6436b86168283173405d810908ae01da05bc4570e16009c39488c1112239a40a0855f016e28a42b58afc816f14ac6da80b70999054e51a856b0aca2d6c6638b688213064c38580270e5223049e680cd03e215ec0d381571cce02ec2e68b59159d03360c980bb0b9a057459084570e16009c39488cb105a22fc40688c1279a05b40d5817f1cca14f410482c51cce461c544835d05ce3f6c0c68109146a05ac06687cd1c02054a104ca530ad22fe20d5c0270d2613242a08b6c82ff115c0a0c70b028105b622b870b004e1ca4460889102fe3f442af8e6503560edc0b68567152d06ae25283b51b6905fe38580270e52232c416869309921ef45b6415d8e16064c0138729119620b446093cd0176173413e846502ba2ff45b88e67230e4b9c1ad815704ee074c1ee855f034d) (ReplayFast.packedGroup 6 0x1fe00b804f23fe03341b940258dd2006409686711b660c5c92a82d9059a16742ec8037078213e401b838b0bfa08840124059862e495401b838b05b20b2c11b80170df61bbc2ec86f9044219c49e282b7051601fc108812b09221b6c06684ed072e13e41cc84810c1e45dc4b08a9b0e0a1a3c02c402594ea032401287050d122b5c6be8a2506822b2a03fc31700fd058e759888681932bfc58e8b23085a206a016d1b502c63bd200cc019005a02fc064879306523e2c2b68673077e0532096c31705b20c5c3748db3002e1bec37c82cd059223d43398233046a187c24a81811f5e17f4213818d110e04b20c6c0170e3e063410c862506e616a4066418d802e166c3b78373263a0332096c5fd11ea19cc30f8a7505864f1415e81f7025a183c5178a4d14de1f5c53840cd85b21bec37793b680f704041024017819a0c5c0c68317019a005c0d5807b0b2906ae20b8317019a005c81682dd05b2201416681ef06e626940a740cd802e06ac3b380cc835706ac00b84170ed203320d5c017033f0c5c0f781548327162c57440cd83de033200bc6e9002d05b60b68e7682ff1e4c194407fa4aa01fc01b417382e618bc318916282e7431c31690d282db431c1f290ca829b01c401b41118d22090207fc319215a2472066c31702e60dda012c24b157d005e0128317002e03f403dc80505b9005e012807b002e053429d80cd062e0b744028251018a03d435c8110819b0c5c16e802500f619cc026831702fe200430e861f044901ee18b818c80b7013c1b94025804a0c5c816815503d23f2c0a840259b660c5c00b802502da016c06680ff00f6271c0bac5290c3101ee18b80cd00b601ec29d80fd057a03ec03f40ff96d60efa066c05b002e08c403d853b10161da40cf407b802e033202dc025002e0d5430f905901fd009618b802502ea0c5c03d872520b214ec07e93c50326016a03dc01706aa03fa027c21106a5005e03d83170356005c16e8317004e1c9440280fd0729005e18b82dd00f641640d583170e4a013c402861f04a2200411880fd009a02fc06180c52476140429d902d0c3216ac01881351f2a3ffc8b88f5f22ba45a400b9152835b06b42f141ab835607ec03d87250a02009c48341ad8ade123a012c53b004a07ec0b941ab862e055403d802709f2241a0cfc7a923d1067606180f306a6130a0c9c67304621eaa0c6c76705ba05fe3fa936e82ef2284a2c417385b2192c0a54001807600e4000407180e20ae20b6c05705b905ae37b86ed0899058e1f291c080ff0e0c03f41538d3e100a096c60102e6513475741118222470c89b86c7237501fe75a916d07ca458203dc07b00fe28ac012831701fa07ec09640d98ad6158c548407f862e03f43b4853707a620140a9407b862e01ec280853b00fe312c62c869f0b1645d48b8876f08ee16aa03fcb1d0a76140423f916908461a7c8ba407b862e5034816831700fe03644b886650ca21a240b18a4514ee2a0454987110e06125c1ab807a82c705ac92f816282d711fc34f86cd114e47641f18a7310362a0a0b1ca3d14ce2994526840514da1c440b140d980fe0c5c35a80d914d62a54540869f0792458a06cc6b5062e277435a807f24be1d9c18b816d26ea036434f917922de11fc2c58a6681b3221c508837a80ff1d9c18b816b12e21994328807f0d1203644b6835906ea0b6416e814503ee0ab49e284110df61be411092871ad21a6c6c893950d720af42ae80c904de08bc53a85d9072e0e6443086cf06e222a463a8cb11919036692f817702d501fe18b89710ca2199438c876702fe25b41ac837524be0b6416e81f7055a104437d86f50df20b34110928701b201fc6b4869b1b224e5435c82bd0aba032411785d9072e0e6423f84050d121b3c1b888a917ba40ac627417fa4be05de18b871926ea1ae416c86fb0dea1be410c416b8ece0c5c35a869f02d625b41ba82dd1f524f142088f63031e410a0bac31727c505ae92f831702d607a41a94173a8460f64754416d8ece0c5c0b9896d06b216ac16c80c90dde1ce40b6866e82e7073c1a9416d862e07dc16c82dd03a21bec37c82cd1f3e12520b5c76706b204b41bd40ff95be03fc0718b2882bb1c5c6fd40e3862e1d9c29c80e30e7503fe07f8ade829b05346248c3d09f6315a0a9c3170bb505360a6890509fa323a0a6c8a518f1051e1198e6e825b0b742d993c50c1d03fe59480cd819a14c446e40cd862e4f8c18b80cd2819038e37782d8819b494429b8141019a038c62b8a6f1892101462d868f0e1e497c5ef83411bf5038e81680cd0cde14dc0a0872f0ca2494418b82d905ba1bec37a86f9059a088406c807f08fe323c63c8ca90d1e0e7444b890881b30844400813502960bbc9c8864e819b40b457786650a6e1d9c18b925f05b20b744f986fb0dea1be4166861f0c3a12543ad80cd00fe11fc58d40cd88620e5a060c70310f622541ce86110dc23742007cda909ee0ee42be86951f3234e4029800f0456029c06280ef1bbe492a05dca210ac6287205bc89125463f8479d8b5e813f0a74637856514f101de5118565161900be03b8abf00ee009c05b802f0176027c28f80c10e8e157c06683390e82166469b84ab09de106c06c85fb0e3e361206cc70513be4a8c7c185ba819b0334060855f016e027c28f802f0e4a07c40508287034e4cd402681471e66)) (q (ReplayFast.packedGroup 6 0x32a0c8c191032f075c0cb81ed9312005a0cbc1972066110a058c2570161075e03f8278832f093413c855f04961d046f1869500fd02c634f87470e96065a032cac90ace2b12005c00b04f204740f84013863213ac00b400b801607c4032920b028209e434c81ed00250196119802318fe159c6554023a41600ba005c1f1049608cc00580230ace2be2011c233162d002e18082790abe4d4c0eb80650e8e1d143a5800b0ace2b241628711163617c434f8ddd032e238c1298891073e0a6425b80b0801709e42af935303ae019418080a51eae1a643a3874b158a1c44162800b15fa1a7c01181970ca2194c129844305321c64117928705f90c0613c855f26a6032c0ebc0a51eae1d0438e83f3058e0c3c11486a1009e10ac648400b8016075c96e8d4685ff19ac00b42ed8aee409a173cd9f07250b5657c884f15d50b4e06e8cb6857f45248a084d1228d050e3fa814305b90ace94f86d2852f13041df428f8e0e18e46d642478a7a168a0cbc323103e23ac74082ec80b7065c02d42118eca47520d5c2310409065e37d925c80030004037418b95a6114450d413180c6020c2309344823f4e2c278410f8356005a01bc527021d006638d873c80132bbc00c8651001221a4578401980122bc40139082801300dc841801915d2002450d811f20fe487439e871b052e091c1a48ae2823f15a427c8525224a2b92004c03700122b8c2988f710dda1cf2004c01915d200dc841800920fe1cf438d82468013159c27c852515ca162c38784970b822224442886723b2138426f83e3023e18b41598aed0012265201bc037003314dc00c403782622bac574818b15ca494401b868f032e481c50d4197a4a22b4c6a981e8826319940984037806e2b4a098caed0d461ad4842403785762a84158906a8033006401b81310ce20ffc841413195da41fc2f38ae50d46421483d84d11062420201bd07f0262065c5788719006d04c609880170bce00bc578418b8b5e133c0c5907f09f62b8c2c59081060a168c6ea828502a9062e27c873105aa0b4c1478583099e16bc2d583050422062a147c73105aa0b4c2c184f9018a11bc0c5d07d210a35546a9850f0d7e0afc15e828f063a096c573855f0afa286c7c0818b15c50b5616a847705a50b5626785af05a634a483b42d38b164202161c45911890ae697c92db09b2119c28a8226856f00fc0378fd501ba418a159c5391d1d0ab62b48fdc85572b4c43c8aec82fb1d948f4416382c605f472d406795a6019c550429da18e119c8674293852622ec31040a381463ef2149cd1102950a3e3a0857306390a2e2bd83b9204d0a262458695076639c490d42878d221a24557428395c20d14515427794560d045684271963a15a45154265990a159c657424d963a159c57f424b84962bdc2b18b0c849715844a842498a72005a123c4fb0a0e2b9211ec97d0f49030634780c0840f1c4c351858b1a01065e10384ff0a162b920c8cc150ace30aa090d25b024105060a0802e82a70ebc90341418272181403fc31703de0b7405092071a65008e34f8ddd02a601fc471400b8ede008c6c8800a827300bc32e819102723d0451482450dd24eb4460814110722b3a0c8c869048e065c3028e69275a1c0446088bf1e822d0c297902b20e206420cbd3ad118222440cb85f1047a51620cbd3ad118218147348247068e41c438090a5032e005c1228e65109a31e20c8cb4316d22ce40c88b5a847b1c1411e4247a75a28a43828288847b1a7c11e424582b2005a03bc0770ad2394200ec01d0621090616385d6847f1964262423d8d1a09c208ac4a7022901963c98064846f4e7c199422b83721f4a112c33d071108660d8824481fb0c5c07e42178c0e12ca104c0db0fc507e699681f9057904c6098814e840f2b8c2828af282a305540a881bf0269081618a8695005e005c1d983171ba505fe0bf802e83eb1ba401741f19552159c55141eb8d121ac20f4c3450f91072e72d8163101106ae333908a801f092400740bb817615942b58af48183197c06041818302298c1a08bd2825b1a4409641a78d1220820cfcc6b19060f2461f419d88fa10520c6c70113f106061a2833d14a900f601e81ca816f23fc7a385d480ff11e405b405980b22d3402c807e82c7099c19a414d8aea4a62096c343115904ae3bd84c68193033406440d983fa2842066c33f06862f4a064cb45067a2d3203fc345146d01c606c8c730aca29fa00cc52b0031016e29884c70eae1cea02cc3470686298a029c68f090d00de3b2873a80330e4416c4017862e005c00c9025141e085a00cc01905ba1fd41289255033900669058019062e005c01b851f035100de01b811d0031013e16e822f0c3100de7a0801903de05fc00c8317006e171c018804f06e60dec02d87550eae069c3558f4c809f006418b82dd029618fc44f4037a4ae00dc0bf8019062e005c16481ef05ba067c0a5837b0012139c3ab8053034e17646f9842b1bd900de92b8db302c61ecc165823700a61bbc16682c900320c5c01b8673057a07cc4598358806f24740a6401980320c5c00b851f0bb5006618b8269002e49448168018804b1cdc1808a5480331ba400c812d062e19c46d9802500ae08d41179255006e01c40b18017009e01fc1b9859f142100966d986e9003204b4338831724aa0b6416681810bb216742fe8059004a) (q (ReplayFast.packedGroup 6 0x2f43cd416988f2133c8638f9707c205b4866843b028a3cf482e813f0f063f8c3cf93171fb1046e7cb8195008211e47f18101036606bc17e87b702361e0c0b4879b09f620bc67e8761218d06be7cb8101032a010465c8fd88313106c21784350312431479e879f0f424c5c3ef81c9035e40c20e4cf9709f211e4081864104323a940db80fa835f3e5c0d781c90aa6098c26784e703733f647f141afa18e3e5c00190cf036a03dc7a58fe3038a1b6a0c4cf97086a04a63c18f3c824b000c36d4115885e4312089c1d309f2053a086c6f11e72321a07bc4d109b203ec86640ef9faa341c16140ed8dde0842075c42f219503a693e8e76816310ec05840cb8da6035466a40c5a18e03746a6824b02e502f696d92f9079a004409240b19426432201cc0e50072343a040c0e50102215204dd0d3012712f486140919cee020694f942080fb110479e404387d24264369403d84de0822003c13b1fc5000e001826d1e79000e7cb80bd2196000c867800720ba16e422e825301a601040ca8d930121001e00190cf000e031406184e901ee3cf485e8f9700861f3403e826f04ea00f485c90310372086c135818f02062faa03ec0430f3e030c06284e91e7a03c473b803901a6024a021c0c3018a13a479e80f1013639da001c0070006010c82e8095017a432c06980811cee03cc07490bd1e7a01f4863806308b6032c0588f97034a010401e808f0f361f4486182a506c6434a058c04320ba020473b80e91e7a032c001800701a6030c861864b052a3f8c81888df0161032e00380c3030a062444c9030812b06cc861864b1fc50206003806b00864174863830301da42f402e80951fc606cc05e90cb08b6034c065929f010242e410e90c28197094c06982b2812b001c00180c3021a0b1c09a4043817e03142a690bd018613a479e80f1022900f600386f90dde1bec13782750079000e05e90cb099e000c86280431cee3f543c792db018e431a021d0c70006431405e90cb099e031c41e9367008500f611b90b8800702f4865800308b6431a001c4cf000e02f486590c30006433427390c71fc603bc73b809502be417491780ea8007430c00184f9000e1bbc37d84f301e241740748f3d00a2133c0038253017a432c05f82f5218e3e5c0ca8041212643241c682d12511000e86184cf000e02f48658e77019641740018fe305ea431c0af87df007a06c4818832f251100f62de80d313d60782001c0bd2196032c82e85bd04a6034c0d780cb20ba06cc267800704a602f486580d3025222d40db82df000640c495083550079032e267800704a6031406184e91e7a1b4c3c792f901963f8c075c1b720620a5419781f327a9032e00382f503ee2d9204ac279218d00f62de8d2f13a1001e05e90cb01963cf400390c5007a1164107403d81963cf401e90cd012a39dc075905d017a432c2de825301a6044c66f89d08227025414c8e76800f032c79e8113000d032e05f80c5000e032c82e854d217a025408ace7704a6093412c40cb8602025686380bd219603c482e80e91e7a00f4866837903ae214a021c0e901963cf201ec0ef04da3cf405e90cb218e001c12980c5018602fc6bc8e77060641742e7854d217a025401e8043218a045486487ad0b52133c29e887e808702fc062905d0a9a42f405e90cb08b613e42c1825301a60dfc36980390f221e649b3883510b2169c04883a109060a04156403da17a427c01e93dd008504561c684070b9e015c30f8e17052e1eb410584e704260452181cf3d060339dc04d82fd8f3e02c2136c25301a603a473b826d056701bc14cc03b1f2d09b6136878e84f3133c27383671fc509b696d800701d2044c86280ed217a39dc05e90cb218e1b1c86988310c561f0c107c43b2191044e07690bd01d239dc05e90cb218e116c0698d4d0c561b1c01fc83121a5001e01f8006812b02f486586cb21a100fe86780c3018a02f486585b920ba13a479e80f7217a093406180c5017a432c2dc905d09d23cf40788e7704a60962003d0cf218e00fc79e800720ba03c414c8e76800f01f403180bd2196117412980d3012a001c6744095817a432c22e82991cee03cc85e82a1218642e413c885326ce034c021909f041e48ec136826f06620bf404a409b84a60aca01fd0c7219e0c0486480eb20ba03b485e80e91cee018c05e90cb219e117412980d3007e431404d844709060ad442982a12686430c85c8d05022640c201fc45d007e1fe201ece77007a427a180c0bd2196117412980d319be03a473b80bd219610ec7ea90c4853302f4865845d04a6034c66f829885fb0624818429984a61b4a065c0f1019509e612980bd2196034c241424d84de09fc13a824d213d094e05e90cb04a643341f090c684cb06546898fd884a702f4077816c84774fac0d980fb827e3f8a077c0e91e7a03c482e813f1f2e21947f140bd81de03d479e8e77017a1f3a07cc3e9218d02f63c893670f1e02f407a8e7701f241740778f3d01f642f47cb819504761e8c2df909f04de42e4979820f21860c7c90687532061093691d90b8849711ec86141f1866242e20ebd3670161065e2738fe281974174058c7831f2d0196380868f1101002e13c800b04de09f403280cb04f2002c137827d05be065c017834d01620ac46fb825704ca064615d831b222102c606582c5001602c40c840cba416) (ReplayFast.packedGroup 6 0x39dc01d80ef07f62744862879910b202c2010c007219a432c7cb90c70042431403d90008043432c00190cf00223cf404284bd21a61b0c868840b002200e2003d0cf000e008402b8011007205b202bd0cf000e000c2378e068073013479e4021a19e3e5c01c80571cee00ec06e806f0f224d9c0108441025100867cb90cf00ae39dc01d80dd00de1e3c86380111e7a00847f181b300f20232010d0cf0072004479e8055010a001c0108ae5218e00048648461070a3e5c02b8e7700760374037878f25b60f3c389806309f2020c0018d771af2073404681b1012a40c4861810b244612f417d90d3071e18cc01a81ff0eda04140838923094102360428001219211841c292db079e018c04180030fa2034423b808b8d4e434a02bc039000e000c14240119f2e0654008403f81ae03742248f3c8073000c01c846f000e022c2494039800243248638461070a0084862808b00721e4402b83cf00c6074c04190cb056e039473b823b0c561a9c01f408ba18a000486490c708c23e5c2d785cb2196039407784831cee214c42b93670fbe1e0c79e88cd030a04fc1b28fe280af008400090c9218e0e14230883d2676215401c85af0b96048c8654039a68600048648247083d00868638001219200e47cb4007a18e00048648f9707ae008429a80070073133c273900b01663f8a010c3d700024324863838508c23e5c00184010812101c8658e7721a2039401d806f00421e3c96d83cf012605ca003c0012192431c23090c5000e103c2068e77018a4342003d0c5000243248658007082639dc7ea878f105e091c17b4007a1a2008486580030d86026a000c0071e7a000482e8f97032a004401c90c50092015c0c480bd1ced001e00390c6810304fc73b4007800e023404580030231001e21a90cb007243141ec845b0002417407290cf0b72120c42a80812676001c73b408d886a432c01c90c507b2116c000905d01ca3e5c2398429219e02340da85b903be120c0c2818710a240c415c8c331fc502ce9188fd8811b431c01c90c50fba4a7c7ea8e772676433c003c0f7018d00060008f3d086a432c8638057000e015c0598039218a023473b8fd50f1e4be40018227039102ce7cb8101000d02360a280568003015c0a280b3011a39dc06a8e77099e00e486280571f2e431c4f780010f1e4b6c97c8cf301720a747a58196817b27bc06540b38072015c0a289ef00ae00e47cb80b32062063c0a28e77218a012406540b38c7a015c09d8fe30166433c7cb81010072431486590c707b2116c047c22709b21f1c4228cf28073015c7cb843b1e7a00e4863842f2196004406d8195031e417481881451cee05b4000878f02763f8c15c80b3219d015e7cb80571e7a433421a843b219643140478e771faa1e4441a9001218d023e02b8f3d0876431421a90cb219a3e5c8639001106620dc96d8855201a0de40af8fe280f720dc42a837880af015c82e808f219e3e5c0ca8011219a044c0e6812480af43347cb807b1cee035402b9031031e0bc408a801080af01ec73b90cd218e0fa4369879510da1e4441a878f25b6106c02b90cf1f2e154c05e842f0642431426784b906fe4ed426d8511074611a432a828e817b106c03d8057219e154c73b90cd218e0fa423980d5219600440c29007245a03ac7f1407ba19a431c03d90c5085e432c1f080bc80f7431c86681371fc60f6c863837f1f2e12e402084d502d24ed405c807a82d312e402087ba81f7404491886f0817b431c8668f972196004406d8185031e40c409b8fe301d603ec86785b5017903ee2a98473245903ae2d780bd219e154c1748031245102f622d82b919d1023e7cb8041219a035c0da81950b6e33ba02bce7701aa015a03cc1cf2185015e86690c91f2e39dc01d805721960fec2da845d17d1015e8668e7700ae3e5c01d80031af210d4218842f08663cf486283f5019606140ca818f20ba40c443a83692185015e23c90cd1f2e39dc01d85af091610d421790731e7a43141fa84b900de032c12c87910f2a06540cd86910bb620d44368c01074a144c158865d0f9501467cb803b08da432486383e909a2011684c806e807b004407580e8802300440b6801101d639da008c0450022015c7cb80fb02023f8c0819031038a432c02080031076434403c813707ae102482e90cd0b7a1b0c36590d3217a0804864803d05790046001909f002209bc13f82bd2179004686580db1f2e0104047879f267605a48688045017a014407d81032062021c0808fe30022000c03c813707ae102482e90cd218e16f43f7845b079e06d40b990c3097a433a0b4c0bd008a000c24d40bd817a39dc0b68788817b09bc00182bd0179057e09b905c81f7432c07d8f9682330b9486140fb81b601044574045a1963e5c02090c50f3a1ebc73b879f0f6e01141f680fa808b432c86287af0f3e1edc3ce8e771f2e010402280fba19a04647cb810101f501163d7879f0f6e036c25c8c8700220112075cf970082032a05ece77213e0b0485e403981d600e405e8e76807305a401c815f20b900e67cb81950071057e26790c702d2036c7cb804100de116c3c792db079a0044003815f245e000c1b3822720ba07260e890ce817b10ec79e8169218e116c2678f97017a43340e4813720ba1e0c9e483788393000c27a81d1029d02f67cb8145027e41747f187830366)))) (q (q (ReplayFast.packedGroup 6 0x13540a290cc800700447cb8fe30202000486490c7070a1184031800520ba020c01c900b00061efc9a193670ec2108429e8021219e1514818803d030a068479e8041012e1dc413781ff04aa099c85c403d800a41740de81bb1f2e040400090c908c2020c9648145219a03ec1f083e7218a432c86885f5088201e485e88491e790086863800121920e142308fe300720f543158831218e0004864838508c23f8c01c83d500061efc9a184210d5a434a001c0012192431c7f1803920160f5c1c2846100223e5c08080630106000c0938227036e0b7c86790312186094484f8047004210844258775040635b485c40218006021c25e8001004100e67cb8101000243241c28461000620f44209343245e10840938227036e0b7c86790312186021c25e80219ada2782008cfe3218e00048648f971cee00ec01080390022402a01cc0211f2e39dc01d8fe30202000486490c7070a1184031800520ba020c1eb816d07d20fac86690d105de434c01c90cf0376089c66187bf0f8e07fc9a1884508420f544f086af02ca037c06a90bd1e7a0a341334039800a205c82e40219cee3f8c863800520ba133c26c84d5219e43340e185cf00423d9c0b64021800a41742e781c31f2e00ec00090c9218e0e14230802121960384037878f25b620bc82a876108421a7429e8f4921a5008600281dd20b900464208845245e1e640548f4a800b00840088f3d0072001402e8448800b001401090cb01ca00048648463036a020c7cb803d056a4d14863804902da3f8c02893d0807b00f47f1803f0093008486590c7009205b41f0805e809300048648385253e4cec01090cb01ca3e5c1af80511ca639da01fc02100223cf401f90c500aa021400290cb0b7203940da858300023e5c00187dd03be07840c28187055e029c2239031217a0a34148810b1866085c10f8554807b008400290cb0b7203940da8003009242f401e93170fba267a01ecf97020200f400240499f2e04040028021219616e407281b5055e07843ee90c7262e089a01fc0390042004479e8005219616e400090c901de112201cd0c707ae00840088f3d000a432c2dc80e5000243241c28049218a00fc86684d106be4cec01c4049800243241c280050042432c2dc80e508c603bc2418e7710aa014499d835e807f0f5c01080111e7a001486585b901ca1024048803990aa02c2010c005036a00048648f97004243140248039009600fc1eb840f1cee431c06e806f253e04c201fc04b0072008400281b5000243247cb90c7007e04c4035931700ad01ae01c8f97004243140248005036a0004864803f02624cec94f806f2016014473b405793de04fc07b81b8809700048648021218a00147cb90cd0972012c818806b0a7a01b4495805718661af446a807b07b6431a03dc005219a16dc5728c39059e179c0d4802f187d01b600090c9004243140028f9709720e041eb82f9218d01ae86680012192001401090c508c60e0402b82f310fa4d0c20f405789a2431a025c103030e151464388fb0dcd00e601c804b1cee431c028c0f70009012e01090c5000a431c05580012192118c6a6862b0d6e022a01cc0ab1f2e008486280490002432401c8e77218e27bc02240398002432401090c5070200147cb803907ae103c8638797219900e601c8fe300424314002858300023e5c02581032062071403c86bd1a7e431c6f68ae507b6017a025c0391fc6014485e8805213e02d40558021218a00140da800121923e5c001805721720aa410190c321a6012c67884910fbe021c04285af1d0e077a02bc0391fc6014485e8021218a00147cb90c700ae043402fc13f2199015e7cb8185032a428c79e405180060a8415290c32172434c0448cf0807300848628f97000a3f6401c8e77035e3cf40268f9702020004864846307ae023c8634039a45e1e540558f9700424314024806b13de01ba010c1d3004249f40a5402180720f5c01080012192001423181b5010649f473b805d01ba015c8188087038a017c8688051219a01b4863853d070a30cc35e807905a604c42d7858526760f5431586710e6216b203cc0870006034423890d3055207c4861405181ba0014001805101a101b6863927d00ae40c40e9806d0002432493e8e7701ba01740028463036a50aa036c10b038a021c00180d108e2434c15282a9217a430c85c8331260a1cd444f405f87d6431a02bce771f2e000486480050a8a01b201cc0210072433402b9031010e01e40e28081000243240028463036a3e5c001805d00760374037878f0f2a4b6c417805f0fbe077c068847121a6431c1c2900b20aa1614357842480f3015c00090c9023601f202bc039219a001400090c91f2e040c2a2878b0dce39dc3e69317027e3f8c01ec227218d00e60108005036a3e5c2db80e90076274496787ea80433e5c0ca807c800b0004864800508c2431a003d00121890016861800703a605547cb8007219a00e486284b9219e000c00290d3060e12f479e808719ce040c81840059f2e00e48628049219e073c001802108de148c85c81d30552001425a8087010a40c40d2860f1e7a23b4a0240058002432485c867d218a42f401e8801213e48dc3fd8243000900f685e86c521a100e601080e9000e433407c8f970042110479e81950079008600390cd000243247cb90cb002203942de8f3d0042) (q (ReplayFast.packedGroup 6 0x1484a078005800a2b6200cc01300320014299940f15b1006600280130b46006460c8c210b16010c18d853900e62b5200cc0e3002500169058ab706aa0b7c0098019069a00140478190800b004c92f8005014a160401b82cd03c900de92e80128033497c009cb1300be2c52008c2251b16097c360849e800b004400c80e300ae004400c8a2100d2001400987010c76014c56c8aa7161a1a4c0f4401380262ee2002c057161e019400280bb006d0196021801880a7006418d80190022113c00c831b00a60064008800516221c34351806b04420b5c37d86f5102605f4005875f23b20192035c64d00a501a679b801880a7015c58740138c56004c334809318461ef42d28451104632242c191d90a4237e425f40378e02014c5884019806e2c52008c037162a002418d8011003213f42838b010bce2c3200cc04315e900460218af500860024002801101760302008c31b0086005c02b80051516308c04f801103a6076464b853700320552008c0171846482c5dc8703054e40f44128823279a476466b925f17e600447914057846600dc58a8057000a19ac11f803f13120a24750800b00d21c0c57a40699602211c4718069193204f46524069840e2c3202bc005002e482c55b8ad9011e37f4589403780ae001401b8ea1044500de03b80bb006e008a02bd20b035604e458740118cea3282002c005002201a41a280571e82308a02bc01124aa01ac02b8069068a0c5c613406980ae2a44002806b1515015e0438ad9068a2882008ca2106822b1a002c00503ce015c0d5823100d20d0452d8011152101a65e6801117ed015e02b8a3106822cfa02bc33f068e293a002ca2100ae00141a38b6880af001416481ab00d22a3c653834506323092002c057000a28841a28b15059201a418c8ad880af28841a38aa6800b0b243a18705040a06ac0138235045a058c02b8729117e476475180a71de2001401740a796ce0d1c546409b8cb6198c59340978aea1a64052842b074e114a011c017004500f60a4803c8097012c00b409581860b6492a814d24d501be6958d28809714d40374019a406012c40085370bce1d941e9814304a206b400c40439bb6010a00dc01b0009024e64f863b192d023e7a28aa6807b458404880f522da00f48b983e1001100f604880f522da03c484180f301a601347b0813f20063e9c0d9803d22ee024c0478d5906aa0b7c930914a812744647b0826f04fe19dc855925525e500f60d985b90079024612882dc811f01347b092ef07863e9a046c689108d012e3b285370095022e076925c81131c0447940878492503a041d1870fd22a22031c67f00c502065708a2b03b22c7203ecae1145607a458e407b828e069a03cc4af0bd501ce27d9170801f0a2c007406f8ed207ec0fc80fc80db482c0fa406ba41604e2034c23105ad019e3808bb680c708a414f405180a2510a02fc02710d10156380805480bb482c090405b8ac63482015cf8b02fd0076015801c80af1bec0e540558d160972023c793066d00663b285e7240614dc7ef904d0bca0554667814f0036073409a400980b60c6c02d800904420064575801715a6482c3268aed0e322acc34780570086497c10888b115862ba4005833d02ba0fbc5728525228d00260238aa10012005c0a9404780b60fcc559801715a60d0c1588dfd15dd006602d831b05ba016c0048055002e2b4c02b82311542006402e86510c3a199402382bb1b3a328c005901f0259017649b8235003205d202bc00900b61c043818aeb15c6015618d81c680130154559800907e6016a02ac01715a6286c02a8ae903b2016c388805d15c6017c572871b0a2e128c02b818b207a07a42c188270db2047a02fca1b00aa2ba400b8ad30326114202ec01715a6286c02a8ae903b215a438182a700af005c56982df1436015457481d9068a016c155868f00ae2baa02ac05b0a6e1d94004804b86360f4a004c00910b608c42c840198636016a004c0171436016c025865100aa0174571831b15a6286c1a2805b00320f440048ae515d222dc06c81fd19261c3c0c98569030636ec6804055802e2b4c02d81d900aa2ba202ec01715a6286c2b58703054d015618d92028097005c5698a1b00b601540ec8ae91fbe14dc18d8ab32406084437686ef0dd61c649078aed0462012c5504055802e2b4c50d83450442016c02a823115d62bbc34f8f5502ee15a42b5856508362ba45718ae70da201cc0be405580aa019a02dc01700462bc202bc6650e32015c311875503c5015e559871100aa005c1188ad3008e3a5455040558d3e2bba010c54f10e20082028c5ef0d1e1a8c47188e511ce224444987870a9218dc1ec86cc80971c54351823c8093095c564404780d22b4a022c31b05b9010e18d805a808317c40c6403f8cd60a6a01ec4d904c900ee5938b0b07922bc200cc517003100e6387858b0e064d82014ca87079229c2010c4990331004617f80fe800f482c0a04005862e0082001c6a304c100060088003218e001482e800121923e5c00390cb026e39dc0b6803b01c20112003c011000a417400180012192431c1c28f97026e39dc09d803b219a010c1f48f3d015a110441a80068023001482e8003027600442678029003649a40a84029899e001482e8003037e49a409a80218052045a008c00520ba04dc001d0c7000a41747f180110006) (ReplayFast.packedGroup 6 0xf40238699001a00b40288021001e005c03d8479090a177c032906d013e009c120805b0682024c0258039061608e402f858f026500a60068013008e001420d804f00ce00f4007869900f63ef469e822104620e6400380bb0081008e34c822f01450036027801702b2011c033807b00ca027c01381610682024c2c3800c800b008c01480810f2602841188007045e0884027902d0d3200b40098051004205dc5af889d0126012c473813d0eba00d42c18053000a015a014c067001e013c03d802b00421a7c032834110f609ec44e80070cda00a202dc07b0682020a015c067013d008e033804f002e011c02d81590046013c04b858712c621dc4749265205a00aa023c699009e369c023405b80ce013c122800f00f601a457b806d0b0e0d048f9805a80d301a41a08ac90fb20082034c07b1102029443781610199019e08e804f809e019c04f802700d20084381869f00ce003c05a808d11c6335c044920b00e50226033800f00f61d3440f808d11c61a049c0876308361b7c2c1865702ae0584009809a80d3019c00780270e06008400f8059011a238c00f80690042017c3878ddc80cf482c033809900c9019e033804e81071c449c080818d3e0082033c04b063e0d3403d808100ce02ac15d82e680cf0cf403d826f0466001c196871100ce02249c08487101e207c34f80828103002c37180ab067a0202038c17b00e10286057801f803e02dc9058dbd000e00840508701003e003c44091d91bba1c4402540698132034402e82e100d21a4406080a90e1a003c01380d38e064e02034c743059201a42fd83c50f26163c24a8db480d3003c170832d016600847a08059108e238c798920b0095001603480048083010401040d180ba0d1c04f405b80b6152c0b08022819b2b244b1806c814b158c6664099803e2d62040cdfd0041007e371801e808f3d0416482d90e861dac90a8013003e024c05b8081009e161c717830d0095007e3c982c90d32160405285a1042a3e3c00f86a9019a1214246804701a205bc19a85970131033600b925f0ed500261ef800881970f9400440c787d2002205ec3eb001102e61e48008815b14f493b40058aae001204dc559000901c62ad800480d305e4002405589620012029c4ab000901463a08004807b0b2c02940398ace00e201bc02f24164994039402f815a095c193402d83aa0012014c10f0181003e01680b9018e02e4016800f000e00a44278009007a15940178069093a482c01582c50cbe0084003803d006e00b405c805507320bb2014c02d109e00a405c855f0592005c905833b0a560424339812a807b0b840164029805a213c00480c1005210dc0288006805b027c2b580268053032c08480a90ce2002404d80c1017201c401086b5005a34dc8da80bd0ad600a2016c0c10be619c4004809b0836182c8da847907c200b401e91c28197030405c87470bee106c63680208193197c00440c7998e0012003c007164500de0038036818b001c5f74081800e020203ec00700f901ee003807a8077001c01d4029800e00a2060c007164d02f6003819e8177001c13b40b9800e09c205bc007050502d6003818080b3001c02c4071800e01c2059c0070b1902c600380c8815b001c0664025800e0092055c00702cd02a6003842c814f001c72e40a1800e069a04fc0071455025e0038a988127001c58e408f800e2dba03bc007169901ce0038b8280db001c5f3406b800e2cea034c00714a901960038ad080c7001c5b1405f800e2c2a02ec0071561013e0038ae08097001c560402f800e2a1a015c0071495009e0038afe8047001c53f4021800e2ca200dc0070d3e2dda00cc4a5000900460ed820d07f1001e00381ab000e004400d85af00321a54010800504fa15cc01393ad118e1e1c0368a1d0a12008c1d9805f016e28a2010c0070036161c010802b0a1a0024427898913162bea015c7f1003500866c7801a80330a1c00d85690446001c1a3802b0045001e0038019004e241c59040198036001c286850905a90046036801b000e00bc0258945144a2b2c57c87050a121cac4608011067a0cfc1718adb15562c144a6802104b60014027801906de0282008c01b000e004403f8ada8097017400d8ac50a1236244638787005e012c01186950b0226241d98acd004e02dc567405d805e012c0d5805d067e2a8c00d85091b12231c3c381ab00461a542c0898907662ab401380b7155d017638281ab003616bc0058027050e0f72025c1ab003616bc0058a1d05d628542848691105500be0038185005e0bac1a081ab159500be00d85af0016001c0178acb158a06ac284882b0d222a7a017c007005e01740258af880bb006c2d7800b0a1201740f5882a80bb00bc025c989004500be00d85af0016001c8198b1f15f601743828509022100ae819898900b9006e905802f2416008c0328205035608b4015802700362aa434886e9001612ec7a0806280370c5c3b481fb0096006c8e240658046001c0ac8b1680c70cfc564405f9312289a00dc2c9003603f41d4812f1d6626fc02f40218ac21424010405f8a36067202ec1ab155900ce427805c803b00cc00e4057a0da0904391404f802e025c027405384524ea200cc0a5002e1a6404b81710b3e3d5c00c403794961c5c543403596160504582401980c600d2009c573000b001400b80130032))) (q (ReplayFast.packedGroup 5 0x5c00a8005281e18ac1278001001a3fac0d1806f00250056002862b002a14e4002800d281e1aec58186b71a5611dc00c4015800a005429c80050c56093c000800d281e01bc7f54019a292190c8a340178a72001200ac0050c56093c000800d27ce2c0c7f58539000a0004a0785c30b6e0d440e0907b0c6a4212009c0010b864f9c26987788017005c005834c80233a9c8a280cb2281003e00792550699003e0438004801b022c0024007800e003407a8090801b0014026800d008a050c1288095034900360488005001a149400280c30822179c078804d001e482c00b800b069a0fda007d20b002e002c1a68f2514450036078800d00ea030c05f920b029e045c09a400d800a03c40618537060a0b6400285372416010c026801700160d3444c8f252292450450f8a1d144613642c9400ba4be0012003c31b000b001408480070e02004c005800d00421a2c03e400d801a0014427800e801b002c006801f0035003e008838b0ce64622006c013001601640078005109e001c1768399001a0082009c01300660012009c005000e0b8400a80b3004217c400980191a2a50641cc83ab274e10742e282210c2a223c01291d900c64e8c0474013800a0b840538247004202cc00580990162001c380920b25561acc1a691050026056c024401ba4160d32009c00505c2018c7b7808e8023007400d80990016001400880b1241600cc035800505c2002c03b801301564f8200ac0150009007600282e10046030400e805e8047001400d826f083a4e9c011920b06260b6c012867302d500961108007000a00cc04c857f00160b84a0c925907323c9c0ab80210e66223c8ec9377006e00bc0624023909e001200ec005109e02e200dc00f000e002c002884f0022016400d8021019209ca00dc0b3000e1c0400282e100c61c3c00d938080230044002884f071500460088005109e19ca008c0110182002c00f80050afa482c1a68dcd242a007420c8fc30ed50046002884f05c218ac01d400d87162072005c6e9000b013c816804b001a0c7c0028011004a002c011832d00f6020a011c023018207b402740238d46009a008c04f002e008c905807f00220304054802680230044333834e804f1c34006800b000a01ec02e8027067e034a009c013011d008e02780170b020c5c905807f24ae07bc34a86f9178e0a4a006c00d00c9004e2c58062801b3d04027400b809e09140054005800a08cc1964005808e001420d804f00ce00f40068013004600a4042802b0b8a00c402a8070805700a4042804f007a011c011800d0026001420d8017005612241d38546805708c4003822100520274042804f00ce) (q (ReplayFast.packedGroup 3 0x226c58f8651211a2c92004c005001a001c0008b1900062c1c0218539240a2bea003c005089e000e0058009227e00140038ea704d2000c21f9141087a031c05e9147078e452a004c00b000e3a9c00491408007001c00840018002002c315801300064532009c0071d4e18ac8a080cb0d6e4512000c0050c56093c000801324a2005493088311fd50056002801324a222c43158013002a093c7f58000802b001481b874f0a42494438d84cf049e000403090410d761adc0678d2b08ea45148a391432292444463384ed0b6a039c151807900a6495411580ad2075004e002862b002a005ca0780130d7634ac23b82be8027) (ReplayFast.packedGroup 0 0x50636482c00782dd04420014003800300022af43888009007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38135 : (runProg 6 (evenMask 217) (s38135,get4 s38135 0) p38135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h56 h63 h64 h74 h76 h84 h87 h90 h94 h99 h102 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38135 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R Z7254 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4652,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,Z5588,Z1855,Z1855⟩,⟨(R u121 Z2547 121),Z6727,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7450 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1090,Z5022,Z1090,Z1090⟩,⟨(R u56 Z2049 56),(R Z5779 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2740 u61 61),Z6813,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4056,(R Z7650 u28 28),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5157 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6889 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,Z4332,(R (R Z7776 u31 31) u99 99),Z650⟩,⟨(R u1 Z1666 1),Z5425,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6428,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3327,(R (R Z7058 u28 28) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,Z7284,(R u65 Z24 65)⟩,⟨Z864,(R (R Z4913 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1894 u38 38),Z5625,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2607 u122 122),(R Z6746 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u102 Z291 102),Z3805,(R Z7505 u99 99),(R u102 Z291 102)⟩,⟨(R u7 Z1132 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5824 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u56 Z2829 56),Z6833,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z512,Z4116,(R Z7705 u99 99),Z512⟩,⟨Z1464,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨Z2276,(R Z6196 u28 28),Z2276,Z2276⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,Z4396,Z7808,Z680⟩,⟨(R Z1735 u38 38),Z5452,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2440,(R Z6500 u31 31),Z2440,Z2440⟩,⟨Z3376,(R (R (R Z7128 u28 28) u31 31) u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7359 u28 28),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4957,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1963 102),Z5672,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2652,Z6762,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z3859,Z7583,(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5100 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2164,Z5972,Z2164,Z2164⟩,⟨(R u56 Z2882 56),(R Z6853 u31 31),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4162 u20 20) u84 84),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u76 Z582 76)⟩,⟨(R u62 Z1510 62),Z5229,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2306,(R Z6268 u99 99),Z2306,Z2306⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6964 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4490,Z7848,(R u71 Z739 71)⟩,⟨Z1767,Z5489,Z1767,Z1767⟩,⟨(R Z2477 u64 64),(R Z6572 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3425,(R Z7160 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R Z7416 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z4987 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z5703 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2680,Z6785,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z341 7),Z3881,(R Z7612 u99 99),(R u7 Z341 7)⟩,⟨Z1355,(R (R Z5125 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2212,(R Z6029 u74 74),Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z6870,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4214,(R (R Z7752 u28 28) u99 99),Z609⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5281 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z6344,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6999 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z783 u12 12),Z4592,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1823,Z5530,Z1823,Z1823⟩,⟨Z2500,Z6672,Z2500,Z2500⟩,⟨Z3488,Z7210,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z7266,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4668,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z5592,Z1859,Z1859⟩,⟨Z2563,(R Z6733 u74 74),Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R Z7459 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,Z5029,Z1101,Z1101⟩,⟨Z2061,Z5790,Z2061,Z2061⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6817,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4082,(R Z7667 u99 99),(R u1 Z398 1)⟩,⟨Z1393,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1393,Z1393⟩,⟨Z2254,(R Z6112 u74 74),Z2254,Z2254⟩,⟨(R u57 Z3021 57),(R Z6893 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,Z4340,(R (R Z7780 u31 31) u99 99),Z654⟩,⟨(R u1 Z1678 1),Z5434,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2406,Z6448,Z2406,Z2406⟩,⟨Z3337,(R (R Z7072 u28 28) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7298 u31 31),(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1899 102),Z5632,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2612 u122 122),Z6750,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R Z7526 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z5066 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6840 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4130 u20 20) u84 84),(R Z7713 u99 99),(R Z518 u12 12)⟩,⟨(R Z1472 u61 61),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,Z6212,Z2280,Z2280⟩,⟨(R (R Z3093 u28 28) u64 64),Z6933,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4414,(R Z7821 u99 99),(R Z702 u94 94)⟩,⟨Z1741,Z5467,Z1741,Z1741⟩,⟨(R Z2451 u127 127),Z6516,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3384,(R (R Z7136 u28 28) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7372,(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4961,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u102 Z1969 102),(R Z5676 u117 117),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2662 u99 99),(R Z6770 u31 31),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R Z7591 u28 28),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5108 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5992 u28 28),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u56 Z2894 56),Z6857,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4171 u20 20) u84 84),(R (R Z7738 u28 28) u31 31),(R u76 Z592 76)⟩,⟨Z1585,Z5241,Z1585,Z1585⟩,⟨(R Z2318 u61 61),Z6284,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3192 62),Z6969,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4506,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5504 u117 117),Z1773,Z1773⟩,⟨Z2482,(R Z6588 u31 31),Z2482,Z2482⟩,⟨Z3441,(R Z7167 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,Z7432,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),Z4994,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5757 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2700,Z6790,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z361 71),Z3885,Z7618,(R u71 Z361 71)⟩,⟨Z1368,(R (R Z5131 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2228,Z6044,Z2228,Z2228⟩,⟨(R u121 Z2954 121),Z6876,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z620,Z4224,(R Z7759 u28 28),Z620⟩,⟨Z1642,(R Z5288 u117 117),Z1642,Z1642⟩,⟨(R u62 Z2364 62),Z6360,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3306 126),(R Z7007 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z790 76),Z4598,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1827,Z5551,Z1827,Z1827⟩,⟨Z2505,(R Z6713 u74 74),Z2505,Z2505⟩,⟨Z3500,Z7222,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z7270,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4714 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,Z5610,Z1863,Z1863⟩,⟨Z2581,(R (R Z6738 u28 28) u74 74),Z2581,Z2581⟩⟩,⟨⟨(R Z269 u38 38),Z3776,Z7466,(R Z269 u38 38)⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨Z2074,Z5800,Z2074,Z2074⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6822 u99 99),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4092,(R (R Z7688 u28 28) u31 31),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),(R (R Z5167 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2266 u12 12),(R (R Z6136 u31 31) u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6897 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z658,(R Z4356 u117 117),(R Z7792 u31 31),Z658⟩,⟨(R u65 Z1695 65),(R Z5439 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2413 63),Z6464,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3352,(R (R Z7088 u74 74) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,(R Z7322 u28 28),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),Z4929,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1952 102),Z5641,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3832,(R Z7547 u99 99),(R u7 Z309 7)⟩,⟨(R u56 Z1197 56),(R (R Z5071 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z2839 63),(R Z6844 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4138 u20 20) u84 84),Z7723,(R u76 Z529 76)⟩,⟨Z1487,Z5212,Z1487,Z1487⟩,⟨(R u76 Z2284 76),Z6236,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3114,(R Z6939 u99 99),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z707 7),Z4448,(R Z7828 u99 99),(R u7 Z707 7)⟩,⟨(R u102 Z1749 102),Z5474,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2455,(R (R Z6536 u28 28) u31 31),Z2455,Z2455⟩,⟨Z3390,(R Z7147 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,Z7399,(R u65 Z65 65)⟩,⟨(R Z969 u87 87),Z4973,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u102 Z1974 102),(R Z5683 u117 117),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2666,Z6774,Z2666,Z2666⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3873,(R Z7595 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1279 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6005,Z2194,Z2194⟩,⟨(R (R u56 Z2904 56) u64 64),Z6861,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7743 u28 28),(R u76 (R Z596 u74 74) 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5251,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2332,Z6308,Z2332,Z2332⟩,⟨(R u126 Z3197 126),(R Z6985 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z754,Z4560,Z754,Z754⟩,⟨Z1789,(R Z5517 u117 117),Z1789,Z1789⟩,⟨Z2488,Z6616,Z2488,Z2488⟩,⟨Z3447,Z7180,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3735,Z7439,(R Z164 u20 20)⟩,⟨Z1077,Z5000,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5764 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6800,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3903 u20 20) u84 84),Z7630,(R u71 Z365 71)⟩,⟨Z1375,(R (R Z5136 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2238,Z6056,Z2238,Z2238⟩,⟨(R u121 Z2958 121),Z6881,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z629,(R Z4240 u117 117),(R Z7763 u28 28),Z629⟩,⟨Z1652,(R Z5299 u117 117),Z1652,Z1652⟩,⟨(R u126 Z2380 126),Z6392,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R Z7018 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z797 76),Z4614,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1831,Z5559,Z1831,Z1831⟩,⟨(R u57 Z2512 57),Z6718,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7243,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7275 u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4907 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u99 99),Z5617,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2589,(R Z6742 u74 74),Z2589,Z2589⟩⟩,⟨⟨Z287,Z3787,Z7474,Z287⟩,⟨(R Z1124 u94 94),Z5040,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6829 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4104,(R Z7695 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),(R (R Z5173 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2272 76),Z6180,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3046 121),(R Z6907 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z665,Z4376,(R Z7798 u99 99),Z665⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨Z2428,Z6484,Z2428,Z2428⟩,⟨Z3359,(R (R Z7100 u74 74) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7346 u99 99),(R u1 Z36 1)⟩,⟨Z917,Z4952,Z917,Z917⟩,⟨(R u102 Z1956 102),Z5665,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2635,Z6758,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z315 7),Z3839,(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5095 u20 20) u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6849 u31 31) u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4150 u20 20) u84 84),Z7729,(R u76 Z578 76)⟩,⟨(R Z1497 u94 94),(R Z5218 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u76 Z2288 76),Z6252,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3119 u122 122),Z6948,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4478,Z7843,(R u7 Z720 7)⟩,⟨(R u102 Z1755 102),Z5482,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2463,(R Z6552 u28 28),Z2463,Z2463⟩,⟨Z3417,(R (R Z7154 u74 74) u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3696,Z7406,(R Z87 u74 74)⟩,⟨Z1038,Z4982,Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z5691,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2671 56),Z6780,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z337 7),Z3877,(R Z7605 u99 99),(R u7 Z337 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5119 u20 20) u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2207,Z6016,Z2207,Z2207⟩,⟨(R u57 Z2937 57),(R Z6866 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z602,Z4196,(R (R Z7748 u28 28) u99 99),Z602⟩,⟨(R (R Z1627 u28 28) u31 31),Z5271,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨Z2345,(R Z6324 u99 99),Z2345,Z2345⟩,⟨(R u126 Z3207 126),(R (R Z6992 u28 28) u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z774,(R Z4576 u117 117),Z774,Z774⟩,⟨Z1819,Z5524,Z1819,Z1819⟩,⟨Z2495,(R Z6652 u99 99),Z2495,Z2495⟩,⟨Z3469,Z7194,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3741,(R Z7445 u28 28),(R Z190 u84 84)⟩,⟨Z1081,Z5015,Z1081,Z1081⟩,⟨Z2030,(R Z5770 u117 117),Z2030,Z2030⟩,⟨Z2726,(R Z6809 u31 31),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z369 71),Z3947,(R (R Z7645 u28 28) u99 99),(R u71 Z369 71)⟩,⟨Z1384,(R (R Z5151 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2242,(R Z6073 u99 99),Z2242,Z2242⟩,⟨(R u121 Z2962 121),(R Z6885 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,Z4322,(R Z7767 u28 28),Z644⟩,⟨(R Z1656 u94 94),Z5418,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6412 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3323,(R Z7045 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z802 76),(R Z4633 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1835,(R Z5568 u117 117),Z1835,Z1835⟩,⟨(R u57 Z2524 57),Z6723,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,(R Z7249 u28 28),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7255 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4654,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,Z5589,Z1856,Z1856⟩,⟨(R u121 Z2548 121),Z6728,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R Z7451 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,Z5023,Z1092,Z1092⟩,⟨(R Z2052 u38 38),Z5781,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2741 u61 61),Z6814,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4062,(R Z7655 u31 31),(R u1 Z392 1)⟩,⟨Z1390,(R (R Z5158 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2248,Z6100,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6890 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,Z4334,(R (R Z7777 u31 31) u99 99),Z651⟩,⟨(R u1 Z1669 1),Z5429,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,⟨Z3328,(R (R Z7059 u31 31) u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,Z7285,(R u65 Z25 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4914 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1895 u38 38),Z5626,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2608 u122 122),(R Z6747 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u102 Z292 102),Z3806,Z7514,(R u102 Z292 102)⟩,⟨(R u7 Z1135 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5826,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6834,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4121 u20 20) u84 84),Z7707,(R Z514 u12 12)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5181 u20 20) u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2277 76),(R Z6200 u31 31),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3060 121),(R Z6922 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z693,Z4400,Z7810,Z693⟩,⟨Z1736,Z5464,Z1736,Z1736⟩,⟨(R Z2448 u127 127),Z6504,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3378,(R (R (R Z7130 u28 28) u74 74) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7361 u28 28),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z4958,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1965 102),Z5673,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2657,Z6764,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R (R Z7588 u28 28) u31 31),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5103 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2173,Z5980,Z2173,Z2173⟩,⟨(R u56 Z2884 56),(R Z6854 u31 31),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4166 u20 20) u84 84),(R (R Z7735 u28 28) u31 31),(R u76 Z589 76)⟩,⟨(R u62 Z1515 62),(R Z5231 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6965,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4494,Z7851,(R u71 Z740 71)⟩,⟨Z1768,Z5492,Z1768,Z1768⟩,⟨(R Z2479 u64 64),(R (R Z6576 u31 31) u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3427,(R Z7163 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,Z7418,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z4989,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2683 56),(R Z6786 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z342 7),Z3882,(R Z7613 u99 99),(R u7 Z342 7)⟩,⟨Z1361,(R (R Z5128 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2216,(R Z6032 u74 74),Z2216,Z2216⟩,⟨(R u57 Z2946 57),Z6871,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z612,Z4216,(R (R Z7753 u28 28) u99 99),Z612⟩,⟨Z1637,Z5283,Z1637,Z1637⟩,⟨(R u62 Z2354 62),Z6348,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7000 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z784 u12 12),Z4594,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1824,Z5544,Z1824,Z1824⟩,⟨Z2502,Z6680,Z2502,Z2502⟩,⟨Z3489,(R Z7217 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7267,(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z4680 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1860,(R Z5594 u117 117),Z1860,Z1860⟩,⟨Z2566,(R Z6734 u74 74),Z2566,Z2566⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,(R Z7461 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5030,Z1103,Z1103⟩,⟨(R u102 Z2067 102),(R Z5792 u117 117),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 Z2777 62),Z6818,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4084,(R Z7668 u99 99),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),(R (R Z5163 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2256,(R Z6120 u74 74),Z2256,Z2256⟩,⟨(R u57 Z3022 57),(R (R Z6894 u74 74) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z655,Z4342,(R Z7787 u31 31),Z655⟩,⟨Z1680,Z5436,Z1680,Z1680⟩,⟨(R u63 Z2407 63),Z6452,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3339,(R (R Z7073 u31 31) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7300 u99 99),(R u65 Z29 65)⟩,⟨Z897,(R (R Z4919 u20 20) u84 84),Z897,Z897⟩,⟨(R u102 Z1902 102),(R Z5634 u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2613,Z6751,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z3828,(R Z7529 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6841 u28 28) u99 99),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z519,(R (R Z4132 u20 20) u84 84),(R Z7714 u99 99),Z519⟩,⟨(R (R Z1473 u31 31) u61 61),Z5208,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2281 76),Z6216,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6935,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4416,(R Z7823 u99 99),(R (R Z703 u74 74) u94 94)⟩,⟨(R u102 Z1743 102),Z5468,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2452 u127 127),Z6524,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,(R (R (R Z7138 u31 31) u74 74) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z7377 u99 99),(R u1 Z45 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4964,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u102 Z1971 102),Z5678,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2663 u99 99),Z6771,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R Z7592 u28 28),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5109 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5996 u31 31),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u56 Z2897 56),Z6858,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R (R Z4172 u20 20) u84 84),(R (R Z7739 u28 28) u31 31),(R u76 (R Z593 u74 74) 76)⟩,⟨(R Z1600 u87 87),(R Z5243 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2319 u61 61),Z6292,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u62 Z3193 62),(R Z6975 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4508,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,Z5509,Z1779,Z1779⟩,⟨Z2485,(R Z6592 u31 31),Z2485,Z2485⟩,⟨Z3443,(R Z7168 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3725,(R Z7434 u28 28),Z141⟩,⟨(R Z1074 u117 117),Z4995,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),Z5759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2706,Z6791,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z362 71),Z3886,Z7623,(R u71 Z362 71)⟩,⟨Z1372,(R (R Z5132 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2234,Z6048,Z2234,Z2234⟩,⟨(R u121 Z2955 121),Z6877,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z621,Z4228,(R Z7760 u28 28),Z621⟩,⟨Z1649,Z5290,Z1649,Z1649⟩,⟨(R u62 Z2367 62),(R Z6364 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7009 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z791 76),Z4600,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1828,Z5552,Z1828,Z1828⟩,⟨Z2506,Z6714,Z2506,Z2506⟩,⟨Z3501,Z7233,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R Z7272 u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4716 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1864,Z5611,Z1864,Z1864⟩,⟨Z2582,(R (R Z6739 u31 31) u74 74),Z2582,Z2582⟩⟩,⟨⟨(R Z270 u38 38),Z3778,(R Z7469 u99 99),(R Z270 u38 38)⟩,⟨Z1118,Z5036,Z1118,Z1118⟩,⟨(R Z2081 u120 120),(R Z5803 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z2790 62),Z6823,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4094,(R (R Z7690 u28 28) u99 99),(R u65 Z431 65)⟩,⟨Z1427,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1427,Z1427⟩,⟨(R Z2268 u12 12),(R Z6160 u74 74),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z3032 57),(R Z6898 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z659,Z4362,(R Z7793 u31 31),Z659⟩,⟨(R u65 Z1703 65),Z5441,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2415 63),(R Z6468 u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3353,(R Z7090 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7325 u99 99),(R u65 Z33 65)⟩,⟨Z909,Z4931,Z909,Z909⟩,⟨(R u102 Z1953 102),(R Z5643 u117 117),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2625,(R Z6755 u31 31),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z311 7),Z3833,(R Z7548 u99 99),(R u7 Z311 7)⟩,⟨(R u56 Z1202 56),(R (R Z5090 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2128 121),(R Z5858 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2840 63),(R Z6845 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z535,(R (R Z4140 u20 20) u84 84),Z7724,Z535⟩,⟨Z1490,Z5214,Z1490,Z1490⟩,⟨Z2285,Z6244,Z2285,Z2285⟩,⟨Z3115,Z6941,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z710 7),(R Z4456 u117 117),(R Z7830 u99 99),(R u7 Z710 7)⟩,⟨(R u102 Z1750 102),Z5475,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2458,(R (R Z6544 u28 28) u99 99),Z2458,Z2458⟩,⟨Z3412,(R Z7149 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7400,(R u65 Z67 65)⟩,⟨Z1023,(R Z4975 u117 117),Z1023,Z1023⟩,⟨(R u102 Z1975 102),Z5685,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2667 56),Z6775,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z334,Z3874,(R Z7596 u28 28),Z334⟩,⟨(R u121 Z1280 121),(R (R Z5115 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨(R u57 Z2933 57),(R Z6863 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7744 u28 28),(R u76 Z597 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5252,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2336,(R Z6309 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3198 126),Z6987,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z758,Z4562,Z758,Z758⟩,⟨Z1790,Z5519,Z1790,Z1790⟩,⟨Z2489,(R Z6632 u99 99),Z2489,Z2489⟩,⟨Z3449,(R Z7181 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3737,Z7441,(R (R Z166 u12 12) u20 20)⟩,⟨Z1078,Z5012,Z1078,Z1078⟩,⟨(R u71 Z2018 71),Z5766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6806,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z3923,(R Z7634 u31 31),(R u71 Z366 71)⟩,⟨Z1378,(R (R Z5148 u20 20) u84 84),Z1378,Z1378⟩,⟨(R Z2239 u99 99),Z6060,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2959 121),Z6882,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z631,Z4246,(R Z7764 u28 28),Z631⟩,⟨(R Z1653 u94 94),Z5301,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6404,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3320,(R Z7020 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z798,Z4624,Z798,Z798⟩,⟨Z1832,Z5560,Z1832,Z1832⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7244,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7276 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4909 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨Z2598,(R Z6743 u74 74),Z2598,Z2598⟩⟩,⟨⟨(R u102 Z288 102),Z3789,Z7480,(R u102 Z288 102)⟩,⟨(R Z1126 u94 94),(R Z5043 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5819 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2825,(R Z6830 u31 31),Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R Z4106 u117 117),(R (R Z7698 u31 31) u99 99),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2273,Z6184,Z2273,Z2273⟩,⟨(R u121 Z3047 121),Z6909,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z669,Z4382,(R Z7799 u99 99),Z669⟩,⟨Z1714,Z5447,Z1714,Z1714⟩,⟨Z2431,Z6492,Z2431,Z2431⟩,⟨Z3372,(R Z7102 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z7353 u28 28) u31 31),(R u1 Z37 1)⟩,⟨Z928,Z4953,Z928,Z928⟩,⟨(R u102 Z1957 102),Z5666,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2640,Z6759,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z316 7),Z3840,(R Z7571 u99 99),(R u7 Z316 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5096 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2157,(R Z5960 u74 74),Z2157,Z2157⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6850 u31 31),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4154 u20 20) u84 84),Z7730,(R u76 Z579 76)⟩,⟨(R Z1498 u94 94),Z5220,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2289,(R Z6256 u28 28),Z2289,Z2289⟩,⟨(R Z3120 u122 122),Z6954,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),Z4482,Z7844,(R u7 Z723 7)⟩,⟨(R u102 Z1756 102),(R Z5484 u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2467,(R Z6557 u28 28),Z2467,Z2467⟩,⟨Z3420,(R (R Z7155 u74 74) u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7412,Z88⟩,⟨Z1041,Z4983,Z1041,Z1041⟩,⟨(R u7 Z1984 7),(R Z5694 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2672 56),Z6781,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z338 7),Z3878,Z7607,(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5121 u20 20) u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2208,Z6020,Z2208,Z2208⟩,⟨(R u57 Z2939 57),(R Z6867 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z603,Z4200,(R (R Z7749 u28 28) u99 99),Z603⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5273 u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2346,Z6328,Z2346,Z2346⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6994 u28 28) u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z778,Z4582,Z778,Z778⟩,⟨Z1820,Z5525,Z1820,Z1820⟩,⟨Z2497,Z6656,Z2497,Z2497⟩,⟨Z3470,(R Z7195 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z194,Z3742,(R (R Z7446 u28 28) u99 99),Z194⟩,⟨Z1082,Z5016,Z1082,Z1082⟩,⟨Z2035,Z5772,Z2035,Z2035⟩,⟨Z2729,Z6810,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z370 71),Z3967,(R Z7646 u28 28),(R u71 Z370 71)⟩,⟨Z1386,(R (R Z5152 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2243,(R Z6076 u99 99),Z2243,Z2243⟩,⟨(R u121 Z2963 121),(R Z6886 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,Z4323,(R Z7768 u28 28),Z646⟩,⟨(R Z1658 u94 94),Z5419,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6416 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,(R (R Z7046 u74 74) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z803 76),(R Z4636 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1836,Z5570,Z1836,Z1836⟩,⟨(R u121 Z2535 121),(R Z6724 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,(R (R Z7250 u28 28) u99 99),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7263 u31 31),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R Z4660 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1857,Z5590,Z1857,Z1857⟩,⟨Z2560,(R Z6731 u74 74),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,(R Z7452 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,(R Z5025 u117 117),Z1098,Z1098⟩,⟨(R u102 Z2057 102),(R Z5784 u117 117),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2744 u61 61),Z6815,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4064,(R Z7657 u31 31),(R u1 Z395 1)⟩,⟨Z1391,(R (R Z5159 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2250,(R Z6104 u74 74),Z2250,Z2250⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6891 u28 28) u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z652,Z4336,(R (R Z7778 u31 31) u99 99),Z652⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,Z6436,Z2402,Z2402⟩,⟨Z3333,(R Z7063 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,Z7293,(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R Z4915 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,(R Z5628 u117 117),Z1897,Z1897⟩,⟨(R Z2610 u122 122),Z6748,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u102 Z293 102),Z3823,Z7517,(R u102 Z293 102)⟩,⟨(R u7 Z1139 7),(R (R Z5064 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z5828 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u56 Z2831 56),Z6835,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4122 u20 20) u84 84),Z7708,(R Z515 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u76 Z2278 76),Z6204,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3071,(R Z6923 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4404,Z7812,(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1738 u38 38),Z5465,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2449,(R Z6508 u99 99),Z2449,Z2449⟩,⟨Z3380,(R (R Z7132 u28 28) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R Z7368 u31 31),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z4959,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1966 102),Z5674,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2660 u99 99),Z6766,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z322 71),Z3861,(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5105 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),Z5984,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u56 Z2885 56),(R Z6855 u31 31),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4168 u20 20) u84 84),(R (R Z7736 u28 28) u31 31),(R u76 Z590 76)⟩,⟨(R u62 Z1516 62),Z5233,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2310,Z6276,Z2310,Z2310⟩,⟨(R u62 Z3189 62),Z6966,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4496,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R Z5495 u117 117),Z1770,Z1770⟩,⟨(R Z2480 u64 64),(R Z6580 u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3428,(R Z7164 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,Z7421,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z4992,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z5755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,Z6787,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z343 7),Z3883,(R Z7614 u99 99),(R u7 Z343 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5129 u20 20) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2221,Z6036,Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z6874,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,Z4218,(R Z7754 u28 28),Z615⟩,⟨Z1638,Z5286,Z1638,Z1638⟩,⟨(R u62 Z2358 62),Z6352,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3302 126),(R (R Z7002 u31 31) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4595,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1825,(R Z5547 u117 117),Z1825,Z1825⟩,⟨Z2503,Z6688,Z2503,Z2503⟩,⟨Z3491,Z7219,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,Z7268,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1861,Z5596,Z1861,Z1861⟩,⟨Z2572,(R Z6735 u74 74),Z2572,Z2572⟩⟩,⟨⟨Z247,Z3763,Z7463,Z247⟩,⟨Z1105,Z5031,Z1105,Z1105⟩,⟨(R u102 Z2069 102),Z5796,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u62 Z2781 62),(R Z6820 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4086,(R Z7669 u99 99),(R u65 Z427 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5165 u20 20) u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2259,(R Z6124 u74 74),Z2259,Z2259⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6895 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z656,Z4344,(R Z7788 u31 31),Z656⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),(R Z6456 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3341,(R Z7077 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7305,(R u65 Z30 65)⟩,⟨(R u90 Z899 90),Z4922,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1923 u117 117),Z5636,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2619,Z6752,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z3829,(R (R Z7532 u31 31) u99 99),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5068 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5843 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2836 63),(R Z6842 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4134 u20 20) u84 84),(R Z7716 u99 99),(R u76 Z523 76)⟩,⟨Z1484,Z5209,Z1484,Z1484⟩,⟨Z2282,Z6224,Z2282,Z2282⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4430,(R Z7825 u99 99),(R (R Z704 u74 74) u94 94)⟩,⟨(R u102 Z1744 102),Z5471,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2453 u127 127),Z6528,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3386,(R (R Z7143 u31 31) u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R Z7378 u99 99),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z4967,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1972 102),Z5680,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2664 u99 99),(R Z6772 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R Z7593 u28 28),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5110 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6001 u99 99),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6859,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R Z7740 u28 28) u31 31),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5245,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2320 u61 61),Z6300,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6982 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4554,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z5513,Z1787,Z1787⟩,⟨Z2486,(R Z6596 u31 31),Z2486,Z2486⟩,⟨Z3445,(R Z7170 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3729,Z7436,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1075 u87 87) u117 117),Z4996,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2007 71),Z5761,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2713 u120 120),Z6792,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z3898,Z7624,(R u71 Z363 71)⟩,⟨Z1373,(R (R Z5133 u20 20) u84 84),Z1373,Z1373⟩,⟨(R Z2236 u99 99),Z6049,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2956 121),Z6878,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,Z4230,(R Z7761 u28 28),Z625⟩,⟨Z1650,(R Z5294 u117 117),Z1650,Z1650⟩,⟨(R Z2370 u38 38),(R Z6368 u31 31),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3317,Z7011,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z795 76),Z4602,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1829,(R Z5555 u117 117),Z1829,Z1829⟩,⟨Z2507,Z6715,Z2507,Z2507⟩,⟨Z3503,Z7240,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7273 u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4904 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u99 99),(R Z5613 u117 117),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2585,(R Z6740 u74 74),Z2585,Z2585⟩⟩,⟨⟨(R Z271 u38 38),Z3780,(R Z7471 u99 99),(R Z271 u38 38)⟩,⟨Z1121,Z5037,Z1121,Z1121⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6824,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z436 u74 74),Z4098,(R Z7692 u28 28),(R Z436 u74 74)⟩,⟨(R u76 Z1430 76),(R (R Z5170 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2269,Z6172,Z2269,Z2269⟩,⟨(R u57 Z3033 57),(R Z6899 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,Z4364,(R Z7794 u31 31),Z663⟩,⟨(R u65 Z1704 65),Z5444,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2417 63),Z6472,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3355,(R Z7092 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7333 u28 28),(R u65 Z34 65)⟩,⟨(R u90 Z910 90),(R Z4933 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1954 102),Z5663,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2632,Z6756,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),Z3835,Z7557,(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),(R (R Z5092 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z5864 u117 117),Z2136,Z2136⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6846 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4142 u20 20) u84 84),Z7725,Z545⟩,⟨(R Z1495 u94 94),Z5215,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u76 Z2286 76),Z6245,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3117,Z6943,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z714 7),Z4474,(R Z7832 u99 99),(R u7 Z714 7)⟩,⟨Z1752,Z5479,Z1752,Z1752⟩,⟨Z2459,(R Z6548 u28 28),Z2459,Z2459⟩,⟨Z3413,(R (R Z7152 u74 74) u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R Z7402 u31 31),(R u65 Z68 65)⟩,⟨Z1030,Z4977,Z1030,Z1030⟩,⟨(R u102 Z1976 102),Z5687,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2668,Z6778,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R (R Z7598 u31 31) u99 99),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),(R (R Z5117 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u57 Z2935 57),(R Z6864 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R (R Z4182 u20 20) u84 84),(R Z7745 u28 28),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1606,(R Z5254 u117 117),Z1606,Z1606⟩,⟨Z2342,(R Z6312 u28 28),Z2342,Z2342⟩,⟨(R u126 Z3201 126),Z6989,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z761,Z4564,Z761,Z761⟩,⟨Z1791,Z5522,Z1791,Z1791⟩,⟨Z2490,(R Z6636 u99 99),Z2490,Z2490⟩,⟨Z3452,Z7183,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3738,Z7442,(R u76 Z178 76)⟩,⟨Z1079,Z5013,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2723,Z6807,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z367 71),Z3927,(R Z7636 u99 99),(R u71 Z367 71)⟩,⟨Z1379,(R (R Z5149 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2240 u99 99),(R Z6064 u28 28),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z2960 121),Z6883,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z632,Z4248,(R Z7765 u28 28),Z632⟩,⟨(R Z1654 u94 94),(R Z5303 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2384 126),Z6408,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z7028,Z3321,Z3321⟩⟩,⟨⟨Z800,Z4628,Z800,Z800⟩,⟨Z1833,(R Z5562 u117 117),Z1833,Z1833⟩,⟨(R u57 Z2521 57),(R Z6721 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,Z7246,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7278,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4911 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1883,Z5619,Z1883,Z1883⟩,⟨Z2599,(R Z6744 u74 74),Z2599,Z2599⟩⟩,⟨⟨(R u102 Z289 102),Z3801,Z7481,(R u102 Z289 102)⟩,⟨(R Z1127 u94 94),(R Z5047 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2826 56),Z6831,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4108 u117 117),(R Z7701 u31 31),(R (R Z464 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),(R (R Z5176 u20 20) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2274,Z6188,Z2274,Z2274⟩,⟨(R u121 Z3048 121),(R Z6910 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z676,Z4386,(R Z7800 u99 99),Z676⟩,⟨Z1726,Z5448,Z1726,Z1726⟩,⟨Z2434,(R Z6496 u28 28),Z2434,Z2434⟩,⟨Z3373,(R (R Z7121 u74 74) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R (R Z7355 u28 28) u99 99),(R u1 Z38 1)⟩,⟨Z932,Z4954,Z932,Z932⟩,⟨(R u102 Z1961 102),(R Z5668 u117 117),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2644,Z6760,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5097 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2159,Z5964,Z2159,Z2159⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6851 u31 31),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4156 u20 20) u84 84),Z7731,(R u76 Z580 76)⟩,⟨(R u62 Z1504 62),Z5223,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2295,(R Z6260 u31 31),Z2295,Z2295⟩,⟨(R Z3121 u122 122),(R Z6961 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z733 71),Z4484,Z7845,(R u71 Z733 71)⟩,⟨(R u102 Z1757 102),Z5486,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2472,(R Z6560 u28 28),Z2472,Z2472⟩,⟨Z3422,(R (R Z7156 u74 74) u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7413 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z4984,Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5696,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2677 56),Z6782,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z339 7),Z3879,Z7609,(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5122 u20 20) u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨(R u57 Z2940 57),(R Z6868 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z605,Z4204,(R (R Z7750 u28 28) u99 99),Z605⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5275,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2347,Z6332,Z2347,Z2347⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6996 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4584,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨Z2498,Z6660,Z2498,Z2498⟩,⟨Z3471,Z7197,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R Z7448 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,(R Z5017 u117 117),Z1087,Z1087⟩,⟨(R u56 Z2036 56),(R Z5775 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2735,(R Z6811 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z386,(R (R Z4050 u20 20) u84 84),(R Z7647 u28 28),Z386⟩,⟨Z1387,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1387,Z1387⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6887 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z647,Z4324,(R (R Z7769 u31 31) u99 99),Z647⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6420,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3325,(R Z7048 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z808,Z4641,Z808,Z808⟩,⟨Z1837,(R Z5573 u117 117),Z1837,Z1837⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z7252 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7265 u99 99),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),Z4666,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨Z2561,(R Z6732 u74 74),Z2561,Z2561⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R (R Z7454 u31 31) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,Z5027,Z1100,Z1100⟩,⟨(R u102 Z2058 102),Z5789,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2772,Z6816,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z396 1),Z4074,(R Z7659 u31 31),(R u1 Z396 1)⟩,⟨Z1392,(R (R Z5160 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2253,(R Z6108 u74 74),Z2253,Z2253⟩,⟨(R u57 Z3020 57),(R (R Z6892 u31 31) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,Z4338,(R (R Z7779 u31 31) u99 99),Z653⟩,⟨(R u1 Z1677 1),Z5433,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2404 63),Z6440,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3335,(R Z7065 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7297 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4916 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1898 102),Z5630,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2611 u122 122),Z6749,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z294,Z3826,(R (R Z7524 u28 28) u99 99),Z294⟩,⟨(R u7 Z1141 7),(R (R Z5065 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5833 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u56 Z2832 56),(R (R Z6839 u28 28) u31 31),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4124 u20 20) u84 84),Z7709,(R Z517 u12 12)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5185 u20 20) u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2279,(R Z6208 u99 99),Z2279,Z2279⟩,⟨(R Z3092 u64 64),(R Z6925 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4408 u117 117),(R Z7819 u99 99),(R (R Z701 u74 74) u94 94)⟩,⟨(R u102 Z1739 102),Z5466,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2450 u127 127),Z6512,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3382,(R (R Z7135 u28 28) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7370 u99 99),(R u1 Z43 1)⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨(R u102 Z1968 102),Z5675,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2661,Z6767,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3862,(R (R Z7590 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5107 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5988,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u56 Z2888 56),(R Z6856 u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4170 u20 20) u84 84),(R (R Z7737 u28 28) u31 31),(R u76 Z591 76)⟩,⟨(R u62 Z1520 62),Z5235,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2316 u61 61),Z6281,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u62 Z3191 62),Z6968,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4500 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,Z5497,Z1771,Z1771⟩,⟨Z2481,(R Z6584 u31 31),Z2481,Z2481⟩,⟨Z3430,(R Z7165 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R Z7427 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4993,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1995 7),Z5756,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2695,Z6788,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z344 7),Z3884,(R Z7616 u99 99),(R u7 Z344 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5130 u20 20) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2222,Z6040,Z2222,Z2222⟩,⟨(R (R u57 Z2948 57) u61 61),Z6875,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z618,Z4220,(R Z7757 u28 28),Z618⟩,⟨Z1640,Z5287,Z1640,Z1640⟩,⟨(R u62 Z2360 62),Z6356,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3303 126),(R Z7006 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z787,Z4596,Z787,Z787⟩,⟨Z1826,Z5549,Z1826,Z1826⟩,⟨Z2504,Z6708,Z2504,Z2504⟩,⟨Z3498,(R Z7220 u99 99),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z7269,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4696 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,Z5608,Z1862,Z1862⟩,⟨Z2576,(R Z6737 u74 74),Z2576,Z2576⟩⟩,⟨⟨Z268,Z3775,Z7465,Z268⟩,⟨Z1108,(R Z5032 u117 117),Z1108,Z1108⟩,⟨(R u102 Z2071 102),(R Z5798 u117 117),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6821,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4088,Z7680,(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R (R Z5166 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2264 u12 12),(R Z6128 u74 74),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6896 u74 74),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z657,Z4350,(R Z7789 u31 31),Z657⟩,⟨(R u65 Z1694 65),Z5438,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2411 63),(R Z6460 u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3351,(R Z7079 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7313 u99 99),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),Z4925,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1951 102),(R Z5639 u117 117),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2620,Z6753,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z308 7),Z3830,Z7541,(R u7 Z308 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2125 121),(R Z5848 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2838,(R Z6843 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4136 u20 20) u84 84),Z7718,(R u76 Z526 76)⟩,⟨Z1485,Z5210,Z1485,Z1485⟩,⟨(R u76 Z2283 76),Z6232,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3105,(R Z6937 u31 31),Z3105,Z3105⟩⟩,⟨⟨Z705,Z4434,(R Z7827 u99 99),Z705⟩,⟨Z1746,Z5473,Z1746,Z1746⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨Z3388,(R (R Z7145 u74 74) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,Z7398,(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4971,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u102 Z1973 102),Z5681,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2665 u99 99),Z6773,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z6004 u99 99),Z2189,Z2189⟩,⟨(R (R u56 Z2900 56) u64 64),Z6860,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7741 u28 28) u99 99),(R u76 (R Z595 u74 74) 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5248,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2321 u61 61),Z6304,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3195 126),Z6984,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4556,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5515,Z1788,Z1788⟩,⟨Z2487,(R Z6600 u31 31),Z2487,Z2487⟩,⟨Z3446,(R Z7178 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z7437 u99 99),(R Z163 u12 12)⟩,⟨Z1076,(R Z4998 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z5762,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6796 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z3899,Z7625,(R u71 Z364 71)⟩,⟨Z1374,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1374,Z1374⟩,⟨(R Z2237 u99 99),Z6052,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2957 121),Z6879,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z628,Z4236,(R Z7762 u28 28),Z628⟩,⟨Z1651,Z5296,Z1651,Z1651⟩,⟨(R u126 Z2377 126),Z6380,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,(R Z7017 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z796 76),(R Z4608 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1830,Z5557,Z1830,Z1830⟩,⟨(R u57 Z2509 57),Z6716,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7241 u99 99),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7274 u99 99),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z4906 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u99 99),Z5615,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2586,(R (R Z6741 u74 74) u99 99),Z2586,Z2586⟩⟩,⟨⟨(R Z272 u38 38),Z3782,(R Z7472 u99 99),(R Z272 u38 38)⟩,⟨(R Z1123 u94 94),(R Z5038 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2816 126),Z6826,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z447,Z4102,(R Z7693 u28 28),Z447⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5172 u20 20) u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2271,Z6176,Z2271,Z2271⟩,⟨(R u57 Z3034 57),(R Z6900 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z664,Z4372,(R Z7795 u31 31),Z664⟩,⟨(R Z1706 u99 99),Z5445,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2423,Z6476,Z2423,Z2423⟩,⟨Z3357,(R (R Z7097 u28 28) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7339,Z35⟩,⟨(R Z913 u84 84),Z4935,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1955 102),Z5664,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2634,(R Z6757 u99 99),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z314 7),Z3837,Z7559,(R u7 Z314 7)⟩,⟨Z1222,(R (R Z5094 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2141,(R Z5918 u31 31),Z2141,Z2141⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6848 u31 31),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4144 u20 20) u84 84),Z7728,(R u76 Z577 76)⟩,⟨(R Z1496 u94 94),Z5216,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u76 Z2287 76),Z6248,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3118 u122 122),Z6946,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),Z4476,Z7835,(R u7 Z716 7)⟩,⟨Z1754,Z5481,Z1754,Z1754⟩,⟨Z2461,(R Z6549 u28 28),Z2461,Z2461⟩,⟨Z3415,(R (R Z7153 u74 74) u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,(R Z7404 u99 99),(R u65 Z71 65)⟩,⟨Z1032,Z4979,Z1032,Z1032⟩,⟨Z1977,(R Z5689 u117 117),Z1977,Z1977⟩,⟨Z2669,Z6779,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z3876,(R Z7602 u31 31),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5118 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2204,Z6013,Z2204,Z2204⟩,⟨(R u57 Z2936 57),(R Z6865 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z599,(R (R Z4184 u20 20) u84 84),(R Z7746 u28 28),Z599⟩,⟨Z1620,Z5256,Z1620,Z1620⟩,⟨Z2344,(R Z6316 u31 31),Z2344,Z2344⟩,⟨(R u126 Z3202 126),Z6990,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z768,Z4568,Z768,Z768⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨Z2491,(R Z6644 u99 99),Z2491,Z2491⟩,⟨Z3458,Z7191,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3739,(R (R Z7444 u28 28) u31 31),(R u76 Z182 76)⟩,⟨Z1080,Z5014,Z1080,Z1080⟩,⟨(R u71 Z2023 71),Z5769,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2725,(R Z6808 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z368 71),Z3939,(R (R Z7643 u28 28) u31 31),(R u71 Z368 71)⟩,⟨Z1381,(R (R Z5150 u20 20) u84 84),Z1381,Z1381⟩,⟨(R Z2241 u99 99),(R Z6068 u31 31),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z2961 121),(R Z6884 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,Z4321,(R Z7766 u28 28),Z635⟩,⟨(R Z1655 u94 94),(R Z5308 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6409 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3322,Z7029,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z801 76),Z4632,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1834,Z5564,Z1834,Z1834⟩,⟨(R u57 Z2522 57),(R Z6722 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,(R (R Z7248 u28 28) u31 31),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7283,(R u65 Z23 65)⟩,⟨Z859,(R (R Z4912 u20 20) u84 84),Z859,Z859⟩,⟨(R Z1893 u38 38),(R Z5621 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2602,(R Z6745 u74 74),Z2602,Z2602⟩⟩,⟨⟨Z290,Z3803,(R Z7491 u28 28),Z290⟩,⟨(R Z1128 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2097 57),Z5823,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6832 u99 99),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z493,Z4114,(R Z7702 u31 31),Z493⟩,⟨Z1447,(R (R Z5178 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u76 Z2275 76),Z6192,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3058 121),Z6912,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z677,Z4392,(R Z7801 u99 99),Z677⟩,⟨(R Z1734 u38 38),(R Z5450 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2438,(R Z6497 u31 31),Z2438,Z2438⟩,⟨Z3375,(R Z7123 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7357 u28 28),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4956,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1962 102),Z5670,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2646,Z6761,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R Z7581 u99 99),(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2162,Z5968,Z2162,Z2162⟩,⟨(R u56 Z2881 56),(R Z6852 u31 31),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4160 u20 20) u84 84),(R (R Z7733 u28 28) u31 31),(R u76 Z581 76)⟩,⟨(R u62 Z1509 62),Z5227,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2299,Z6264,Z2299,Z2299⟩,⟨(R Z3123 u122 122),Z6963,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4486,Z7846,(R u71 Z736 71)⟩,⟨Z1762,Z5488,Z1762,Z1762⟩,⟨(R Z2475 u64 64),(R Z6568 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3424,(R Z7158 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,Z7415,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z4985,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z5698 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2678 56),(R Z6784 u31 31),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z340 7),Z3880,Z7610,(R u7 Z340 7)⟩,⟨Z1341,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨Z2210,Z6028,Z2210,Z2210⟩,⟨(R u57 Z2941 57),Z6869,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z606,Z4208,(R (R Z7751 u28 28) u99 99),Z606⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5279,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2348,Z6340,Z2348,Z2348⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6997 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),Z4590,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,(R Z5528 u117 117),Z1822,Z1822⟩,⟨Z2499,Z6664,Z2499,Z2499⟩,⟨Z3472,(R Z7208 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R Z7449 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u56 Z2047 56),Z5777,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2738,Z6812,Z2738,Z2738⟩⟩,⟨⟨Z387,(R (R Z4052 u20 20) u84 84),(R Z7648 u28 28),Z387⟩,⟨Z1388,(R (R Z5155 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6888 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,Z4330,(R Z7773 u31 31),Z649⟩,⟨(R u1 Z1663 1),Z5424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R Z6424 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3326,(R Z7049 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1838,(R Z5577 u117 117),Z1838,Z1838⟩,⟨(R u121 Z2542 121),Z6726,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R Z7253 u28 28),Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38135 ok38135)
