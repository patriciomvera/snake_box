import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495612427) (lf 57349) (lf 57349)) (node (lf 1515687) (lf 9150666036628746534988) (lf 1515687) (lf 1515687)) (node (lf 13826056386) (lf 7674737351848366751806) (lf 13826056386) (lf 13826056386)) (lf 7449927759)) (node (node (lf 113261375897738) (lf 837764093523214380) (lf 113261375897738) (lf 113261375897738)) (node (lf 1450033) (lf 1103490771497566246) (lf 1450033) (lf 1450033)) (lf 14966989007) (lf 8121139288)) (node (node (lf 85232590957988797898440714) (lf 8412553067204515938358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416639157) (lf 8781397853597086302220) (lf 12416639157) (lf 12416639157)) (lf 16711885013) (lf 3277089)) (node (node (lf 10625612834976808796176) (lf 9150620990736868098106) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144299262110) (lf 972878685319921696) (lf 864796144299262110) (lf 864796144299262110)) (lf 1876195) (lf 819749693805658123))) (node (node (node (lf 1597603) (lf 8486276978811053899804) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 1117018059967332438) (lf 12550774955) (lf 12550774955)) (lf 43435877294147) (lf 62129789796400)) (node (node (lf 14161207443) (lf 9150566939844758159404) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880044) (lf 16443179112) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12396716465226540220432) (lf 7919747134)) (node (node (lf 1286173) (lf 1026920777310076982) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 855760901994168332) (lf 34638576050203) (lf 34638576050203)) (lf 999920078253867210) (lf 3244337)) (node (node (lf 1335331) (lf 1026926274868330560) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 7969849213937586257956) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 125909316706469) (lf 1116991671687872519))) (node (node (node (lf 1155211) (lf 9150404801462079504412) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1103478675124649996) (lf 97318390292621) (lf 97318390292621)) (lf 44535388921869) (lf 2023669)) (node (node (lf 117108525670547) (lf 864790090273521716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 5903624713299868942348) (lf 1482805) (lf 1482805)) (lf 14698569923) (lf 3178765)) (node (node (lf 121506840682637) (lf 1080963973643943990) (lf 121506840682637) (lf 121506840682637)) (node (lf 846779546229620890) (lf 828753600833699860) (lf 846779546229620890) (lf 846779546229620890)) (lf 6376087639) (lf 3162443)) (node (node (lf 29140078338053) (lf 116554004594760) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 855775195645329446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 1026922976333217803))) (node (node (node (lf 139271) (lf 9150539909450900865052) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 1103500666028621846) (lf 3154468903) (lf 3154468903)) (lf 990906280989769868) (lf 991351)) (node (node (lf 1319063) (lf 1026919677798563892) (lf 1319063) (lf 1319063)) (node (lf 279253416822489110) (lf 7010456379322219577356) (lf 279253416822489110) (lf 279253416822489110)) (lf 9003002018649834291348) (lf 3293461)) (node (node (lf 4228112407) (lf 102260353335354) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 855766399552307222) (lf 4362592315) (lf 4362592315)) (lf 14832836817) (lf 3342687)) (node (node (lf 10847144907794593103878) (lf 1117019159478976584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358554259650) (lf 936856486981271620) (lf 125358554259650) (lf 125358554259650)) (lf 62129454227529) (lf 126450682888203)))) (node (node (node (node (lf 155659) (lf 1117012563684425818) (lf 155659) (lf 155659)) (node (lf 1515697) (lf 8412697198885266473044) (lf 1515697) (lf 1515697)) (node (lf 126457663250626) (lf 999903577860980798) (lf 126457663250626) (lf 126457663250626)) (lf 16175194319)) (node (node (lf 3288604689) (lf 954857684640268332) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 1103478677137915946) (lf 62126769446929) (lf 62126769446929)) (lf 16040714443) (lf 9445854497302812229816)) (node (node (lf 120407194837147) (lf 864791188845625398) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515703) (lf 7010555458514021908492) (lf 1515703) (lf 1515703)) (lf 1794139) (lf 3162407)) (node (node (lf 1297071879269629968) (lf 981890277923422272) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356162593) (lf 855771897110446112) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 1035922479140667403))) (node (node (node (lf 4630618117) (lf 8412526031313100505116) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 8855464095949909688410) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12175202411205714526218) (lf 140753663541456)) (node (node (lf 1220629) (lf 9150620983040286703660) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1103500669115629636) (lf 3557187619) (lf 3557187619)) (lf 16174948559) (lf 2105593)) (node (node (lf 18143888187405) (lf 7822338321638029361206) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 909804097522712588) (lf 32438948806682) (lf 32438948806682)) (lf 999919527894007962) (lf 3350935)) (node (node (lf 11208532131) (lf 9150566950839874437184) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 828759099599880230) (lf 4765294659) (lf 4765294659)) (lf 134155788124324) (lf 864791188308672523))) (node (node (node (lf 1155085) (lf 9150449837458353291292) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 134699570495500) (lf 103915728511117) (lf 103915728511117)) (lf 42336164282380) (lf 2023651)) (node (node (lf 117110136348821) (lf 918833285130944564) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 6493920523659648335884) (lf 3557064724) (lf 3557064724)) (lf 48933972369477) (lf 3293453)) (node (node (lf 8117414157133615939732) (lf 9150566945342316298294) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 855765300040679444) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3178833)) (node (node (lf 10773132750418740527108) (lf 1117009263874179144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 101166479114282) (lf 55530505183301) (lf 55530505183301)) (lf 1108016365720846502) (lf 1116994971498381370))) (node (node (node (lf 253963) (lf 8486529180390187106332) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 134702523744288) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 974951)) (node (node (lf 1319061) (lf 8486484157588052852788) (lf 1319061) (lf 1319061)) (node (lf 105015642841239) (lf 7010483400919983849484) (lf 105015642841239) (lf 105015642841239)) (lf 52232641470487) (lf 3227927)) (node (node (lf 12819112095) (lf 1080966172667084858) (lf 12819112095) (lf 12819112095)) (node (lf 4362592287) (lf 7969714100451206758426) (lf 4362592287) (lf 4362592287)) (lf 17248690337) (lf 3285391)) (node (node (lf 15503515811) (lf 8486457149184428113996) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 999907981276201030) (lf 47834058006599) (lf 47834058006599)) (lf 13282196226605860028488) (lf 136347495497739)))) (node (node (node (node (lf 548883) (lf 1080989264223535204) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 9150611997831264501844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852103) (lf 7969930296323065118788) (lf 48933703852103) (lf 48933703852103)) (lf 16040911023)) (node (node (lf 1812111379) (lf 1080958476085690412) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1103500667370799146) (lf 11879702701) (lf 11879702701)) (lf 1712209) (lf 2105565)) (node (node (lf 120407194820755) (lf 8412580088802280210486) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515701) (lf 882806691430170636) (lf 1515701) (lf 1515701)) (lf 50033282596890) (lf 3309863)) (node (node (lf 10805829789) (lf 1116998268757803072) (lf 10805829789) (lf 10805829789)) (node (lf 4362469408) (lf 7305676355290286866468) (lf 4362469408) (lf 4362469408)) (lf 1876069) (lf 819754091852234763))) (node (node (node (lf 188423) (lf 7084369465202851627036) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8855473108646722584676) (lf 24741897609229) (lf 24741897609229)) (lf 13758980291) (lf 140753663295664)) (node (node (lf 46732801122309) (lf 8412535051706494795828) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550840499) (lf 1103512763877933126) (lf 12550840499) (lf 12550840499)) (lf 5839167571) (lf 2105537)) (node (node (lf 17594132365324) (lf 9150503894947532996662) (lf 17594132365324) (lf 17594132365324)) (node (lf 103916399583387) (lf 7231817312605183361044) (lf 103916399583387) (lf 103916399583387)) (lf 14832853149) (lf 3260741)) (node (node (lf 12013854883) (lf 9150620994035402981440) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 891813892429758502) (lf 13624713411) (lf 13624713411)) (lf 61029942616103) (lf 100064886964278))) (node (node (node (lf 81000833945388945089052676) (lf 1035913683047874588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123788) (lf 1103478675661520916) (lf 846773498580123788) (lf 846773498580123788)) (lf 121509793849541) (lf 1859763)) (node (node (lf 10256777031044682629126) (lf 1035926877187407924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 7305577262904345001996) (lf 101716973625493) (lf 101716973625493)) (lf 48384216547348) (lf 3244303)) (node (node (lf 1302559) (lf 9150620988537844842550) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 5903651740395191353366) (lf 12953559197) (lf 12953559197)) (lf 14967087313) (lf 3293521)) (node (node (lf 15369281699) (lf 131948912230472) (lf 15369281699) (lf 15369281699)) (node (lf 97926681079912863791333380) (lf 7231979457584931782704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870067985174806694) (lf 1080969471201902603))) (node (node (node (lf 647215) (lf 9150620974244193681436) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1103475378200330276) (lf 16040468655) (lf 16040468655)) (lf 6375989323) (lf 7986798647)) (node (node (lf 1515681) (lf 8855464075059188760628) (lf 1515681) (lf 1515681)) (node (lf 7010591510958326464662) (lf 7231862344203410636812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1777753) (lf 3162395)) (node (node (lf 14966579355) (lf 954865381355978810) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 101165405372442) (lf 106115691405471) (lf 106115691405471)) (lf 1153043565163184288) (lf 3187075)) (node (node (lf 127005875298467) (lf 1117004865827684428) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 111063023288394) (lf 56630687883331) (lf 56630687883331)) (lf 15973761226) (lf 1026937272601968724)))) (node (node (node (node (lf 1335435) (lf 1117019159478976523) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 1026940568519524438) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 936857581124190278) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913457)) (node (node (lf 10403094675) (lf 8412670155297269645356) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 134703329247300) (lf 12953460909) (lf 12953460909)) (lf 44535388905489) (lf 1810621)) (node (node (lf 8043492070650799079562) (lf 918834384642572342) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 999900281742016524) (lf 16711688377) (lf 16711688377)) (lf 122610245066955) (lf 3244331)) (node (node (lf 12953329821) (lf 954868679890862144) (lf 12953329821) (lf 12953329821)) (node (lf 141300197630113) (lf 792723701350400036) (lf 141300197630113) (lf 141300197630113)) (lf 57181383442500) (lf 1035926877187244039))) (node (node (node (lf 106507) (lf 8043600157037493141532) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 1103466580496564236) (lf 24741830492172) (lf 24741830492172)) (lf 14698504387) (lf 811091)) (node (node (lf 10537312403) (lf 837768491569725492) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 134704670769240) (lf 12282388643) (lf 12282388643)) (lf 6107586579) (lf 3227907)) (node (node (lf 103914386186389) (lf 8486457137089800208438) (lf 103914386186389) (lf 103914386186389)) (node (lf 102816351084699) (lf 7231844334202947633172) (lf 102816351084699) (lf 102816351084699)) (lf 14832804045) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 1026932871938015304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 999900283486847014) (lf 14161600707) (lf 14161600707)) (lf 65428391780423) (lf 1080963973643681803))) (node (node (node (lf 112160656171146) (lf 8412634117704157593628) (lf 112160656171146) (lf 112160656171146)) (node (lf 3288719403) (lf 1103490770289606676) (lf 3288719403) (lf 3288719403)) (lf 121510062301325) (lf 2007269)) (node (node (lf 100615985488019) (lf 9150503893848021368884) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 8191020978444014092300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003002018649834406084) (lf 3178773)) (node (node (lf 6375612447) (lf 8412580091001303466042) (lf 6375612447) (lf 6375612447)) (node (lf 7084401006900703232156) (lf 828753600967917590) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14967054497) (lf 3342681)) (node (node (lf 15369347237) (lf 1035953265466703944) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 972881985465417790) (lf 125908377182403) (lf 125908377182403)) (lf 66528037642343) (lf 9328836680))) (node (node (node (lf 1695883) (lf 9150395803058917769260) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1103500666968145956) (lf 12819226791) (lf 12819226791)) (lf 7449862223) (lf 136356019617974)) (node (node (lf 1269787) (lf 9150666023434607001652) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 828753600296828940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526426865737) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 1116994970223034426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 828753601639006240) (lf 105015911309471) (lf 105015911309471)) (lf 6913040483) (lf 1116978477548142599)) (node (node (lf 12416508069) (lf 8855464088253328293964) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 7305793463174249873470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130857051963562) (lf 1117009265149542484))))) (node (node (node (node (node (lf 155653) (lf 136348770959446) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 1026937269984608340) (lf 12416589989) (lf 12416589989)) (node (lf 126457663250626) (lf 891817186803892286) (lf 126457663250626) (lf 126457663250626)) (lf 7449927727)) (node (node (lf 2214731789) (lf 9150422824656682041388) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 1103500667102363686) (lf 62126769446959) (lf 62126769446959)) (lf 16040730831) (lf 8121024600)) (node (node (lf 85232590957989897410068490) (lf 8486340043499488362550) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 7010528436916257636364) (lf 12953526455) (lf 12953526455)) (lf 1777877) (lf 3326241)) (node (node (lf 1297054836638056464) (lf 9150666026733141884986) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 864796144030826654) (lf 101165808025632) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789635) (lf 837764098019508268))) (node (node (node (lf 106663500726410) (lf 9150359765465805717532) (lf 106663500726410) (lf 106663500726410)) (node (lf 11745452195) (lf 1117019159478976598) (lf 11745452195) (lf 11745452195)) (lf 50033081294923) (lf 62129789599792)) (node (node (lf 12013756563) (lf 8486529189186280128556) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1103500668712976446) (lf 1466419) (lf 1466419)) (lf 12396716465226540187664) (lf 7919616062)) (node (node (lf 18143888236565) (lf 1035927976699035702) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293674) (lf 7453376395475658784780) (lf 34088820293674) (lf 34088820293674)) (lf 999920078253867162) (lf 3260721)) (node (node (lf 2617548835) (lf 1116998268757917760) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 855774096133701668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 134155788370116) (lf 1116991671687872523))) (node (node (node (lf 1269899) (lf 9150422815860589019164) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 134702523580428) (lf 103915460059301) (lf 103915460059301)) (lf 42336231399437) (lf 2007267)) (node (node (lf 12147990677) (lf 8043645206227906461748) (lf 12147990677) (lf 12147990677)) (node (lf 3557179428) (lf 6051198665889813790732) (lf 3557179428) (lf 3557179428)) (lf 14698569875) (lf 3195149)) (node (node (lf 103914386137229) (lf 1116992771199778870) (lf 103914386137229) (lf 103914386137229)) (node (lf 855786745484361882) (lf 6494019607249497178132) (lf 855786745484361882) (lf 855786745484361882)) (lf 6376054863) (lf 3195211)) (node (node (lf 55528894341157) (lf 1026937269984591944) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7010555475006696325162) (lf 1613893) (lf 1613893)) (lf 135805726941383) (lf 1035930175722176523))) (node (node (node (lf 253969) (lf 1026906483659030556) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 134700241584150) (lf 4228243499) (lf 4228243499)) (lf 990904631520952460) (lf 8121147495)) (node (node (lf 14563942551) (lf 1080962874132316212) (lf 14563942551) (lf 14563942551)) (node (lf 531458844581576742) (lf 7231817308207136849932) (lf 531458844581576742) (lf 531458844581576742)) (lf 52232775721031) (lf 3326229)) (node (node (lf 6375596055) (lf 981886979388538938) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 828750302701420570) (lf 35738356211759) (lf 35738356211759)) (lf 14832771233) (lf 3228009)) (node (node (lf 10847144912193109417990) (lf 1117024657037197384) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839618) (lf 107764488405060) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66527500738633) (lf 126453166161992)))) (node (node (node (node (lf 286731) (lf 1035953265466703883) (lf 286731) (lf 286731)) (node (lf 101166882275492) (lf 9150566961834990714964) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 7674737355146901635140) (lf 44535120453701) (lf 44535120453701)) (lf 16175194287)) (node (node (lf 5436088337) (lf 94563771940908) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 134702523826218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14966972615) (lf 1121531563521802424)) (node (node (lf 102814874558611) (lf 7822284278442500816950) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 7305703363693911605260) (lf 16711622839) (lf 16711622839)) (lf 52232909840411) (lf 3211559)) (node (node (lf 1297071879269613584) (lf 1026926274868215872) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 4362584112) (lf 7674737335355692335136) (lf 4362584112) (lf 4362584112)) (lf 15504007331) (lf 1116987273641295879))) (node (node (node (lf 2483200005) (lf 8486313007608072929308) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 9150612001129799385178) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 140753663541424)) (node (node (lf 29139004465171) (lf 9150666019036560490540) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 134703328591940) (lf 3557187603) (lf 3557187603)) (lf 16174948557) (lf 17249018049)) (node (node (lf 17594132414484) (lf 8412634131997808754742) (lf 17594132414484) (lf 17594132414484)) (node (lf 105016045559979) (lf 1071933684510949388) (lf 105016045559979) (lf 105016045559979)) (lf 1810651) (lf 3178821)) (node (node (lf 11476967587) (lf 8486529200181396406336) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8781442903887011250214) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 100060390408203))) (node (node (node (lf 42334217707533) (lf 954848888547246108) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 1103469879568367636) (lf 103915460010125) (lf 103915460010125)) (lf 43985633050636) (lf 2023635)) (node (node (lf 954862087519248530) (lf 954862082686779444) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103915996995749) (lf 828743704692031500) (lf 103915996995749) (lf 103915996995749)) (lf 48933972369429) (lf 3326221)) (node (node (lf 8117414157133615939724) (lf 8486529194683838267446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 7453367392674450538516) (lf 12685107357) (lf 12685107357)) (lf 14967070879) (lf 3211601)) (node (node (lf 10773348923200854310916) (lf 119852807929928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 855777394668585002) (lf 55531042054213) (lf 55531042054213)) (lf 1071983720075411622) (lf 1026926274868150283))) (node (node (node (lf 385035) (lf 8855464061865049227292) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1103489671583268896) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 974935)) (node (node (lf 14563942549) (lf 8855419039062914973748) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 7231844329804901122060) (lf 135802505322663) (lf 135802505322663)) (lf 47834326425623) (lf 3277079)) (node (node (lf 14966595743) (lf 1116994970222919738) (lf 14966595743) (lf 14966595743)) (node (lf 4228341815) (lf 7231862351899992031258) (lf 4228341815) (lf 4228341815)) (lf 1153043565163249872) (lf 3309935)) (node (node (lf 12282355879) (lf 8855392030659290234956) (lf 12282355879) (lf 12282355879)) (node (lf 56630151028807) (lf 108864000032838) (lf 56630151028807) (lf 56630151028807)) (lf 16040878283) (lf 136348770959432)))) (node (node (node (node (lf 548899) (lf 1117018059967332359) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 8855473099850629562452) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874311) (lf 936856481612562500) (lf 57729796874311) (lf 57729796874311)) (lf 1080995317645164718)) (node (node (lf 5570207763) (lf 1116987273641525292) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 134701583761450) (lf 132503030849709) (lf 132503030849709)) (lf 62127843434573) (lf 2105533)) (node (node (lf 120409073901723) (lf 8486367065097252634678) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 891813890684928012) (lf 16711622837) (lf 16711622837)) (lf 423388398255423514) (lf 3326247)) (node (node (lf 12953329823) (lf 7822338327135587500096) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421873) (lf 765702103586127908) (lf 106115691421873) (lf 106115691421873)) (lf 57731139264581) (lf 837768490630152203))) (node (node (node (lf 319495) (lf 819740898920677404) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (lf 14698520779) (lf 974947)) (node (node (lf 10182836931262867980292) (lf 8486322028001467220020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 134703731245130) (lf 12148170915) (lf 12148170915)) (lf 6107603027) (lf 3162371)) (node (node (lf 88521223397525) (lf 954863182332723254) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 7969687075554907602964) (lf 105015911276715) (lf 105015911276715)) (lf 1810645) (lf 3342661)) (node (node (lf 15235080355) (lf 9150666030031676768320) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 909828290939273254) (lf 14161584323) (lf 14161584323)) (lf 65427989127239) (lf 1026920777309929479))) (node (node (node (lf 81000834017446539126980612) (lf 1080949679992668188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 134702523645972) (lf 846771849111306380) (lf 846771849111306380)) (lf 112713566560397) (lf 1728691)) (node (node (lf 10256777044239291965446) (lf 1080962874132201524) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915996881045) (lf 7453151215494289850380) (lf 103915996881045) (lf 103915996881045)) (lf 46734747664404) (lf 3260687)) (node (node (lf 2214846491) (lf 9150666024534118629430) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 7010456384819777716246) (lf 12685058221) (lf 12685058221)) (lf 14967087265) (lf 3342673)) (node (node (lf 99517413499043) (lf 136347495612488) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 855780693203468336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 62129454243941) (lf 1116998268757737483))) (node (node (node (lf 81605370723245044590002182) (lf 9150666010240467468316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1103478676735262756) (lf 11745452199) (lf 11745452199)) (lf 7449731147) (lf 16712130791)) (node (node (lf 1777825) (lf 9150611980239078457396) (lf 1777825) (lf 1777825)) (node (lf 9076653869361651925158) (lf 7305649320498383061004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 48934106603593) (lf 3195163)) (node (node (lf 12819095703) (lf 8043735281518988918842) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 7231979445490303877146) (lf 106115691372719) (lf 106115691372719)) (lf 1153043564894748832) (lf 3219847)) (node (node (lf 127005875364007) (lf 8412697194487219961932) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 114361558171728) (lf 56630687948871) (lf 56630687948871)) (lf 15973761194) (lf 1035944469373550603)))) (node (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 1117012562409111638) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 972886378143219782) (lf 57730333745221) (lf 57730333745221)) (lf 62129856716849)) (node (node (lf 12013707411) (lf 9150539918246993887276) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 134703463465030) (lf 16174686381) (lf 16174686381)) (lf 12396716465226540220488) (lf 140753864720572)) (node (node (lf 8043618172539944263818) (lf 954863182198407222) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 101164465848332) (lf 16711688377) (lf 16711688377)) (lf 122610245066907) (lf 3260715)) (node (node (lf 1319069) (lf 8412670166292385923136) (lf 1319069) (lf 1319069)) (node (lf 7121298999747529801888) (lf 891813892295540772) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 57181383442468) (lf 1035926877187244043))) (node (node (node (lf 221195) (lf 8412535038512355262492) (lf 221195) (lf 221195)) (node (lf 26391299260428) (lf 1103469879031496716) (lf 26391299260428) (lf 26391299260428)) (lf 8043708269824413548682) (lf 811059)) (node (node (lf 12147925139) (lf 8043618184630142189620) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 134706147213416) (lf 12282388627) (lf 12282388627)) (lf 14698586323) (lf 3260675)) (node (node (lf 103914386186381) (lf 8855392018564662329398) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221098) (lf 7969714097152671875092) (lf 855787295844221098) (lf 855787295844221098)) (lf 14832803997) (lf 3260743)) (node (node (lf 1351717) (lf 1035940071326974024) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 101166210678822) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 1116992771199516683))) (node (node (node (lf 112161729912970) (lf 9150503880653881835548) (lf 112161729912970) (lf 112161729912970)) (node (lf 3288719399) (lf 1103500665894404116) (lf 3288719399) (lf 3288719399)) (lf 121509793800333) (lf 2007253)) (node (node (lf 100066162565266) (lf 954862082821095476) (lf 100066162565266) (lf 100066162565266)) (node (lf 9002857885867424645268) (lf 666609717644263436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9003002018649834406036) (lf 3195157)) (node (node (lf 2080595991) (lf 8486367067296275890234) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 747680008495218710) (lf 1564735) (lf 1564735)) (lf 17248805073) (lf 3211615)) (node (node (lf 15369412773) (lf 1080989262411497544) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 104465953521726) (lf 125908377247941) (lf 125908377247941)) (lf 62129454243913) (lf 125351037042695))) (node (node (node (lf 1433759) (lf 819749695013699628) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 134701181108260) (lf 16040452263) (lf 16040452263)) (lf 4058707078566841499718) (lf 2039929)) (node (node (lf 50031738724379) (lf 837769591081353270) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 7305658327697637818380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1549287205854937160) (lf 3178785)) (node (node (lf 1318945) (lf 8412697184591615311930) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 882806692772347936) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6778806339) (lf 1116978477548142603)) (node (node (lf 1368229) (lf 9150611993433217990732) (lf 1368229) (lf 1368229)) (node (lf 98531217821735768226848774) (lf 7674728344649111994430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 125351037157387))))) (node (node (node (node (node (lf 548869) (lf 1035947767908483083) (lf 548869) (lf 548869)) (node (lf 1450149) (lf 1080980466318360660) (lf 1450149) (lf 1450149)) (node (lf 15436669122) (lf 936853183077679166) (lf 15436669122) (lf 15436669122)) (lf 13503521126143398363182)) (node (node (lf 3288473613) (lf 9150449846254446313516) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 134701315325990) (lf 35737416605713) (lf 35737416605713)) (lf 13893198023) (lf 1153058410315284696)) (node (node (lf 87421711769747) (lf 8855274924974350483510) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 7305676342096147333132) (lf 12953526455) (lf 12953526455)) (lf 16711885013) (lf 3195173)) (node (node (lf 1297071879269629980) (lf 954868679756546112) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 860289795624386718) (lf 1071957877122252832) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369789603) (lf 864785690750451723))) (node (node (node (lf 1409392645) (lf 7084360458003596869660) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 1117024657037197398) (lf 12550791339) (lf 12550791339)) (lf 50032947060803) (lf 62129386946608)) (node (node (lf 14161240211) (lf 8855464070661142249516) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1103490773510832196) (lf 3691421747) (lf 3691421747)) (lf 14027448525) (lf 7382745150)) (node (node (lf 18143888236557) (lf 1080963973643829302) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293658) (lf 891789699013197836) (lf 34088820293658) (lf 34088820293658)) (lf 999920078253801626) (lf 3309873)) (node (node (lf 2885984291) (lf 8412697187890150195264) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 7969876235535350530084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 134155788370084) (lf 1116991672963498036))) (node (node (node (lf 1400971) (lf 864776895194464284) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1103489670241091596) (lf 95119232770189) (lf 95119232770189)) (lf 44535388872717) (lf 2007251)) (node (node (lf 14295474325) (lf 8412580087702768582708) (lf 14295474325) (lf 14295474325)) (node (lf 3557179412) (lf 6124985642184786214924) (lf 3557179412) (lf 3557179412)) (lf 981901281160872082) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 8412697182392592056374) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 828759098391920660) (lf 12953559227) (lf 12953559227)) (lf 6376054815) (lf 3244363)) (node (node (lf 55528357404677) (lf 1035944469373550664) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715075) (lf 7305703380186586021930) (lf 55530236715075) (lf 55530236715075)) (lf 131407143297191) (lf 1080966172666970123))) (node (node (node (lf 385041) (lf 1116978477548617756) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 1103469879971020826) (lf 7449468971) (lf 7449468971)) (lf 990906280989720716) (lf 8121147479)) (node (node (lf 1515671) (lf 1116991671688151092) (lf 1515671) (lf 1515671)) (node (lf 531458844581576726) (lf 7969687071156861091852) (lf 531458844581576726) (lf 531458844581576726)) (lf 52232775720983) (lf 3162391)) (node (node (lf 6375858207) (lf 1026922976333332538) (lf 6375858207) (lf 6375858207)) (node (lf 4362592311) (lf 7010483408616565243930) (lf 4362592311) (lf 4362592311)) (lf 17248755921) (lf 3309929)) (node (node (lf 11745419427) (lf 8043735291414593568844) (lf 11745419427) (lf 11745419427)) (node (lf 125358554316997) (lf 909835988728627270) (lf 125358554316997) (lf 125358554316997)) (lf 66528037642313) (lf 131950724382792)))) (node (node (node (node (lf 548875) (lf 1035953267949748324) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 8486529211176512684116) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 7969885260326791331908) (lf 48933166964805) (lf 48933166964805)) (lf 132507192058031)) (node (node (lf 5436219409) (lf 1026915279751938092) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1103489672254357546) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040714439) (lf 1153058410180837560)) (node (node (lf 120407060603027) (lf 864791189785149494) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 792710507210866700) (lf 12953526453) (lf 12953526453)) (lf 51683154083914) (lf 3227943)) (node (node (lf 10805829789) (lf 1035933474257174592) (lf 10805829789) (lf 10805829789)) (node (lf 4362584096) (lf 828753601907441700) (lf 4362584096) (lf 4362584096)) (lf 1859779) (lf 1116987273641295883))) (node (node (node (lf 4630683653) (lf 8855247889082935050268) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 9150621008329054142554) (lf 26941055131685) (lf 26941055131685)) (lf 13893214411) (lf 132507124760752)) (node (node (lf 46732801122323) (lf 819754093060210740) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 1103496271203270726) (lf 3959873587) (lf 3959873587)) (lf 131955422773452) (lf 2105585)) (node (node (lf 17594132414476) (lf 8486421108292781178934) (lf 17594132414476) (lf 17594132414476)) (node (lf 105016045559963) (lf 828747003763834900) (lf 105016045559963) (lf 105016045559963)) (lf 14832853205) (lf 3195205)) (node (node (lf 15235063971) (lf 8855464081656258527296) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 855785095410728998) (lf 5033746499) (lf 5033746499)) (lf 57731273482311) (lf 100064886849590))) (node (node (node (lf 42334217805837) (lf 85767678918684) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123812) (lf 1103472078591655956) (lf 846773498580123812) (lf 846773498580123812)) (lf 114912724082885) (lf 2023603)) (node (node (lf 1237015) (lf 98961818452020) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 7010429357724455305228) (lf 103915996995733) (lf 103915996995733)) (lf 48933972254741) (lf 3162383)) (node (node (lf 8117414155484147122316) (lf 8855464076158700388406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7674728321559367811092) (lf 12953559221) (lf 12953559221)) (lf 122610177917086) (lf 3244369)) (node (node (lf 11611185315) (lf 125351037157448) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 891813893100847152) (lf 55531042086981) (lf 55531042086981)) (lf 1108012517094375590) (lf 1026926277485690944))) (node (node (node (lf 647179) (lf 9150611967044938924060) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 1103500666699710496) (lf 11879702699) (lf 11879702699)) (lf 7449747535) (lf 974903)) (node (node (lf 1515669) (lf 9150566944242804670516) (lf 1515669) (lf 1515669)) (node (lf 135802505322647) (lf 7969714092754625363980) (lf 135802505322647) (lf 135802505322647)) (lf 52232641372183) (lf 3293463)) (node (node (lf 10671579287) (lf 7822338323837052616762) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 828753601236353050) (lf 106115691405495) (lf 106115691405495)) (lf 999920078052524192) (lf 3342703)) (node (node (lf 15503581351) (lf 9150539935839179931724) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 1071965575314260038) (lf 56630687899719) (lf 56630687899719)) (lf 16040878251) (lf 1035940071326973963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018059967332363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702001000833034) (lf 9150621005030519259220) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57730333745223) (lf 972885278631592004) (lf 57730333745223) (lf 57730333745223)) (lf 1974385)) (node (node (lf 1812127763) (lf 918828887755554860) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 1103500667773452336) (lf 12953460911) (lf 12953460911)) (lf 62127843434569) (lf 2007261)) (node (node (lf 120409073868947) (lf 8855301946572114755638) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 909828289194442764) (lf 16711622837) (lf 16711622837)) (lf 122610379350219) (lf 3162411)) (node (node (lf 1319071) (lf 8412634137495366893632) (lf 1319071) (lf 1319071)) (node (lf 141300197744817) (lf 7010555471708161441828) (lf 141300197744817) (lf 141300197744817)) (lf 57731139264549) (lf 864790088797028363))) (node (node (node (lf 581639) (lf 7822239228152575868956) (lf 581639) (lf 581639)) (node (lf 26391299309604) (lf 9150666049822886068324) (lf 26391299309604) (lf 26391299309604)) (lf 13893198019) (lf 974931)) (node (node (lf 10182981046450943836164) (lf 8855256909476329340980) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1103500669920936016) (lf 12148170899) (lf 12148170899)) (lf 6107619411) (lf 3187075)) (node (node (lf 88521223397517) (lf 8043735279319965663286) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 828750302298767380) (lf 105015911276699) (lf 105015911276699)) (lf 1810637) (lf 3162439)) (node (node (lf 12013887651) (lf 954875276826345544) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 936849888703545382) (lf 15235326147) (lf 15235326147)) (lf 57731273252903) (lf 1026920777309929483))) (node (node (node (lf 112711552966797) (lf 1116978477548503068) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580074636) (lf 1103486372243030036) (lf 846773498580074636) (lf 846773498580074636)) (lf 121509793849485) (lf 1108019663920054450)) (node (node (lf 12282159251) (lf 1116991671688036404) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 7674512144379207122956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 48384216432660) (lf 3293455)) (node (node (lf 2214846487) (lf 864793387868880954) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 7010483406417541988374) (lf 12685058205) (lf 12685058205)) (lf 14967054545) (lf 3178841)) (node (node (lf 125905692565667) (lf 1026940568519524424) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 882809992917844030) (lf 117111747289283) (lf 117111747289283)) (lf 66527500755045) (lf 1116998270033264704))) (node (node (node (lf 1302667) (lf 810742495758942252) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1103489671851704356) (lf 12819226795) (lf 12819226795)) (lf 6375989319) (lf 16712130743)) (node (node (lf 1777849) (lf 8855473082258443518004) (lf 1777849) (lf 1777849)) (node (lf 9076653869361651925142) (lf 738667311682322444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66526426882133) (lf 3244315)) (node (node (lf 14966579351) (lf 8412670162993851039802) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 7969849208440028119066) (lf 106115691372703) (lf 106115691372703)) (lf 1153042465383121056) (lf 864776894657298443)) (node (node (lf 1035927981531652258) (lf 9150566957436944203852) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98530627489893313900199942) (lf 118759604682840) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15973564586) (lf 1080980466318344203)))) (node (node (node (node (lf 1335443) (lf 1117024657037197323) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1035953265466703958) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333810761) (lf 972891875701358672) (lf 57730333810761) (lf 57730333810761)) (lf 62129454063665)) (node (node (lf 14161191059) (lf 1116987273641639980) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 134704134553680) (lf 132504104607917) (lf 132504104607917)) (lf 12396576851988690042896) (lf 7449862207)) (node (node (lf 8043618171440365453450) (lf 100061330079798) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2039993) (lf 7231979437793722482700) (lf 2039993) (lf 2039993)) (lf 122610245001371) (lf 3309867)) (node (node (lf 12953329821) (lf 8855392024062220468288) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 101166076461092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 55531914428452) (lf 1080962874132037639))) (node (node (node (lf 352267) (lf 8486322014807327686684) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1103472078054785036) (lf 97318390292645) (lf 97318390292645)) (lf 1679437) (lf 679987)) (node (node (lf 14295408787) (lf 9150422829054728552500) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 5534689831825006821388) (lf 12550824099) (lf 12550824099)) (lf 14295916739) (lf 3318163)) (node (node (lf 88521223348365) (lf 9150539923744552026166) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221082) (lf 6272631656766815633428) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832738461) (lf 3293511)) (node (node (lf 55528357404707) (lf 1080976068271767624) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 1071957877524906022) (lf 14161633475) (lf 14161633475)) (lf 4353927054535982596166) (lf 1116992772475125814))) (node (node (node (lf 918828892453707914) (lf 8412670146501176623132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228259887) (lf 134700107366420) (lf 4228259887) (lf 4228259887)) (lf 990906280989769924) (lf 2007221)) (node (node (lf 1237141) (lf 8855392017465150701620) (lf 1237141) (lf 1237141)) (node (lf 1499191) (lf 8781316788803793485836) (lf 1499191) (lf 1499191)) (lf 9002984002601856041108) (lf 3227925)) (node (node (lf 4228112411) (lf 9150449853951027707962) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 882806692101259286) (lf 35738356244535) (lf 35738356244535)) (lf 14966988961) (lf 3277151)) (node (node (lf 1026919682631049378) (lf 1117018059967332424) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 116561924366530) (lf 891820490707484740) (lf 116561924366530) (lf 116561924366530)) (lf 66527500755017) (lf 125351037042699))) (node (node (node (lf 1695903) (lf 8412535047308448284716) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 134702523793446) (lf 16040583343) (lf 16040583343)) (lf 14027448523) (lf 66528373178456)) (node (node (lf 85231410240267290920763402) (lf 7822257256844736544822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 7453232280287582666764) (lf 106115288719541) (lf 106115288719541)) (lf 1549304248486510664) (lf 3211553)) (node (node (lf 35736342749213) (lf 9150566947541339553850) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144299327662) (lf 891813892027105312) (lf 864796144299327662) (lf 864796144299327662)) (lf 6778806307) (lf 1116978478823964700)) (node (node (lf 12416589991) (lf 8855473095452583051340) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 7969876249829001691198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584211047) (lf 126450683002891))))) (node (node (node (node (node (lf 155655) (lf 1117012562409111563) (lf 155655) (lf 155655)) (node (lf 1515685) (lf 1117009263874195540) (lf 1515685) (lf 1515685)) (node (lf 15436726471) (lf 972881980096708670) (lf 15436726471) (lf 15436726471)) (lf 16175194343)) (node (node (lf 5435957261) (lf 918828887084433452) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 1103512761730449446) (lf 62126769446957) (lf 62126769446957)) (lf 14966972619) (lf 1153058410315284664)) (node (node (lf 102815008792731) (lf 9150422830154240180278) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 765688909446594572) (lf 136902151184567) (lf 136902151184567)) (lf 2040025) (lf 3227941)) (node (node (lf 10625612834976808796176) (lf 105558888218688) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 7969849211738563002400) (lf 1581121) (lf 1581121)) (lf 1892579) (lf 1026915279751708683))) (node (node (node (lf 2483134469) (lf 810733699665920028) (lf 2483134469) (lf 2483134469)) (node (lf 12550758563) (lf 8486529214475047567450) (lf 12550758563) (lf 12550758563)) (lf 99739700883462732043010058) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 9150611975841031946284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1103496271069052996) (lf 3959857203) (lf 3959857203)) (lf 132505178595533) (lf 17249018097)) (node (node (lf 15944730714125) (lf 1116992771199664182) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 8781541968785162420236) (lf 34088820228122) (lf 34088820228122)) (lf 990912328639266970) (lf 3326257)) (node (node (lf 2886000675) (lf 8855419045659984740416) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 828755801064947750) (lf 1597507) (lf 1597507)) (lf 1099004218327990436) (lf 837769590141796363))) (node (node (node (lf 1663115) (lf 864776896133988380) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1103496267310956556) (lf 97318390243469) (lf 97318390243469)) (lf 43985633099844) (lf 2007219)) (node (node (lf 14295670933) (lf 9150449850652492824628) (lf 14295670933) (lf 14295670933)) (node (lf 29140413874196) (lf 6272559594774731063308) (lf 29140413874196) (lf 29140413874196)) (lf 1744981) (lf 3260685)) (node (node (lf 8117288054694580748428) (lf 8855419040162426601526) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 7231979442191768993812) (lf 12685107381) (lf 12685107381)) (lf 12913148743045081579550) (lf 3342667)) (node (node (lf 55528894275589) (lf 1080980466318344264) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 792726999885283370) (lf 46734412161093) (lf 46734412161093)) (lf 1108016365720846534) (lf 1116994970222805003))) (node (node (node (lf 647185) (lf 9150566931048665137180) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1103472079396962336) (lf 4228243495) (lf 4228243495)) (lf 5436465227) (lf 8121147447)) (node (node (lf 1777815) (lf 8412697181293080428596) (lf 1777815) (lf 1777815)) (node (lf 531458844581478422) (lf 828750301761896460) (lf 531458844581478422) (lf 531458844581478422)) (lf 48934106488855) (lf 3211543)) (node (node (lf 10805829787) (lf 1035930175722291258) (lf 10805829787) (lf 10805829787)) (node (lf 4362592303) (lf 7231844337501482516506) (lf 4362592303) (lf 4362592303)) (lf 14564335777) (lf 3244399)) (node (node (lf 12282290339) (lf 8412670172889455689804) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 936857586492899398) (lf 1630279) (lf 1630279)) (lf 13282196226605860044872) (lf 136347495497735)))) (node (node (node (node (lf 286739) (lf 1080989262411497483) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 8855464092651374805076) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 891820485338775620) (lf 57729259987013) (lf 57729259987013)) (lf 16040911055)) (node (node (lf 1543675923) (lf 1035922479140896812) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 1103490771766001706) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16040845519) (lf 2105589)) (node (node (lf 120409073885339) (lf 8043645207327418089526) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 855785093665898508) (lf 12953526453) (lf 12953526453)) (lf 51683154083866) (lf 3260711)) (node (node (lf 106113677910173) (lf 1080969471201968192) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738289045536) (lf 7010528450110397169700) (lf 35738289045536) (lf 35738289045536)) (lf 1859747) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 9150395794262824747036) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9150666044325327929434) (lf 26941055131661) (lf 26941055131661)) (lf 120410282221763) (lf 1153054011731607728)) (node (node (lf 46732801187861) (lf 8043600170231632674868) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 134703462809670) (lf 12282405043) (lf 12282405043)) (lf 1728595) (lf 17248952513)) (node (node (lf 15944663597068) (lf 8855355989767643299894) (lf 15944663597068) (lf 15944663597068)) (node (lf 103916399648939) (lf 7010456383720266088468) (lf 103916399648939) (lf 103916399648939)) (lf 14832853197) (lf 3227973)) (node (node (lf 11476983971) (lf 9150611986836148224064) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 882806693175001126) (lf 13356277955) (lf 13356277955)) (lf 61029942616135) (lf 954863182198259723))) (node (node (node (lf 80999653353768227677749252) (lf 1026906483658915868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1103475377126588436) (lf 792728653582860428) (lf 792728653582860428)) (lf 114912724082829) (lf 1859795)) (node (node (lf 10256632915856606773254) (lf 1026919677798449204) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 7231790286609372577804) (lf 99517816152213) (lf 99517816152213)) (lf 48384216547396) (lf 3211535)) (node (node (lf 8117414157133615890572) (lf 9150611981338590085174) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559213) (lf 7674755343157132083220) (lf 12953559213) (lf 12953559213)) (lf 14967087321) (lf 3260753)) (node (node (lf 12148056227) (lf 126450683002952) (lf 12148056227) (lf 12148056227)) (node (lf 97926090784102505085681668) (lf 972878686393663536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1108016365720617126) (lf 1035933474257109003))) (node (node (node (lf 647199) (lf 8855473069064303984668) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 134700912672800) (lf 12819243183) (lf 12819243183)) (lf 5302214727) (lf 7986798679)) (node (node (lf 1777813) (lf 8486529193584326639668) (lf 1777813) (lf 1777813)) (node (lf 135801968320663) (lf 7010501415318493364236) (lf 135801968320663) (lf 135801968320663)) (lf 4353854987594686316566) (lf 3326231)) (node (node (lf 12819095707) (lf 9150503897146556252218) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 882806692369694746) (lf 106115691405487) (lf 106115691405487)) (lf 1153043565163249824) (lf 3252619)) (node (node (lf 15503646887) (lf 1026932871938097228) (lf 15503646887) (lf 15503646887)) (node (lf 47834057990211) (lf 936859785516154954) (lf 47834057990211) (lf 47834057990211)) (lf 16040681643) (lf 1117004867103031372)))) (node (node (node (node (lf 1204363) (lf 1117018061242564708) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 9150666041026793046100) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933703852101) (lf 7969930297422576746566) (lf 48933703852101) (lf 48933703852101)) (lf 62129856913489)) (node (node (lf 10134659219) (lf 9150503889449974857772) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 134701986414640) (lf 16174686383) (lf 16174686383)) (lf 62127843418185) (lf 2007229)) (node (node (lf 6862900449933387776138) (lf 9150449851752004452406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581241) (lf 936849886958714892) (lf 1581241) (lf 1581241)) (lf 122610379350171) (lf 3195179)) (node (node (lf 12953329823) (lf 9150503900445091135552) (lf 12953329823) (lf 12953329823)) (node (lf 106115557105825) (lf 7305703376888051138596) (lf 106115557105825) (lf 106115557105825)) (lf 57731139018789) (lf 1026919677798285323))) (node (node (node (lf 1138699) (lf 819740899860201500) (lf 1138699) (lf 1138699)) (node (lf 26391299309580) (lf 9150666050922397696102) (lf 26391299309580) (lf 26391299309580)) (lf 14698537163) (lf 974899)) (node (node (lf 10182981059645083369476) (lf 9150404814656219037748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550856883) (lf 134704133898320) (lf 12550856883) (lf 12550856883)) (lf 6107586627) (lf 3195139)) (node (node (lf 86322065875085) (lf 8412670160794827784246) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 7010483405318030360596) (lf 105015911211163) (lf 105015911211163)) (lf 1810589) (lf 3211591)) (node (node (lf 15235113123) (lf 112155958018120) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 972878685722574886) (lf 13624729795) (lf 13624729795)) (lf 61029808365607) (lf 1035927976698888203))) (node (node (node (lf 94568470126730) (lf 7822338307344378200092) (lf 94568470126730) (lf 94568470126730)) (node (lf 1433647) (lf 1103489670777962516) (lf 1433647) (lf 1433647)) (lf 114912724033677) (lf 2040053)) (node (node (lf 12282224791) (lf 8412634130898297126964) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424759956) (lf 7969660049559096819724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311307415701) (lf 3326223)) (node (node (lf 4228128799) (lf 7822284280641524072506) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 720658410730946582) (lf 12684992669) (lf 12684992669)) (lf 17248805081) (lf 3227993)) (node (node (lf 12148121765) (lf 1117012562409111624) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 891817192172601406) (lf 125907840311491) (lf 125907840311491)) (lf 57731273498697) (lf 116553870278663))) (node (node (node (lf 1433739) (lf 8043591158634331406380) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1103490771363348516) (lf 16040452267) (lf 16040452267)) (lf 7449731143) (lf 16577781943)) (node (node (lf 972878685320429716) (lf 9150620987438333214772) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076626847213796245654) (lf 6272640659568023879692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66526426882121) (lf 3277083)) (node (node (lf 14966841503) (lf 9150539925943575281722) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 855768598575562778) (lf 105015911309487) (lf 105015911309487)) (lf 1859683) (lf 1035913683047514123)) (node (node (lf 11879637157) (lf 8486529206778466173004) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 130854232637544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15168258218) (lf 1117009263874179083)))) (node (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1080989262411497558) (lf 11611234467) (lf 11611234467)) (lf 1663051) (lf 62129789796432)) (node (node (lf 10403111059) (lf 8486484153190006341676) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 134704671424600) (lf 16174817457) (lf 16174817457)) (lf 101553901283135817486237712) (lf 7919747166)) (node (node (lf 8043618172539877081226) (lf 981884780365283382) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 7969849200743446724620) (lf 1531963) (lf 1531963)) (lf 120410684874907) (lf 3178801)) (node (node (lf 1581217) (lf 9150539929242110165056) (lf 1581217) (lf 1581217)) (node (lf 9445602264933595545760) (lf 7231979450987862016036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 57181383196708) (lf 1080962874132037643))) (node (node (node (lf 614411) (lf 8855256896282189807644) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 1103475376589717516) (lf 103915728511147) (lf 103915728511147)) (lf 44535388921925) (lf 64877763379250)) (node (node (lf 99516339626131) (lf 864790089333997620) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 5682263784414951669772) (lf 12550824083) (lf 12550824083)) (lf 14295916691) (lf 3350935)) (node (node (lf 103914654638221) (lf 1026920777310191670) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 6493992585651732906004) (lf 855787295844155546) (lf 855787295844155546)) (lf 1826911) (lf 3342663)) (node (node (lf 55528894275619) (lf 1117004865827602504) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 7231979452087373643814) (lf 15235375299) (lf 15235375299)) (lf 4353927054535982596134) (lf 864793387331960843))) (node (node (node (lf 139275) (lf 8855392004271011168284) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 134702523662358) (lf 7449485359) (lf 7449485359)) (lf 936861435992506508) (lf 2023543)) (node (node (lf 14563860629) (lf 9150539922645040398388) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 828747003226963980) (lf 34638307581975) (lf 34638307581975)) (lf 9003002017000365523092) (lf 3277077)) (node (node (lf 6375596059) (lf 954865381221662778) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 972878684648833046) (lf 35738356244527) (lf 35738356244527)) (lf 17248805025) (lf 3318163)) (node (node (lf 10846928735012479320070) (lf 1080990361923141704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125358017388738) (lf 909834889216999492) (lf 125358017388738) (lf 125358017388738)) (lf 66528037642341) (lf 125353654517832))) (node (node (node (lf 1695919) (lf 9150404810258172526636) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 1103489671985922086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448519) (lf 8121139304)) (node (node (lf 85232590831888008332066826) (lf 8043618185729653817398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 747674510937079820) (lf 12416639157) (lf 12416639157)) (lf 1549304248486494280) (lf 3244321)) (node (node (lf 35736342732817) (lf 9150611983537613340730) (lf 35736342732817) (lf 35736342732817)) (node (lf 864796144299327646) (lf 936849888300892192) (lf 864796144299327646) (lf 864796144299327646)) (lf 15504023779) (lf 810742494416699403)) (node (node (lf 1450151) (lf 9150621000632472748108) (lf 1450151) (lf 1450151)) (node (lf 127007486173379) (lf 882809987549134910) (lf 127007486173379) (lf 127007486173379)) (lf 7584211023) (lf 136347495612423))))))
set_option maxRecDepth 524288 in
private def p27664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x344e2c085f69a231b743624d0f8b0e1732686c1250305342e1d78d0989161002364c2310d91341e23f8d00965311140284b23964616d45944d0581a2317c00a4d03854e0c8a125c24b0d3534061d7840099ff00841ef4cfd855a0c92384c25b0b62186438481e099a71b346694cfb899a02d267cc27d0c250be611582f8999f034466780fe99ef12342014cf587520fda679c45700b533c61d783e08d93009c0d2804f0d92084a38ac03d045a069438a4cd1876a0ecc32a4ca984fa0e0a651c55f0d35324e15282c28ee71a9c62447718e0e1c623b7c497088d0be60908ca685e30bc432682f88e231c441fb471584b21c523b6c039195112e60198c92896f12dc25c46f784c61bda108c03d04211dae23584a28ed30974668476584c2328a07ec03b01f9077e01981de80a700e40294213807a084a07fc03b01fd040e01d810287f300d41fc43f7806a0fda027c039009d10a601f842887eb00d41fa43fd806a0ff21fdc03507f5078e01981e281a300c406840d38062034a067c031019d109e01f842680a300e40284217807a085a10ac03d0429040601d81008d731dbc35c47638ede1d8a3abc76f0ead1c1e3b787068dbb1dbc36e46cd8ee21b32359c7710d651d063b887408e531ca43b647618e521d823acc7290eb11d4e39487528e671ca4399475f8ebe1daa3aec75f0ec91cb63b4875c8e031da438046b78ee61ada382c7730e591aee3b98704802b1aec00a46b98d72005235bc6b700291ace359801499df054c6774c75868e31d2638c04518e11a3632b868c989f195c6274243808a090a628c65718a110ee023843a80b7010402d45a58cb2169216cc65d05b108a602282289867011461944db8cb6136a02cc04100b10176020805c8b4719642d145a98cb216a22d3c6590b4d138632d84e089bb196c26e44d98cb6136226fc65b09bd0b5e32e82d685b7197416d42d58cba0b52343c6570d0d1a2e32b868a8d13195c3444c2f808630ba08cc0430231045e0218116823b010c08e4c5d8cba317262cc3b718b11c5638a821299df00ec048812301f9051e2c68022828b051c34c814499db0974044838905151bde01e815d06421bdc07e471b82d6153237bc2170e361bda1d1c6910d320e721cdc3a30d260e6a3a3c7290e8d1bc63b886f099d7120c2304ce9803e0f8a673c01f07c1339606a80a68e2f1c5c10b46d38cda18fa0f0c03303c101ce369807299c711fc0404ce189020202654cca900a5337e14a808099bb0a5c04046df8ed21b7a66dc3890301331e66381888e871dcc3a14cd9808a09b40404c9d80e632740684cd78902153266ac48f0a99334e3a4849e8daf1b5c03946cd8d9a01ca649cc9303c133461c4828e999f1ba437a4c99802a01cc64c86b68e5f1dbc397473f8e521cfa654cca900e51b3e3678072999b09c4314421186420842665c03d042133261b0838a998f1ba437f471b8ed21c6a38ec7530e521b2a364c71d0ebe1b2202bc041048e015a35fc6bf0ea51b5636a807298cb0a9c16247158e2a31941454cc586120bca661c36507153306255862e997f175433f4cbd855a0dac1924cbb854e0c9265cc4b30c7d32de2418080996b01d402b4cb3854e0b0a38bc07319321c5a658c7710e291c363b7870c8d871dcc3614c8f991e0a32651c03d0066069c65182130e1632be3b98716995b06741d24cab8066328a654c6cd0ee21b02653c04100ad2086410882b038621a235fc0730d7e1b5a368c6d100e5329603983f70da21ce63b787388e231c443af873c9947069c0f04725812a1c92650c047193f11f404047258e4a01ca374c76f0dd13276374876f0da11c963698c5f019d1af635e87248dcb1dc43724c9b8ed21bda379c7730de51cd63b8873499331dcc367411b8086046a35ac0730d9a1ad437d81828dd71bac3b4870e992f1bf436dc7730db5325635e871099271c4403986bd0da9047e021809f023d32461458c8f80e61c7c3b886cc991b19a43504c8b8086047a644c6610cfd0dfe33086a086fb0dfc03d837c990f01f41c04c858bca19f20d9c1b103661952641c6630bba19f2640c6610d4531f632e8c7c98ff0a041c54c7d855e0b5a63dc6690d4531e625a850e98ef19b43514c758cb60ac406382d698e714bc34d46858cae1a12638c275045112e625984b9079e005439587710d6531be297843308b931b6336836505c531ae2798c698962133a633c01f07b9090e0d582430451310e1db8c4293fb319c4fe85d30bbe27fa4feca010baa27f2633c9fb13f217644fb468d8d521a32384c28d0e1231963b8871e98c70d241a04005869e1a6a000c00500060004234841109ce0fd40688c618e76317e3b486ea98bb0d1c15882d498b701e40114c59890a100262bc6290c6209c462ac48f0101314e29a846098a31aac3464c4f8ce61a2a626c46709410b3e00f83b3076a032c1678654989714d42324c498cae1a32623c7350ee21d22622c2710c25310e0238485087515a62b485630d35156e2ad85510d35310632e81db0b5130ee02383b1187530fe23f8403875e100a61ec47f080530ee226847d087530e623f8400986f0d5c34d4c358a7a1a6a619c1af045130c629a869a985f029408c4c2d8cce1a02615c4bd097e008a614c681184f18dc1614c25850e1892611c2ad06ba0c8a610c1af04e607d260fc2870469) (q (ReplayFast.packedGroup 6 0x39561a682d49ca70a7c35786309ca3125c30f4e4f808e010c29885249c9b0eb464c4e4b862e392635586869c8f011c02286490bed38b629a8e2c9c4714d47114e45833e03da721c19f074939060cf839e9c5b011c0228d130082006c7164e3f879a166271ec3cd099d38ee02380451a2538e629e84609c6f0a7c3184e358a7e3202719c5fb0d4138c61b586a09c5f181c3154b2d966a2cb40928aca9c5b0f842314e2b8cce19fa714c34f0082011414e82509c4f0a941624e2186a201040218e209c4b02a40a64b958ebe1b52212c1c31965108e211842519312c26118822d16112bbe577822f1729388e023804109561182710c537033a052a709c047008614b47094e1f81520b12709c4bb0a4d2ba61a98ae8966f0ab470f4ae983ae094a570cae11c262cdc0938ae895c32b845b24e1f81f60c925bacb75170e049458f4e1d8082010c29b819b0295386e1b08c809c330d741c64e179a4e17d26e6c34f1b99385625984d0965f1a641d24ae1965e04a45704e13824604945664aed824e2bb20dac1b5036e1952708c05b06ae0162707c03f08e21b32706c24100b5382e0b480809c1305ac0404e07891a101a11ec26d047a38160d5822893bf178c2ef89de9c0717642ee85d513b538062fe89e29bff12cc2874dfd9bea020402183409bf7110421f8ace85cf0a1c1c542e185c218dc1734df98a16109a6fbc5c503e933ee0168cfa9beb011413a80809be7023c04a8abe993b00c464e4df18b1219dc32a4def88ee16bc1fb4ded82da027c06d47e1890a1f826f5c2af06aa0b5a1bdc16f066e09d41bd4de9866e31c26f3c04d089537961ad8de3841a0cea6f0c36d056e0cea6efc53d00aa053a6eec4ad0ae1376e13783849bab37541d24dd9891e31126ebc5070d191e260cf85330f11375669585749ba715e431f4dd18af2166a6e7c5070a6e15ba6e6c2990749372e18c8c509b93030c16b4dc783ae0b526e2c0c7061e0b5a6c3c6ab0d3535b6299869a9ad714cc26c42fd8132045a064c0c905f9206632785a28193032428388188ffb09d41c147f3897613623f6c27704850bf606488190d520bf23f0c3b708111e262ba856f074a34ac1cf42fd9ada0bf406488190cae1a6a17ec78905fa02a43f086990fda192c26c87fd0fe6202e25884f309a11fb6064868510311e6e02a82548f131e6c3c48d6d0192206432b86a91ad61a6a3cdc7e107861fb43cd8d870fe51e6e064881907b6202c6e2879b0d52032440c83131891371601c803d1b87070c11c4dab8c7616723f6c7ed078600fc01c84489b130ec41ee4777837635ca17ec0c910321aa43f08d890fe635b432b869b0ffa12c427984cf09a20f0c1e5880b0192206401c803d05fa35ac3bb8789015e08e43cd81bb062a0b6432885a69b1314cc6c440c9819236ac29987f2819303246d587f31b3613c46c4cd8909b5370629684bb09b536ae3308dab0d0136fe31d85989ae30ac41a045138a82144a17ec2fd1ae10c9e1b083269b7b00e401e8d7a9b77076c16c4db98d5e0a7c3154db78d6215aa6dac6ad0d3536ce29f869e9b630a941b282e49b5f193c2d183b307b936ae27a87fc900b0abc16c47b787b6169a064c7b7100a02a401d803f00723594288812f0fe618f406487768f6f36ac05487b68f87088463147b78a5600ec01c812f0eee0bf43e187b7021e320429f85229b5b177c33f4dab815212bc25d87f30ffa36a627a84d08f9f16042f847b786b614ac1a5810f067a191c15b869b0f6e1ac41b287ce85fb00ec01e8329197a0c9c15387b706b60d843cd87cf05fa0d543588da7833a0e7a6d2c52f086614826d1c531021e148a6d0c2a30589367e2c280229b3b1a4c3144d89807600fc25784bb1b11366e33086809b331abc14f83a49b2f09d41c04d958d5e1a6a6c9c4d10c6a1a02064c0c9058a1e6a6c8c5850b06008a6b5c03b007a0d241a98d6a9b1f0c5c1cd4d8d89ea30b26c5c3490d35362628888049b0f31ac3fe4d858cca1a026c1c19101013606281856a9aff13c43404d7d818a136a6bdc287046d35e6057812e9aef13d43404d6d807600fc29585331ad935d611085f29ae716042d24d7186961f0a6b7c221067535b63f98d65100935ae3e1879b1ad30a9c1944d6785320e726b2c4b30a21358e019873d0e723254368800b03c111ce01f84730d99358602080809abf14f41a880810082052a6aec52f0a4d356e094804e9ab3161c2f84d578a6e053a6aac53500b115ce0b6809f022d15b62b986910ad9354e0278d1b030535460b082df019d353e04c81670266045a2e1c1170236029429041479a1e184a04ec58f028d026e00f809b013a10242e0c5c10b8619526a6c53b0d351b2609286c89a97052429e805a9a930eec1dc86549a8f0d5416a4717807a098c19087169a8b14d422e4d4399a20f721cbc399072e1a6a6a0c53d029134fe259850c9a7b19243434d3b855e0b5269cc46b0d9934de0b980809a6b16042d14d2f87020e0c1a58d2e9a6714e434d4d318642098c3788cb101fa003c10b40fd8642057407e4d2f856e0d02696c371010134ae137817719c134a60bb8c548ee3069410987710395349e3098d258b0e17da691c3a907e9348630480809a3f007c2004d1d8306014468dc6c30df9346666883e09a2f123c67c42e985da0ba432a4c5584fa315268ac48b080d) (ReplayFast.packedGroup 6 0x19dc17b5005837616927ebc6771fad400e28f8654a003023c7754fff83863d1a7fec6a71fdd3fee25585709ff303e41ad83429fef05ec1c84ff589f23b1a7f9c4ab0ad53fc627c8c2c9fdf19d47f54fed895618a27f5c30b0d0d3fa60f78cc49fcf19c465f46d3854a1b4a7f2c5fb1f1d3f8e0e18c929e5714c41a58f2a9d0f0ef4743462d9d82172c0fb862c9fc30d1415b836d06793f7e33b8f1a9fbb013411c4fdb809a11227ecc2a51f993f467e882c69faf07bc2e64fd5879a3f4e0578d529fa318f42694fcf80b209427e6c1bb05853f2e02c82549f9311f4244862e9f8f06ec2cf4d539aa6134a7e2c4b109a53f0e0578d929f8312c471e4fbf856e37c27dec1d904993d161d88f449f770adc1bc833a9f73318c7dbc33b02de04627dac4f70cf93ece0238c2b09b2136c1d880c100453ec62a0850c9f5f177c2f188d29f5b19ac2a086a29f57177c2f188529f5302f46724fa780fa0e0a7d2c50509b53e8e28184d89f43140c2b74053810a014a7cfc16f07013e760548c649f370d841914f99892218927cbc17b07193e5632b86a90d353e4e31e82c29f230a6c12a4f8f8cda3e361b286a09f17198427c86809f13041c0a54f8781f635a27bec0af18c90efe1df8f7c9ebf06dc7af4f858bca19fa7c1c5d919113e0627a84f913a13dfe0b6809f02313df61d885a29ef70d6c3504f798afe3dba7bbc5790ba616627bac0af1ee712cc2694f3b85323cea7b8c37905e93dbe33985c69edb22fc1b288ac9ed7178c6444f5b89623d6a7b4c6ad0ae13d9e320869a9b5312c46d44d878cae361a7b2c36112fd3d8e1e58c6a9ec312ac3184f5f835616927aec4f51b093d6e0578da89eb302bc7134f57815e13427aac873015e285a7a9c19f0ae13d462fe8c8c9e9f059c0404f4d83760b227a5c0af05893d262fd862a9e8f02bc1644f4583b2169a7a1c30505e13d061b0838c9e7f07642d44f3d83b2169279dc1d904a93ce627880f69e6f13c426a4f3589a2354e31e82c49a3b020c6a9471782ba1c5a331c5d50cc52c260418d1c8e8b0eac3a24aef96122bba735c3c91cd5026e246809a98ab010462a4edd80663b72737c52f1cdd353e2998d4e9b9f066c6e749df8baa277a594c08716513cce1378e0a9aab14dc6aa4d5b804a356a289c4b50a25084613182108ed7022c3b5476981121da2796c5311e593bbe0b88eee9b930d546e44edb804a3b6a75cc53d1d7139263578e489b8b0d346e24f318ba637426fbc27b1bed3cbe0bb8ca88a3705c428d432b84ea0caa6f5c0c31bd530ce1398c329e5b043c2924f2b821e3ca6291865306813c9e01d803d1ad13c96247827701013c8e06284de9e43067c2b74f1f81520b2278ec19d1cf13c6e15b82f29e330c746244f178cd61a7a725c6731c953c5632885cc9e27194c17b4b6985620d1c19e43f987520fe2576c22d19d92b965728aed16d13c4629984da9e1f17842ed85e514653c3646789c3015e213a785ca15079a27fa784c5d30bc2177c4f04e0393ba380c4ec451b814a146a783c4bb0a450bf60b882fc9e0b162c0114f03805e10642cb83d0862b0c543434f018b1a10c42f84eff8a6e0d5c6da41a9835207d277ec22104993bee2fe86a09df3090465346638cc619fa77bc2a50c7d3a5e2dd8e969deb14f40a74ef3826a016268ec0251a393bc638581e09ddf147408c4eed88ea3272195c32b04853bae0aa808919392b96094812315c93ba60b184ed01a13b9e2268c3b1dcb37041ee4ee3850e0e42770c4c707b93b7e29784609da715847694edb82523b6a76ec03d034e1ada76dc08300a13b6605a8ed78dba1bd268ec1291a39344601280831a213b5629c83db1032137a769c5650d353b462a387610ddd3b3e39b8ecd8e8610a235fc6bf09413b2e2fe836519193b261a581189d8f178c3414e9983860b22655c5b11d311db61308caa87d708cc647405384b6068c119876d00a60fac362870d03c13b1608782b7067918de31b82c49d871cec39c8c5f0da200240684ec18afe16922e7c6af1d05172e2e786490b9534460948d109d7f196434d4ebd8cc21a7a75dc4330be13ae602a84649d47068c7514eb78966133a75ac1c30b3d34460288d1101693abe1a58eae9c930d3c14e83a4860f19d41838e489d6719a42fe869e9d630d9463b4ddf86ae377a757c531021e0522756c08f19393aae1a3869a9d530d141d04ea78a621a6a752c57f0b993a8e12d84b89d43193c32981b89d3f0adc74ec34906793a6e1d4840d07e93a660d18e9784d2078274ac01b004230ac26e474588ce10fc21383cf0e5e1d12749c48d08113a462c385f89d1f114c746c3b108753a2e048812701fd146e28d8c8a986b0d2c61a4e898062058c36a4e87877e1952394c7290c092e565ca86049bc30d146f04e8581f6143a741c3450d353a062ef8c88800b1ac40024e7f897a0f7a73ec63b058d39ee31a84d09cf314dc2b84deb860237aa73bc5df1ceb166c319867e9a9f12ec2ae85670a46353c6e04e7382d237d2738c6610cf91fb62c08d130fda17c2737c43308c539b62bf85a29cd7175c734c5790b3136266c485a29b7f36fc1624e678d2210b42304e6586ca0e32731c5031b81349602380451a4939861ce8e5f8502188272ec1d705b5396e02080430332051272cc077053e0c5c03a8385033e0e6a72bc5071b95))) (q (q (ReplayFast.packedGroup 6 0x3d162988f44a2330d1c88c47f38a5a1fca7f5c6750d523faa029c03500a5108e01f84228f131ac43c44ec380623b0a388c5bb0e223a5a8a8c1552219411e8238390a1eb07647604dc786a6371a7c8c3530d353c862818f1098af09c470445d18a063c82086c5f318661742082c10d020a0d5c02a81d91f21041669a810d0a7a12ac711903307ae008c35686290cb243940cd8f6918ae123c082854b1d1e43d28a7c041008e118a17dc043008e149a17ac6930c6107e617a81f905f5453606a82f6a2970bd48a4c1eb1f3d451e325864d014d41b61a58043008a01d403b8d2f20d9043686a810ca28b19dc0f79058a283160c1ec85a2a27303cc0a7512fa25e267a883c5a90b4a160c1ee410d821a1ab431891410a7644e48839130a28716140e881e7057206e2882c2f103ee169426bc6510c920bd21dfc1e70371043614b9141227216042d185a507b2016c0e883bf220a10dc709853b21ce445404084d71e8a04340b58144a28344e488b50c58cc2431289fc53f0add407e80f84cea27b05dc1c04d9586a2365289dc6770b9944068319100a273196487251379b2e05a40b7814aa20314ec6159101004544d615d8c8aa267008c0859066a26303140cd85030ade051428d84daa25f264427989a2a25b0abc6f8512b8c1617ca4ccc99909ea13e44c35129973a2c6c1188bc8a1cb0d2c8725127845a0e2a892c3d9097a137a885c6070be52f0e1168d02877f441488583bf0356443a5c7cc3320612c0e021804506812bbe5778bc3160608cc5c75115808e4452891c177067944861b08324a23f192c82c4f45821a3d1288ec26d04e217ca88bd1171ae5446e1368228965300a4594511985620b5a88bc5811b12441288ac3b10045444e1d891119f9210ea887c07f0451443604780d0a21716042f985f70c120efe1df843aa2130ef421d50c58cd64312883c4ab00b536c63368db0a20b16043e785f7035643ca812c42f08b9407e812901ea207409480f8a0a821304242915101a1ce03041a5810b014e038c0a450ff81ae05e2874c67721de19524b9c97321d143f61b088faa1f7267c1b08976a1f30bdc0508654a1ef169432882d4a1eb16042fb8f5f21e717dc3058228817f02fc01150f185660ad401150ef85720aec01150ed93020d844d850eb84f607d2874c95d06d6245a0b9c2f705e609d40b98380831b03541784105820a02e40c68144a1cf14ec61580230182136a872c5371b69438e02a8e38a1c3030c16d50df8a8225825e7c19b0ad92e065ec8bcf07122e0286ec6790ca9255e4ab836b121525ce1b28361120d25c64b8854112e5436e29b8f94a163198485850d98a7a118a86bc5310a4143562c08f3ca1a70d847a850cf892e18927a2c4c30a453ca61ab8581044217cc8678f45021e14c4794833f04fa05dc6974f459e8a08841ab805503b2094a868ccb10df5433e32c90cc9e8b08842c085f70be612247a2843a9a5b0dbc69650cd8a6e0012865c8e309ee234a85ad0b5119526664c284f7133123d62ea85df11e943260878526a18f186c35f50c58cd2288a861c8a9038623da860c3af080937f62548dfca17f23e42f088d4a17b175c51b50bb861a366285cc26f070542de84d82d4a15f0f3485750b59fc6246a859c8ab038623e2858c66b0cda250a857c3cb137d40962599024a15b129404050ab985a24da854c4f11859429e32784bd20b13c162c48f04a0f3162c83c50a5a076008a851c3d509bd42863a98702a0131abc804509f8386427616482c3015218ec84584dea137073c0115099862e366284bcc2d1b0a24fa84ac71d0939424e1e683cb137942461ad8fac8e5b03e425a908080e701cc3968546a11f14fc351508d81f20522845c3c30b39387e70f81488c6f18dc3514f939f26143a844c1db06223172843c2ff05ad42161888dc8a1071b6c39b50818a82143a83fc3191b311ff61a087fd067941f633489cea0f70a1c3104c6b878e31aa83cc1e90b9941de15282e4a0eb17ec29f8ebca0e7016c0a6507180420f72837c2a50cce0b8a836c04320cd41ae831833aa0d305a40a45067867a0cfc0229062a0cb010c022833ea0c70af415f8022a0c3010c020814ca0bf02d464b81828e4b00c4392501b818a406a82ec67703de15fc2e4500f8cca403a7f4c6771fd13c5e2a08f16a0b702a47a64de3856e378a82cc5cd0b92415e2468400a0ab179464450538a821a7a828c3db1cd9413e143900a9c4b0124712504d8bca39c2825c2870c4541262bf85a6a08f08cc1644fb1896a3ec273bc1c31ced41162788682a0870f6c2d1504183fe172a81fc949207b3f8c450503b8cee162c32a4f238a763c8a0f8c64f0c9607c281cc65b0a72173a0f8c1f10ba1302e20e841b082a302a81bc651067540d629684bb09b20ec41ef50338b0a07442d2503198b2172a817c3091fbd40b615b8377067540ae7138c2d015213c426d50298cae0adc33a8654a04f0adc1a14ff785023fda812c4b5140d408e1e48598a04312cc80fc4b114351cf63af873ca03b13c4267501b8332053a80cc19b1cf136ae6d582c29fbf07bc7ef5017879a134a80ace151455404e32086430b8d3fce29a8ff2a023193432885c68ebb1d7439e500f89ee1a02806ce27129d402e1c8900b0475367e6cf85a498ff0d6c63f500b82520b22804c29f073933366668630a00f) (ReplayFast.packedGroup 6 0x36241f2445188a214548d443859c7620440228b6307091f8e2ca863e870b0e143f187df0bba2032408ce3b241e0e142f185e51021483e1c287e50bbe1f7a598c047008a010c19f83430d32194c2934ae9808201145744ae595ca2cc2906c041008614ec8d5520b8a720f6c8a75209803248223f1c3850bc617543f1520985360772903c64f0bed480602080450d26094a59fc231045e2cfa1c2c38500f24802902c6ad24070a6c315520180361002748c047008a3a428fec041008a0942343c6930d0d47d676986309c9b11bc72651f3856e2c0a8cfc0e105e11ef60228043056e318a1c2ce3b23fa467c40b91f310361fac2f0881f0f7a01dc03a8383070a2bbe1a291d48f7b01143de804123ea1f541b2920103fe07ec1278aef0f1d48067f285ca9e2b193478a51ff9586165c56751fda3fa3ff470bc07900ee011c0228e16a3fb205c8fe881f0ba6206c687c67703de343a8fec817008a2d8c8f9881aa3f7011c02285f6a3eb47d472c51f98cee47e28fac045008647d26b3c34f1acd47e60f785cd0ca20bca8fbc04500860d2419f51f5868a0cfa6b8c04500860d1c6b8519f863a467a8f9c5d70fd5467e022804700f201dc72386870d4e385a870c1d721c1357600f84c11aba467c29051f186920904137834102de02028f7c34920ce0874835502589760f546b585652049419e011811520cd47b62c0801f04420afc6ba8d1318c6122408a843aa3d708841a4805904a516162c281d50f6d02ae15580ab058947a613e85f2a3cf122467c51e58a7e36928f1c68f0c6123d647a88ef0bb223c28f0c45300b1477e31d82c2a3bb1cd43aa51d3889e46de23e84aca00306742b74de184423782376d1b70dda473c32d865907c20ec4550820901e208040728aaf15662a5c5378a8514c600fc237825b20011bb68db84f10d2a1a3c8ee91d3041203c4100820701ca2aac54b8a6f150a29ec531840d04b6068c8a88aaf0dda32542b781e10b5634528eed1b71556196c26689c0a3b7115c1f251d98e6a1caa8ebc6590cae197447980af10d947560cf9098a257190c89551d3a36e2a828e8c68f0c55473e32c865b19e1472e32c86570cb6472a8e6c9c30bbe271a8e5ca11142e17844e451b78152195c32d865d2396239450380af10ca195c32c8a21100613c434a86430c821a3c4e9819b0bae17842b78575236e288c512817119c207b430685c8a39713c405486950cb21a5c347865d2396133427c89cd119a177c05789d1109a066c0a7857500921244255844b136d472e32c865b1406178c4e051c98c0e18a262bcc570c51459601691649c6319b471851c78b0e17ca8e2c30d2011470e6ae82fd0a41448e29c83db09b1315e2478c569e5b10cc7964bab82e2448a130c26504c209645d54fa989760adc08a8fa890d3177c43451c18cb614b434d51bf8a06138282fc08f02aa417a885c52b0a6e0462801c36b055a0c8a5b3d00306812d8e2c3910a95bf2d9c5b18adea37b14ec26f4d3b85fe34ea8ddc4ab1a8946e63038d58a36f1a5c34a814896cf04a456f4b3b8b6a12e24adc95b06d6244a59cc15701161b5a599c47f080d2bae29c84e094cb1aa4280868494770c0c1cd4a39947629940948a389477049c0918a3a95c72b8c093812315d52b8e571812916cd2cc656b8b33024a2cea573cb31024a2ce256fcae702462b7a5b1c12716c546d640b878f03861e9268dc08302523b6c68d818a830f061c391c7010e4546ce00d83dea363025406851af812a03fa8d6c611044617ca8d5c351029506d60da8228a353121c74651a7836a31c25a9c15716a546961d6846f07ed468e33386651239468603e84aca33714cc8cd519f82e2045a8cec02307b207728cdc5030ae9466637986fc8b4316840ee4edd84c23b7238acac915861c545635197803e0f7a663c155198e033a8cac45700b1464e092802700a1464639986ca9ac7022c0c144b99ac60fdc006801309713bc6208849c8e7b1cf43024edd9dba3bc28c7c4331ab946361a285230a4e121c1d88d2d20cd462e06382da835309ec0d44897a30e221e44b88871b3522560cc83512131221e44a9187112e13dc443518988ce127a8c3c31d1bad46162838c489a7b0c4c0ed918505aa1a4c69e85a4a30b19442d25181862246028c1d0f1004602ec16b518183b640cc62085a505b20ed405d8022a2ff121c21d512d8cba44b23adc54701fe1bcc3ad4e6186b639828bec1ef0cee45ee2c385c8a2f308346814fc99f9218242f8419383260dd41cd5177887214828bac6af053e38ba8b9ce4b06320c1c64fcc2104153246182819907350be6046846b192108460b38043193d03f607e82f904211c9e046828d093e1d4c3935171887e3c0a8b7c16309ca44328b6c4751d351b6e23484e71d3502de37386db016d09ce0228273010145ae23783ad07e945a6048815301fd06de11481b70be1459e04f8eeea2cb0ea420684cd079d458e2278058a2c316042f94f078a5a3c1a8afcbb705be2f621afc35f071545762c38d74a2b70d2c19e471188ee068c3885159883e17c26bec53b1af9455e2768bb8a2ab1abc14e862a9adf0d246b751539aea088481b508786a60abc8434f3b869e3cea86cc05521b143861aa90e0a1770d3485d50c98a62432278ec6b11e3931560bb8c549dfb0d2477e4dcf8d52373a6adc0831ab5)) (q (ReplayFast.packedGroup 6 0xabc89690a49d870d3c8e04e9781320462518c5f704a6122474747098e123c3c70785e30bba28c2707cf0f1c1e28d2744c54b0211383e2c88f0f2179382e010822904ee3c02704c2210692094a618c6ad186135b63568d6c9c0712f48a24dfb81ae0adc7b84d4d8c0e45726a5c6af053a18c2690c60b1a41119634884649a7308341914cf586ae05225e4cbdb17920c845b84ccf86a6075c69d4c958a6615d25e3c4f90d052c36764833a95eb011c2438e08957b2af45868af5045a2c1a5ccc5fd1e2d2e4e15b913496771ac41a88da695db0a741ce4add86a20d1408b4adb807209641178c8e95b3174c30f4ad78a5e2b5632e8f9095a70a947e68d7295a30b942728c76959f02546674acd87863f1a565cd4b02892b2611085f6958f008c2c78227158b10cc2fb4ac38696196c6a64ac18ca219241794abf84fa382a066c08901990e861a883a0957b2af45e3823117312af6119822f1725277e138862705411c560458d388e13380c4ef8f0913c51aee30984890bed12e60208403869644ca134c42d1ab1068e2d5840281a7113425640cd84be1b42038d239245a2b6c1348add070a034c56a8071019a11fc0408ac309722b6c30c8257249a48ec56085b103460784384870d045a1c84563876904ea2b32134cadb070a034c56a8071019a11fc040924d050248ec560827704fa2b341c4922d0e2903360698ad515b60e1491d8ac100e22b4413480cd15ba120c040827b04ee09f45628ac7159a1db4386872115da4922066d22d15861aec066426995b60e1403885b50b5e2b1456e827b196d034e25c80d304b6493456d923b158205541348ad108d2104c59d4269a4762b040aa8adb249a48a4565922b040e2b741348ac28e27122413880808e1f11a42058cf48e17121c04047058a3a153225cc6bb15890ff6284854c83e30ae40f8903a84d3096c91d8ac1011212340aa803304d216ac20487e11a2a0e9c1d78ad315b22b3c7078dfb0e563c0c56d426984b602240d181e10e163254382826915b211ac744803f244d09a62468c591a1610045698acf074e45c456d40cd958a068c5688e970e1e1c4c64a8c5f0e7e09a40668ad909c613b491e40cd819a2b549198abf158a2b440d18e970e261d4c766861715b509a623b82690b7600cc91d8ac107fa0fec006801109722b640668ad5157e104436a923f15ad12e67748abd01ce2b5c20a8ada84e709c465b41ed84ca084a066c0cd0aaa2b5a066c481019a2b4491d8ac100e22b6c1c28415010248dc564808903da48bc13d8277159a2b145638157071216d43b6870f0e0206220f6cadb15a22b742d78ac900e20e140408257097209cc0fd81ed158e093c561822d111d12e656d8ad115ba16bc23b923b15822b240448ac5245a12e4105815501ca2af24decec307e9033656d8d09076e2b4c1d78acf074e033456a845f169e119c56a8419157e12743a6872f1e062b0c1028ac90c3a26f4655c6ad0c61033606680d39eca2af2066cd09075e2b3c038855515ae106c74a848b0036020412b83bb24762b0406680f7040e082418b831d23fe169c564898b13ba270c1c48acd09ea48bc56e923b158205541008207158a2b0c0698caa957f022c92541e38816348a038d23915b6078c038861915ba2afc35d8ac504b62b2c35d8ac500fa01ec1038ac3034607842d58612957f48ec56080890d762b1412d815100fa1c3c380923103122b5c1c48acb159a03940bb8abd15b2139406941e38c2a01c635d8ac515b648b456181a30502082c91d8ac10112096c019815100fa03d40728ad7157a078c3908769159a05bc0bb8abf15b200ec27286d101a601c423881e115a22b4c2d587e083c71aec562825b00fa1c340f085ab0b6a101c568407180e21aec56285b508ea078c56c817502ee2af416f8acca49b0224925d23b158137ce377873f07f52cb629984de8ebb119c1d584288d77080456545e78eba179a069c70b0e1e32bc35d8c5f01a6034416f8003012a37cc5658acd0086081c0b78df515860204563826f165a2b22924d22d1585491e0ab825d0d9949166a48c38a4870edc61c524199a2008a91fc15501ce2af291ecabd01ce2b5a0efc00f03bd48ee0788acaa4732b2491bc209159548d6046861d094548ce56b923181ea2b2a917cd29070a2b6a915c6190b62096c917800b24560782917c25b00662e52916c207159548ae3948712a453119c913cc5915a53d960728aca965b069411681c91976332a0c3c38902ae061a4adcadf165925667b289ae9223256c488836b12b1256e1b283611201240e4ad836506c2240a90ec34924392d164cf8849015e231a084c53102112cd629e845c95c32b845a28adf16692d161c48adf16892d366fd8b4c969f489c5a7844315a9489e222843f15a5489634a868f0ae146267858a329d9b11a420884a2956310fc5588ecd0e952ac621f9188950f48241294a8182de029a38ec71d0b6216d4558471d950e16bc540449f8e3a127a911c3b107c145ee303917aa4433274761921f80220fd290ecc6302de0cea90dc1950ad948660ca856e8a2f05c428b811aa42f028c08b50fd8b2e270a78cc36521f91a1635386850aaa3c6290ac6a71e31484e0928d1ca423447460bc60b0c551a1635386290a0e1a1432f8c16a0fb19ac83e520fa1360b6260bc5fb1b65204620c8c16901b) (ReplayFast.packedGroup 6 0x489e1ea9226a55f0cdc08d4e418cee10220c5c6b11c81061635883511959018e0c5806303094ab63298f10a55714ac6da52a98d5a3afa532ca650a02192c7884ec586963b12953c46907e94a96284843aa547194c26f52a183b635ca94fc35d224e308a94ec1491c22051294dc3570499457e2fd907a8f370d5c3cd4b5fa2be2d7a94cc5330ad54a5e1a38c30a52b194c9379293844e0d02946c2210f860cfc32882b702ee32a46ba4dc5897630ba26ec655067206d2187c503018e371432984dd061e31d415a928d0cb6445472e86510c9a4a46329928f8be217dc13b81b4a51b0acc6e2528b98b21f3a944c53b09c1488662c8d589e9f351402c4c1d930617844b54c1b80863d3a408c40f1021305660a8c1b081630724dec999134613cc4cf400da44200344de472580761c92943c655250b146424391089be737cc068528390ce1504432528180ea35c41c0527f88ee0fea93ec349067549ee29984e0a4f330ac26f5277879a112a652c03508ee329293ac11b014d44b6023912d060149ce32a926f898649ba938c19b0a6e33d2937c4c1004544b61de912ca4d311b430d84a2998f02546634b658aea05ac2b54b558b024954914472188b6016216fcac9091235d20efc2df19da09740ef872096a7163c10f85f296a32d440ad815502c22d925a8cb5102a605745aa4b5196a62d4290bcc210be547a61a4822104a139761a98e5c961b2c341a14f25808a3c9219ac16f066a485a4fbc07f1bb927a64dd89e9079627da699c69907462afc1d24b5b8cb634ca5abc15902c62d5a019c03100662d6a739c0f901d20384739807704ea09f493791e90c9e49a28f4c0f91ce609d48f4526f8b1a10e42fc52698ca2163c9374e7382d214ac9348e730102011c90382faa4d310dc934526f814e008a59fcb3f00e149ae1be90630ff949a629585490a49498e01e80391609444629a8f3f8956360228bc22122c10bf628d82fd0a2e136a6c0cca708c119be3499202847f0d5c11f90d510d908fe1ab88651b0221c4337823f10c212c41a9882f0692210c1538dd29b030d5c432834910860d3c424866b06c249ac350423f86ae1df434c926310b6360479f887310aa49a426f864f097612f411f88711cd621b42d381d5185508fe3498b63237208fc8884f3f86ae21541ab8f3f10da3604931885b10ca0f242f0849724de21c41f68c131666303a937c3571e7e21b42f0926310b6125c30f926b8bf60d241ab8843069e21241a9882f238e0d848bc4f3f9e7e36061ab886524d612d41a9882f0692210c1538d810aee161c31f866f10e136063498699069e0d5c931926b0a1236041a9882f0692210c15388490bee49b61068f9a9b0346a461d8d80a4d70d5c4338e6324d30d5c1a4884306a63e7441743bf843e163c1df52678a063e7478852638d26498c14d8f60a4c70d5c1a48843069e2124432887306c2498c33586a10d4617ec2a0886724cb10cc6ac5263a1a621c2930c21f0b1e06e292fc17102354976244843aa4b703ec65e513f8d321a4c1c6913f1c35093e020824ea4b308348e35257803e032a92ac6111ab1494e0e680228517022414587230311494663380caa27f05ec89f476597821d945e5524f86ba33f285fcfaf217d098e1338263174d3eae0918f408edb0d8465d46eb9f5621aa191ccfd06463544375876ca49b045c293524b81460472924c36b18ed46b632885f0817b02f40114d0d82a63432766c08b1d9935762178d5ca327020c8c9511f8c9e447a3aec43f0eb93e962998fa48ba31ac42e850018d624002761c6af1d85078e23481e28e27011c38950a38a72428a870c31121c116862c591ac835b06b42d0516d89c645b28b4c12322d1064e1828192a0db006c836411f82da047a87cc2bb21f11e262818788a23f130488f51318a6e44c27d9c53b1f6540ee15c903a9da33b4488651b198b2341c2304d0d810634326a8c15b2361077e374870d03be35426bec3b108a60f7a069c47d01a50ece8ca845719e607641ef83e5076635f21f5c08507d548fe0b78df4a47b0e4c1ca869a9e27192c7894ff38d5a3fca91dc4f518d13e661408f989b3345546cc8d4a9b4f0d446d34dd58d6214dc1a88dd5167548e62818d7ca11b02a4846523783de3d0a919c3611f59400629b9000a46317f430f522f82de046a916c483157d48ae28392148ba314cc2e84d6d8cb635b27fdc6ad0a6a3fea0c3c089030d3ef61a782991f792bb61a786af15d909e613c8c2106750c061809182a013013411d4d9989060d3c8048abf1b3148a62fb85f104ee184a56cc5fd15b1315e62b8630a44f14e426c520f844e06e276ec2a7058d0c865d38321175909e613c81f4834f069c76e51ff85aa193434451df83ee18aa352c5fd0d49464601483cf232201428eed1df0b3545c62bb86331c6738cc2f9513587961352849c09d0bed061e0c3876893d7424c4e383c913d544ce1a886b10d3542f60aa81829a5f05dc13e848f1a5237d40218e211a5d42963539202822f045c08e81710a413f1e6a484009f7300740108d9f07c13a0e3588e829b4f0c146d3406789f61d543ab87350dfe0fd4037806703053e4623a84e307ea3dc68ee84fa9ecb11f421d4c979ac6325c67d4df988e237e2726c03f1c993c3e1888533018e136c32984bd097e483a781c349044247b47948fb89d93)))) (q (q (q (ReplayFast.packedGroup 6 0x346422e4ebd8d5a3fb271ac6ad070a315e2558ff318ae4c2a70dc6910c5536de3758da983de19dc8bd4d6b961208ea375c67b0dd61c224b4c1bb21391bae37589690cf60c240f7867705760e1485f865d055e3c146db49d581320472375c9690bbe178c4e886eb12d2177c2f181ef0cee0e1418482bb1eb6271c2818e031ad63c148a283af22751bae4b485df0bc627444b485e30dd63d2471a46eb92d2177c37549699fbe42ec2f289cd1c3639642f28ebd0cf6213c4b48da913aa3a1625a85411d0936a675e81ef1cb20e1488f90351d9236a48e64e1b8bca273433b85e51d7a262c0f7830921be27542a08e1b12ca424478d50df8a5607bc88f85e5109e19dc1c2830905763b244678f5b1b36270c278865b0fe6370481d9115017a3efc9264ec98cee07bc18482bb0cba3b2215dc2bb22993af675e90bb8cf61c2275ecebd1fbf287c80789da9d7b179475e89c31e93380c91c45498a9210dc2904ebd8bca4b4a72cc36d06063f7a6dbd13b1a9245124c7c287199122461a49152861f12ac87192231d71061664492f31b6e258c18790bf0bbe06147f18890830b258c644829925e636dc440830f217e0a942ef8385068a06144c789c6830b42fc2ef8f4b10a60c5c0c2430f8bbe27441878e359eba473270cc439159136de4b188811b364b0c3ef8d99868a263a6c7c3171ba9353e696906a962f0c5c721498f862e1e22108c53d0421258e96489631c562c5c4c790bf054a177c1b286670d022b444e84b179316233c1b282a50cce30b456889cc92c7258c4c5898f1911258e4408d712592258c64485df1e1e4b348e6496386ca276c97182e71119255615887c302164b82440cb1705ca249c3f4888112d62554978903513ad255642a89c912aa3d6446a4955a4b6275c295865d069a36d2440cb17112a1fa2422c4911bcd1fa617289270fd223544228b170d5a25ac15688810a0614cc4c8892706d622e63369310910321547a589c8908b0b943f4899112d6249c4ee88d5055a324c16292e70152493c07c92708fd30b9458b86ad132225ac493836b0cda1fa4278884510aa496c4eb852b26212116356896b1322249c1b5866d0a6e4c423f4c2e513ba2c5c4c8896b124e1f9c3f4884510aa496c44089d725f62722440c36b0cda496c732838b1c621a8c0bd817d02fe097c23c853f00e63fec8578c68908b2c5c191c6ad0a6e4b72172cb17108a25541728d9b0cce0c8c27886af12ca2204299853f21be15bc6db8d4f12c5220629986a306b63af42fd91551b1e2202191c36b0cce423c2e842e592aa2c5c4228e351b324b9445c92c3055a0dac33382e515a22702172c4f5055a0dac33382e505c6198c191495f833e4c2a45cc95f033e3d6485d88b89b3330b44aa4d8f869a47124c4c19f1b1d255658b88451cb2248447d92fd061e22b418b8d9925d1211671a8b171e924c3c3338f19185a13c44aa8e19108a423c29986ad0ade15ac6a7925b1311386629986ad09e2199c9808e1892ab14cc356895526234c041c6530f9e3223ec4848d9b09e2198435685331e824c060bd9300a61b140c35685330add3d2658b8d9b25fa3c647a48998a5874b0c4e1530b8d5a4c2a7a4c6ad07160a047a48f8ea61712ac984c5350ae94c1e29b819d030a2cec7248ddb02ee05bc7fd930580b646aa981c53f0c6d38d671a8895162d4bfe21c85f09c6b2c5c78c8e3525fd4c06847856e9c6b14dc3568c2d09e2066c71a856ea5ff2c5c97e86ad22614bf648d8f5d12394bee1b58c770a7e4bec67e52f186d64bc297dc0f91e0d40d629684bb0ba2140c17e8527086640d2964d2c912410e86358819d0741390e3588e42a59b4b346cd52c9a592322258bcb1713c6249c4b59003041a38c42fd85fd238e278258bcb1712d21984979836b0e124be635085fb24b2400a97bc19b02914bd629a8ad4a00317ec10685f29bab06747108dd520014bce9648920a5e33eb44e952e5a5ca212a977c60f0c22020278ccf1912123c641b58954a5db12ec296909ea5d73f8c44752e9884a21ea93accb312d5220633188b91102259c7f1909f1c0623ea8d1c0d524e93c3e2818f0e97bf3f8c4454b17a34619fa58ac09d0bf12c4658b8b15088210fc5884b1597be111458a4b17962e2fbc2218be09f333e6475c52e7a5ce2352129c35704a525a64b4896a9c07193c70152e78386224a834c16f20d144c629d913124720314281819b251215d42b784570a364a72972c85509ea213294bc65d252d4b8e15883111b8d3fde3cd8ff71bbd4b8604e8d74a5bf3ff448e52cba59627726d4cf0d1b514b7632e83550d354b6e78e82730309084602a8ddf1d724364108814ca5b336144e852c5a58a270a96bcffd12414b5607c820d1ad14b4e7ae89cc821b161c0864d8786a214f46c352d183864772967cc93124925a64b285df12d14b3627a89d084a7015412952c593ba4b14965cd8513994b2649285df124d263e4c785df13214b1e7ae89cea58b2774961c4f513994b0630b8446a57f13c475b4f77879a3dda4e5c50b13954a361a4928ca57b194415b8f2f0be5463e8c7811508660cdc8495037844240dc5644d1788662b142fa85871a2d4aee1a58ea6a573272485789dca2ef49bc8bb8022958f0f7c8c78115158d4ade2608520a56b02ec85b52b3839e426c2c69272a5633cac6d1821d24dd) (ReplayFast.packedGroup 6 0x391c17b529184524c52882c439220946ae0c98e70a29b42c4351509989aa281c4308a0b1d0a25da72ac58d1c52316c3094e15886217da6a3ca0f1c2a28a21ccc691073246aa0e9cd4703a645324fcc9f9141d392645385e11155390e2188d1287471abc1d14b4f90da28ac4bf925b129d2d3624084ac816f023c05b910c96972d3c5a68b4a8dd7181c086434d98b24c5a186c6eb1c9100162998004856b0d3418693211caa317416d82b5056603a484c91cd2522390c14a911b26014a46186834d264239549488c591c8607fc78a5291a39a0c34990865d1caa19443268c5d25214c86102830d069a390a98fc0470862460a98ed31d0b6216d45f6531d976216bc5de531ba22a17da98ccc590bed2c562568483194201e458a53179c0e17e298ac6bb0be54b26964892aa62709dc114530f8d7638a2980ce29188a1aec2c68c5a9c5317cc2fa804701391bae71486eaa5fb2e3457c8231174d331633b8cc4a5e74bcc2f092fb9442150451552f3944a15045174b3790da25fc4a78b37145519ce24b83c71bcd0c5633983149cff031473f52f19be23c148744e7b9cf619f27d5c76d1f563192961c4f91f8520d6485883511fa24d407d9120a0d306ec73a48198a0620622c2c3db0b0a49e2543c04500822a1c1284dbb862236ea46dc40320d2008a465c8cb09f213dc46d4a05940a13dc4e34a0394064b0a974ccdd0c5d4b9e349834b226139fe0cd8ddf2472140c73f9288a5bb083480152d3809a2c6a935c0c11b2141a6085906924d5327e87a81d9193e09327cccf990f354ac6045905ea55f0f6c2d4526987da2faa923c5031b1d21be158886e830b19ec0c249559ae22552172c67b05c9393e72792b0a3e302349344fb980323ee2812c52b20493bc60458ef09b3f160c6cf4c958d6232528f7c16f255d40de2558c4a9abb0d2481b48518a5e35722c1c58310a1428e25e90a295a319ac5684a31946217ca558c4671561463617d918c9c9b00d47264adb810a2b6a3adc04123e1014e0af875a804f009c02950678112491a38ac1590e292cc65989066a38714bc8e14ef188d23bc2835d1f723dd4196832906aa59b1ab46c552cb8782192c2e652c9879624a24b6c3cb079225b21f5c03907d54a068568570926701dc94047b18f623c3c49952c78562197468c5183862243c48c1801d216d25067ae8940a56b1a4c126486f86220d1c95a911890d321bc2ec886890df21bc2ea886aa4770a1c80451cd869e0a6458b51c5941e13d450f5079870a192c83c8c2a920b0a94482519f832624ec2ef8936a303041c11280808a53044c294517b822645ec2928653175545ee0898526a2a7152c66e4d47a1e2351a8a6c355017e43c416b4d4f868a353a1d1ce1b074618c491683a4a15342a471a513383b61694328918093d30f1c4f448cb919613d446651238326248c2ec8924a23f30b44a55035a06a37024afc50312bd44461ad84031e314416295924ca1bf0d2490e82510c8e435e77f8058940713dc27c8a029ec31ab47b050bb8d5a18aa4fcc3c713f13f7e616894c9aef360c0a74b0d8afe3a941d7905893570f64586419383260e144d59141206634da509c4bf1afd238e91d88e29357284c4d585e50bb2064c7ef89c4942726ac85d86610bca17646bb89ce935726ac85d90d7142617744e350d793563e046cd50bb83263f7e69a85810cee07bc75283af22893c4629b91329bf7435c2b94db7a4de14826c2c1db1a7535fe81980229a6f30ac05e40eb81d615aa586c57f1fbd02f605e8f20943b123c28192989357064c4d59141070a40cc6158661143a35fc7884a1d870a02f24d5c19321aa064c08286ad070a26ac50e8b0d0c6218a40fb82030c12445c6908f5b0c192c360c981051356287435683850952081431591171a423d6c18480d715db07ec1784a1d9ae6064a4d5d0330d5a19641c28ebd1ec214d4888829f091226ac6b98db51a42076c101835901b23d6c88249d9895234da4dcc6091d19183606b82f083e719dc30681f30b9126ae1c2896690330f6c40c912292cf008c6c8885187ae168a375d1551a9648b457644a7894e02020c9c851143a064c6db86eb0612140c4478661135638d4299865b0d5a26e46c589670bba25941b09310937319ec4b385dd1372213c4e6888d009a4b2c4ec8d85253234545864d8596662c3602e8b1293b316bc271869e92cf42ec4ec4851943a1bac428888f8a66196c35680c50336140c89892890aea0d2c6c58cf3029d21463758db7032628746c285e30baa14cc32d86ad070a0c242818f0f0cc2263442889bb11a24c441ad836112ce0adc6c5888f009a427c6e1864b097e12ec1068dfb161936162818e34943b437c50e85dd25a6270a50ecdb721be27645068a1d09f236124d5c9ab0bba262a86fcdb70baa178c96389c4a177403c50e501b85363bf2294d26f0a510e76295869a83271bac0c9837306ea475414f838505ea32dc6dc439b86a2406a0c9d0bb0dd60a7c0c9830507360e7413d919e873b0e1465b839ca17f008411441b58ca206d42f950bb9b721baa848c18f073d06de0db85f4992b140c0cf8c94873b1abc17a839ca06b12ec2968feda49a02642934fdf8cb630ac8744f5b86ee0de40404f4985e60bdc1bb8d369e370ebc82b43d58a7230ac26d84d907aa02f22c5c58b0c9e162405e84da9d93)) (q (ReplayFast.packedGroup 6 0x18ce7058e148bdb48a403f92908b1302742f680771ca915962cf885c8a53016c89c44d58b1a43ca268c589259509e613882a083af11d456d411989a209e40eb8d7110de007c15882b50a6a135408c84c10a423c047978f25067513560eb82b11ae221bc2688279252e14d488c80a918ba06ec010908918ea4b8c32e8bab196a14a4780869b18a63e5423185fb0aca0f0c963865f0d3e0ad431984d50ce24bcc2f285e3238913563fe818509aa27223fed2f30bca178c7ef463397ea0ad431986719d264cba319c2b5137a0ad431984f309f219c44a146339f1e18ca268d31f04f10eee2ee85e314190b5e2ee85e3223d09e60eb827910221a34158865d1ae221bc6a483b9076e0eec16b867884f3075c8448c7518ba06ec6b8886f003e008488c92e305620ad43fe86ad1bae204447e8279040a03a406e84d1106a42c4452835b0676493410692e51206224c7ee89be9207266427a83651239229635686a10d4617ec29f8e1b0add13461f28c5d03761344452841508362f72452c3e5114a13245f148a5968e280a268d11901520ac46b8865d114a386c2fd84d1095e4372452c65d1b69134626890b1114923f662e860723be172a408c1d701de44623fec1d7211231d41f28c5d0376446497182b50ffa375c47e47fd9ae221bc00f82b1056a03bc3d891a1095a1ff408c847d0902442c95b47b19022302c3d88c130822303a47ec963112621544df89912476278a452c6a106b62d7c49489371cd624e2408c811182920d64e289c913863f9c48d4811902230442098c0c8f63105c2068c188ce3167c3508365135d17062cf8a3485af17042f841d785ae371c3288f3d03ad18ce3d885411269075e16b81d70c66141c8ff4633856a0b5c0eb918b1cba02a431992f52402460c3f487f10ce23c02319c2d703ae3f2c15a82d703ae462c72e80a90fd21fc41f28dc705660df457491830c66275445289d5106a02a43f487f107ca0df459b933717a92296115870917462ddc5ff805901d203740178b2117122d449094835906a35641db9010906b016405487e90fe20f94115837d25de05440ca80ef106a3dac501483597fa2c7c5d08b75170e00bc68e47f1922223f45b991348ce317ec99744c9a66e4ce450842d79bae43dc16b865d18620b5c32e8db5056a13244ab852b0fd22d3c7c5883489930ad43f4895707ca0b5c32e8db50a5619c402e837d12061fc40dd84c90cfb178c2eb93370cf921a60268b1c8fe3255c32e82d50ca61934328928f083e1fa43f885e30bae4cdc4ff88a91fb621c23f8c9030fd20f941be8c89266e39a433ecb1d13fe22a402688708ce32e3c16bc2d705b7255c98f8e2d209a460c0e7858d26750b5e32e82d703b60b6c16a80bb0ca6193432882b326650b5e6eb8671056a0b5c48887f110ba19f41c29183004218ca42ec97f146a26bc8698a328fe30ad41be805d05ae24443388b4f0cfa27f44348b0f009a22947a888a28cfb38ac4a58f51129919c66eb82b50fd20b5c4ab8671039e19f43198385102e2f1c3f8467d906a19f442e8b4f0bca3fc44a6485d9ce22d3a338c58712ae0b5c16d82d5015225c4338883592ea2174504925b126d19c6338867d89e613e451046719a8e4052319d18324de007c88244c98b3e166c6e886330c763c2c33e934709920f343388dd31e1638ac49646718cc23c2c338893085af0b5c3468957106a0ad438487e9162a06ec5a34b7392e613e447e4b15856a1fa441a870912ae0f9416b837d05b60b5405480bb0ca20acc4b8934512062c545ff841717e50b5e78c865101de0b5a4abc503255923f64ab836106ca23f241ad343255a313c15a865d0fd20f9499f81cf106a4cf46929182968f167c9a5931692e3194c3269334906b06ec15a805d06fa4d04990863b269220d416b924b12e213e4857859f163a2d1c5b985e1266120d60dd93210c724d04054883509f242bc2694835a64218ec41a924f2697167c7159336a67f0ad49a18c4f0fd24ab42c382db05aa02a432982a30c9a4cd49a2897109f242bc81084d292e30ad49a4883512e2493e2f1933e92e30ad433686a3137a25c4715924f141603ec430534992e6178c27c93479c5620d29a2c3e50fd20df46a38973266e2ff2956c0c725594d0e2c38f19856a141c3f4850309e23c640dd93419d8e4c8499b86390b3e133c99fc5e1142d3c6615a85070fd2140c27882db05aa02a4329864d266a351c99b90989207240c78c504d85aa194c326865120994cf62c6801b087249bc9918679251d4c8e2c3843926454cee2fb93130be14ce61e383cb13f54cde1e483cb13d94cd632e928f008e10e48c153338b524454947504d8cba4c7c9474d479d8e41346a35331824e21ca87bc1db21ed4cbe85886a0a65b15342b6532b8c9e47ec615532997962f4c1178b20a1bb027430390dc9f970a6c7e55327a3f63484714532588162ffa5fdc413081e2fea749c96313220d9449349039222240c74985790b3239ac1e5896d12520d744c951ff8d5247fa956d2ad05ad4c8e2fb925504512c568d084ad00fe08a458a53218b3617844f5859ca62f0f2496450f1856243c470593169d27240c2eb89108813102474987e100fe06da5c7cb632372181c5c7524d96be2e0448450f3a1e617c2887c4392499046608c87fc869b101c887834ca62f194470a90f09c8f) (ReplayFast.packedGroup 6 0x333c32e90f303ea3a1c21d8f650c1218a20fac311004e333c40281cf0c9a43cc157864b03ea007c672843b00fa046a0fac311004e333c40281cf0c9a43cc8fd87e92542031c1578c7d0aca1a4c84d843503f6047432f805d132648441148e290bf6169c264932703ea035c49441f589e203cc4fe81f510c119360638311004e4a8415a8c7d100a15940dd87e903d115963498fee83d31c242b291891ba22172063c0c703d1169e4e9905313ad16260f381eb252107a61888027199e4a8463e88050d32073c0f489710b110b56325864d0c920b5434c85a71fda41c488a4a0d8b3a18e42bc84d314290b3616689b2940b226c4f6804d10c127f65718ae700e10b364d782cd133d27e659f8b3c814f3c4c053922f05e127ae0e782b5133227a416980bb263e255c8798933158127a663e869912c6255c06a82bb228e0bc4324816f1bd2279669085f2933307dc7b0497187be465c4b849299c8e03dc55f82f0831b37ac0e782b506a649bc494818d0d11264e67483e312e3445426a496d8d3236742f78d8092c7006c1f0914e92af027431980228c1b1534694860c927336cc0bc40eb81d63da2496cc3318e224b20b9c353013a05cc3258fed0872008c0f381b9044624a4496c0dd05e124a67cf913d0a450d4e1a991fa90d3008c21c909290af38a4022809d25fe008a3fec1930cfd0bde15782f710091fc67c08a048fd30b5c3b9c19319111d960f5911d04151a260e7926f221e426a0b9d27303ce05cc0dc42f781ba0bda33ec2a1041519c62bc85be8777123c91443838bfa41ea1a9c64f05f50d3621981cf26760abc32e92b324de035426b8da5234e345a16dcf0f018e011402392071e410b6633d85e30fd106d61a081b51d2d0b5e1888026859b26c47bb89968567013411b42979d12020212dc6930ae1090e19d81b5070507d681084ce836b0cec0b783408367360c0a540c38fc233dc2f8403389b6192c8534027804e0d3401981db2266388c8834033856a030c1a380271bae1fa434c835506a60d34653867107ca0b6c1be8693077617b43fe86790c2a06cc169820503f618ac30582430066096c1658bf9082a2ff2019c3e50ffa329c27880f301ce155401982d70cfa0b2c4fd886d10d2229a0d9c6990d2619740da862b0416182c61081f50032007415981b31a42424c16c928501de48620dac353068e197414b8627059a0b6432981b48ce312ac62592231b010b3634c86930cba0b3405d80ef01d238a42b78045013a4a1c2f845ed9c0e2ccc31445a19a424ba20ebc4f310c100ce6048b5718062f2c5908bd30066075c60442db85b61fa2204c7e10812008426a434d804e0d347118f0e8a0b14143b943bb8186009c1a38353171d0d36063831501861a641a691b31e1d0d3606391be862b076c2d2865105b10b2e26483bb0bba27a20f4c1e909be073c99542798b1e0462013c0c30596009c69e8353068e1a64349865d0b42141c344864b0c9a136c2f6402785960ad40618347004e1fa40ed82788597030c16586931892141c165c2b501860d1c0138c410fd1009e33880c3062a0b2c0ed81cf05a6009c15a834706a60d54349865d069a17b43b28c49056a030c1a3831506a6073c013834d0cba076c16586710bda0d5416985070ecb0df416d870904b7096c5a445ed9a3217b41f2425b98061ff45ff8ca7081a07ec1028b21180e2f045e98039010a03cc073855504b62e245b08c09011e13b40aa8eec8ce3030c18a82d3039e4cac7904315862a030c34991848b4334f41a98347018e168218ac31504f335cc13c80c306a60d1c2d0c3e50ce20f8213cc02704f2031c16c4315862a009c0618353068e0ad4620870904f20b642d0840900420d3213cc0c306a60d1c15a865105664a4488e8279242e082a2d0c37d01521fc45ff8c03081a03bc603431581861a6406381e9a5460b62013c315056a030c1a383530b0e4a843f48929004e1aa40f4863307c207ec3b282b501860d1c18a92a105b616823b2c2b501860d1c1be831525421fa4494802706a61aa462c835505b6329c2d58205206217bc3b2840f17ad1d96994876483d31fa416d8c5906fa0f948db87fc804f030c6928353004e0b6487881e88b430df45ea41e981860d1c1a9802705b20acc9508929056a0c543f4837d07ca0b6c0f48587186617cc3078df7095a1ff20f4c65d068e0d4c2c386530c9a4a3c62c85cc804f4a8449482b501860d1c18a87e90b0e34941be835306aa1a6405487f110ae10f431983e10176008c2d081e90542329c06e80e901de39bc23189d517b22d4462c8bd7081a2e7c58e8bbf004e2f4242bc2b501860d1c18a92a10fd224a405487f106fa0f945ea8355068e0ad41a9831525421fa405480bb059a161c69284c910ae07a40dc820d125a27e42f28a031ce124b61e4896d07964b24611899290af008c99188571406351a42bc3c912da0f2c964885724b62792494cd251e1d1aa62c392551c0a17da2f6c3e10c9218ca1a6c4090b1a0d322c4c3df232e44542c685ec85b725cc4888b731d8d046604e8589008a38a2061c0c30562372408c40c382324384061819b05b6016c6ab427984f243ac10543158d520c52481c10f0a62130421c852691fb27ac4fc483580fe3e9a2dec5790b792046325864907811ff63fe8bfb17f2106460047fd98064c9460246718b1a))) (q (q (ReplayFast.packedGroup 6 0x142462146a58cce1a042788e6506ca06d466142d985b21a92343c5330cc21a1a352cc891ae618ca345c79f0f3a1a267328365071605f40bf837f1902097c23c8b948b2b177c33086890bbe366c2ca899d233e217c3fa836519863ac41528db11f1e02ac7328ad104be11e47754595879a354c7e984cb107e3bdc2ca8c928d1323741e688e28d0f0a9481584af0fc6324a16ccd7319120b6433ec5e30baa009c4dd8b6305ca246446482211fc6225a16cc5e30d5a009c2b48d7305b22d8c8dc8e2f23920b941068221083e0a04248867d088e165c649823510f519f64568cc3117d0b662f185d50ad235cc16c901b0cfa178c2ea92eb124519f601388d08cbf01ec13a89e48c9b0c5c18646338bc60612304c1c3009a2bc22e0c61b0e4d15a63b980270ad2169c2b48d73191206142f185e511e2283c4358f591299169e64a8b4d0ba115a664485659b36117e358829f0c6212a46dc860b070a020427883171312117c69492188a93163c907421186ae0842282c31d0a0914a62c68e1489ab12f491344d186c244fa264d0611aed117e3488d3288130eac558433386664af21e0ce2125b50e6e18091768703056c392435380fe2d5214bce210a6e152414b40058cb600121a6c2211aea48749779314868f0ccc6fe43158bfa3942189c6af15850c4612f90c68603010c023852485ff384c25d90e885f744546db42f780b60512179ce510ede17ec8ac42f18b0217dc4dc916085df01fc64342eb86a20c1465642db8c9e49ac8de42d78a760e6a16ac0ef0a510b4e0cf8a3a859b0d5c14c8c9e855f0fb45894293815e39ea145c349044228c2111c25d07120a2a0fdc1951a4107d62198ebb2452120c6c041e9883e17ec3e741db8336053a0e7c6b1073906e62958522836b05ec14088a4831b058c7684173a2c21f3c114807f1d19046620f8d1281d70a4c13a8fcf04a2116431740d98a664492063c89d009a27c204bcc2b1e41009e32e8027018e35c41a382b105ae0bfc33b81ef200e31f469d8097039e490485b912d1a921342063c027056a0c4416b82af0cee07bc8038cc50576035c49983811e0a09f42e44027804e0c4c16b8675018e03bc34540c7804e0b5c33a83130d0e31f2013c02701b24a5c06340d9804e0ac4842802705ae1fa41a38d85199e34ec0dd82ff18fa0ac46b880c710de4c7c2c68f012452120c03e8ca71dbe3a5c22f833d07860d6c38480ea817708840da40a78ba641ea013c02705b6029c16b82ff199e031c05d81db13d502ee06c82db018e029c16b8ccf055e34ec6b986990176258c4ab809d03ce06e4255896c81b30b6c06380a705ae0bfc6678805062a073c4cc89e8814f031c15a82d7199e0bfc05380bb04f247ec2c4863321361592053c2d705fe333c0638c7d100a1a640e780a708664cec327864905f60d32053c2d705fe20140e782af014e193c324811901b2468a053c2d705fe201406382af199e47ec2c486332136035405340d981b22a040fc40c7818e009e1888deb004d031e0b98311018e31746b881cf031a076c15891190cba14ac43780bb08724acc8bb83e51a2a20420c6c311031a3fac013418d818e0c4462e82b11b8e44641a381b5044a083405481db037635c43f482b50cba07a4348817307ca009c0c6886f03ea07ec1bc8dfd0c52182455f932c83f731745b48f7f15d907d62c686910ac2037c3148e070bde0f0478981f723e907a606382b1068e0c4488c81b5041a31746e380a903b606ec3f482b50cba05cc6da818d82f21c241668a0d0b82307c4534173862231d406340eb8b3e170451992fb0d49031e18880271fd6063405d87e90622009c66780eb018e07d415a81730376073c0f488570bf6182c7028869070a200c3f5881b102e19ac1f685bc82e7063405d8311004e03ac15a82af0cba34ec34c8172831b1fa4188802701d6031c0fa82b5100a06ec0f48027100a073c63e8699055e0ad41a9868924de339406a818d0c92135c8a482ba831b009c63e869906a6201434482af039e49bc672811101aa333c8798437031a07ac040418d8d32009c0c682f10c160cac2f941f5855e19740ed8dbb017616a416a8d4282f3132495c40eb83ea0c440138ccf056a03ac0e782d302f23ff405d81fb03d630cc13c930e83f702ec33a82af0cba0bcc4998c710602027474385f682f303ac0dd80c725420ad43f481e90d5a07ec32e8311004e0abc15a87e9199e4a8406380eb037607a40e7864d03ea0b4c204830109aa0ef405d809d0caa197c21a83e513aa088c1758e290bf6182c30685a70f6215a465080d71ef605e2175c1bb03d2484470242238cba0b4c01382af039e333c15a87e90c9a0c0426a83bd0176027432a865f015213c476986290bf6169c264909881d70c4401381f5199e03ac7fe867505ee162405d827881d70c440138d3b0d321a4c66781f513aa0ad415787e90cba193433e80bb013a088c496802321e638a421a8e870bf6197c07582ef05d64c9c0ca893881d7183407586270415088e15a87e9004e193405d809d1a761a6434982af03ce06e411180dd01de0bc46cb913d243119f6188802703ea333c15a80bb04f216242b2c7650cf907d615a87e90622009c1578c7d0aca19340fa864f0c92027406a82bb22963392326c7c90faa200c919880883eb19341888027100a073c63e8693055e) (ReplayFast.packedGroup 6 0xa446b989cc8d570a444e685cf8b020e8e8028cb285230a444b084250c5a273c83e829112c20e8c35589d10b9e222a355c3611df5173e31689cf0746198c4e98ffd214a3f9448e43a38c5a41f44e78987074618b483e89cf0d56173c4e885fd1e62070c18c888b1ef6359a2e7c9d90b9d0c3618c830c8b9f0c642e749d9852225841a784251115173e62880f320fd0a46316907d139e0a441d1ccbf13a50a461488ffd123a2f7c7ec901a85230a444c3862d139e27442e985fd20f6222c72f862d139e3bf40dd8c931ea224741ad86ea852318b44e787d913b2274c1d189d11e6206ec0e1888b1bc20a4477e43a38632195c1a2829f0746173a4ecc62d0cc6273a316c9d90c5a392c4c3462d93b218b47f5891c8c5b3f9431648cd804e23324ecc9d913ca27444e68e8113a52796303862c93b3009c4ec49ab8cee19644d582b71a85276646689d90cee15fc32c81ef228a44ec5868d4920920adc0dd8cb312c1275617389bb9bca08d2316c9d513a246e462c89bb0c5a39b42268110937726ec2c38027119a27344f2891d110235d45ef49e593aa36a44e849d59376274c01388cd13aa222c4f28e771399279682e89d9804e2334569891c93ab43d430a89bb13a645f40c249bb8b0e48847b7454ba5163de21a1c99106c225aa0dcd0630685044608880470d5a18c43148ccd091217ac2d185a51d1a06e4295851d18363da20dcd153037207449374111808e11f42c08d350a963a341d886ad101a48447838ca1022235fa2a5c0470b02152c356921119c1152e23e8d350a963a324dcc035007e11bc368423d8082011c2304229835608a411e8c16933306ac01381dc932b400411a49938c7649b48b848258a7e45323ccc34b0a6210cc3cc8f2d22f6193c41243539a260d4c702498d821e3a9c3238c6292e30c5c6e6429184420d241488299262a19441214959838625624b6d0050469259e06292e70336355a4acc027116d255e06291be927338442ad49338dca1cd42768475243e3ba2497c709170524b63488b2e925700740ee4929976211d45dc49158cca3ed2489c9591f5924162438570920314cc2818d3718560f6426c486f9b8a3a5c79044ef8b0221bc2d444059a2a1f8420283b90a410e061c084ee862b21544388873062a216a471c3c311b90c562ed831491bb06ec2d448d7a066259a468c581262922d62bf8583228922ce1188bc4914b160475d48978cea39b42bf865703de3a9487c887d875e35fa437d071252121ae88a84608b1b447498040bb8b1a386405d48699a4218a2431ca15015e21c242fc89b015e208a32fc6770cbd21760388b3f04662d0a1bbc2b71ade1f0c110837910b227921a6c2b71ade1f0c1bb834d10b3042c04e4857a1f2008a41fd0c50d45073615c81cc907b10b42528d80905b0d441ba9090905723e42e988f68dd70adc6b7446398b246c423144a98d5a12a450e862e877f0d2405d41cd839a0efa32fd1b918b21baa2d0d2ef0be50e6e10f839a849f197c4ec4191808a093a09fc1910d2604fc71c8047085a1682414c21f04a520962f88f250bed2046085834087770eec2f848058862008a3fac10b1c51074e29e914f21b210c40e9439b8a623d141cd47e985b2225464485e30b2206122cdce7d0b351f8e08580b902911ece78085f3044e008a3ccc43321911c661a8831719591a2e632908d1975184608792951b45100e30884028d132bfc2dd8b2485b332242f1859105b206122eac34904421a1c344845e85b30b642ea85ff8c0e3af22eac5ff19121a2c2ea85e305b2248c66186a585023d82345c5d50bc62632344c529057e494a343c34904423bf470485290082418c83288350eb519f615181bb0ec918ce11082428c23089c83245ff9912178c2c881850d620b642558e368b2b17ec8ae456988662b246ae864f231d15966b7854985be34b223dc4bb23c90b662c882d888bf08848ae861104850b6601382d88843065c69042d988be0b640e081bb0842177c33e8c93125d117e16c84210bc6232216cc1c103760b6473a85e30cc6117c0dd86331ce9117e0e08549038206ec23d42d985b210842ef866308be20b434588b488bf07042a4882b116603243cc868885b310840e0845f05b206ec2ea85650bbe152448a86870b29152635685488acb324c489447b9926248a16cc4210bbe0b6422f8565038206ec1c28f470586324c23d8d99233d117e21085e3117e19842108faf08be1a022a4ce2f2372181c0fb903088f70a9c4824421a0d2070216ccc890bbe07040dd866305b2324c418883d22ea20fa16cc825105645d441641c1804e07046b982d911ae15a46b982d90382265442c84210ee624aa210ce2706ca02a405789e713de398c7d689f28383009c3b981c087df0af42a441c18fea35cc16c87e31b362014408900f0d4a070415287e8838335cc2b482d91b363eac41480ab0f6a1ecc4a691eb10fa01341438ee305ce35ec11d815702fe0d9c0d2821703821c6465786b90d9e10841f784930bfe150c23d4829922224041528ad08d4b1a944904811991224fc3528cc31f1e186450f4805991222c43528cc31f1e186447847f59ae60b643f1882905b235cc41d82a510c6366c3f4c36515a11f8e2b48d7305b226846cd84f713151e7620f876f841a17da3b2cd6f18fe3bf2393c58721d10b663b982d88e4b)) (q (ReplayFast.packedGroup 6 0x26041c98a2d072a28dc17388a9071a05ec75780a92606393a1cac393145a14dc1928981069606644d88297255222a451981c3071a05ec78f8eae8727288c2a0883e86eb32cc0dd838b1a060a04106929a86e73e747cb8dde864b080c659819913620d8468181bb06e60a04106822d11524a6c1924373833233244d8434f9e8205ec3454297833226c414b835b069e0d943758950869f0a5c0cc90ec852f1ab490185fb052d0c9643881991f5626c218acd4b22aa120c69642f784422342174c66d06d61a842fd92dd22c106668e6819885af12d451142d38cb23c420ccc8a9004e23dc0cc895105a6009c47b819915a62542169cfe31465066616b82e90d220db44c082d31bd623dc153819906a20a6470f8c9101f20d6c19242e985a6369c1b9830503320d441d2882d06da206c8988a1513c2288c63589ff215a018c78e42d385a60b5e454836d1302009c47b82a7058606ec0e18d7314650b4e182834f06da260401388f7054e206c162878910c5046610681190a210a5e86286a08407009c47b401b8c6635bc13e8954802f009c356856b0c62006c29b8ff3002e07042b68d35241207ea00dc56d1fe61ab494c83dd003607ea00bc017052e1ab431882030d190aee42080af12790a5e14b87a503f615b214bc6ad2532005c2b585370ada3d3414b80af0efa07ea14bc7f903f5005e6b992150d5a15ac29b8ff319560a6c02e929907ca14ac14b848d1886005c90d8cdc852f1ec42d488d513ba26fc42a889302f2182200bc0170efa1fbc3d287f9019602bc5a5429581ee090e0208457232a33cc05c80c507ca364479e41e58a3a45fa0d8ceff234104360f281b10485035e41588f280eb21744fc4063862e0bdc18b8dd5062e2cec14a8063053e0c5c16982e900ea081414c810d20820b5c0ff80d7062a0aec6cf835101de14f40738395052e0cdc28387090d362abc52e8ab314c629ec5428a9315760eb42dd808f0056069a14bc07d052a322c28d829685770a6418b806305d20b5c03e82d303fe035c18a810b167614f41a883951ece0aec6ed431586a20c0e29b82d481af08140cc835101ae0c0c0778aca8607066407b87b1017203147dc8c5b076a3c042d283e485af0a54031831705a60ba416b80758332010c00d807500f2483472d8d5f07ba03bc3d842e9862e0ba2031c31700c60b4e59d8e211a55018e0318199062e0a7c5bf82911706185c17b8b8480c7018c18b829f05220b4c17bcd2f16750b4e18b82d305d3122c59d81771c42337a169cbe717d6185c5f6406385a6043418b8121052a0a7c1c383ad05d2018c176c3e703fe081498e8b9d17761c445fb4063a34a1cec380806285d337642d591a50e6e1d0c6978dd9091e11bc1d6819906a20e7c69292ef1a4e10a40b8843d1c1a0e62169c2d3021a0c5c5f2848b17e20e1416bccdf02ee2cea169c10d070e048403187030ea61bfc39c831705322fbc0ff808b08d212745f88bb3087a16d402d83f705ae2c441d383dc821b011c2438cdf02ee0c5c59d40df92a61fa44a640d781ba350406e82f681ab035c1b9802706da3fac8e680d51c7600640ee8e2100f2011c02281b71a4e388c0e087c9236a32cc3d240d5833e473406b837506e61ac4181836d01aa037c49681b7021a34a42b8410d996e06da06fc0d5239a035c1ba837306da037c13981b681bf0c0c06b83930f120dd466f829f01aa067c8e68feb06e61ac41b681b725de123c3f883c10ada14d4295805d023613c406f8709125e0b4c5b881251635037e1a984ee81ab035c1ba80d5033e0c0c49686b106e63284385857081ab067c8e68feb01ae0dd41b9830306da0e1c14f839319be32843c48437090a121c2168435091215b478e811b00ba13c491280d501be16046c440df87ca037c8d5817881bf0b745f08b6f16f62d740458cc681ab13c417680d501be0434262895b05d21604169c7090d060c5206bc6b106060db46b3818b033e0b4c34c829f052a1e0c26b80d719be1fc40db8ca112091fc6139848f0ae11e0e01380430032011402083851c7607745e491290f05135e181836d1e86135c91b858886db0d141b6830303151f964ff8eb314011aa642f8878859b3cec1668058852734d487a85830a7a35fc05c87e31dea114c3544291a30e278c14887f105251f6623c825f02b20a1435a4293a30e4b644f14291a30e278c1498193124a199c340918713c6064c0c291411ae60a4442987e509e2074487346658cfe19940504293a30e32244f1429185221f648c389e302420a4c0e081bb109b309c33f47d9a30e278c0908293038206ec0c992ce8527461c4f187d9138e0a4c8c389e30fb2064c42689248fb31f6440c89da85271fc4149488b8a820282426d18713c61fc461645658b0219641a48569044235d45648e4320ca418c8f387c30aca487422f8c2f0e4d1f668c3812113c61aae3b982d88c5b160479482210b520a2c56291ea8523009c46942299c022782050c0a1119907e61148d7281430a444e6862d139e1aac4b080a10bf617f44e88517111604144268291139a45841068d7303763f7475e89b6814318b483e8f7b130e324c48e86ab12c227644e889e513a619d415b8291139a160481486590fb235cc69a81f903a23344050802293cb18b47c189ce93b3261c649891d13b21dcc4e949d9930e324c96f49878376) (ReplayFast.packedGroup 6 0xc5a08025007211d401a809102be049c0298bb70ace2de40418d0d1a3a1ad437e822b04ae1bcc07f8cef0a120c7c1078f65217e2e9a029c0031682024423a84e300a6142461d8baf073745b48418cfa848701146948bb900062d04916848316f248fc044815916da048c2858183233245a20a1cb59011e3ba209ccb6d0122142c07f4137976a02e45d88bbb0826028409b83a7027204f45dc848f263a172c2f38f5d138904f627184ed07ee2eda09ccbb508d22eec209813707622ecc1c28dd70272185430b861d177a2ea41388205010206545bc808b1ae6104c23483e50e1210f42d5849d188e469209cc13707620ed45dd8385176a0a44356813907ca10f429a8e351ec2126c23080f3053633743a78ca716f2054438081211ac504e631882050b4904de1f083dd026e0a440748f60826f0f845dd8bb5026718745d480e9840a35ca05cc0b9075e0f8462c90570f9d02e605c80f301722de462c83f7175e2ed45d9843f0116000c5a0815516122be47a78121217a1bf43a1875c8173000c5a08baf005a2ed45db84cd082e02e45ac808f02662de42b681550916325c0918b6d02e203a2099c0b916b22ebc5da8bb7082e000c5a084cd18b227045d984e5087e2ee44da855308b902e60708baf176a2edc20b800316821334016856d091605d405c85370aea1a4c0a480e98a9a142428e8745176502e62b68b79175e2ed45db841700062d04266884b00062d04094812315f22db402c8d5522ce1172001c003026602e45d880ef01d215b42458d1e8267000c00f80b918722ec2065cbb7012b106c5dd400381722ec404a80ef000629f40748027019614cc26c864b0ca649142b6848b1f8d02e60778bb7012a2ebc20680b8812b04cc04a8bb101de02e45db4133812a2ec407780dd8e222eda05cc5bb014102560778bb7075e03745ac87831a0e2ed4017c77d0141000e099800315f204e405c8baf005e2ed409e8b79026e2db40a981210116060c37f87030ea61ce437d84f1082e15b40a18095176216ec0f14095812a310c24e843f1765050e0178bb500062be409e8b79026e2db40a981210116060c37e86f30a1246bc2b2409588da119c5de8095176504e605c8baf005e2ed40018af9027a2de409b8b6d02a6048404581830e061d4c37d843d01de2edc2b68d45082e12742368bbd012b31542f78bad1a622e9a017c00315f204dc5b68143024229f40778bb7005e11fc06e8b59012a016c77f84ac812b025453e844f1766156c5dc850b09ca11c4029402f81de2edc05c8baf00062be409b8b6d028614dc53e8bb1081a00bc2278bb30ab62ee429284e3139500be05c8baf075203bc5db803500062be409e8b79026e2db40a9803b0286048453e805b0272091c706855b171a2e9c5dc802f034a45b439b86090d6d04e653e8ba90112060c37f873922da156c5dc40b980062be41218bb501722ec4234800315f204f45bc8121011603bc5db84110e2502e60018af900820ebc06280b91afe33c2014c43d08a613ba001c7ef00062ed40148baf073603bc5db80490a6e04840bd85750d26052c09c8bb1082211a4389c56502aa42f4273881b0df504e606287b0800700a45d7839b01de2edc09080dd01d22d640628b79217a1bfc374800317620ebc3d887830e25000e0148baf01ba2d64090839b01d22de485e86fd0d861bfc37486fb02aa00c406280ef1baa2edc01c853709ce03446a8800316da34740288139045610f41ee83e507624aa45d984ad08de01fc24186cd05422ef412f8ba8805300a41cdc08307e900a6014813381de2eda014c5650266139c5d8802902420e6c02886c70e0242f41fac19b16f10e6e2228443176a490c5d9413389e23754014812102661cec363839b165201445d88bb5087a110c5d98c430a120fd45b6815b159d0fd6621847f14fa04e495584ac8267048462f87011aa242f45b6813316f10e6e1d4840d00521b6c8b683f522d62ed45dc806f08ee2ecc2ae8bbd16f2347411589df07362ea2415c2570101206e39a86e507ea004406847ef81d22de23d8ccf10086026443e478389ca34245dc477d883a2eea389cd5116d91c4620a8bba893f021c24f80508e1710645dd4691888a4642345cbbd0e262eca2f3cbb1177a4c746f786170bcd1a0e84a80508c1302542b245bb89ce159606e8b58898b13145da44ef9766135e233849c898b18745dd442988262eea1fbc0e716b10e6e11785ef174d0e5652e869a8727129c76f414da5aa0532192c10f04420e5217bc3570736093216bc42d19d61f3a14bcf5511f1080e79485648333080c0cc82d710c60a5c438843514290a5e16b8199142a28cc01388f710c6354c1e589e0833310a414b853907ee0664192898105ee131434342f7864a260415b83f7052e206c2b48d6f145a0d6c1c9429787ee0a5c29982d7064a26041a491eb0442131417b8581223a3f3a262c1bb07ee206c519802711ee427425e84bf24a50fde16b887111520fdc50a802711ee218c7ff8a33086b354c4718f4687ef0fdc5198429a066450440d8d3687ef009c47b90c305860b2431d80a9078316741e183a58a6646fa1ccc35b20c90e569468f2a85af080c1928981072a0d6c1a5819913620d944a882b7067a03e41cc8a2d05ae143c2a08a2287330d6c1928981033226c4762836512a10e560cc89b1064a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c02b849d0e9a1ce4374872f0eae45b48b783cf07a613fc5d88b59074e0b6424285731c8243bc7a44057804a2ed45db800d15f2048420f805908a62ebc20b8003168200b421e8ca708d603e4030805f011602345bc8ba901c2090402b8b59174e2e3427281a5031a12dc2884025801a2be42278025010f048402c4025810e147c53e800d15f2009422780d302120162069c00d15f2113c6508059010e29f40068af9004a2ee42278bb7008e04d47a28b7902b2019c066c25700b6008c115821b03422d4c5d3821321a213ba033c00316820e9c1d883b7175e2ec4266840d09c6019a043ca7d001a2be40128bb9089e11f45db800316823a3c621843b175e2ec41d384cd081a3e42012d1630276156a006cbb700062d040248025001a2de4041812901a600445dc808716da147461d8baf099a033482f8b58819b14748b3811f016f0d2c6ab4087801a2de40698bb900062d040948011176e11d40ba806f0dba0c82037c6ff0199003662c8bb700062ec40378baf09362ed4208800c80df2ec45db80e116b210345dd8bb10752000c5a084cd006a009401c808f09ce021c5dc816b02c23a6c1fc806f263a02dc6828f2505522e9c0d282c282c313347b84087a2de31848b6400d97622edc0018b41176a00440438121024e2db40708b5909ce11a40018b4114fa061c5dc851d15ea157c2a9925f04ae00340b0869b065a2eb20c3c4e7011e11a40b189331be61d243aa84a31f0613f2069c00316822edc0418159025200440c1849b0dfe2ebc39c916d076902b639a8bb3090a12245d88bbd09c6185c93f85b90cfe13f2028cbbb070a08ac008804900062d0402892fd041609b406982a1070e067c5bc8d1b087a02b2069c4ab015b35cc1f28cff012d01460088051004e08ac10281ad2176034c2f8405197760e1400880031682120c0288205175208bc5d385ef04ee2ecc0408243032a2eb45bc83891a36061c21e861509590146241822b0092000c5a092fd0416336431389df234206541c3843d1a362de2027cd07176100460278003168200440478b590b762ed45dd82051752187414880e7083a2eda027c003168200440478b5901222db40b685bb176a01245c6804f04564bf41198ba904da0a841c38bbb00062d0407380e1176e2de420e82911a36185c220868a809f2eec5c68003168200440478b59001e16ec5da8087004a013c36287070eae07240e580ad01ce2edc20e82910bbe13fa008c05118b20042099c3b11dca310a008cbb500220fdc5db805109ae000c5a08025176213ac21e8133016a1b6437186f10eb207945dc84e309f507961d88003168207948d48b6d0a1245a47458b7902ba39cc5d6413389d610f45da8bb108d200441fb8bb700a2135c1d88047098e0f8c2c88bbb0266138c27384f517722d6424381750b02020488e8ba9246a18743a687630bd104ce5da83f700a200441d884eb087a131c5dd83e300062d045db84cb02662ed45d8846900220fdc5db805109ae0ec4023808700062d0401284a3093e1d343a58b790e721b7465783fb254e02cc98e85ad0b66004c24485ef157e18fc5d38bad054e098c10b44eb976a2ec423483f7176e014426b808700062d04012868289af1044222cc59176101461fb8bb7176a1df40018b41004a2ed45d98441010e0144365875309ad0fde278801107862ed40438003168203cc5bc80e716b20fdc5d8844517660ec40aa80251612417c21e8ee0888b021c012844100a2344436286e922a213ac26743f781e62de40738b5902aa2ed40018b4118b22ecc2208b0880232ed45d7870b176a2ebc59486c50dba000c5a080250c122edc00884c707ee02cc22280b91761111659486c50e5e1ce43608445007200d42e583a90e1e0f44359864b837e3cc21fbc0031682023c1fb401196521b1436e8087004a1a4400880b48c132ca436286dd010e133467d80110d21127e234800316820094208849f08822ecc21e80871d9a1d3c38081831a1a05645b681e51771172e23485ca8b7718545da808700062d0401285bb176231645d9844108ce014436587530941179e0798b788b7718545da80031682009423485bb175e172e222840b093d16ee5da84690c2a000c5a080250b762ecc2208429093d16ee5da842907622ed4234861500062d04012849f087a04441ef45a5889a014c2b38b788acb110c584427596b2000c68380f7176215548ab4073889e09d457c86c50d8e1b0c01c80830dd21c046868b6d248615545d8803500062d045dc892902b204f4367910d04ae2d640b68ca080a72ec423e8a7d00a615542568bb900e62be42a6d0d700b5014e5d8817b16da000c2aa8bb90ac2014c57c929d00b10c860018b41024602445db8cfb09362eba13ac003168210f42278edb15f10336650847d00062d0437a8cef019a2ea466c826f064103360a98ca109de2ef41078bad04ea03345d883b70be6161c61e40cd82a600ec01a8477019913be138827d1752083c5d6449b87623b9a23ac17b00063ce21dad2431761083e0448cda80e711f41078b790ace059c60d825700e6058c042c0e116b101ce5db803908fa011c0398085175209cc7998bbd0d3a2eb2039c4e308ea00d436880730e7214248b68c3b175d083e01c8475006a000c5a08159010604a435a818304ae1bfc65086e902da2d64276910c80a7) (ReplayFast.packedGroup 6 0x7b45d3405780062d040098bb700ce2ebc2668bb9001a2ecc02b8bbd18aa34a457c8043088634440488b6c80af2ee40bb8057090237d400685fb0be9019e5dc817700ae12046fa8ba700262edc0068bb31a162ec41d68bbb070a10546948d2b177a098498e8ba91bde186439e405780262edc5da8bb900222be40208d29177a014c0458057176200345d983ad1776185c6f787390e9a3b3202bc0411a522ef40bb800d1766122c040825704de2ea48f8861b0ea210243af8baf03461812029cbb7082e10445d78d0b1761004e5dc80131762014c02b84291769017e3b490670e3d015e2aa8bb880a72ee402985550a0604da008c003168204a40084053975e00345d98013176211bc0018b410aaa2ed4045843f093a1d2c3a786c30e023b6c57c8f4f0242039c85e8b588027000c2aa8d0b091610041dc8b2d0171003662c801315f2015c5bc8003168204a4008800d00e6014a009c44500062d0402b8b7901462db40918153012200ec037808700ce113c5da843d00262ebc02380ad04ae02040bb805f175902b62058469075200d4045802d0d9a1b446698c990db21cac39c80b307a2192c38740a3810e01bc0b8870480df019c2278bb500262ebc205846900ae2de4045843d177212743a6873900dd021e033844f176a004c5d7840b08d2015c5bc808b087a000c5a0848708562ee405181590306127409081230e922db44998f7f16b1019e033800d14fa016402d83570aae153c34d406780ae2de40338bb501162ee40ac80a3010e060a051c44500262ebc37f8739177201be09e81e280cf015c5bc800d18b2014a02fc26b04c617bc5de405780262ebc00680031682038c5ac808f0ab22ee462c8bb112523ba427686ef0e7e348c2078bba804b3ba427686ef0e7e348a009c00d00062d040098af9004a004409485e6804b003462c85a48027114c02d90d51af90036001800d15f2015c0098baf08a604ca009c05f0242015c1db8485004a2db40098bb902be000c5a08091001a2be45db84cd19f61b6437186f10eb203fc284843b089e2ed420b854109f5017e02b800d15f2000c02c844f08a62bac05c4057801a2be40098bb9176e000c5a08bb109c6015c02c843d089e114c5da8baf03c647648b2405780262ee45db8bb100062d040128b6d012204841cd8baf09362f3a009c067001a2be40018b41176e114c5d784cd005a113c5da8417087a015c0128b6d0122004c5c6805f19f61b8c3998bbb0b2e0f4a02fc00316822e345db8baf099a2bac5dd85a90b2e25d407d8c6f1411004e033800d15f2004c0018b4108aa00945b68a7d0496017c091855f16f1017e0068af900ce113c5da801300aa000c5a0805f176d004e0018b41176e003457c806708a62ebc266802d089e2ed420b843d004a2db40488ca7024233ec03786d90dc21b8c5bc8cb10de21af43998af507a60f3c12b85910026028c102899917522e9c5dd808d01fa18741c6828e8147000c0068af900ce114c5d78b41004a2db4048843d089e2ed46538121176e33ec0168417099a1b8c39983d3171a165c5dd4067801a2be402d80a3175e00940068af900b204840378b790282019a037c00316822edc0128b6d012233ec36e8153192e2ed4037817508e9019e1ab800314fa019a051c025001a2be40018a7d00b6114402c835700cf328c67a4057804a003457c8bb700062d0402b85190a2a02b403384cd014502b602b85150a3200940068af900062d0401680a3975e114c02d918d2519019e18f8003168200945b68091001a2be40338b7901461bd436e80ad016a2ebc09091e0815b2bd402b8003168200945b68091001a2be45db8cfb0242011c6538059043210bc8318c628147015c284831f00062d040128b6d0122040c0ad808480af0c7c243802516da003457c8bb700062d047478baf005a13340338b7900ae2bd2033c09102463b64677405780062d045db800d15f2121c7478baf099a00b488c831f004a2db4048804704ae08945d38057016a1b646588d3100ce08545d681a1034a08ac6948b8d22c2077202bc00d15f2048402c8025001a2be409080470862418c02b4061857e015e3e18ca6804b003457c8bb7008e00945da80571772121c28e817101023a3c12b8baf082e01840908eef0236028c02c8ca71ade10f41158d2904de2ef45d4846d0b8101860128bb5176e003457c80571772121c28e8e8f175e105c0018b41099a00b40b88047010201845ac808f19f61b643718cb10e6a1ccc36d8bb1188610f41e7801300ce497c09a92b116f1019e12b831f044a085c5d34061801a2be402b8bb922ce04d45bc813b0a3a047c04f84871d1e2ebc0b88047010200945da8bb700c210f40338225080634a47144067882e000c5a084cd005a0e9c1db83cf17621cbc3a68ef080c3003457c80571772147408f809f02e2011c02d8cd525c1015e0128bb5001a2be45db841f00062d0402b8061026a2de40ac80670116060c37f86fb0e061ba43ab875322de2d640b6809f01a62ebc22984d70ed602b402380cd0101034e045815903061c0c3a986ff0eae1b7437d8047083e000c5a0841719f61dac0038009015a20ac38a406180ae003457c8025176a2edc0018b4100b2017e2298baf15d6133420b884a80af003457c8025176a2edc235804700062d040908059087a114c5d7802d099a)) (q (ReplayFast.packedGroup 6 0x40068bb3176200948b5800716f203cc06e4025801a2ecc1d6846f1d9d004e3a0875c802315745dc400196b200045da8bb1000e2de42ae8bb902c6001c5bc80f3176e139c0018b41001a2ecc88686ef0e7e1c448b54001887a000c5a0808f001a2ecc5d883ad006a001c5bc803f08822be402c805b1de604845b6815b002202345d480f30482091c5db8ba7171a139c00081a51a0900460ad80031682023c5d8800716f200345d980110dce1ba437989b901fe095c2858bb902d635842478bbd04be09945d48241174d00460ad800316822ec40038b79221a003e27380f3176d001e0018b41000e05640078bb50022022c57c8029087a016409081830dfe1ba40128bb10026050a012c00f00222be40128baf005210f402d83af07be43d48604029801e001c29f817b005200c45ac80e70ad900a6003800f176a022c0068bb308e2056401f8003168200a438a86d10d9e1ad435f86fb0dd232bc090812303122db40288bb100262d640278eac80a3003c0088af9004a2ebc3908ca7176a0034003853f075e014c5ac8051177a340430d807d17520e2c2e18ef904920e62029c00f00222be4653822b0082027c7bf8573004641ac18f83370342332c5d34029801e004457c8025175e001c5da808b001a2ecc238815900522d6402980131e362ef412f826517522e9c0328ef90c2a048425090a10305004e0078bb51762015c208801280af003402b8bb280a7003c0088af9004a2ebc0208007176a022c0ac853f001a2ecc0018b410dfe1d340c18189189a04840918283194e1c845b68ba90482091c04f8f7f05f63a842904029801e004457c8007176a022c0ac80291752014c30a8065177a014437486ff030606240908ef904c60e2a028c0031682023c0128baf00a2001a032c257001e004457c8025175e29f41358265175a2e9c706824108b648f4150405380062d040478025175e003c0038bb5011600345d9847102b212843a6874f0dd21c040678ee903120b745d8838706c6340441a8bac8053000c5a0808f004a2ebc003800f176a022c0068bb308e2056401f8311177a00a4250874d0dd201467748f1b176100a600784c4804b003c0088af9000e2ed40068bb308e2056421f870b0786022c24e874f0e02060c0908f4e801f003c5d7800702b200345d98003168200942b28af8804b00a40128bb08053014c028802880af1ce4027916a80a3003453e8c390772007c02b84591da61a4c09d805080af11fc2a684ac80a700345d9800f175e0eac003800316822db428591690df21d1c6fc843d08862be402c927100b5014608b8d8b194d0096014800f175e00345d9800708e2000c5a080e716b22eec047840f004900a60068bb3001e2ebc003800316822edc0288b6d0052014c04a80a080a705b429f800d14fa138c6f68bb108fe30e420383b91be23efc6fd8b9280a30244091850b19f63b5c8b4404f827a001a009c0e7176d003e0098b5900062d04003804f22a21ba437f800f00a2019485e4051800e004c5ac804f00062d04047800d176611c40ac817b007e29f464e808315f2115c7088ed30529013e276804e8027013c0738bb70e22004c5db80e702f609d40504013801e001c0ac817b000629f427880f70026060c0418af9232a115c1d98cf30362014404f92708027003c0038159001a2ecc0018b410dfa1bcc09c86fd0d86004c8ca8a7d08ae000c67981b109e20ecc0bd80f7013e0146020820b04e63834714401380062d040078af900a2356a007c00316820484094919515f1001e5dc8013001a2ecc003846f1762119c5da800f176e000c5a08d0b175e133401481751a2a30e4627801f1d2a2eec4e4819301b500a6001817b01ed003e5db8d0b012a2eba003c013176e001c5dc800f00a62eba007c013176e0254003c00f177a015c5d68013177205ec001806f000e00a413180671e49001e0098bb7177200345d98003168200c4003803516b22ec40438bb51a162ebc266843f00e5021e01a8bb1176e000c5a08d0b18722ebc74a84cd0fad01be5dc801302f6000c045808301122ed457c8ba9008209cc033c17501ed00a65dc800f177a123c02b8bad02ae00345d9803f00062d0436786d50d9a1b0c35e86fb00522be402080670242048c6538b6d045605c4040827119da2ea2033c157001a2ecc01f86b48053055c0018b41025200446ad820f030208ac5d4838713bd003e02b8bad02ae2ee40068bb3007e000c5a085fb04d6003c5d7802915f2020c09480671a162ec401a83ad194a11cc17686fb041e2ea2033c00f175e004c5db8bb900a7342c3888bb08053003c5d78013177229f4014805300cd00a60078baf00ae2eb41358bb914fa342c5d880350052019e5da8cf3232a0d5c2ad402982ae00345d9803f01162ce435a8753024200a402c400f80262edc0068bb300062d041e184cd001e00c40038b5900ce2be40378073087a016494487d680e700345d983ab00062d0401683cf0e561cc43a086df084e02d4284812102463dfc5b6406f8026032a033c4431a21003e0098bb7012a004c5db8057175a000c5a084cd07862ee4007808b01122ed45d48bbb040a15445c685a909c243f2007c00d176600fc0ab826b0756000c5a084cd005a1b4436784730dba1cbc65786fb079e10f42218af900b2016c090822b041e33ec5d4800f1c1a) (ReplayFast.packedGroup 6 0x40e00180e1087a03a430a8d730b0243546c483530696436a07ec34b067503a60708d73106606ec7a382c9123602a453240e181c218544938d73224634d40dd81d90b020f0c43d80e910663d1c06b891b20a22462074c0e1124e35cc0ec8d3503a206ec30a91230f5a03a448c8cb3033623ec1a5829281d316040dd89270cc2185421e868109e203a41a98fb3101903a649386590f5a0d2c16480a9014214dc7888f5d11b6036448d40e181c2322449340e181c2040c07e883301d20c6443d8ca725a5040e16980fda1aa242443d907b0bf617f42a5892281c32464644892701c220cc06d891b1daa416c95740e1a1aa21ec6b985811b0e06ec4848287132a41ea06dc0af086901d64718d528007042403a800313160ad435788cf01c20c1c49082a5058a036c78640e180ea4b1206dc29f0e31000e00180fd1241000e75880e102420d943368003111a1f6c3ee80da81c301d44e1884f1eb2040a03ac075131603f449083650cda042407089dd0d4e14cc280931081c301d44c580fd12420d943368109185a0e2c1c684f1036901d615a88cf00ea25940849039062604444908c93037614140e089dc80071f7c084807512ca000c4c5829d23d20384323865120c62b246ba84310c16352c02c81b11941038618a8d6e800703f403a896501c227740848387022e248496680030376046c1588c93119d046e08b8eff259a1ab41a480dd01d635ba08bc2210c8e44ac06e40e181fa038449040eb8c1603aa070c0e102110446183811680eb040c084811125ae046c4c582dd00ea044418f810906364c1a08dc07502223ac429f8dce80eb213c03a8fab131501d60888cb302120b040dd811b111a0a7c6e591730d0a03bc65380750ba23c3208dc30d021104464ee8661063e1ff444041098212262c088892102360c1c4ee411b82221dcc49041178ee62772088c117022214fc08485d11315045e4e181110a7e0b740c289dd0212262c15a88cf054a3d2c6e7884e822304244c582b5119e0a94088884f022e3d2c4e14117a4922594084898b068a0b740c289dd0fbe0c6c3c441118212262c16e818513ba31dc1ad83191675042607e892106ca0a443ee838b071a0a240138ecb01fe233a081c027119d03fe1528f8f1d62324c636847902b23a8a07ec7731fd6277207bd023079215dc17940e985323ef40ec917281c716547c740e19fca429206ec3490c65036e66186a10fb20e3206bcfdd0f3a3f6a069c1c3209d00be017862c819f14e42c240cd86c226ca065c6891655031e0638864817f140c92b407380e621fa05cd31302e502d629a8d8a81670db43f440ad90f2226c3548d528147222c4eb409f804e235204ac5331f41021e15d88b680df1ab403784ab0c620a6c043806f0a6a19641cb85810d5a12ac34d8e3b004e168c314813f07ae21a46c0835902d2059c04a40878b0201bc32c85350d5a1a6c2558e3b1ff6021c013829b0b4618a414f83d710d234a408281711b020d6404ac5ef0371021e7b0806f81d21ab471d862b1a4201bc2108087012a35cc32c86ad0d3604443f640958d5a03a43158e3b1a42108404385810a663cf488b406f9ae6081c07485810b4601bc2998c671b5e14ac17886ad222618c42b08537242235cc71786590d1a02547bf811d23de2b2426e8aed0cf1025635680e90c6201bc2c085a30a560bc42a885630c5638ec6908d73012a43fc1bc81d903f1025635680e90b02168c037852b0c6214dc39085611f921a3429983dd0aa2158c71d8d73037638bc20386590cf20b3c07b824f004e025404f8199225e2b84941802517d1027e465895b19264b9427b8836812b2b945c08849185a20c2037c0e90d5a18ac71d85811ae638bc32c869b022217dc3f68f5f06560cbc19880950caa01bc9158d210cf207ec87f406f8cb21604356869b022217dc6b987ed065e03a47178f5f012a19543158e3b0c62348403790e50b4615742aa868502ea19e44809251061203da04ad32b1b5d021e1b88ea8810b220c1b0888480cf1ab4033407392b2253a033c43300cd01be32e8eaa80cf14bc033806f25763cfa037c4ab0c8a4324033852f1b01019e297834900ce01bc8bd86ad1d7e2b5c543829b00e6093410c8f25094e18ba039c06f0a5e0d24356869b1d7e2b5c543917b00ce01cc10c8245072501ce14d864706922a1c93e8d290c5501be03383490a5e1474215806f00e61a6a037c3490c8e2eac0378e9c80e70a6c039842f008e494c95a821d004501ce033842f085614741a4801d057e2cc45d5806f9bea0d02033c52f060215a2032d2ef22b9015e82183db24160b6a029c51f185d01460ec862c809f06ec804402f8b022b240ea91ed0872008a014d0cb1b35009643283ed10a9004e86c843103a60b4441480be802314f41ab8055029a094a007c02103b9003647a80d6800f1dcc3f440038a6a14dc0e040018002001c5bc800f176a00445db8003075e03845ac8783005d000e0088bb7001e2ed40068bb300062d045d7802d0756105c21f84cd079e004c3954011800e179a007c00716f203cc0008d07000e2de4042800f00062d045db8baf099a00345d983ab005a001c5bc8bbb0d1a106c0128af908860f3c39586e522de0042012c059004e2bac4e481931a6a0b647864001800e2de40708000801f001c1fa40019762001c5bc8b59001e))) (q (q (ReplayFast.packedGroup 6 0x2464c41a380120be2097c0091d4504660048eea8207002435f40158012005207ec0090dad038e00486b881a3002464740b79ff634a4660408b81f604646b4401f913a289405b8a2100121604143838b1dc6055c3ff80a101a2007c071862520f6433c04584950bf609ac4f886cf22c21f3c45286c3041a107c50d8c1f046e06ec8c987b71aca281a071c0a10b02176c6b9819903764514649894281a30a1c2c08d351ae606ec0e891150ede08d205bca25113a3b8c0bd828701a6070c4328cb3059208ec4bc80a9009202da064d1c70331030e649894680db45841068d73037608d2035c1d1120101a6117823317210146028823104662a22028ca71045e29ca01ecc5917cd00ee15180fc80733d2c33e8f46806f3d2c31e8f56802302a4008400b91b220bc0268878801300dc3b98039001600246b981bb007a00ec7c785fb0a2e324c0974009807a002401b80390016199c33f85d90192177c01d80e30f0d00f601c8dbd0011002e004803b0072002c3da80511b7a1e02005c0091d0200da004c03b006e00243dc800b0f6a0b641a58d6d0f5e3fd43d5400b801201bc3dc4009806e00e4004806d00d2199c616867f09e20d947c78eb10bf614fc00585b1007a0b8469a87cf09ca034437787611cca05ec2a38509187615b2005c037185a002c004806d00d201ac30287670dd21c340f082e109ca034201ec0370cce19fc33185b120de040a01dc0c3007600f41938038818700dc01c87a719123e3c1c381a90186330c30c806f034506a601b80390f4e32247c785fb070e198c2ef80c9034648145c7414185460b1405490a320c5032e31681bb05920b0c05482a3019e00bc78140c3804e06e201cc1b50072030c0f281c9006d00e601c8037036a030c003880e818700e406180371912009c3cf8037032635cc7ec87b88187030c0da80371ca636e486a8d730196064c69a9175187630fc67980c90352072a081c0270f2d00e601b81410ffa185433f85e5030a06d401b81410ffa1fa433f85e5004e00e45698102807300e43cb41418cc200da061c037036a07943f480c303b20d140a081cf101d050601b81b503ca1fa406181e30ff605040c241e3836a07641a281cf8cb2073a0ecc1e5004e00ec01e81e30f221e4c1568328807335cc0dd81d900721dfa0f1c02703ca00dc0da87e9037200ec01e8d6915a61e9a061c0370ee606d406181e28197322401b40c39b72394c86a8d731a6a16048ba81a9018633cc06480cb0395078e01b81b503931fa400187b50cce07242ee91750191072633f8036836b00dc3b981b50f52072456987ca839300dc3d48667039236b43e841c980de1f2c013879503ca1ea47f1878503ca009c3ca86ad03921dd429b803b007a30dc08b81e283cb1dcc01b41e39ad21efa0e9c193109900e601c803d0471072601b812100de1aac3e5412f804e1dfa01bd18703a600dc3bd803b007204bc0548e630fee35e40e44037a30e078c3c680370fa600e401e8d7b103a01bc40a8dc30391078e0f18037064a461c0e941e3a30e1f1c8c380271e4e1e8a0eac44f00b506e63e08f270f2d06d6013879483471f443e2803b007a0c9a08fc11f159100fe02a8325020e042c1108efd00ca068c08f858c806f395c0e48037068a06d201bc0370d6200ec01f869b039e14cc4038d650fed00de32d86970fee00dc3bd86b1007600fc01c8d791aca1e8c403865d073900de01b803b007a07540f180270f46433432185490371078e3c682d3102a009c06a87a31fc61eea0eac3a1050200e401e8299046e1e320e9c807007600fc28884b51001032e0648039007a032c0e98af715f617bc2d78b00819703240e58039007a2c1c2f780ca83a700e42d885b5164e17bc93141cb807e00e45918afc8393009c3d141b99ad21f1a0dacf270f8d06c625f84bb097a068c011401b8562006a0b9c5fd02e506b61ef8ac70866470a0d2c10311a9068e010858f03450636022818c8347087c0c641a1808e20120c6c5f324ba17da0c4cbcd17ae0e245be418794a61a6a0c0c4bb19ad05ce73086a082e322c4057883a82db28844898a2a82d30f0c054927a82cf009c09e41239976048c632416385363d820b0cf5d0141057e1c58cb3050206ec8bc824c81ff0d94661838d051203fa0adc66720ed00be71d802e829b14d441e414386961f8a0a0c5e5122904fe29d8956819f482c067413d805223e209dc60f04d104e6247860c826f339c98d4135a1aa0c3a099c65b05fd047e2c38278823b120c50e411b8b6e0b8a08ac20d183d04461b0899282070384081800282132644143889282073fac081806f022204240378e3b040614d408a8581014222d478b89d70f3207d2084c115052234d408d88930212028208dce3b0b020764017828a822b17ec82e822882130db44c882870cd61604350835b12da1a7c10685412066344c81389d7022a4452081c109020640cc18586750cb2160471d90d51ae634d444b858906a60ec442b411183261992084cffd020735cc0dd8cb30ee625aa074cfab1321038600180e10522041407485cf11f503a64198d730b0234d40dd81d9078621ec06b891900ce410c48f8f751235038600187ad01c203a408189190b06235c86a801d10f6361c484828722220e2a081c00301d2038408187ad058235cc86a8d3503a2467461580c11f49) (ReplayFast.packedGroup 6 0x45e03f86590cae042438486270006104c08b407f83fe046432c868f0cae082403f85ed0e122a8203fc11900fe000c32c865702121c2438e829b0332178c4514119a026316406bc6430be1028654c8457148501fe102822b00fe035c0ff8209004202840ea8a428143190432185cd0cb2195c55087090c4e17c2010c20903fe028432186410d2e30e462c847f166600842e482710c4e277c0c58d271a5a446a06bc0d7022f082454e40d780fe035c11580e18d2a016c0708c59239e1172070c2091536082400184131541035e34a86590cb6291c06b8a4507ca488c23040d780061064524407f8cb2196c34a80490456035c070811700fe03a423183e504da000c32186410d2e195c0ff82091532106c20c82cb02f22ad482c81c101de0ffc26440e980061a5432c865b155a10640748aa480ff000c32c86430c82195c32d811900fe2a940ff85cd0e1240dc165411781c2012408b8aaf023309b4050869508c631646718b332372468208bc0e10092000c34a86590d2e195c32d8ab7155e118c1f28aab02f2105c0e082d515710386070810984122a82070c04900061a5432c865b081e104c0708aa701d30f946738fb910d503860018415081e0f9c02486950cb2190c32086970cba01fc53a8aa903fe03bc2b385cd14fe295c0a78a6b0b6a04a4410407f84da028432c86430c821a5c347865b07ca3ee4226911b0be201fc139862713be34b40cb839f03fa051a06bc6590c86196c06b8fb9026d035e02480030d2a035c074846301c2103c08440e98c8603a498c80e0821329ec1188a9281d3000c206822b0d2a196434b86570cb605e40e080e904620b5453c40e98d2a1a5c16a8a9081c329dc1188a8e81af29d41188a8c81430114321820e80ff01f403f864304e60282051c4191531028665085f0813f086c88e825081272f3c02c4003a30e000a031c36102bd00ee33485791dee3e3c71383651b623ac41c68cc30126180c30084e9023100be2fe86690d42187c34f81650ce2188413381a2802b1bac15b8f5b0f86216416f4003802a00bc00187730309000e0178003002a00ec3f4888105b20854191865b022e058485a888880771dcc00a402f802a1dcc037803b052200bc01380631ae606ec1c38c931eda0b9a031c59101c100ee01780150b22009c07086670d0234d401d8ad307b6232a01dc59101c235cc0dd8d350786160401d8ad31192035c413403b8b2203841698ad3117d00be2c8802701c2160479e8ad310e9005604f8015005e264414887eb0142215401d83570012249c1a680e880133b2c004403b802a00bc14880630006224c08481c30075018e0508855005e2644051835700c603a64b5834302bd028e449802f002a0a4408487770077005414880a110aa00bc4c88cb305ce08d44b5835b041a00ec16140a1814200bc07440a192d6018c00180a31126028449382b7005e26443f58039039a1d944e481bb0a6630ac84e406381420b0403140a3805e264400a829101a6028416081a4814300540178291132202840848cc281430884336802f132200541488ecb1f1a06642fd91c6805f473444982b511aa00bc4b580a1043900be15a88d50146000c01782b50431028e15a88d5002a0a448e6889325a23f8c7848e59124d028615a88d501aa00be5698926802b009c46a806f0006028444981c3002a21547ff82c9139202a4161863b0781005600a80a30a6e00bc1a581351392196c6da41358a6e00bc1a5806f0006009c46a80a11126070c00a89d71bfe0b2407c810181524bda050c06f0006009c46a802f002a275c1a48d6d139212cc0508eff026a26fc0bc8e3d1aa602a4376872d24e1028600a89d7005e0d246b689c9096601bc01388d510aa028429f8f571fa613c47f98178814302840178d4d0dd606641ad8c7a8143027c05089270cda00544eb82a5020232e44e440a1814201bc001802f0af235340cc4101805e02841a48d6c8143249c03780031126009c7f188d4805f00bc0808893002a028442a8217043d02864b589d71d0a028210fc343132225ac01388d50202224c1ba8fab10a9040601388d512d6040410ec4250005040601782dd004e018e2c881a4805f01bc4404015813e00bc44985090fd60b040318121043a000c0e1821f063e019c1a5810f1206080c0ee910100061f9c4e4817907ca16747e88b6b0afa15ec04880b10202326c00a421f805e224c10e8003038649d210ec10500c708744938ad300c5087603185910582086616e81a480c72154017889300063ffc97689c8805f027c031802f10aa25ac1538f4b13923eac761899080c70d5c017896b054e32cc0dd829b049a0bdc1068f9b13221abc031402f8692058c110802f13221abc14e898d1f9d00be0b1802f00060e1c19288550072272480d84bb0a5a25a210bc6af053a0baa10ac00305ca439416c4213811a0342107c0470bed080e15e929283f330a401441f589e6407a0f6ca35216637420f2c97f038622f20f1c7e9212d018e031871882b335ac16440e181c222b2097cf8f1d6211e41b282a507160e346498c6d0112056409741e1a30e267c3b981ce83b30d2c20141cf839e26744c29187133e1794715890a839f461c4cf806f13363dac4c241cb992623b20e4c1bb03a506e6085907281ff41ec4cf4009801203fa02fc00900bd06d600486b48353)) (q (ReplayFast.packedGroup 6 0x5e051922b0076286c0f783091012219c00b8a0b015e3cd4079c4f30005005e33b86ad0a66162c0f985c90272005c90c8cb68077028c9158005129200ec2d5812e8077001403780a31456252401d819881df3d8c50d40e781e60f52002c0050146461c4d440db8796000a051c77301de001407380a301872b4c48740a381ce03bc06180a301fe20e406d893481ff002407740a381ce01bc05180ef804e001446186ab11ce01bc4758773115e0d947c182e711d243d443b40c38d56009c33080c311ce01bc47580d70cfd030e0778819038206ec0e98819038206ec03780c301ae2132079c00118624c2c0fd805081e300ec09740ef8ee6039e002802105b22512072c5e1000502d600080b4819f2284050c027084a23b2002c0d5004e395c07288ed12920284515903d000a033a070c02711da4b4445040cf81ca395c01380e111d9028672b80e5014227d401388ed1292219c40c8a0b015e0a943bb82c68143395c07288670142033c450861501ce282c074c6730005039e21e85a6819f033c18b82cc819f395c0728867004e23b407380a9015e033c50540e79cae03944a480271c4e23b2072c0710141035e2f280028143395c06b80a1145e0b6451440e190ce25247ac8a0a8143035c05082d9191245d4016c02d144d028606b80a11cae28ac3268e57207d035e050806f01472b4c4a340a1804e395c47588ed05b201bc473408f8cd2174c0b940318cd61394351402185ba0b6401881c1037600840138c93118900c6013803080ff163c00e8227057a080c5628fb68063008416e82d9006226b4038d055000501462c7801d16a61ecc1ac40318a6a0b7401082d9134223146c681cf0f9a12ac3568e2701523c84281919b1cc6193c7f98b651a4217c4243871a8043199c33f82dd00a2330c14080312176181c64981bb0042000a018c2dd05b200c4013805119860a0447786ad1c5d01466618c2d06ca03a416e82d9004e0d9433d813d054a2b4450f40319c5600b62ee8002804307046b982d90cf6177438490a91295003e2ed85e50331000600086590cb600b400783e51e020f82007c0310002196432186410cae003c0388708801f00c40108003001e000432186411556103455780711665008601880010c861904010805100e308042e4402180020084347862f0006003c32c865720261c245578411156d00c6001800f00622a6c20a8aa08063000c00791cf1532106c550400f80020084347862b001e039c00086590c86190432b8030801f000432c86430c82195c007802d00632ae438485c904022a7a016c0010269003e007802d0aaa000480980210d1e18ac32c86570cb6000c3848abb14c62a5c55b8aaf04be11b4018861b011a102c55583e501e610f45378155020500b662c800101ad003e007868f0d2a03d4078856e801f003c00080210d1e18ac32c86430c82195c55087090b8e172423f80a30959003e007802c80a3473c001800100421a3c31786950cb2195c32d87090fc22aec54b8ab71556117430d88fc805b1a3c34a856a801f1a5434780f30ae1000600086950d2e1a3c00180f501da003c52d8395082a106c52c91cf14ad003e000820700421a5c00783170612093410680f5014200b434a86470d1e195c32d865d00a2237c49e81e1054a15bc7928bab1f3625da028c001040e008434b800f040247f411580e501ea028400186950d1e04645368a9514c22a0c0ef8aa31a5215ba007c00101da03d40508003005a008432c86570cb6014403888a711360f2c03f811915722aa4724800f23c501fe34a868f14ae003c2ba40718142000407686950d2e01446538149062e0c24016802100e229345288a4b00fe08b41c48a4f06f62952038c0a1000203b434a869700a2329c0a483170612016c07a8003005a17ec32b865b00e201fc04781192616472c07f8a16811f008454a808f045a0dec5484071800629e453d86ed261613cc8e54051800203b407a80a1000600b434a86970cae196c0a780ef00a201c40708a67147a29e409481d70dd9038634b800101da028434a814f005a038407a80ef0006195c32d865d03860c2418b88df105e231c51c837b0232023a038c021149a2944119807081df000c32b865b0cba226c3548a5b09e62272050c0f1000100b600080f10059023e0108aa3152a0e24536402da0ea000434a868f01ea15ba007c6590cb6476a000c6590cb6000454e8003154210642098a9919e22a6a000c65b0cb21a542418117095a258c21e80030c86190434b868f0cae2a843848001153202848e78a9b0b9a105413d8a9f010203bc2b38151030e2c2453440018cae045c32c8aa10e1216ac24184ad0006008434a86970d1e1974207841b15362a7c2e280ef0002082c0c380e7005a30e42318a5f074e003c122808f034e2a2a08bc6590cae196c08b84ab00062a841f28a990c0e0b2a09ac02123a1046627986ec822f00848f1410982e224da074c61906fd038632c86570cb6475c508407f8cb2195c32e807f135d028e32c86570e12171432180a323a617c2051c69508c501460108051148228f41168a3e80ff070c463402180fe03842468c5904e21a5405180210c4e12b423182411a4d028e1048a9d00fe0384104848d1a020424051800281c307fc084807f0cb2190c32086570b9a1c2414d8627022e2ab410280e101d1) (ReplayFast.packedGroup 6 0x1dcc06f89bd1b3500466598c65037600420c3c9a3004e2304644819315a62432000c001186d0616000893882eb0004393417380024aaa0b8c0011d91058600092f082b700049664155800231ca0a8c0011dfd053e0008c30828f00047414139800236d209bc00103e104d60009240825300045b341198002439208bc001207504260008df08137000404d41038002156a077c0010d3503860008654819f457c8be406b8042033c71d806a81bf008406780df1c7614ec062912521ce13c404f81bb004e000c07085e503f1038671d853b018a449482290e681bf40cc01040cf9ae60082061c52f0009027e0378020812f0004788402180423dac0014031999208b47cd402d8a6e140c91c8967033604fc9738e1d1cfe193c6be8cf3029217dc04b856d044e146a010c003013e00b40108031111e199c0018f85185a13dc50f409fa01e24fa018c02d0006009c0188021107622c49618936806300c40f084f9212d00c604f834b212e000427c89370a6e36d4018409f8002027c488909709e213e444c89750a6e13441738db5141d027e000909709f224dc77f80318cce3e14507402d9b3600b406184bb1c26027c01884f109aa1fcc0d68dc081871fa450180c281970c5c0c540c3985a0ad43f4809f126e04246c9402d8062067c04f87e9005a47340018a030a6a00143f480c309563fec29f8d81083e34fc855402d806200b43f480030d62067c4af919b0ba2335c06480a90186389c27b893e819317440ba8503062e391204fc09f1b3500c60018031112a027c061c67b1ce230b42f280de81670d441818d8e813f13c46c74031805a1fa400181c10376078c27b8c93127d00b615a802d0fd222c4333800311e200c4642402d8fd20ad4001802d006313dc470402d856a1fa40019175190623ba009c5d505be35d404f8612800b461c002400f8bb6000a003c36106e90016009800f000a02cc0828c89005a02cc0038031000a004c08280c3128a25ec15689a506ca34e45b140c380020014872801281670004009800f000a3bfc87280b30cc62e3c44f40b380020014009800f064602cc77f90e5171e198c47440b3884a00040188013000a0c8c87288ff1fc622ea018c773001d004e0078773001e00c40098a290cc600c40038947134e009c09788ea8063032400781930026177c4a2802711ce001c00489a48027009c003800f0026230c6b981c90185004e007803100261dcc4a34031804e00c456988ea80630d9486a802715a60b9c43b4007800e032c01880d5128900c606580b3000e25ec01388e7001e19841b5815b0d0200c450c4007800e003a059c0cf0196003c00280b3144e03242ec88951451033e0078c89001e032c72c87e922ea035c51440cb85a60012009c01301933224007401381ae003e06580030192003c5158a2f0bc2004c07b89f48193004c4fa800f14560f240dd800501920d5c14d82550092112c2488caa8197032c4a480270395032e01388ed196625f40648809000a0d3401388ed196625f4064800510120dda064c02711da004c4fa800f1456228405cc1c301430b0c31d803b0b39013e0e18daa80770f24001400fa1aa00ec517801313ea03fc450803b145e001416989a9001e004c1438623014634d47af80b8801f00ec517801313ea000c24b804f0332003c918404f804e23b400988091d8207440dd8d351356324c4a4403b820a0012009c005002628bc01d8105145500ee0008013145e001429e8d95007625f44d48361000a013c45083730195013e01d80a112f900ee0008013145e4394002403786960adc7ad833b2302456a009c013145634d40098a2b07b6282c1e1800303ea286a009c0e51012001401b80e11f323ae40dd84910c3e028c10d82110152004c2cd88ec806f00dc4be80cf006e25f40028acd004e00ec4764037800a013c064803700aa22841e18eb50197009c47640378192032c01b8005069614f44048e6701de08940408107036503be70488a1014618841408abc8197124461d861f15b217ec6ac81988193001429e8f99114203241138225019617ec2fe8f01033204ec6ac80ef0922113c61289a919420d2c0c78f8881df00dc404800508ca12e47ad8949004e3f8c47640cb9012001430f907b092226a459a8431085a34b40ec40c99012001429480a30c3e41ec24889a9166a10b46a740a38bf617f4064404f800a0d2c2c88809009e22844cc852903b2418c1ad83411ea2042c0cc8e290bf61a8483d866d135239644a4404f9012001402a822123d214a414090630c421f0c2fd87f4807700446324037800230d400240178bc203da002c0a3230e005c01b803b129228bc00480048077028c8c38867006e00ec4fa804f14163f4c7a38fd5078606ec2d48a2a809f461c051800510ce00dc00b803b1f5625f451789f501de28ac06588a1050e013c6b940ff892e000a077d187014600144338037002e3eac4be8a2f1012034c45082b7039a0efc04b403b802e028c8c38a2f1012219c01b80050076140c26a83d51032007415c81e71456034c450925324c100ee00180a3230e286c43380371416440c2798f56806f009c051918711d9005e0518027245623b401b80a32456005c0cc806f1456202435680031cd6315c4fa4037814648ac0378a2b0a06282c0778002802f028c9158867002e13c428180371415)))) (q (q (q (ReplayFast.packedGroup 6 0x4f43268293041d005e86a82670042097c00b81650b0e000c2f080f7044614bc0d185690866214430f820b092238c40aa81330411059686a80210456095c0cc8f090cd215e42fe92310b7e3acc64681650c41005e86a82670042005c0d1843321c61244072861e802f43540108223002e000a14ec66b04710a5e8be819884cf099c00282970bfa06646ac841f1f6208e214cc54104710a4e14986a084cf17ec14b41a38bf617f4932819882cb099c0b2829303450a5e00282959e2e08e2014c57f0cee00a2149c35b06c23e3c10586eb04110a4622582370476165c106822fa2c2008208ac1c320f617ec08a91c6845b140c1ea4069845e01a4582822d161501a603488b2851f35640cc406380c606ca145c2a7054a0752117cb9115e608bc5cb427b9c4e073213ccb630331058611181c3110d01861a4807f008e114c0118161013201820adc2bf102103ae86a8020816b0a6c13c811906921ab40ad80eb016a3f3c1a3863084f30a6c35680b50442437a0b4d2d1004104be0e182c902d236aa08dccb317860e2a01cc3650cda3bdc09782a502361a82010c0210071028e01080a283db00840f641e580420792005c0210015007e010801e84ef008450240878042021a066c021019901ce0108072818f008406340ad804202b2042c021010909d601086a8804b0084012427380420a5a0ccc021033109c601087e484df0084859426d80423d520bcc02102f109ae0108c1c847f008411f426980422d12132c02112e5098e01091b484c3008487d425f80421e9212bc0210f410956010877884a300843c5424f8042200a125c0210ff10926010881e848f00843ea42458042281a121c02114490906010897884730084472423380422572118c021136508a601089ec844b008449842238042236210fc02113e1087601089968433008450042178042216a10ac02110e508460108822841f0084463420b804222f2104c021116d07fe01088de83fb008448b41f9804224f20fac021113507ce01088aa83e3008444241e380421e3a0efc02112dd0766010888283af00844c141d58042241a0e9c02112ed073e01087c8839b008443f41cb8042254a0e0c021109106ce01088428363008444e41ad804221e20d2c021105d065e010886483270084420418f80422182070c021142d035e33686a106b6032a04fc5d7000501ae25d800480530adc07040218ee601ac6448021013e01bc014819301ae2b4c4a0409f804201bc04f80030cc21dcc7c2893a813f2b4c0144071844e450a014c027013e01c4014409f8ee6027a0c6c47b0009051e29a81468253038416f8ac922120d245648221025101ee2c391fb00f6086c2d0416d897612f4327818d03610426084817482c314e48a7927882ab0f8422e414f8a52494a0a0c521000904ae783800481cf0a0c1af40d184be0342062c34b23e60adc29b8037094a10b40b8402d818a164401640219912064c01040b3878e000a01cc03901ce25fc0e0894f249200e409589af01664bea095c86d031e04ac50880af01ce05b2095c86d01ce25fc09580051d0a2882095c86d0256229c01c89af192a124428180e70fe640d41e1844d1bce27ea095c039239a26ba073ca2101ce12d409540e781ce04ae0a7800481cf28842a08039135e19ac1a2850d0d3e1a8c20f85fb06b631e407c91ad067900e60c7812b02f600e400280e7142212cc0d2886d02823d5c0aa84f1261504ae0d2886d01ce2844057812b02c1039e299850302821ab4073894f06ca22e2073c03925f6065c01c8161034a21b44538309056e039c02e89fb009a2c640d6835b06f20e3431b886f02f62b7a0d6c3091fd2066451080031a2a0aba0a0c039032e229c0b08a3500120b9c4a7835b056e06b2073c387034a00e40cb88a702c20b0440b814101ce28d400482e7129e0d6c0d6cfe925f63acc0cc419782c206cc0cb41a58072288497d866b0d4600e45108161069600141ad83650a6e04e44a78a35205e2e640cc4197944219ac01c92fb0d45058601c8005070e065c4bf415582f23f4a0a7c039135e0d1440b814f056a23cc0d28789060a40320a7ca211422009c47981a500cf202c0014039835a072c0bd802711e6069401c8a111e6a03cc51040398072229c0a785030fe60f0c0aa886d00ce1ab44fd88452335053e01388f3034a205c713894f02c2288201cc02711e606941c3815510da0d2401c8a111cc6053c16481bb23d5072e0c781ad02aa21b40d2812b9c4e04ac4a741618976000c15b852b06123ea40b08199080a383c934412b871a0d6c095813101f2411c74f88a6834b05540d241ad92fe055443680271f5623ca0aaca21016626bc335815512fe06b41ad83651d8a253a0d6c34b102e1a8c29f861082ab19ac05989af06c21a8c2a28543016626bc1b0866b0242204c1c6838b0d42022412f81b481670d4435881550165053e4d78817029e001425d91c1204a140c0d687f2816702cc0e4c6b1033a25c20e0c0d5135d069e94f8cb282db31944bf414f870e14240b6897f0692053c51a82210146069c0d9c35b06ca1bac4a741a78d4219ac51040e78a06039a0d2c86d015202bc7318a1082db0c7c0b64197935e0d847d68a20831f009c479418b82ae088a06fd1871346062c01388c101be211c00189a303c226f47e1418b8ee601aa06fc0031346) (ReplayFast.packedGroup 6 0x89e1e690171c4a1122086c41f01de03e40868d650135043601380f9083e14dc07781db004214447d884af213e08e2083c023044e38a42fb84892549016e1a58537012e06740858107160603bc09c8015045e016c4cc8e29067617dc13e86bb1952122408483bd2549016e01380970696016c08683ee80b7025c1a5853702722c0c01081db00b630ac128d09f027a083c0c08237850e0394312405b869603bc00a809b00b6355c05481791ee5003609e8199001a0e0a117c34b160602720cec34b0a6e00540778139033a009c117419d8a6e0674982422f86960cf41ad801504073eb401fc03f01bd07b6013820e83cf009c11c41db802a025c0f88537069604e40f980ef03623eb478b835b06ca17f40e6902f033107266b980208373009c0d641af802a03bc25981a3110e405c0548015069614dc02d81da826b0f346d5409b802a0d2c0fa802703fe0464070809703c20a1c04d80210386324c0fc82b71376005417381f4813706bc0cc8537004e07fc00a814b069615fc76081bb03a2168c64981f9056e19dc82e8fd7026a026c45a81b8835f00540fa811901c217f404b81e1001e41ea0d1c1c301b636aa0b2c5fb0bfa107c14740ef821e03bc0a5c09720d903be1a581a301de080c0a58165035e008a0b2c34b0346052c10180050abe050c011414b83ce099c156403f803e08e200ac1c9002a041c085803f02ca41b465492e0807f00fc6b7412583c2038400481f8807f0ac400b82a3002a07240a88fcd20da00fc704401b8da607f200ac19b0a6e0d2c0a58cf5015200540e4834b0f86006c15182c5002d023e0138016805f06640108027062e00bc09e86b10bfa023c092820a811f0d14047402f8e1200840cc81ed1e62070c8e6825100420e1c01741eda39a009c0f6422986b60db472b882482df019c120407383763b0403940fb80fa3192064c0db004101f60cf8e5700f902de0598eb680fb009c05b807d0416025c01380c901aa021c1b5866d211e03ea03ec07d016e025c05781b3012e009c06491cd04ea0354043836b200619b410686a10bf6458401080db038645c42ce40b7804e032404b8345162e0a04065836f06e20d6c577827306da021c03e86b10cda1a8c350853f0bf617f407d8199015e3a4404a821701fe02cc312844701ca107c3e7802080fb032404b8027239a09d4125818f016e0a0414f827300fa0d141b680cb010e34b406b85fb029a08a407f82b31bce08348b0817880fb032404b8027239a09d40ff818f016e0a7c13982810d62074c0b78535046e049c11d822f0376070c03e8c451d82008211bc097004e032465e80d5010d08be13a8237047608340e1822e82df08a413b80ff0c4618942fd8290816f009c06481ff012e2c5c1a281d313120d6c05b827301aa340c043820d014638c205bc097004e03248e6827503fe01bc01081c313122c5c0c7824b01521ac405b827700ba0f940bc89fd15e205bc4958adc830304f407f8222819317440548c951e4203240c042e19f3a075a16ec2dd088e05820a0c17302810b766d5822305b706b46f381a485b301ac0b984da813f066404f802085ab009c157803b0b310abe11192d1110d0a4e14987ce8533088c037803b0041096e0378021092212ac12d4285828e082c0d2812505b63a1411c41259c62035410440fb802e049414280fb047219ac7d682db0d4103ee00b81250016088c015820f0922112c2e880fa850b12440d681a500de12ac010825b844600ec6f341258056083c35881250a6a3d4a092c5d1044607fc05986b1033e15b4092857081f7088c05981fe812b14d4940402b802e06b4015813d05ce005c0d6802b027a0a1c07d800b046e083411181a506b6096c0bd836106ca082c10482b706761a4c34c80950ae207fc24880b31bcd096e01582d9027900ae00b80fb0016088c0d681a504ae01bc010825b025a04c41c680f901220d6c0ae836106ca0d9c1058209056e409c19e8391041a1a641428fdd005606f401d8fdb083e108c157425b802e01bc01086ad01f6002c111817b012a00ec0ff844b09223da42b68125a57e055207dc0fb027a3fec0bd86a5072103ee00b81ad050e0a6407c8535034a030c07d820b04b6028c1068237024a3b8a12dcf8f2096082424882b705ce3b8c1ad817b04b60cf214cc017035a0b5409e82991dc605ec16d907b209612442b684f10a060aec11c8c6903fd0b6e09e85fb0bfa066414e8d5885330b5409e8017035a0a1c14c8cc904150a6616a813d05b205ec12f829903fe08b404a869300fd0a6614c8dfe85b3005c77181ac85ab06947fd84ab02f604b40248c53083e0a7428982388187030c14e82ae80070fa400142d38816000a168c41300050b3e24c8002859b125400142cb878a000a15dc41900050ae62078002856b0fb400140058a460012157c52500090ab62938004853b10cc0024293886e0012089c1130009099e21c8004821f043c00241e7898200120d7c4c30009068e298800482e714b400241558a560012041c0830d9101f603e8154821b06bc086401580820052032cd2500c905963de801482b70d2c0ad415580f21fc2086c1e7021904ce1a4845e81770d2405d40f7a3f61eca00bc017027a03dc2fd8133016a2242099c2390416005c09e864d041e0d847d68005002e04f40b980f70bf619ba07bc29d002e)) (q (ReplayFast.packedGroup 6 0x402b8005013a001c0398089039502b614e80c3055a193c1dd407380020014145805704ca027400380b5039a0a1c1c790d3224206640a980ad087a01cc0ac40ad80ae00040028265013a02d40e68225216202b205ac2650012001e11881fd0cda001c08686a0815b1a842fd85fd1a060664106858722c217e4010841f079a4b0475a409d84ca000402b8005013a08c40fe866d0d4217ec2fe8d0324b2066204ec26500ae0dd40024089834e07ca02bc0050002075c119800903a9001600280390047009c1054005804e0012003c66d25f1001600b820f0412000409e835d05ce06b2000c0bb004e00040ff800503ea00540e9800701690016000802703fe01bc0108023009d0006011802700020012018c20b06c2005c35680570a7e40640154005847212c407984ce800302ec000831f004618541b0809d0eda03e400280af00620222002c4d31ee612bc31a8155211e001204ec06f004218540908cb3038602261538f4119921db47cd808902a609641468723030500060378021004602b429b801b000202740ec40018d5a000204ec06f013902b601180271fa636ac0d981c3002a02b205dc06f004202ec1198027041e07847be8cb30382070c0a881f08177009c1078023002a01bc0f8809d809e0082011c023013a0782011c0270046036405d81d303fe001c0fa81d300de03ba05dc02301b604140104031836600fc153803080470274011403d91ba0082011c0bb004e07d40ff806f00424b4474c802300de0f0c184817905720aec8dd84ab007902ee0138015002e02740e980b59f56063a052c23f02bd027603780c8813302bc7e240879b52066203fc1fb2615019610d827e807f32cc01f82c880c30f0c1e68d35004101660dd81c30391014e15a81988047021c0788268802b004c05a91f7002a0d2411086eb1ade0afc011814f05363f3a011c68723d5004e03280150026008c15b87c304420d2481686eb1c2e435402980a502124c5432480591eb610b42fa84831e4235540b84053856e1f0c1108349205a3eec70b809d023e4c54029810880470adc3e18221069240b470b80990176008c04e807f262a19dc0944013a162005486a80610442385c010834900263bf47e781bb00fe14a483180230f8604cc04c8199040e446400b8f31042a072c7ac80e080270194009883506b608843ad86511c650196704820523d1004e00a822106923574448927d067e17ac2448013044249f415e82bf1aba068402c406184420d2406e86510bee04ac19f8061044219442f982df0027385c1a48e0923d207dc62280130ca208842fb80650236044a095c22101ba19442f982df0bee385c1a48335066633e409580611c1247a40fb801302371c9478a406180c2016206ec221069203746b7921d217209f47e791e90bea0186218806082330b0411281611925043e74c80208217064c00481c0820f009c1048eb1041d02de1078037211e00aa059c0270189024e03e803903ae0334049823106aa0d5c09e811b03e5024e03e8093046202a40cd8537029203e408781d7019a33f40e5876d1bd604f2049c43d0152066c29b8039016603849738967247204fc281814902da146c6798092816700e421e80a9033614dc2598107083e042c08c8693016e03e40a181450aea02cc80e4145887a066c05481850289050e0cd853713ee39e40db84831bb902de259850f0a7e15bc27880b6823301f4054819b0a6e052407c81d704621db40b3410b80fa00e40eb82310152066c29b8cf501f2033467e81cb0eda421c09e41078966066c29b8d3f0a2214fc07c9271028a052434989f71cf237748e98483036d022e05482c10492048413991411e4212bc32784bf00d6022c08381d6820309247a382c901c202a479083a5097e12f41e18dab1afe0082077c4250041026e0eb8243019a3c847d6806a80af31dc35182090cd2197c0cc403f836602bc0e94039812e006c06c80ef00ae026c0a5834b007208c429b819b0286235c10e80b301fe3dcc22580a90092355a01cc0ef00ae026c06c803f096604040e5803902cd040600d858103b60a1c6b981bb03a208d4106815b0bee445469a40d9820a006a01fc0ef056e0d2c01f833d06b6076c00d8fe101b20b9c7d6824281b33eb40c3403f804e03e407780570136005400d810506da00fc2a08dfe80af006c3bb8027012e036402b801a81b3006c03781db0696036405482c9041e04f41738c1f06b6378c01b40d981de006c00a814b0a760d2c06c90730216160408340c5a13e04f202dcd7104bd011e02382ac806f08241b2820e8037009c00d810100b5006e0138021029604640ed801b018a026c0d1813d050e003409d8cc3006e0822086c5fd0331031601680208037025c010820f005a00840ed81c3012e046411880ef013612cc8ee8dab0b263c2400d86770189016e08c8097002a04340ed8021033a070c137820f1dc605ec02d419d812e0d2c08c81db033a04f4107828713a9067604b811903b63a6416180a90c76028410c821d035e026c8458b2d0c9e03948af85f0820319440868101067217da080c015012e0d2c29b813901de00840ce865305460ac4113809b096608bc0809016844f14dc12881da821b005404b834b0a6e04e407781db0042107c086819d0ca60a8c158822704a2026a113c4b3044e08be11181610585) (ReplayFast.packedGroup 6 0x90c7d68004804b00bc00082e701be3eb40b9806b213e07b2002c17300d602ca001c0250006001402d802f0002016406f82e70485016e00081b100b319ac7d6818d0d450016012802100b617fc0cc809f056a37440e181e680070094017805900060b4c0028061004200bc75a8e690332009c303917d006d016e0d882b50bfe0662002c00305a611a402c8025006a008401785990af600140f881f304220d9c1b48066800b008473481990b3e00bc9688005004e00dc067820e8007000c02c802f004a008402d92d100c307c40d88365056a021c0e6405b80b601760178027041e0d84105405b804e016c00083e7005e00dc11c820f00560ad4335853f03321a7c2fd81370459000e02c80250042000c0f992d102cd000e0108025005e016402e82cb006a01840f881b104220d9c1b4800300cf00cc0dc4061805e0084918861f25a206642fd869d22fa041a02ec0210b32167c00286390c3e1a74009841f0a1a0a7202cc0250042039415c8059004e059c1378daa80b317fc04f4025804a00bc00a802101ca016401781630462059c7d5821480b3058c1354033a3ba06fc0e38011015606a2012c3e7005e0054012819900660d6c132830923f100ce1f380250332000402c8bdb040214e407a80ed0065016601780151a1e0df2012c02f002a0ad4012824103ce00bc7d580de805f4734000802f03c6366401781d9004e03ec0d6402f80b20004923805d00c2000403e802f20a2043a030c027050901762d3800080b345d40174057844605846d5405582e601ac84e403d90320002017c001007a257c017803c80970a74003402f80022064017403d800200f42d3403f83e608640268214807b01bc010809f033215e432682d4800f01ac0a040018002009c003823903fe01f403340138bf617f4147400780024734000800706da0b04000807d059206ec01e805703b1001e000807d04f6000403e803d000e092c0e981f9068a0a9412282c70386032c06b802106b634b42fd8fad0525001e000819f00261ac403e803d000e05bc0338345049e032c1b7822906e20254074821e8027004c000807d031e019c0cb403d854e0b1403e8000801f066400792308027025c00040078002001c8ba803d0332004c0dd8021013e374201ec06f000d004e0138001000e19346b98021002607fc0fa81c300fa2bbc76e81d28027001c0008d730042036c44a91d5033e1a64009803d000201f400386af1e6e15ba01ec001000e35cc14f82f50042036c000864d0956155402e83e5174a2bc407980c68027001c00091d50d320a7c4c4819f0042036c013864d0d5e098c009856f1a5236e2009c00100fa3cda003c007004e0004009814703ad004e07d813c800f001c8e68000800f038410c8027027a018400381d7054e004c010826f0585004e0708219004e04f4030800703ae000406a82e90395001e01c82150132090a002c02704dd0006000800702ce00f40028001000e09b4632801303ad00f6000800702ce00f40108001000e00140f982151ffe038201ec005000e000410a80e11e8e0014003800104da01d40704007800e00fc0f88055000a07040f08fd31ffe3d1c1e1803c807f01541608005000e09a40008c65002608ca003c00500aa01640038015007d001e002805900aa001c7a3825504223b8c60f828705ce055c106823b06ce0564051804b036a124c8254059800e001402a82c1037601643bb8021038609d403381b080b30154002801500b2018e11f806280b3015400380af1aa60f0c2d480c8800f01640dd800700aa00140c78001002607d406981c880b301640038055000a063c0008013201607d202cc007050e00540fa400780aa0b0400381d280ab07b40138005005614fc00b81ad1d663ac40cc820905ce263c1ad902f04150126013802a80230a240bf8390800f0784002818f1f5607fa002c027009200140ed8007002201540ec81f5035a0214153838b071a0b14659828301621db40888d0300f6020c71f861d24ed0156008800503b6001c02a81d300b206647bb80ea80b3090402c80f31f81016687a802080ab14dc00b835700aa0122008c049000a076c00885370446077c443835700ab0d841a74049800a076c00381f10466009c1078cb303763194054835724e203e46b4820d049a028c86a82810c4203940104005807200140f680238466016465940058072001c002802300220a1c1c5836104c2077c143838b06c201243bb828707160d6c16182a31fd201ca024c2c10042079409a4023800e00e44c780228023001c024802700220154107898f0359015602a85810746012203dc1f101ce1dc47cd405580920044003802100aa070c0fa81f10222039406d859880ab32cc0244011804e012400880168093009c0008007000a015401c81d904660124039c199001e0e0a024c073009200e411981d9050e22d40f2823a80e700e40ec8537007208cc1058073116a0084135811480e706642fe80a70042160416b9229053a3c5c12040579ae6079202ac00721aa008402a81991e1217f479881bb1cbe1e6a02ac0390416073c02a807b0276360c78f8dde80ab01541ab8039041608cc00285370376094c89b8ff7015236847f440078002059c00082310072075c06680070432024c632400783ae0a9c1b98f9b1966449c0f9400580720014000812504ca))) (q (q (ReplayFast.packedGroup 6 0x12d42a0869f03d21432001c001000a00440068007002e00bc132835b0026000c14d8da90952101c18480150311005e0098361039d00560ca829b03f602040f5806480230034003805d004200bc042801100260d8405c81de800f0014000888f001a009c00286ad000214cc0098015000e090433585032621005600981a5002e06b412d8030800f001400980111f560294003400d804e00bc00a801b0022001430a8013004200640d2823904ae088c14c81ad006600ac33582db0a7e3f6c23382cf00b61a7c1ad836906ce003407e8e690e5100660108019005e0054008801d0172046200ec021003200042998169013e380c84f4019805e0054008800500260084443805901e200ec1ad81cd001a39a4043400da05e027a002c001005e006400a801b004e140c0088021000200140d881f3110e06b4108801d01ca03fc01d80a905aa112c16c8639024e4202002c01300420034002401d802200840f9888701ca00ec6df4019804e00640098021006a00741b0802d000a015410840358026004401081ad030208dc09e401d802200840ec81df04d600ec75a40198002005c73f8013009e004c00880211f56077c13581d7007603fc30f8165088d004e0178013002a08cc013820f003200d40e04019800239fc009c021005e07c4009801b0466009c212820e8027009c01781f1041e00840e180010a6600bc0e08011043a3f74106909f005e000406f865300d63eb42a0805f1ff231e2008c0190026004200cc08f0031004e017801d005a006400a8053005e005402f804f006e12d42a0850d083e004c78b40379f560902008c001009600bc00c8015000214fc024801106b6010401382d9002e02a431b4011805a00bc00c80150002012417e8539004e0044035829d055900460168019005e005400b805f009e00b40178019002a0074010853f002e014c02f800101ca012401b853923ba00440dd804509220b3411e930900a21a4c106824d050218842fd805680bf00bc06f81c11d0a08ca02bc00116a608b2028c02f003200540168021002e000c028804f1f0e090433584b518f203c435183670701014601781c11f0e08ca022c02f003200540168017003a008402980e5008a342401b822b00061894140819100a2040c5c5818b180101460178019002a007400b80530092000402883d480a700bc00082e101350146017802d0042039430f85fb00a101262818000808b000426a90a3004e02fa020c02f05de05dc1fe4037803200042af8b5b0a722b54016802f0aba08f400a855905fa05ac00e822d00a24bbc08e83fd015900760b18019804e0004001802f0a061354029801d00320114020807700f2388c0ee82a1080201a200ec001045a00740298503005a00bc02b820f005608e401980490cd614fc02e869f006e17ec32780f680af014c01081c3000208b400e850309aa00b429c8003005e05342c7840100ae03dc2f985f100a206ac14e813917360c24132820280af000428184d5005a05342008053004214e42fd807f00ae4b4407290790189015e00180210332027c33485bc80a7000428181ad03c608b400e8001036200bc0f8802d0422008407881cd1f56076401b864f00d63c5c2fd80f6806f000429c802109b2045c1e18199013e39a2016c02d0041000e0108003005b00b40004033805e42c405b4003804e000c0178015002e00cc0e08233006b00bc00080df1d0a01ac01240338006005c017801500c6000c00b8fab0006005c019802f002a00841158615048200d41ad80f103aa090402b8052806b19ac01a838b071a1a840be817f08ee0342019c02f000600540108037004e005c0278fab03ae0904078866b03aa00cc3508f510bf60a5a019c02106b60d9c1b4803300af07bc1f38f151fd10156091838c809f00bc00a8062806f00bc00a800101be07041198e8500d6023c012d2670001000e0018021005e0004012804f00ae003406f81c104620874013820f25a2070c02a90090c323c5a006c027005e0d6c010800d042a06941b092d1021606cc8178f08801b008400681c301a60402006c361005e0d6c01b820b205e003202bc02f009e00941ad802103e202140d881f304220d9c1b48365039a009c0d6902f006700d40cc8f0907e60fc4019404f804a000c0178021009e07c41b38369004e00bc108888703e2185400081ad015602840df81c70076015c1c8817b02fe393435684470922466a02bc887006a015c22582dd08de0faa02bc03508d2084a027c025000600840008057032e085c01381a503860154161804f1f62150415582a908863e4c37b8dc280af000c010805f00c2009c02b40618006008401382b9055d017e010803b0c2a009401a802100c2379c234805f056608341688e6904f101860128021009a00d40178de71fb611a41d6812d026205740488061038a06f40e180e300ce0e440f6406784ba02344dc40619bce3f74804859d011a15f438b4025804a000c003c059005e0084000805b01be070410e866b1f5a0134351853f0076001c20f844880b700840008049004e140c097823880930084000866b1f5a1a8c0b9806b0a7e427c0244059805e00040f881b1071a19ac0bd86a30a7e4c32012c02f0042000400281f10362078c0f9866b1f5a3d44351806b0332009c29f84ed035a001c6d8826702ea0732002c001004a) (ReplayFast.packedGroup 3 0x4002806b001606044438219004a00240ef8225005201ca005c007000601bc000800500d6002c44382230432009400481df20960b9c11280290d3a09c2005c011000e000c0378001000a01ac0068015007e0134007800a8023000c037800d0422085414380112095003e012800903b20734014800e802b0004002806b02e6112c1e18fa2801b0004002806b000600341ec8f22801b0004002806b1e420004002817300d60034009c043008d003600080c11afe000a002c00300de0034002828700220a540068005050e004478b801e8023000c2fd806c800b000c0028242801b000c00281b0800f00f400140058cd6)) (q (ReplayFast.packedGroup 2 0xc0178005000200f410e4001800601bc002802f03e200040e0820f005e00e40114001805e08c4107824700060004299914101fe379c1e18a130006000426f80a911ba0b22002c003000200140b9806b000e004c006806f2282002c0c0800901fe08540458fab1c4e075c0e5807101790026003800300de) (ReplayFast.packedGroup 0 0x180050d1a0002002c5070001000e18e8001800243540014001804e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27664 : (runProg 6 (evenMask 217) (s27664,get4 s27664 0) p27664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h76 h84 h100 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4615 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R u68 Z1004 68) 84),Z5750,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z7777,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,(R u63 Z2842 63)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R Z5223 u100 100),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨Z1182,Z6422,Z1182,Z1182⟩,(R u71 Z2012 71),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z624,Z5425,Z624,Z624⟩,⟨(R u76 Z1423 76),Z6970,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u112 Z2280 112),Z3472⟩,⟨⟨(R Z779 u12 12),Z5579,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1603 u127 127),(R Z7449 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 (R u117 Z2538 117) 121),Z4195⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4932,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z5805 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1872,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z5290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u72 72),(R (R Z6562 u28 28) u116 116),(R Z1232 u72 72),(R Z1232 u72 72)⟩,(R Z2054 u48 48),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z652,(R Z5448 u100 100),Z652,Z652⟩,⟨Z1461,(R Z7007 u116 116),Z1461,Z1461⟩,(R Z2342 u125 125),Z3547⟩,⟨⟨Z811,(R Z5619 u107 107),Z811,Z811⟩,⟨Z1656,Z7535,Z1656,Z1656⟩,Z2596,Z4305⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4964,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z6058,Z1105,Z1105⟩,Z1928,(R u121 Z2949 121)⟩,⟨⟨Z473,(R Z5343 u107 107),Z473,Z473⟩,⟨Z1288,Z6886,Z1288,Z1288⟩,(R u121 Z2126 121),Z3372⟩,⟨⟨Z693,(R Z5478 u107 107),Z693,Z693⟩,⟨(R Z1498 u125 125),(R Z7097 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u63 Z2413 63),Z3661⟩,⟨⟨Z881,(R (R Z5663 u100 100) u107 107),Z881,Z881⟩,⟨Z1706,(R Z7603 u116 116),Z1706,Z1706⟩,Z2651,Z4399⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5019,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z6218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z1974 u118 118),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z5384 u107 107),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z6923,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,Z2188,Z3418⟩,⟨⟨(R u7 Z722 7),(R (R Z5523 u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),(R Z7263 u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u112 Z2491 112),Z3757⟩,⟨⟨(R Z940 u20 20),(R Z5700 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z7743 u28 28),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2678,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R u68 Z1013 68) 84),Z5762,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7794 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z342 7),(R Z5248 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,Z6450,Z1202,Z1202⟩,(R u71 Z2019 71),Z3120⟩,⟨⟨Z629,(R Z5431 u100 100),Z629,Z629⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6983,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2295,Z3498⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5590 u100 100),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1614,(R Z7459 u116 116),Z1614,Z1614⟩,(R u121 Z2547 121),Z4235⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4946,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,Z5825,Z1070,Z1070⟩,(R Z1894 u53 53),(R (R Z2925 u116 116) u118 118)⟩,⟨⟨Z440,Z5305,Z440,Z440⟩,⟨(R u57 Z1244 57),Z6614,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u112 Z2064 112),(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z663,Z5454,Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7025 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2347 u125 125),Z3613⟩,⟨⟨(R u65 Z840 65),Z5630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z7578 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2612 u116 116) u118 118),Z4319⟩⟩,⟨⟨⟨Z247,Z4989,Z247,Z247⟩,⟨Z1116,(R Z6094 u116 116),Z1116,Z1116⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u121 Z2955 121)⟩,⟨⟨Z485,(R Z5352 u100 100),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6890,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2138,Z3378⟩,⟨⟨Z701,Z5486,Z701,Z701⟩,⟨(R u126 Z1535 126),(R Z7143 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u112 Z2429 112),Z3689⟩,⟨⟨(R Z885 u20 20),(R Z5670 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1724,(R (R Z7650 u28 28) u116 116),Z1724,Z1724⟩,(R Z2661 u116 116),Z4416⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5042,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z6310 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1984 7),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5392,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1379,Z6937,Z1379,Z1379⟩,Z2202,Z3425⟩,⟨⟨(R u71 Z739 71),(R Z5529 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1563 63),Z7303,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u112 Z2500 112),Z3823⟩,⟨⟨(R u84 Z947 84),Z5712,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1770,(R Z7751 u28 28),Z1770,Z1770⟩,(R Z2692 u20 20),(R Z4507 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,Z5777,Z1044,Z1044⟩,⟨Z1823,Z7808,Z1823,Z1823⟩,(R u117 Z2864 117)⟩,⟨⟨(R u1 Z392 1),(R Z5255 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z6478,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2030,(R u126 Z3202 126)⟩,⟨⟨Z638,Z5437,Z638,Z638⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6993 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3505⟩,⟨⟨(R u112 Z788 112),(R Z5596 u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7505,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2560,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5854,Z1082,Z1082⟩,(R u117 Z1903 117),(R (R Z2930 u116 116) u118 118)⟩,⟨⟨Z460,Z5321,Z460,Z460⟩,⟨(R u121 Z1268 121),Z6650,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2086 57),(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5462,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1481,Z7060,Z1481,Z1481⟩,(R u126 Z2384 126),Z3637⟩,⟨⟨(R u65 Z851 65),Z5645,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z7590 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2620,(R Z4336 u107 107)⟩⟩,⟨⟨⟨Z269,(R Z4997 u100 100),Z269,Z269⟩,⟨(R Z1126 u118 118),Z6126,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z1955,(R u121 Z2962 121)⟩,⟨⟨(R Z515 u12 12),(R Z5358 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1328,Z6894,Z1328,Z1328⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3385⟩,⟨⟨Z705,Z5501,Z705,Z705⟩,⟨(R u126 Z1542 126),Z7173,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u112 Z2482 112),Z3694⟩,⟨⟨(R u84 Z894 84),(R (R Z5677 u100 100) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1735,Z7697,Z1735,Z1735⟩,Z2665,Z4459⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5049,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z6354,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1992 7),(R u57 Z3033 57)⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z5405,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1388,Z6951,Z1388,Z1388⟩,Z2242,Z3441⟩,⟨⟨(R u71 Z746 71),(R Z5542 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,(R (R Z7360 u28 28) u116 116),Z1582,Z1582⟩,(R u112 Z2504 112),Z3866⟩,⟨⟨Z958,(R Z5723 u107 107),Z958,Z958⟩,⟨Z1779,(R (R Z7757 u28 28) u116 116),Z1779,Z1779⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z5790 u107 107),Z1051,Z1051⟩,⟨Z1830,(R Z7825 u116 116),Z1830,Z1830⟩,Z2885⟩,⟨⟨(R u65 Z418 65),Z5271,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z6538 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2043,(R u126 Z3209 126)⟩,⟨⟨Z647,(R Z5443 u100 100),Z647,Z647⟩,⟨(R u84 Z1438 84),(R Z6998 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2332,Z3521⟩,⟨⟨(R u76 Z796 76),(R Z5608 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1652,(R Z7520 u116 116),Z1652,Z1652⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4293⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4958,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6038,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u117 Z1914 117),(R u57 Z2945 57)⟩,⟨⟨(R u76 Z467 76),(R Z5328 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z6694 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2102 57),Z3321⟩,⟨⟨Z684,Z5468,Z684,Z684⟩,⟨Z1490,Z7074,Z1490,Z1490⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨Z859,(R Z5657 u100 100),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z7594 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2630,Z4359⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z5006,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u7 Z1132 7),Z6142,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1965,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z531,Z5371,Z531,Z531⟩,⟨Z1338,Z6898,Z1338,Z1338⟩,Z2183,Z3412⟩,⟨⟨(R u7 Z714 7),Z5515,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1547,(R Z7217 u28 28),Z1547,Z1547⟩,(R u112 Z2487 112),Z3732⟩,⟨⟨(R u84 Z903 84),(R Z5693 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,(R Z7737 u28 28),Z1746,Z1746⟩,Z2671,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5206,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z6386,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1997 7),(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z599,Z5415,Z599,Z599⟩,⟨Z1392,(R Z6961 u28 28),Z1392,Z1392⟩,Z2256,Z3449⟩,⟨⟨Z754,(R Z5557 u107 107),Z754,Z754⟩,⟨Z1591,(R Z7413 u28 28),Z1591,Z1591⟩,(R u57 Z2509 57),Z4113⟩,⟨⟨(R u84 Z998 84),Z5740,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,Z7769,Z1789,Z1789⟩,(R (R u117 Z2771 117) u125 125),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4616 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1007 84),(R Z5755 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7780 u116 116),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z336 7),Z5233,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,Z6434,Z1191,Z1191⟩,(R u71 Z2013 71),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z625,Z5426,Z625,Z625⟩,⟨(R u84 Z1425 84),Z6973,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u112 (R u76 Z2281 76) 112),Z3475⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5584,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1604 u127 127),(R (R Z7451 u28 28) u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2541 121),Z4200⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4935,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u117 Z1062 117),(R Z5809 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1873,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z430 65),Z5298,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z6586,Z1235,Z1235⟩,(R Z2055 u48 48),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z653,(R Z5449 u100 100),Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7016,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2344 u125 125),Z3548⟩,⟨⟨(R u1 Z814 1),(R Z5623 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1657,(R Z7537 u116 116),Z1657,Z1657⟩,(R (R Z2607 u116 116) u118 118),Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4977,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z6062 u28 28),Z1107,Z1107⟩,Z1931,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z478 76),Z5344,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6887,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2128 121),Z3373⟩,⟨⟨Z695,(R Z5479 u107 107),Z695,Z695⟩,⟨(R Z1499 u125 125),Z7107,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u63 Z2418 63),Z3663⟩,⟨⟨Z882,(R Z5666 u100 100),Z882,Z882⟩,⟨Z1712,Z7634,Z1712,Z1712⟩,Z2656,Z4403⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5023 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z6226 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z1975 u118 118),(R u57 Z3020 57)⟩,⟨⟨(R u76 Z579 76),(R Z5387 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6924,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2194,Z3420⟩,⟨⟨(R u7 Z723 7),(R Z5524 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R Z7297 u28 28),Z1558,Z1558⟩,(R u112 Z2495 112),Z3795⟩,⟨⟨(R Z942 u20 20),(R Z5705 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1763 u66 66),(R (R Z7746 u28 28) u116 116),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2680,(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5766,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1819,Z7798,Z1819,Z1819⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z343 7),(R (R Z5249 u100 100) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R Z6454 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2021 71),(R Z3121 u116 116)⟩,⟨⟨Z631,Z5433,Z631,Z631⟩,⟨(R u84 Z1429 84),Z6985,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2310,Z3500⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5592 u100 100),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7469,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2548 121),Z4245⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4947,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5826,Z1076,Z1076⟩,Z1899,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z446,Z5310,Z446,Z446⟩,⟨(R u57 Z1245 57),(R Z6622 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u112 Z2070 112),(R u126 Z3303 126)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5458,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1475,(R Z7036 u116 116),Z1475,Z1475⟩,(R u126 (R u112 Z2377 112) 126),Z3632⟩,⟨⟨(R u65 Z843 65),Z5638,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z7587,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,(R Z4323 u100 100)⟩⟩,⟨⟨⟨Z263,(R Z4992 u100 100),Z263,Z263⟩,⟨Z1119,Z6110,Z1119,Z1119⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u121 Z2956 121)⟩,⟨⟨(R Z491 u66 66),(R Z5353 u100 100),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1319,(R Z6891 u28 28),Z1319,Z1319⟩,Z2140,Z3380⟩,⟨⟨Z702,Z5494,Z702,Z702⟩,⟨(R u126 Z1536 126),Z7146,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u112 Z2431 112),Z3690⟩,⟨⟨(R Z887 u20 20),(R (R Z5672 u100 100) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,(R Z7658 u116 116),Z1726,Z1726⟩,(R Z2662 u116 116),Z4447⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5044,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z6318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1986 7),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z585 76),Z5394,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1385,Z6938,Z1385,Z1385⟩,Z2204,Z3427⟩,⟨⟨(R u71 Z740 71),(R Z5530 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1566 63),Z7312,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u112 Z2501 112),Z3824⟩,⟨⟨(R u84 Z948 84),Z5714,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1771,(R (R Z7752 u28 28) u116 116),Z1771,Z1771⟩,(R u117 Z2757 117),(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4685,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u53 53),Z5780,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1824,(R Z7810 u116 116),Z1824,Z1824⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z396 1),(R Z5256 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,(R Z6486 u116 116),Z1212,Z1212⟩,Z2033,(R u126 Z3203 126)⟩,⟨⟨Z641,Z5438,Z641,Z641⟩,⟨(R u84 Z1435 84),(R Z6994 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2321 u61 61) u173 173),Z3506⟩,⟨⟨(R u76 Z790 76),Z5598,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1634,(R Z7510 u116 116),Z1634,Z1634⟩,Z2563,Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,(R u117 Z1905 117),(R u57 Z2939 57)⟩,⟨⟨(R Z461 u12 12),Z5322,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R Z6666 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2089 57),Z3317⟩,⟨⟨Z679,(R Z5464 u107 107),Z679,Z679⟩,⟨Z1484,Z7064,Z1484,Z1484⟩,(R u126 (R u112 Z2386 112) 126),Z3641⟩,⟨⟨(R u65 Z853 65),Z5650,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z7591 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2621,Z4345⟩⟩,⟨⟨⟨Z270,(R Z4999 u100 100),Z270,Z270⟩,⟨(R Z1127 u118 118),(R Z6130 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z1957,(R u121 Z2963 121)⟩,⟨⟨(R Z518 u12 12),(R Z5360 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1331,Z6895,Z1331,Z1331⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3386⟩,⟨⟨(R u7 Z707 7),Z5506,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),Z7179,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u112 Z2484 112),Z3696⟩,⟨⟨Z895,(R (R Z5678 u100 100) u107 107),Z895,Z895⟩,⟨Z1738,(R Z7703 u116 116),Z1738,Z1738⟩,Z2667,Z4463⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5054,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6358,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1993 7),(R u121 Z3046 121)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z5406,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1389,Z6952,Z1389,Z1389⟩,Z2244,Z3443⟩,⟨⟨(R u71 Z748 71),Z5543,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,Z7362,Z1584,Z1584⟩,(R u112 Z2505 112),Z3868⟩,⟨⟨Z961,Z5726,Z961,Z961⟩,⟨Z1782,(R (R Z7761 u28 28) u116 116),Z1782,Z1782⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R Z5794 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1832,(R Z7828 u116 116),Z1832,Z1832⟩,Z2888⟩,⟨⟨(R u65 Z421 65),Z5275,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z6542 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2051 u48 48),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z649,(R Z5444 u100 100),Z649,Z649⟩,⟨(R u76 Z1439 76),(R (R Z6999 u28 28) u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2334,Z3522⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z5611,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1653,(R Z7524 u28 28),Z1653,Z1653⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4960,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6042,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z1919,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z469 76),Z5332,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z6710 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2115 121),Z3323⟩,⟨⟨Z686,Z5470,Z686,Z686⟩,⟨(R Z1495 u125 125),Z7078,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2393 126),Z3647⟩,⟨⟨Z864,(R Z5658 u100 100),Z864,Z864⟩,⟨(R u65 Z1701 65),(R (R Z7595 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,Z4363⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z5010,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u7 Z1135 7),Z6154,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1968,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5373 u107 107),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1340,(R Z6899 u116 116),Z1340,Z1340⟩,Z2185,Z3413⟩,⟨⟨(R u7 Z716 7),Z5516,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z7225 u116 116),Z1553,Z1553⟩,(R u112 Z2488 112),Z3752⟩,⟨⟨(R u84 Z905 84),(R Z5695 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,(R (R Z7739 u28 28) u116 116),Z1755,Z1755⟩,Z2672,(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5210 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z6394 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z1998 u167 167),Z3071⟩,⟨⟨Z609,(R Z5419 u100 100),Z609,Z609⟩,⟨Z1393,Z6964,Z1393,Z1393⟩,(R (R Z2264 u12 12) u48 48),Z3469⟩,⟨⟨Z758,Z5560,Z758,Z758⟩,⟨Z1600,(R Z7445 u28 28),Z1600,Z1600⟩,(R u57 Z2515 57),Z4115⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5741,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1790,Z7771,Z1790,Z1790⟩,Z2825,(R Z4599 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4631,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z5758 u107 107),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z7789 u116 116),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z337 7),Z5245,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z6442 u116 116),Z1196,Z1196⟩,(R u71 Z2016 71),(R Z3118 u116 116)⟩,⟨⟨Z626,Z5428,Z626,Z626⟩,⟨(R u76 Z1426 76),Z6975,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u76 Z2284 76),Z3489⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z5588 u100 100),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R Z1605 u127 127),(R Z7452 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2542 121),Z4203⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4939,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1064 117),(R Z5814 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1876,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z5300,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z6602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u112 Z2058 112),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z654,(R Z5451 u100 100),Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7020 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2345 u125 125),Z3550⟩,⟨⟨(R u1 Z817 1),Z5626,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,Z7542,Z1658,Z1658⟩,(R (R Z2608 u116 116) u118 118),Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4979 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z6070,Z1108,Z1108⟩,Z1937,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z479 76),Z5346,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6888,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2131 u107 107),Z3375⟩,⟨⟨Z699,Z5482,Z699,Z699⟩,⟨(R u126 Z1530 126),(R Z7118 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u63 Z2420 63),Z3665⟩,⟨⟨Z883,(R Z5667 u100 100),Z883,Z883⟩,⟨Z1715,Z7636,Z1715,Z1715⟩,Z2658,Z4411⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5027 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z6234,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z1976 u118 118),(R u57 Z3021 57)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5388 u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6928,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2196,Z3422⟩,⟨⟨(R u7 Z725 7),(R Z5526 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1560 63),Z7298,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u112 Z2497 112),Z3799⟩,⟨⟨(R u84 Z944 84),Z5709,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7748 u28 28),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2683,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4676,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5774,Z1023,Z1023⟩,⟨Z1820,Z7799,Z1820,Z1820⟩,Z2858⟩,⟨⟨(R u7 Z344 7),(R Z5252 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z6462,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u71 Z2022 71),(R Z3123 u116 116)⟩,⟨⟨Z632,(R Z5434 u107 107),Z632,Z632⟩,⟨(R u84 Z1431 84),(R Z6990 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3501⟩,⟨⟨(R u76 Z785 76),(R Z5593 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7491 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 (R u117 Z2550 117) 121),Z4247⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4949,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5830,Z1077,Z1077⟩,(R u117 Z1900 117),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z450,(R Z5315 u100 100),Z450,Z450⟩,⟨(R u57 Z1248 57),Z6634,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2079 u72 72) u100 100),(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5459,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1476,(R Z7058 u28 28),Z1476,Z1476⟩,(R u126 Z2380 126),Z3633⟩,⟨⟨(R u65 Z847 65),Z5640,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z7588 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2616,(R Z4324 u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z4993 u100 100) u107 107),Z267,Z267⟩,⟨(R Z1124 u118 118),Z6114,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z1951,(R u121 Z2957 121)⟩,⟨⟨Z493,(R (R Z5354 u100 100) u107 107),Z493,Z493⟩,⟨Z1320,Z6892,Z1320,Z1320⟩,Z2151,Z3382⟩,⟨⟨Z703,Z5496,Z703,Z703⟩,⟨(R u126 Z1539 126),Z7147,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2453 u107 107) u127 127),Z3691⟩,⟨⟨(R u84 Z891 84),(R (R Z5674 u100 100) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,(R Z7690 u28 28),Z1729,Z1729⟩,(R Z2663 u116 116),Z4448⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5045,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z6334,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1987 7),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5395,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1386,Z6942,Z1386,Z1386⟩,Z2207,Z3428⟩,⟨⟨(R u71 Z742 71),Z5532,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,(R Z7322 u28 28),Z1580,Z1580⟩,(R u112 Z2502 112),Z3825⟩,⟨⟨(R u84 Z950 84),Z5715,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1773,(R Z7753 u28 28),Z1773,Z1773⟩,(R u117 Z2758 117),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4687,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u53 53),Z5781,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1826,(R Z7813 u116 116),Z1826,Z1826⟩,Z2878⟩,⟨⟨(R u1 Z398 1),(R Z5259 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z6518,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2036,(R u126 Z3205 126)⟩,⟨⟨Z644,Z5440,Z644,Z644⟩,⟨(R u76 Z1436 76),(R Z6995 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2323,Z3517⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z5602,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨Z1641,Z7513,Z1641,Z1641⟩,Z2564,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5860,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u117 Z1909 117),(R u57 Z2940 57)⟩,⟨⟨(R Z462 u12 12),Z5324,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),Z6674,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2095 57),Z3318⟩,⟨⟨Z680,Z5465,Z680,Z680⟩,⟨Z1485,(R Z7072 u28 28),Z1485,Z1485⟩,(R u126 (R u112 Z2388 112) 126),Z3642⟩,⟨⟨(R u65 Z854 65),(R Z5653 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z7592 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623,Z4347⟩⟩,⟨⟨⟨Z293,(R Z5000 u100 100),Z293,Z293⟩,⟨(R Z1128 u118 118),Z6134,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z1959,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z522 76),(R Z5361 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1336,Z6896,Z1336,Z1336⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3388⟩,⟨⟨(R u7 Z710 7),(R Z5509 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),Z7193,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u112 Z2485 112),Z3725⟩,⟨⟨Z897,(R Z5681 u100 100),Z897,Z897⟩,⟨Z1743,(R Z7733 u28 28),Z1743,Z1743⟩,Z2668,Z4464⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5196 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z6370,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1995 7),(R u121 Z3048 121)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5409,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1390,(R Z6957 u116 116),Z1390,Z1390⟩,Z2245,Z3445⟩,⟨⟨(R u71 Z749 71),Z5545,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,Z7366,Z1585,Z1585⟩,(R u112 Z2506 112),Z4071⟩,⟨⟨(R Z969 u67 67),Z5730,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1787,(R (R Z7764 u28 28) u116 116),Z1787,Z1787⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4723,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R Z5802 u107 107),Z1054,Z1054⟩,⟨Z1835,(R Z7844 u116 116),Z1835,Z1835⟩,Z2897⟩,⟨⟨(R u65 Z422 65),(R Z5283 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z6550 u28 28),Z1223,Z1223⟩,(R Z2052 u48 48),(R u63 Z3231 63)⟩,⟨⟨Z650,(R (R Z5445 u100 100) u107 107),Z650,Z650⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7001,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2336,Z3524⟩,⟨⟨(R u112 Z800 112),Z5614,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1654,(R (R Z7529 u28 28) u116 116),Z1654,Z1654⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4301⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4961,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z6046,Z1103,Z1103⟩,Z1924,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z470 76),Z5338,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z6884,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2117 121),Z3326⟩,⟨⟨Z689,Z5471,Z689,Z689⟩,⟨(R Z1496 u125 125),Z7083,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2394 126),Z3649⟩,⟨⟨Z871,(R Z5660 u100 100),Z871,Z871⟩,⟨(R u65 Z1703 65),(R Z7596 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2634 u179 179),Z4364⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5015,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u7 Z1137 7),(R Z6162 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z1971 u118 118),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5379,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1341,Z6900,Z1341,Z1341⟩,Z2186,Z3415⟩,⟨⟨(R u7 Z719 7),Z5519,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z7249 u28 28),Z1554,Z1554⟩,(R u112 Z2489 112),Z3754⟩,⟨⟨(R Z915 u66 66),(R Z5696 u100 100),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7741 u28 28),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2674,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z6410 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2007 71),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z620,Z5421,Z620,Z620⟩,⟨Z1421,Z6965,Z1421,Z1421⟩,(R (R Z2267 u12 12) u48 48),Z3470⟩,⟨⟨Z761,Z5564,Z761,Z761⟩,⟨(R Z1601 u127 127),(R Z7446 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u57 Z2516 57),Z4116⟩,⟨⟨(R u84 Z1001 84),Z5744,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,Z7772,Z1791,Z1791⟩,(R u63 Z2830 63),(R Z4603 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4643,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5759 u107 107),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7792 u116 116),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u7 Z338 7),(R Z5247 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z6446,Z1197,Z1197⟩,(R u71 Z2018 71),(R Z3119 u116 116)⟩,⟨⟨Z628,Z5429,Z628,Z628⟩,⟨Z1427,(R Z6980 u116 116),Z1427,Z1427⟩,(R u112 (R u76 Z2287 76) 112),Z3491⟩,⟨⟨(R Z782 u48 48),(R (R Z5589 u100 100) u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1606,Z7457,Z1606,Z1606⟩,(R u121 (R u117 Z2544 117) 121),Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4940 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1067 117),Z5823,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1893,Z2914⟩,⟨⟨Z436,Z5301,Z436,Z436⟩,⟨(R u57 Z1242 57),Z6610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2059,(R u126 Z3301 126)⟩,⟨⟨Z657,(R Z5452 u100 100),Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7021,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2346 u125 125),Z3551⟩,⟨⟨(R u1 Z823 1),Z5629,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z7568 u28 28),Z1659,Z1659⟩,(R Z2611 u118 118),Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4982 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z6082,Z1114,Z1114⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u121 Z2953 121)⟩,⟨⟨(R u76 Z482 76),Z5350,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6889,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2136,Z3376⟩,⟨⟨Z700,Z5485,Z700,Z700⟩,⟨(R u126 Z1533 126),Z7137,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2423 u48 48),Z3670⟩,⟨⟨Z884,(R Z5669 u100 100),Z884,Z884⟩,⟨Z1723,(R Z7641 u116 116),Z1723,Z1723⟩,(R Z2660 u116 116),Z4415⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5034,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z6294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1981 7),(R u57 Z3022 57)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5391,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z6936 u28 28),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,Z2198,Z3424⟩,⟨⟨(R u71 Z733 71),(R Z5527 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1562 63),Z7299,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u112 Z2498 112),Z3821⟩,⟨⟨(R u84 Z945 84),Z5711,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,(R Z7749 u28 28),Z1765,Z1765⟩,(R Z2691 u20 20),(R Z4505 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4683,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z5776,Z1025,Z1025⟩,⟨Z1821,(R Z7801 u116 116),Z1821,Z1821⟩,(R u117 Z2863 117)⟩,⟨⟨(R u1 Z389 1),(R Z5253 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z6466,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u71 Z2023 71),(R u126 Z3200 126)⟩,⟨⟨Z635,Z5435,Z635,Z635⟩,⟨(R u76 Z1432 76),(R Z6992 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3503⟩,⟨⟨Z787,(R Z5595 u100 100),Z787,Z787⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7503,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 (R u117 Z2551 117) 121),Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4950,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5835,Z1079,Z1079⟩,Z1902,(R Z2928 u118 118)⟩,⟨⟨Z459,Z5319,Z459,Z459⟩,⟨(R u121 Z1265 121),(R Z6646 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2083,(R u126 Z3305 126)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5461,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1478,Z7059,Z1478,Z1478⟩,(R u126 Z2382 126),Z3635⟩,⟨⟨(R u65 Z849 65),Z5641,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z7589 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2619,Z4331⟩⟩,⟨⟨⟨Z268,(R Z4996 u100 100),Z268,Z268⟩,⟨(R Z1125 u118 118),Z6122,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z1954,(R u121 Z2961 121)⟩,⟨⟨(R Z514 u12 12),(R Z5357 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z6893,Z1322,Z1322⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3384⟩,⟨⟨Z704,Z5497,Z704,Z704⟩,⟨(R u126 Z1541 126),Z7158,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u112 Z2481 112),Z3692⟩,⟨⟨(R u84 Z892 84),(R (R Z5675 u100 100) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1734,(R Z7693 u28 28),Z1734,Z1734⟩,(R Z2664 u116 116),Z4451⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5048,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z6342 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1990 7),(R u57 Z3032 57)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5403,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1387,Z6950,Z1387,Z1387⟩,(R Z2215 u171 171),Z3430⟩,⟨⟨(R u71 Z745 71),Z5540,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,(R Z7354 u28 28),Z1581,Z1581⟩,(R u112 Z2503 112),Z3854⟩,⟨⟨(R u84 Z952 84),(R Z5719 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1776,(R Z7754 u28 28),Z1776,Z1776⟩,(R u117 Z2761 117),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u53 53),Z5786,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1829,Z7823,Z1829,Z1829⟩,Z2884⟩,⟨⟨(R u65 Z415 65),Z5266,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),(R Z6526 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2042,(R u126 Z3206 126)⟩,⟨⟨Z646,Z5441,Z646,Z646⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6996 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2325,Z3519⟩,⟨⟨(R u112 Z794 112),Z5606,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1646,Z7515,Z1646,Z1646⟩,Z2576,Z4291⟩⟩,⟨⟨⟨Z194,(R Z4957 u107 107),Z194,Z194⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5866,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u117 Z1911 117),(R u57 Z2941 57)⟩,⟨⟨(R Z464 u12 12),Z5325,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1274 121),(R Z6682 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2100 57),Z3319⟩,⟨⟨Z683,Z5467,Z683,Z683⟩,⟨Z1487,Z7073,Z1487,Z1487⟩,(R u126 (R u112 Z2390 112) 126),Z3644⟩,⟨⟨(R u65 Z856 65),(R (R Z5654 u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z7593 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2626,Z4351⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z5002,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1129,Z6138,Z1129,Z1129⟩,Z1963,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z525 76),Z5367,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1337,Z6897,Z1337,Z1337⟩,Z2177,Z3390⟩,⟨⟨(R u7 Z713 7),Z5511,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R Z7200 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u112 Z2486 112),Z3727⟩,⟨⟨(R u84 Z901 84),(R Z5685 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,(R Z7734 u28 28),Z1744,Z1744⟩,Z2669,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5200,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z6374,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1996 7),(R u121 Z3059 121)⟩,⟨⟨(R u76 Z595 76),Z5410,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1391,Z6959,Z1391,Z1391⟩,Z2250,Z3446⟩,⟨⟨(R u71 Z751 71),Z5549,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,(R Z7368 u116 116),Z1590,Z1590⟩,Z2507,Z4103⟩,⟨⟨(R u84 Z997 84),Z5738,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R (R Z7768 u28 28) u116 116),Z1788,Z1788⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5804 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1871,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z5287,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R Z6554 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2053,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z651,(R Z5446 u100 100),Z651,Z651⟩,⟨Z1447,Z7005,Z1447,Z1447⟩,Z2339,Z3545⟩,⟨⟨(R u112 (R u76 Z803 76) 112),Z5615,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1655,Z7531,Z1655,Z1655⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4963,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,Z6054,Z1104,Z1104⟩,Z1925,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z472,(R Z5340 u100 100),Z472,Z472⟩,⟨(R u121 Z1280 121),Z6885,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2119 121),Z3328⟩,⟨⟨Z692,(R Z5475 u107 107),Z692,Z692⟩,⟨(R Z1497 u125 125),Z7084,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2401,Z3651⟩,⟨⟨Z873,(R Z5661 u100 100),Z873,Z873⟩,⟨(R u65 Z1704 65),Z7597,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2635 u179 179),Z4371⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5018,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z6194 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z1973 u118 118),Z3018⟩,⟨⟨(R u76 Z576 76),Z5380,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,(R Z6922 u28 28),Z1358,Z1358⟩,Z2187,Z3417⟩,⟨⟨(R u7 Z720 7),(R Z5522 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,(R Z7253 u28 28),Z1555,Z1555⟩,(R u112 Z2490 112),Z3756⟩,⟨⟨(R Z938 u20 20),(R Z5699 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7742 u28 28),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2677,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5220,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,Z6418,Z1177,Z1177⟩,(R u71 Z2010 71),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z621,Z5423,Z621,Z621⟩,⟨(R u84 Z1422 84),(R Z6969 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2268 u12 12) u48 48),Z3471⟩,⟨⟨Z772,Z5575,Z772,Z772⟩,⟨(R Z1602 u127 127),(R Z7448 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2535 121),Z4191⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z5745,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1803,(R Z7774 u116 116),Z1803,Z1803⟩,(R u63 Z2833 63),(R Z4613 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27664 ok27664)
