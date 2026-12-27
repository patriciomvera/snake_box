import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20447 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704965174) (lf 155653) (lf 155653)) (node (lf 1351817) (lf 855766398478565398) (lf 1351817) (lf 1351817)) (lf 6375989323) (lf 3473717)) (node (node (lf 3288473613) (lf 8486529206778466173004) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 936857581124190278) (lf 11879686289) (lf 11879686289)) (lf 15101305051) (lf 128654403534855)) (node (node (lf 48930482233353) (lf 108861046964236) (lf 48930482233353) (lf 48930482233353)) (lf 1432179319744348190) (lf 127008828350631) (lf 105563317338136)) (node (node (lf 35736342732825) (lf 7674737322161552801800) (lf 35736342732825) (lf 35736342732825)) (lf 40136939708425) (lf 16510632114) (lf 100067101294636))) (node (node (node (lf 73735) (lf 15302344804) (lf 73735) (lf 73735)) (node (lf 1053944578930204834) (lf 747685504979615776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 62127843418185) (lf 3178833)) (node (node (lf 7674638256168252833928) (lf 128658297274470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 14967070927) (lf 1116998269764829248)) (node (node (lf 120409073885339) (lf 6493884492663606050824) (lf 120409073885339) (lf 120409073885339)) (lf 12953575585) (lf 62129454227529) (lf 1053968766843273240)) (node (node (lf 8265006124671624773784) (lf 6125039685380314759180) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 57730333745161) (lf 17248952545) (lf 9150593961442522431532))) (node (node (node (lf 352267) (lf 123158187999296) (lf 352267) (lf 352267)) (node (lf 96768634470540) (lf 1071944679627096096) (lf 96768634470540) (lf 96768634470540)) (lf 132506252353681) (lf 3457393)) (node (node (lf 29138736029701) (lf 9150666047623862812768) (lf 29138736029701) (lf 29138736029701)) (lf 170427993604118) (lf 1153045214564941984) (lf 15301640199)) (node (node (lf 1279038238836817932) (lf 8781325793804024987656) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1613893) (lf 132507192090855) (lf 119859250954268)) (node (node (lf 55528894275619) (lf 7305793435686459179020) (lf 55528894275619) (lf 55528894275619)) (lf 120410282221763) (lf 3195149) (lf 128655344173108))) (node (node (node (lf 253969) (lf 8855464086054305038408) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 891809490222497840) (lf 16040452263) (lf 16040452263)) (lf 14899789974) (lf 1026904284635267083)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (lf 2040001) (lf 195720049893412) (lf 7084324427007554584600)) (node (node (lf 2080595991) (lf 738665111585325064) (lf 2080595991) (lf 2080595991)) (lf 56630151028807) (lf 62129454063665) (lf 8855464061865049227292)) (node (node (lf 10846928735012479320070) (lf 891794095985967124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1495239061920055308) (lf 3391773) (lf 8855464075059188760628)))) (node (node (node (node (lf 1204359) (lf 13423296584) (lf 1204359) (lf 1204359)) (node (lf 1342097980609806346) (lf 891795195497594902) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 14027448523) (lf 3162431)) (node (node (lf 5436088337) (lf 1053968770332934220) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 1071965570348154950) (lf 132503030833297) (lf 132503030833297)) (lf 1843421) (lf 11543085067)) (node (node (lf 10268893321) (lf 108861583835156) (lf 10268893321) (lf 10268893321)) (lf 105015911309487) (lf 1108016365720846534) (lf 9150503878454858579992)) (node (node (lf 53330676293657) (lf 936823495189987336) (lf 53330676293657) (lf 53330676293657)) (lf 57730333745223) (lf 16577781943) (lf 981890283426283564))) (node (node (node (lf 1122439) (lf 1917114) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 792721502327144480) (lf 26941055131661) (lf 26941055131661)) (lf 123709085573325) (lf 3514795)) (node (node (lf 1812127763) (lf 16107913328) (lf 1812127763) (lf 1812127763)) (lf 20669964308) (lf 1585320401457315920) (lf 1026932871938015243)) (node (node (lf 837756402579759250) (lf 5903624711100845686792) (lf 837756402579759250) (lf 837756402579759250)) (lf 17248559281) (lf 131407411962059) (lf 15704719384)) (node (node (lf 2617548835) (lf 738667311682322444) (lf 2617548835) (lf 2617548835)) (lf 114912455598217) (lf 3227907) (lf 125355869110316))) (node (node (node (lf 42334217805837) (lf 15705047104) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 792723700276658212) (lf 3288719399) (lf 3288719399)) (lf 8855446076609906966672) (lf 3408249)) (node (node (lf 99516339626131) (lf 8855473108646722584676) (lf 99516339626131) (lf 99516339626131)) (lf 16577454263) (lf 15504023779) (lf 15436144742)) (node (node (lf 86322065875085) (lf 6125039683181291503624) (lf 86322065875085) (lf 86322065875085)) (lf 55530505150469) (lf 132507192058031) (lf 1053947876390469660)) (node (node (lf 12148056227) (lf 8781541968785162420236) (lf 12148056227) (lf 12148056227)) (lf 129207314800843) (lf 3244303) (lf 105565196386356))) (node (node (node (lf 1433745) (lf 9150620998433449492552) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 7453376426261984362564) (lf 35737416605713) (lf 35737416605713)) (lf 66526963769417) (lf 1116976279532273688)) (node (node (lf 10671546515) (lf 16644915320) (lf 10671546515) (lf 10671546515)) (lf 105015911276699) (lf 125909316706469) (lf 9150359763266782461976)) (node (node (lf 6375858207) (lf 6494019600652427411464) (lf 6375858207) (lf 6375858207)) (lf 127007083520195) (lf 141303419363537) (lf 8855473069064303984668)) (node (node (lf 15503515811) (lf 6125039690877872898070) (lf 15503515811) (lf 15503515811)) (lf 112713566560397) (lf 3309863) (lf 9150620987438333214772)))) (node (node (node (node (lf 1597587) (lf 15705260218) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 1071939182068957206) (lf 129204227498147) (lf 129204227498147)) (lf 13893198023) (lf 3522881)) (node (node (lf 11879456909) (lf 15705145420) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320592) (lf 1810589) (lf 1116991672695062580)) (node (node (lf 720660063086346376) (lf 13959364688) (lf 720660063086346376) (lf 720660063086346376)) (lf 864796144299262110) (lf 1108016365720617126) (lf 1053965468308340760)) (node (node (lf 123705863954589) (lf 7305577262904345001996) (lf 123705863954589) (lf 123705863954589)) (lf 57729796874309) (lf 25233924200) (lf 8265042159511796252716))) (node (node (node (lf 9739988966106397196292) (lf 109964048269376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351104630041640972) (lf 7305793446681575456800) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 132506252353743) (lf 3506533)) (node (node (lf 10403111059) (lf 9150612004428334268512) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 123710025212113) (lf 1785867)) (node (node (lf 981886983952621714) (lf 666607518621007880) (lf 981886983952621714) (lf 981886983952621714)) (lf 5033746499) (lf 130857656139978) (lf 7084324429206577840156)) (node (node (lf 15235063971) (lf 747674510937079820) (lf 15235063971) (lf 15235063971)) (lf 110514207752328) (lf 3449251) (lf 15704883244))) (node (node (node (lf 95118293082253) (lf 112163608428616) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 7305793449980110340134) (lf 7449600047) (lf 7449600047)) (lf 1802436) (lf 3506553)) (node (node (lf 12147957909) (lf 1117021365750136932) (lf 12147957909) (lf 12147957909)) (lf 1499317) (lf 15772475619) (lf 16107044875)) (node (node (lf 990879889489084564) (lf 7305631303900850290696) (lf 990879889489084564) (lf 990879889489084564)) (lf 13758931139) (lf 1080995317913796782) (lf 128657491460124)) (node (node (lf 12148121765) (lf 6493929535256949604372) (lf 12148121765) (lf 12148121765)) (lf 1053962173398221003) (lf 3162391) (lf 112162266251316))) (node (node (node (lf 1695879) (lf 15705112648) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 8781541999571487998020) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 122610379350219) (lf 1116978478555529244)) (node (node (lf 1253401) (lf 108860778528776) (lf 1253401) (lf 1253401)) (lf 104466155454618) (lf 15369535652) (lf 98966247473176)) (node (node (lf 14966595743) (lf 792708308187611144) (lf 14966595743) (lf 14966595743)) (lf 13893165251) (lf 140753663541456) (lf 1117021360918298652)) (node (node (lf 127005875298467) (lf 8781370837496880168982) (lf 127005875298467) (lf 127005875298467)) (lf 121509793800333) (lf 3457325) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 1117015865373425760) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 738678305724858400) (lf 129205167055019) (lf 129205167055019)) (lf 16040714439) (lf 3195211)) (node (node (lf 14026940553) (lf 128657894621280) (lf 14026940553) (lf 14026940553)) (lf 12148170899) (lf 123710025195727) (lf 125356808634379)) (node (node (lf 102815008792731) (lf 5682227753418909384712) (lf 102815008792731) (lf 102815008792731)) (lf 35738356162593) (lf 66528037642343) (lf 1053967667331629080)) (node (node (lf 123705863938193) (lf 7305586270103599759372) (lf 123705863938193) (lf 123705863938193)) (lf 57729259970569) (lf 2105565) (lf 1008926174841929772))) (node (node (node (lf 13490135177) (lf 14631305280) (lf 13490135177) (lf 13490135177)) (node (lf 95119232770189) (lf 891800694129475616) (lf 95119232770189) (lf 95119232770189)) (lf 132505178579089) (lf 3211631)) (node (node (lf 1220629) (lf 9150621011627589025888) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 123709890896033) (lf 15033171979)) (node (node (lf 15944730714125) (lf 7010438362724686807048) (lf 15944730714125) (lf 15944730714125)) (lf 13624729795) (lf 1071985919098699946) (lf 94568469331996)) (node (node (lf 12013887651) (lf 765688909446594572) (lf 12013887651) (lf 12013887651)) (lf 12175202411205714526218) (lf 3211529) (lf 981884786404933684))) (node (node (node (lf 94568470151309) (lf 9150593976835685220424) (lf 94568470151309) (lf 94568470151309)) (node (lf 11745452199) (lf 792726998811541546) (lf 11745452199) (lf 11745452199)) (lf 14765555860) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 136354743648356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1581237) (lf 15772442787) (lf 8412417942723020161048)) (node (node (lf 2214846491) (lf 8781370829800298774536) (lf 2214846491) (lf 2214846491)) (lf 125907840344261) (lf 1974385) (lf 9150593952646429409308)) (node (node (lf 1026919682631049378) (lf 6493974571253223391252) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 42336231399437) (lf 3162395) (lf 14631206964))) (node (node (node (lf 927837191354318982) (lf 128657491853388) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12953460911) (lf 107759119564868) (lf 12953460911) (lf 12953460911)) (lf 122060556427466) (lf 918828887084204043)) (node (node (lf 18143619768329) (lf 90169349013516) (lf 18143619768329) (lf 18143619768329)) (lf 1564735) (lf 57731273252903) (lf 12483493912)) (node (node (lf 12819095703) (lf 7305793433487435923464) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 140753663295664) (lf 136349911810076)) (node (node (lf 1450151) (lf 738672809240461334) (lf 1450151) (lf 1450151)) (lf 990906280989720716) (lf 3244337) (lf 8412634131997808754742))))) (node (node (node (node (node (lf 286725) (lf 119859653853248) (lf 286725) (lf 286725)) (node (lf 1450121) (lf 855766399552307222) (lf 1450121) (lf 1450121)) (lf 7449731147) (lf 3522869)) (node (node (lf 2214731785) (lf 8855464088253328293964) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 999907975236354118) (lf 16174686381) (lf 16174686381)) (lf 1810651) (lf 1080958476085461003)) (node (node (lf 88520954929301) (lf 114358605185036) (lf 88520954929301) (lf 88520954929301)) (lf 106115691405495) (lf 135805726941383) (lf 8412616101106624823320)) (node (node (lf 53328528777241) (lf 891787498916200456) (lf 53328528777241) (lf 53328528777241)) (lf 48933703852103) (lf 16712130791) (lf 119859251085356))) (node (node (node (lf 188423) (lf 128658297012326) (lf 188423) (lf 188423)) (node (lf 1053944579064422562) (lf 747685506053357600) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 62128917192781) (lf 3318163)) (node (node (lf 1204243) (lf 15436824678) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14967070879) (lf 12885426187)) (node (node (lf 102815008776339) (lf 7305541231908302716936) (lf 102815008776339) (lf 102815008776339)) (lf 17248559295) (lf 66527500738633) (lf 8855473066865280729112)) (node (node (lf 8265006124671624773776) (lf 7305631306099873546252) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 99135754527527676485877828) (lf 17248952513) (lf 123156845821996))) (node (node (node (lf 614411) (lf 1053967670015983680) (lf 614411) (lf 614411)) (node (lf 95119165653132) (lf 1071944679627227168) (lf 95119165653132) (lf 95119165653132)) (lf 8855446076609906966728) (lf 3482023)) (node (node (lf 10182728842672787832836) (lf 131956428636256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388631) (lf 9445746397716005126304) (lf 15301927012)) (node (node (lf 1279039888305586188) (lf 5903651732698609958920) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 55530236715075) (lf 132507192090831) (lf 1008908581582143516)) (node (node (lf 55528894341157) (lf 7453376395475658784780) (lf 55528894341157) (lf 55528894341157)) (lf 129206375243971) (lf 3244301) (lf 12483723316))) (node (node (node (lf 81605370723245044590002182) (lf 9150611991234194735176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 936845486496284720) (lf 16040583343) (lf 16040583343)) (lf 16510599318) (lf 1035911486239457304)) (node (node (lf 10268893331) (lf 136354877866086) (lf 10268893331) (lf 10268893331)) (lf 2039961) (lf 1603338648727093284) (lf 8264916047727113371672)) (node (node (lf 4228112411) (lf 738665112659066888) (lf 4228112411) (lf 4228112411)) (lf 12027736546106338197510) (lf 1657386792662138960) (lf 9150611967044938924060)) (node (node (lf 10847144907794593103878) (lf 891794097059708948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724082885) (lf 3440925) (lf 9150611980239078457396)))) (node (node (node (node (lf 1335431) (lf 128656552181836) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 8191246163922941165590) (lf 102816082665643) (lf 102816082665643)) (lf 14027448519) (lf 3309887)) (node (node (lf 5436219409) (lf 8855473095452583051340) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 114356189331536) (lf 16174817457) (lf 16174817457)) (lf 15101305037) (lf 102266661404683)) (node (node (lf 88520954912905) (lf 108862389141536) (lf 88520954912905) (lf 88520954912905)) (lf 105015911309471) (lf 1108016365720846502) (lf 112160387203096)) (node (node (lf 87046200935750735069642768) (lf 936823496263729160) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 48933166964745) (lf 2023607) (lf 8265006130714777223212))) (node (node (node (lf 1237127) (lf 1117024661466447984) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 8781442900588476366880) (lf 24741897609229) (lf 24741897609229)) (lf 132505178595533) (lf 3391845)) (node (node (lf 10134659219) (lf 16644784248) (lf 10134659219) (lf 10134659219)) (lf 169328347742228) (lf 1585320401457315872) (lf 13690830859)) (node (node (lf 981871590655615122) (lf 6493920521460625080328) (lf 981871590655615122) (lf 981871590655615122)) (lf 17248559265) (lf 131407411962027) (lf 9150666008041444212760)) (node (node (lf 11208532131) (lf 6272640659568023879692) (lf 11208532131) (lf 11208532131)) (lf 114362699792580) (lf 3260675) (lf 1053968768185450540))) (node (node (node (lf 80999653353768227677749252) (lf 131954281152576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 792723701350400036) (lf 4228259887) (lf 4228259887)) (lf 8855446076609906933904) (lf 3424633)) (node (node (lf 10537312403) (lf 9150621013826612281444) (lf 10537312403) (lf 10537312403)) (lf 12282290327) (lf 15772459235) (lf 15435874315)) (node (node (lf 121506572230797) (lf 6493974564656153624584) (lf 121506572230797) (lf 121506572230797)) (lf 112713432342723) (lf 131407411994831) (lf 9150449837458353291292)) (node (node (lf 15369281699) (lf 909804097522712588) (lf 15369281699) (lf 15369281699)) (lf 129207314768067) (lf 3293455) (lf 7527172400960118521908))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 7674737355146901635140) (lf 62126769446957) (lf 62126769446957)) (lf 53332287234073) (lf 774704900767711243)) (node (node (lf 12282159251) (lf 136355548954736) (lf 12282159251) (lf 12282159251)) (lf 105015911211163) (lf 15369781444) (lf 94568200896536)) (node (node (lf 10805829787) (lf 7305676339897124077576) (lf 10805829787) (lf 10805829787)) (lf 13893181639) (lf 141303419363505) (lf 9150620974244193681436)) (node (node (lf 12282355879) (lf 6493974572352735019030) (lf 12282355879) (lf 12282355879)) (lf 121510062301381) (lf 3162411) (lf 126455917625396)))) (node (node (node (node (lf 1597603) (lf 136354073100408) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 7305631313796454940698) (lf 129205167038635) (lf 129205167038635)) (lf 14966972619) (lf 3547567)) (node (node (lf 14026940557) (lf 9150666036628746534988) (lf 14026940557) (lf 14026940557)) (lf 12282405043) (lf 14832738461) (lf 12080021515)) (node (node (lf 1269787) (lf 13959495760) (lf 1269787) (lf 1269787)) (lf 864796144030826654) (lf 62129454243941) (lf 9150593950447406153752)) (node (node (lf 88521223381137) (lf 6051207673089068548108) (lf 88521223381137) (lf 88521223381137)) (lf 44535120437257) (lf 25233924184) (lf 9150485875051465343020))) (node (node (node (lf 9740205138888510980100) (lf 1053954475876253760) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510409228) (lf 882793494874718240) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 132505178579145) (lf 3539301)) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (lf 12148056213) (lf 141302345490641) (lf 1026943867054456843)) (node (node (lf 1286173) (lf 5903633718300100444168) (lf 1286173) (lf 1286173)) (lf 13356277955) (lf 130857656139946) (lf 981879287236100124)) (node (node (lf 11476983971) (lf 8781397853597086302220) (lf 11476983971) (lf 11476983971)) (lf 114362699792520) (lf 3482023) (lf 9150666019036560490540))) (node (node (node (lf 112710479126669) (lf 128657491820616) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 891803991590617126) (lf 11879702699) (lf 11879702699)) (lf 1802388) (lf 3539321)) (node (node (lf 12147990677) (lf 15705342052) (lf 12147990677) (lf 12147990677)) (lf 1581239) (lf 15504007363) (lf 16644104312)) (node (node (lf 990879889489084556) (lf 7674566185375712411656) (lf 990879889489084556) (lf 990879889489084556)) (lf 125907840311491) (lf 1080995317913600174) (lf 14631010332)) (node (node (lf 15369347237) (lf 675621314945531924) (lf 15369347237) (lf 15369347237)) (lf 1053962173263995074) (lf 3211543) (lf 1008926175378800692))) (node (node (node (lf 1433759) (lf 9150666034429723279432) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 936856480538820676) (lf 11879702701) (lf 11879702701)) (lf 122610379350171) (lf 10469212171)) (node (node (lf 18143619768341) (lf 81373255860236) (lf 18143619768341) (lf 18143619768341)) (lf 104466155389082) (lf 1892455) (lf 8412535036313332006936)) (node (node (lf 10671579287) (lf 7305766411889671651336) (lf 10671579287) (lf 10671579287)) (lf 15503777987) (lf 140753663541424) (lf 15704752156)) (node (node (lf 8486322024707295297670) (lf 6272631657866327261206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 990906280989769924) (lf 3506477) (lf 136351522422836)))) (node (node (node (node (lf 2483101701) (lf 15033909344) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 738678306798600224) (lf 129205167022243) (lf 129205167022243)) (lf 16040845519) (lf 3391821)) (node (node (lf 11879587985) (lf 15034171488) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 123710025195679) (lf 1523719)) (node (node (lf 120407194837147) (lf 5903588682303826657288) (lf 120407194837147) (lf 120407194837147)) (lf 175926223028272) (lf 62129454243913) (lf 8855464059666025971736)) (node (node (lf 123708011454621) (lf 6272586616372495335436) (lf 123708011454621) (lf 123708011454621)) (lf 57730333810761) (lf 2097372) (lf 128657491591212))) (node (node (node (lf 900803498022609030) (lf 8412724209487914467392) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 936836690403262496) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353737) (lf 3244399)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036613654) (lf 141302345375905) (lf 1035953267681312868)) (node (node (lf 18143888187405) (lf 7305586267904576503816) (lf 18143888187405) (lf 18143888187405)) (lf 15235342531) (lf 1957999) (lf 981883685282676764)) (node (node (lf 15235113123) (lf 7305703363693911605260) (lf 15235113123) (lf 15235113123)) (lf 113813212455107) (lf 3227913) (lf 8412535051706494795828))) (node (node (node (lf 112160656195725) (lf 123158724870216) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819226795) (lf 792726999885283370) (lf 12819226795) (lf 12819226795)) (lf 16577716423) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 1080992568865325158) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482905) (lf 8634112179769926238370) (lf 1053928084912439320)) (node (node (lf 2214846487) (lf 6272631650169745866760) (lf 2214846487) (lf 2214846487)) (lf 15369576645) (lf 62129856913489) (lf 123155772080156)) (node (node (lf 1368103) (lf 7305631310497920057364) (lf 1368103) (lf 1368103)) (lf 44535388872717) (lf 3195163) (lf 9150593965840568942644))) (node (node (node (lf 1187857) (lf 14631403596) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 909835982286176326) (lf 16174686383) (lf 16174686383)) (lf 122060556427418) (lf 119858310512651)) (node (node (lf 48930482233367) (lf 91268860657676) (lf 48930482233367) (lf 48930482233367)) (lf 35738356211759) (lf 61029808136231) (lf 8412580072309605793816)) (node (node (lf 14966579351) (lf 7674728314962298044424) (lf 14966579351) (lf 14966579351)) (lf 44535120453701) (lf 2023651) (lf 981883686356418604)) (node (node (lf 1368201) (lf 7305658333195195957270) (lf 1368201) (lf 1368201)) (lf 6376005711) (lf 3309873) (lf 8412724203990356328502))))) (node (node (node (node (node (lf 286739) (lf 128655746875456) (lf 286739) (lf 286739)) (node (lf 96768164659336) (lf 7305793441184017317910) (lf 96768164659336) (lf 96768164659336)) (lf 7449731143) (lf 3359031)) (node (node (lf 3288473609) (lf 9150611993433217990732) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 108858631192646) (lf 106114751766673) (lf 106114751766673)) (lf 14832853197) (lf 1116987274648551468)) (node (node (lf 84122774184073) (lf 9396092940) (lf 84122774184073) (lf 84122774184073)) (lf 106115691405487) (lf 131407143297191) (lf 1053952274168610840)) (node (node (lf 53330676293661) (lf 891787499989942280) (lf 53330676293661) (lf 53330676293661)) (lf 57729796874311) (lf 2040055) (lf 128655344107564))) (node (node (node (lf 319495) (lf 15436562534) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7674638256163890004000) (lf 1417261) (lf 1417261)) (lf 62128917192777) (lf 3440993)) (node (node (lf 1543675923) (lf 136355147104376) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 1008928926708908190) (lf 128656283328584)) (node (node (lf 120409073901723) (lf 630578720528236552) (lf 120409073901723) (lf 120409073901723)) (lf 141300197744817) (lf 66528037642313) (lf 126454038577176)) (node (node (lf 8265006124671624741008) (lf 7674566187574735667212) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 114912455614661) (lf 17248821441) (lf 1053967668673806380))) (node (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 765702102512386084) (lf 96768634421388) (lf 96768634421388)) (lf 8265082710607389065360) (lf 3252619)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 12819292327) (lf 1153045214564843680) (lf 15301640203)) (node (node (lf 88521223397525) (lf 7305604282303086018568) (lf 88521223397525) (lf 88521223397525)) (lf 55530505150531) (lf 132507192090799) (lf 12483526684)) (node (node (lf 55528894275589) (lf 891789697939456012) (lf 55528894275589) (lf 55528894275589)) (lf 129207314784459) (lf 3162383) (lf 981890283963154484))) (node (node (node (lf 1187975) (lf 125357748158536) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 891817185730150462) (lf 1450033) (lf 1450033)) (lf 16510402710) (lf 128653062103064)) (node (node (lf 10671562903) (lf 1117024664687673456) (lf 10671562903) (lf 10671562903)) (lf 1116998272919437464) (lf 195719848296484) (lf 1053936881005592600)) (node (node (lf 4228112407) (lf 7305658325498614562824) (lf 4228112407) (lf 4228112407)) (lf 113812943986883) (lf 1657386792662138928) (lf 125354795368476)) (node (node (lf 11745419427) (lf 81370840498196) (lf 11745419427) (lf 11745419427)) (lf 114912724082829) (lf 3473693) (lf 125356405981236)))) (node (node (node (node (lf 1597575) (lf 13691732044) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 891795196571336726) (lf 129204361732267) (lf 129204361732267)) (lf 14966989007) (lf 3408193)) (node (node (lf 9731940489) (lf 9150621000632472748108) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 122052770775128) (lf 16174686353) (lf 16174686353)) (lf 15101304989) (lf 1026919677798285323)) (node (node (lf 10805780629) (lf 10738139168) (lf 10805780629) (lf 10805780629)) (lf 864796144299327662) (lf 1071983720075411622) (lf 14630977560)) (node (node (lf 88521357631641) (lf 74773770731528) (lf 88521357631641) (lf 88521357631641)) (lf 57729259986953) (lf 2039929) (lf 1053947877464211500))) (node (node (node (lf 1368199) (lf 16107651184) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 855771896036704288) (lf 26941055082509) (lf 26941055082509)) (lf 123709085573321) (lf 3424613)) (node (node (lf 10403094675) (lf 8486529217773582450784) (lf 10403094675) (lf 10403094675)) (lf 169328347742228) (lf 1585320401457250336) (lf 125358956118027)) (node (node (lf 981886983952629915) (lf 7305577260705321746440) (lf 981886983952629915) (lf 981886983952629915)) (lf 141300197630113) (lf 131407411765419) (lf 131951596797976)) (node (node (lf 11476967587) (lf 7305658327697637818380) (lf 11476967587) (lf 11476967587)) (lf 936859236700815496) (lf 3293443) (lf 9150620983040286703660))) (node (node (node (lf 81000833945388945089052676) (lf 136352327729216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 891802892078989348) (lf 7449485359) (lf 7449485359)) (lf 8855446076609772716176) (lf 3449251)) (node (node (lf 12147925139) (lf 126459138850916) (lf 12147925139) (lf 12147925139)) (lf 9076653868811560468630) (lf 15369789635) (lf 136355146424440)) (node (node (lf 88521223348365) (lf 7010483398720960593928) (lf 88521223348365) (lf 88521223348365)) (lf 13490495683) (lf 131407411994799) (lf 105563585773596)) (node (node (lf 125905692565667) (lf 936825695286984716) (lf 125905692565667) (lf 125905692565667)) (lf 981897982156300482) (lf 3178773) (lf 8855337974269622157364))) (node (node (node (lf 1302663) (lf 1080992566852059208) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 891820484265033796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526963769369) (lf 810733698323546123)) (node (node (lf 12282224791) (lf 76974940848136) (lf 12282224791) (lf 12282224791)) (lf 102816351084699) (lf 15369781412) (lf 981883685014241304)) (node (node (lf 10805829783) (lf 7305703361494888349704) (lf 10805829783) (lf 10805829783)) (lf 127007486189767) (lf 132507191877809) (lf 126454307012636)) (node (node (lf 15503581351) (lf 7010483406417541988374) (lf 15503581351) (lf 15503581351)) (lf 114912724033677) (lf 3391789) (lf 15704948788)))) (node (node (node (node (lf 106663500726406) (lf 1786042) (lf 106663500726406) (lf 106663500726406)) (node (lf 102816082649251) (lf 7674566195271317061658) (lf 102816082649251) (lf 102816082649251)) (lf 16040714443) (lf 3211591)) (node (node (lf 10805715081) (lf 131955086458956) (lf 10805715081) (lf 10805715081)) (lf 12550840499) (lf 1826911) (lf 12214255623)) (node (node (lf 10404098780955983101962) (lf 852056) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 860289795624386718) (lf 66527500755045) (lf 123155503644696)) (node (node (lf 123705863938201) (lf 6272568601973985820684) (lf 123705863938201) (lf 123705863938201)) (lf 57730333745221) (lf 206716307046488) (lf 109962706092076))) (node (node (node (lf 9740205143287027277830) (lf 112163071557696) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 7674737335355692335136) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353741) (lf 3457383)) (node (node (lf 12013756563) (lf 1053968771675111520) (lf 12013756563) (lf 12013756563)) (lf 99517749035156) (lf 123710025113761) (lf 1080987063388209163)) (node (node (lf 18143888236565) (lf 6051207670890045292552) (lf 18143888236565) (lf 18143888236565)) (lf 13624713411) (lf 130857655943338) (lf 8264916049926136627228)) (node (node (lf 12013854883) (lf 7305676342096147333132) (lf 12013854883) (lf 12013854883)) (lf 114362699776136) (lf 3547567) (lf 131952938975276))) (node (node (node (lf 112711552868493) (lf 14631370824) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 891803992664358950) (lf 12819243183) (lf 12819243183)) (lf 1605780) (lf 3187075)) (node (node (lf 810733705035423890) (lf 9150666049822886068324) (lf 810733705035423890) (lf 810733705035423890)) (lf 1499289) (lf 15504007331) (lf 16643981323)) (node (node (lf 990878240020267148) (lf 720650713075810312) (lf 990878240020267148) (lf 990878240020267148)) (lf 15369543875) (lf 1080995317645164718) (lf 8412724189696705167388)) (node (node (lf 15369412773) (lf 7305604288900155785236) (lf 15369412773) (lf 15369412773)) (lf 1053962173398212802) (lf 3227927) (lf 128657491656756))) (node (node (node (lf 1695903) (lf 131954818023496) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 936856481612562500) (lf 106114751783085) (lf 106114751783085)) (lf 121510733373595) (lf 810742494416699403)) (node (node (lf 13745439023113) (lf 84671790792716) (lf 13745439023113) (lf 13745439023113)) (lf 102816283967642) (lf 61029942616135) (lf 119859250921496)) (node (node (lf 12819095707) (lf 855758701897170952) (lf 12819095707) (lf 12819095707)) (lf 15503843527) (lf 132507124760752) (lf 9150666010240467468316)) (node (node (lf 11879637157) (lf 6493992586751244533782) (lf 11879637157) (lf 11879637157)) (lf 990906280989769868) (lf 3522861) (lf 1026922981836488758)))) (node (node (node (node (lf 1409392645) (lf 128658162794596) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654370) (lf 7231871362397781671968) (lf 837765199746654370) (lf 837765199746654370)) (lf 1712209) (lf 3457357)) (node (node (lf 14027071633) (lf 128658163056740) (lf 14027071633) (lf 14027071633)) (lf 12282388643) (lf 15101321423) (lf 1523723)) (node (node (lf 102814874558611) (lf 6051162634893771505672) (lf 102814874558611) (lf 102814874558611)) (lf 175926223028256) (lf 66527500755017) (lf 9150611964845915668504)) (node (node (lf 7084274890716363292816) (lf 7305604284502109274124) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 48933703852041) (lf 17249018097) (lf 14631141420))) (node (node (node (lf 106507) (lf 1053965470992695360) (lf 106507) (lf 106507)) (node (lf 96768634470564) (lf 8781587015776552484896) (lf 96768634470564) (lf 96768634470564)) (lf 123709085524113) (lf 3285391)) (node (node (lf 29139004465171) (lf 1117021365481701472) (lf 29139004465171) (lf 29139004465171)) (lf 170428463505446) (lf 1153045214564942032) (lf 1080989262411497483)) (node (node (lf 1279039888305635348) (lf 675614716802023432) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 15235375299) (lf 1648379043718479918) (lf 98966515908636)) (node (node (lf 8338730055520019054755) (lf 792710506137124876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 120410416455883) (lf 3293449) (lf 100067638165556))) (node (node (node (lf 112161729937549) (lf 8486529204579442917448) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040452267) (lf 936842187961401386) (lf 16040452267) (lf 16040452267)) (lf 14966907031) (lf 702645113813434392)) (node (node (lf 10256632912558071889926) (lf 15705358438) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 2039989) (lf 1876069) (lf 9150287705672744402968)) (node (node (lf 4228128799) (lf 6493992579054663139336) (lf 4228128799) (lf 4228128799)) (lf 15369609413) (lf 62129856913457) (lf 8486529180390187106332)) (node (node (lf 30239724199971) (lf 7674566191972782178324) (lf 30239724199971) (lf 30239724199971)) (lf 1495239061920104460) (lf 3244315) (lf 123157382692916))) (node (node (node (lf 1140957193) (lf 9150593979034708475980) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 909835983359918150) (lf 132504104607919) (lf 132504104607919)) (lf 999920078253801626) (lf 1008900880973791243)) (node (node (lf 48929945346057) (lf 96766418878476) (lf 48929945346057) (lf 48929945346057)) (lf 35738356211743) (lf 1612349146718330918) (lf 1053947876122034200)) (node (node (lf 14966841503) (lf 882780299661443080) (lf 14966841503) (lf 14966841503)) (lf 48933166964805) (lf 2023603) (lf 98967589650476)) (node (node (lf 1450149) (lf 6494019608349008805910) (lf 1450149) (lf 1450149)) (lf 7449747535) (lf 3391797) (lf 8855464076158700388406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117002671233892424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7674737329858134196246) (lf 1400875) (lf 1400875)) (lf 7449862223) (lf 3522871)) (node (node (lf 3288604689) (lf 125358016593996) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 999907975907491910) (lf 132504104607917) (lf 132504104607917)) (lf 14832853149) (lf 11543085063)) (node (node (lf 10268893333) (lf 130851279847436) (lf 10268893333) (lf 10268893333)) (lf 106115691405471) (lf 135805189808295) (lf 109961363914776)) (node (node (lf 53328528744465) (lf 909801897425715208) (lf 53328528744465) (lf 53328528744465)) (lf 44535120453641) (lf 2023655) (lf 12483657772))) (node (node (node (lf 581639) (lf 131957100331120) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 792721501253402656) (lf 26941055131685) (lf 26941055131685)) (lf 101553901283135817486237712) (lf 3490145)) (node (node (lf 1812111379) (lf 1917146) (lf 1812111379) (lf 1812111379)) (lf 20669964324) (lf 1843297) (lf 13422878792)) (node (node (lf 120409073868947) (lf 5682263782215928414216) (lf 120409073868947) (lf 120409073868947)) (lf 12953460897) (lf 13282196226605860044900) (lf 1117021360649863192)) (node (node (lf 8265006124671490523280) (lf 738667310608580620) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 110514274869385) (lf 1157561459784024256) (lf 9150611975841031946284))) (node (node (node (lf 42333143965709) (lf 126456722931776) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719403) (lf 765702103586127908) (lf 3288719403) (lf 3288719403)) (lf 8855378520966094717072) (lf 3375481)) (node (node (lf 10268876947) (lf 1053968771943546980) (lf 10268876947) (lf 10268876947)) (lf 12819292311) (lf 1153045214430625952) (lf 1117019160485757030)) (node (node (lf 88521223397517) (lf 6051252706886319079432) (lf 88521223397517) (lf 88521223397517)) (lf 55530505183301) (lf 132507192058063) (lf 8412580074508629049372)) (node (node (lf 11611185315) (lf 891789699013197836) (lf 11611185315) (lf 11611185315)) (lf 129206509461699) (lf 3211535) (lf 8855301945472603127860))) (node (node (node (lf 1302673) (lf 8855473093253559795784) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 891817186803892286) (lf 35737416622125) (lf 35737416622125)) (lf 135254830006422) (lf 1080947480969019403)) (node (node (lf 12282175639) (lf 16108044400) (lf 12282175639) (lf 12282175639)) (lf 105015911276715) (lf 1603338648727093284) (lf 8855211858086892765208)) (node (node (lf 6375596055) (lf 747672310840082440) (lf 6375596055) (lf 6375596055)) (lf 13490512067) (lf 1657386792259289136) (lf 1053968767111708700)) (node (node (lf 12282290339) (lf 6051252714582900473878) (lf 12282290339) (lf 12282290339)) (lf 121509793849541) (lf 3244321) (lf 8855473082258443518004)))) (node (node (node (node (lf 1335443) (lf 123159933567072) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 82470352125974) (lf 102815948431523) (lf 102815948431523)) (lf 16040730831) (lf 3440961)) (node (node (lf 10805715085) (lf 126457528238156) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 130849266532440) (lf 132504104607889) (lf 132504104607889)) (lf 1810637) (lf 1080962874132037643)) (node (node (lf 10268876937) (lf 10738270240) (lf 10268876937) (lf 10268876937)) (lf 864796144299327646) (lf 1108012517094375590) (lf 8412724187497681911832)) (node (node (lf 106113677910173) (lf 1071931485487562760) (lf 106113677910173) (lf 106113677910173)) (lf 48933703852101) (lf 206716307046488) (lf 105564659515436))) (node (node (node (lf 1630343) (lf 16644522104) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 855771897110446112) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 132505178595529) (lf 3457381)) (node (node (lf 12013707411) (lf 8855464099248444571744) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 1585320401054597152) (lf 1785863)) (node (node (lf 981886983818403986) (lf 666607517547266056) (lf 981886983818403986) (lf 981886983818403986)) (lf 1153027620231053472) (lf 129207851638955) (lf 136349643374616)) (node (node (lf 12013838499) (lf 7453232280287582666764) (lf 12013838499) (lf 12013838499)) (lf 936859236700815496) (lf 3318163) (lf 126455380754476))) (node (node (node (lf 81000834017446539126980612) (lf 9150503904843137646664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 7010528451209908797478) (lf 7449468967) (lf 7449468967)) (lf 14832672917) (lf 3473785)) (node (node (lf 10537345173) (lf 1080992568731107428) (lf 10537345173) (lf 10537345173)) (lf 12953510069) (lf 15369789603) (lf 1916939)) (node (node (lf 121506572181645) (lf 7231844327605877866504) (lf 121506572181645) (lf 121506572181645)) (lf 125907571876035) (lf 1080995317913796814) (lf 109961632350236)) (node (node (lf 125906229436579) (lf 1071933684510949388) (lf 125906229436579) (lf 125906229436579)) (lf 1053955576194228418) (lf 3227925) (lf 8855355988668131672116))) (node (node (node (lf 1433735) (lf 1117021363871088712) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 891820485338775620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526426767385) (lf 1026906483658555403)) (node (node (lf 6715326495144419672198) (lf 81372987424776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466155454634) (lf 125909249589412) (lf 9150395792063801491480)) (node (node (lf 12819112095) (lf 792708307113869320) (lf 12819112095) (lf 12819112095)) (lf 15503794375) (lf 141303419117745) (lf 1080992563899269148)) (node (node (lf 15503646887) (lf 720658410730946582) (lf 15503646887) (lf 15503646887)) (lf 121510062301325) (lf 3440941) (lf 9150666023434607001652)))) (node (node (node (node (lf 872488965) (lf 128657894359136) (lf 872488965) (lf 872488965)) (node (lf 129204361715875) (lf 7305793443383040573466) (lf 129204361715875) (lf 129204361715875)) (lf 14966972615) (lf 3457353)) (node (node (lf 11879456905) (lf 136353133035596) (lf 11879456905) (lf 11879456905)) (lf 12148170915) (lf 15101321435) (lf 112162668904459)) (node (node (lf 1270031589404983306) (lf 5460866824533992112136) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1581121) (lf 57731273498697) (lf 8486529178191163850776)) (node (node (lf 106113677893777) (lf 6493929530858903093260) (lf 106113677893777) (lf 106113677893777)) (lf 48933166948361) (lf 17181909238) (lf 112161729380396))) (node (node (node (lf 13490069641) (lf 128657491755072) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 891800693055733792) (lf 97318390292621) (lf 97318390292621)) (lf 123709085556881) (lf 3228009)) (node (node (lf 801725406134829203) (lf 8855473106447699329120) (lf 801725406134829203) (lf 801725406134829203)) (lf 1499191) (lf 141302345490593) (lf 15033491552)) (node (node (lf 18143888236557) (lf 6493929528659879837704) (lf 18143888236557) (lf 18143888236557)) (lf 15235326147) (lf 129207784521898) (lf 1053936881274028060)) (node (node (lf 15235080355) (lf 765688908372852748) (lf 15235080355) (lf 15235080355)) (lf 1663051) (lf 3178761) (lf 136350985551916))) (node (node (node (lf 112711552966797) (lf 8412724213885960978504) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 91266445148198) (lf 16040468655) (lf 16040468655)) (lf 14765555860) (lf 3219847)) (node (node (lf 30238650343447) (lf 131956697071716) (lf 30238650343447) (lf 30238650343447)) (lf 2039991) (lf 15772442819) (lf 6346382606463792283672)) (node (node (lf 990879889489035404) (lf 720650714149552136) (lf 990879889489035404) (lf 990879889489035404)) (lf 13758963909) (lf 1076488969238724782) (lf 1053965468576776220)) (node (node (lf 125906229502117) (lf 7674539170375017906196) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 3293463) (lf 1080983769416859700))) (node (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 999906875724726340) (lf 132503030849709) (lf 132503030849709)) (lf 122610245001371) (lf 102266124468235)) (node (node (lf 48929945346069) (lf 87970325725196) (lf 48929945346069) (lf 48929945346069)) (lf 855786745484361882) (lf 61029942616103) (lf 128655343943704)) (node (node (lf 14966579355) (lf 855758702970912776) (lf 14966579355) (lf 14966579355)) (lf 8486430125394151096454) (lf 1153054011731607728) (lf 131951865233436)) (node (node (lf 1368229) (lf 738672808166719510) (lf 1368229) (lf 1368229)) (lf 990904631520952460) (lf 3178801) (lf 8412580088802280210486)))) (node (node (node (node (lf 1105927) (lf 1080989267377651812) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438178) (lf 7453232291282698944544) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 53331750395977) (lf 3490125)) (node (node (lf 14027202705) (lf 15302606948) (lf 14027202705) (lf 14027202705)) (lf 12282388627) (lf 15101321375) (lf 1035933476472012864)) (node (node (lf 120407060603027) (lf 6272523563778688778248) (lf 120407060603027) (lf 120407060603027)) (lf 175926222913568) (lf 66528037642341) (lf 125354526933016)) (node (node (lf 8264866511433774596240) (lf 7674539165976971395084) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 57729796874249) (lf 17249018081) (lf 1053965469650518060))) (node (node (node (lf 221195) (lf 9150593972437638709312) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 87967910264864) (lf 792728653582860428) (lf 792728653582860428)) (lf 132505178546321) (lf 3441009)) (node (node (lf 29139004497941) (lf 15705309280) (lf 29139004497941) (lf 29139004497941)) (lf 170428463505430) (lf 1013431976714698912) (lf 1117018060974129252)) (node (node (lf 1279039888305635340) (lf 675614717875765256) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1017924579749298371) (lf 1648378493358686254) (lf 8412535038512355262492)) (node (node (lf 1351717) (lf 792710507210866700) (lf 1351717) (lf 1351717)) (lf 129206509478091) (lf 3178765) (lf 119859251150900))) (node (node (node (lf 112161730035853) (lf 1053967670552854600) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819226791) (lf 891809489148756016) (lf 12819226791) (lf 12819226791)) (lf 16510599366) (lf 1008889888475185176)) (node (node (lf 10256632915856606773254) (lf 9150666050922397696102) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1581209) (lf 195720049893444) (lf 85772107743256)) (node (node (lf 6375612447) (lf 7305649318299359805448) (lf 6375612447) (lf 6375612447)) (lf 1026932878649893058) (lf 62129856716849) (lf 1053967667600064540)) (node (node (lf 56628540137507) (lf 720657311219318804) (lf 56628540137507) (lf 56628540137507)) (lf 1495237412451287052) (lf 3277083) (lf 8486529193584326639668))) (node (node (node (lf 2214731789) (lf 123158993305676) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 936857580050448454) (lf 12953460909) (lf 12953460909)) (lf 120960977551514) (lf 1026915279751708683)) (node (node (lf 18143619751945) (lf 104463000387596) (lf 18143619751945) (lf 18143619751945)) (lf 1432179870104141854) (lf 131407143526599) (lf 9150449835259330035736)) (node (node (lf 1318945) (lf 882780300735184904) (lf 1318945) (lf 1318945)) (lf 57729259987013) (lf 1859763) (lf 8412535047308448284716)) (node (node (lf 11879620745) (lf 792716004769005590) (lf 11879620745) (lf 11879620745)) (lf 5302214727) (lf 3424565) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p20447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x525cdc41d095d1716090847a84ef09dc2e24199964a0c720c8c199032201e25ccc0d3056908be135822e972f084c2994b95899613b25c9c21305dd2e46021803d07bb108c1ee4b8f807e00f45c6c185027d2c8e206844100f1187612d82eb1645179630e85e48807010c20180629717121423f41a787a20f5419a81a696b702745ad4b8989a214c25c3c48d02ad2e162508478970705cc0588128898b11cc25884a4897f13142cc84be9703041c0774b7f8b0206c400a84cd03b12df60b282b901b12dee240849708f12de6056816b028a04a25bbc077088d2cce26c8b3289ff13fc281858096eb136c2c04b738922166a5b8c25505212dbe19d8580865b0cb42cd4b6d88160dda081c14d02052dae015817900f12da605582b316cf041c06a4b6582f603ba2b5c56b0b352d8e26584ea8207040c0ce4b6187ae01322b7c56f0b352d7e03b844496bb12ec2224b5b896a068a5acc48f0b352d5e188831305360bd25aac30700f12af60be8abc96a715542a984d10a6d2d462a18078969f106c2ee4abd84c62af22f3c4cb0a6d062e2f3818a969b123c2294b4b938613e44e54b49881611125a3c5b71629053e049814f07de016a5a2c3230b352d0e009835e884f018c2134b41801e076259fc1c9002917761318554822b036c2ee81148c6f18dc2e64b3d8362076259dc4190bd70ccc1bb42098b6e17ac1044b3982f22cde05580ee8bb310ec2bc415984c60c42054c0a902b217642df45bb8b7600c2566c33306bd2b1604983ed00b9196601885b70ba2078232ac09d033d193624581a28c8b0cdc2c0464384c60c4a31bc5d101b518d604e84448bb3176408a462d8b160b3206fc0a901bd0d8e562846283c3056c0f0404f807a013a019c39d159900860108032806300840184115807e045208bc03f022d012e01e804a804f009c1b140df8046037a06dc02301b5037601180dc81b3008c06c43b980860ee2026c03d0099082602082088c531934316461b8cb2186a2f6c6590bd9178632c85e08b5319142d446138c8a18da2e7c6450b9d018e32a80628c23184c30846038c26180a2fac6130be9189e31486268c3f18a430f462f8c8618d230ec6430c39185e32186168b5b190c31740078b5a001a2d5c5ab000d16a62d48006966b124432d41f3805a07ca1bbc02f06ed03be01580ee807700a401d4a91805a2a42586c16d0056040c5864b3389ae00522f8c6430be12c560428b148c4711fc252460b8c46182a585c43307e5176632a85d88caf02b400a40e181c202da310c36f08c9186612e855683c700940f1461584f601e22f4c6150cae18622e2c28900f1000615c8000809f005c02744278c42109a2dec43900f1078601080f901b5018e2e28062806b16ec2fc400587da016a001c0210069000601080010c4617a40f0800500062c2a000c0210b7a175c00045dd8baa1772598c2570aad2cbe0d682408b8f171c0314b2d84ae15c2595cb25063d2ca62dd85c2964f09541884b258c96183a255c44d0955192e326864a8b97172c0314b2382ea0c52590c51515312c7e20d84a4963b023402c42c7805605e416380ee8bd719542f545e78bce16ee32285ba962b009458a4b1b80ea0c5258cc2a7162f2bf42c84b15803200c22e0c6570b811906320826e9627024c02c463d810208b413745c98b92018a000c031000203622fdc40900f1175632285d48b5f16bc2fd45d18caa17422efc63d0bbd2c461d2835e8bb7195c2ed4b0f835a088a586c0ab01dd2c2e06c80310ba219542db4b09810e2c12583c5af0bd12c16136864180c617dc32a85c48b67019c0348314861f16cc320430d861e01cc186460786ae16d62478450836f16d430341b5836a06dc2c04add89262b72581c18309552c0602983f895ff14742c74afd8c9217f632c85fc95f7099418d4af9813a068a57bc59d0b2d2bd60d880148cb7034c22946058cb61812579c185063917fe24880cf08a516c62ff831d0b62183a578c03907652bbe242859a95db066c2634aeb85e20bcc150821e95d32b8c2c04ae78bc62b9632685fe84fb0a3c13e807895c7003c00884da95c3124c029819902a52b7e0dd825d043d2b760cb805302a52b6e12c821e95b312141e283f295af163c254844d8c9619343124443888601ac22641af835e06b417a4ad585e20bd40d68ad384b6087a558c2b1015e0352446c3391561222e208833907a92216081888381560352440c8811106144c28f888c9107224c28a888a91032214441851911012b465688989070a260a568cacd13160e244c04acf80ce01ac25246098caa1822566c39b07062612565c02f0b0e0dda085c029012a042c01d4ac982e21292563c071002906c60d781b10b012b162c38461005e10441bb4ac388260f52560c5850b2d2afe2b8857904ae2af620d80789577122c1fa4ab98af6118a0d3c48b07f106860d3806703412ade206844a956b01cc0d14ab384ae1552558c411079912ee25d84b90b352abe25984b10b352ab60ea84f09557118c230858715512a8e19a8aa29553102c01783a506660dda553c40d09492a960148099075200ea551c3e3154310241e641cf839e005254fc46d0b252a76249859a953706cc10e4a998b222a5e27086490c5719643154a958916166a216c42d087a01e2549c26b0acd2a460d9825903e521f6210842510f9) (ReplayFast.packedGroup 6 0xbc01480170096260a061c13b00fe0132030c4b716c1012e014802f005624ec07b80b900da00245e6804b124601844a2812b0296114a030c029005e00ac49d80f701722f34025892300ca01845a6805a80c300a4017802b127603dc0528114809700a4017802b12760294025894502c218dc497404b803a00a4017802b12760294016896500da002409581310266030c2e685cf0ba2170c5be80db12e60184175804b125a25aa497c01d0272030a496c229045625b40fe895e831703e40c5803092530ca42cd48ef8afa119a00bc017092a2d8235dc389072a25e2348c02f0052242435d45118a2229b41d08a6e8a230e5c288416587020e341c58a78804f00bc0148ad11319005e01380170d2223bc1c38381071605942278a77096229ca0b2c69102ca005a156c1c3055a305c273490987160e341c38a8a91df1a4401780d10d22005c47784b102cb05942cd48ef805e24220b2c02f02ca23bc259890995060e8454348ef805e03420b2c387071a0e2c54684b3151500060b280008d8f0adc1894691805e00a43488ad1130a00bc01486bb95a22634017802915a20e0c4c546b7930a0df44bf46a18bd2260a348c0170d0b2abc5b04617962e0aa20f1c12103c517a64be837f131914461cc8a8487470e8c30b84a78c9e163a00bc0170d6d0346068839d073e2a12068ca7f07422a02013c02701a10ee6247845881a300a4017892d13c60e844f04027877223ba00bc029094e005c068892f01a2129c00b802f0052009c4c140d1894e28bc35f807100da00bc015846908d619a42ff8461094a2f3428880d0804f1afc517802708d211ac0688669019e144616f8510804f005c35f8379145e01c4032802d005226244b385e9088a0dfc27c83d712fa0f8c4c380270d8e0d7434245e9802e17a2068c46908d619a4068869118d212b234fc4c909d91a1628e85230d7519c62bd84648a2319c40c286a087ff100c2db4017802e013e2c38c6a802f0ffc35f837900e201b4032802f0a2224241d08399002e29b453f8a370896111408681a507d62e8a00bc08307320e841bc8a2f00e20194017802b141229b453f80f9088a0f5c1f689c5002e00c42dc85c1009a013c0c286850cd214743314685844a00bc005835d01a2076452686850a3a0b7c34f490986f228bc0388065005e2a04225892908d211ac1cb866914de113c067810d0ce228e40c28ba30d4114461c0838d071629e41c58a2f06f20e3403880650d7e2a2c22283eb089600b452b851109f62a3c2b4859a8a232b5c36343ff92120ee61c6838b13c9009e19883ff09e60ee4013450d8a2215ec2864909805e24224cec99d142604e44d1499d827604d44ce4bc3891e2f0a478c3c50a611afe478839f073a1afc494c02f150923c601786bf005223c2493c05707f11afe1c38385070617a6014898c877317a41dc46858d0a1a440e186be9237192448cc5fd054d23be01488ee922f24644948917026e249a48cc919123604e44a14919827604d448c4c718386139a637c02f00520eca636c02f0052263c27d8982806b00d41374c6b805e00ac2324a2f805e00ac2c2846485730ae45174c6985522b943124c67890e166a632c02f005a318e264850e98c314b4297850883c70a6c17841a98352093c0f14c5f81aa3176248845098b7023401d4c59958e0dda62bc41906ed31562a584d10a11314e1f48c51866a0f3206fc16101bd313e19a8014989b12141de8b84833306240cc85949897054c5c380ad0261312620a8529067a0f3a5e3cbc70c91311e2c58580988b16942cd4c43982e0aa2620c603055530fe2c58462987b0d1c29184de95fb2bf41554c3b82de2fd261cc3c507ed30de26484ea8c63187c3184c358b16117a619cae5055130c614c80cd056930be02b8240985b0d3c00a4c2b837e1382614cbcf0c65309e2fe82aa984b0dbc2874c2389260fd2610c28b0af1307e01c836f076130762a0857298370aa43018c198ca6164a60bc5ad0c01305605f82a88c43161c3104c138912114a608c30f0ac5303e2648580836f0afc2c981b70ca5267e09d8135133d2a5e54b858e981b06e40dd858098170a84604c58103760bd2603c09f08911006021840100c5301604d8c0382e201e211ac253046a30060d6821c90cf148c28f886690c3146428e851510c12ffe22d8b6e96c300ac5b0465b891a196a5feca9104092fee2b28bf9861e193a5b0c02f08c101f603e801716b612d4222813316c12fde2ed811697eb096c03c4115826604525f9c0b5026104560b0811497e316145f7c59f0b2d2fb626985890b012f562088bd48bcb01241f085e502812fae18882e916ad183e572860e97d30c0c14d82ee97cf124c02b815697cb095418a4be38c5613825f0c4890b352f7e244845097bb02b40944bdb84b60c4a5ecc499079d2f5e049844897ab0ce41bb4bd38b3a166a5e8c5970af613b25e7c603054d2f36241845297970f145bd4bc986820f7a5e3c62b09bd2f162428057024205525e1c35d08ad2f062c58466977f168c1458572977b0d6c22a4bbb8b42166a5dcc5a10876131a5dbc35d09dd2ed610982f49767132c2984bb1890a0f1423c45c5890e17125d7c34108a12eb62c580e708c52eae226859297530d6c2754ba780720ed25d2c25b06212e8e2d1859a974306242574b9f8682137a5cec4cf099a)) (q (ReplayFast.packedGroup 6 0xbc24e0cc410c6526ee141823c91df102425e4389986a23bc22f83130711268e02d824093330a0c4aa4987837e0a9a4c2c0f7048925ce43083ce92df16844b6c4810b3515de20484150aed25ae093847a92cf14542c8496585362fb24afc33908220f3a4aac1d30479174619a85d091df25540ba817911de0bd24aac2ef05e615f40b98466928b09dc00a81cd047924f60e380149277123c1f1845083c30784230492f8812112a387c18503021c3a496c27f040a0b7c01d492795fa164a42bc45108a60cd406580148b8317043a347038e06215c237870e8e0711a42368702924b01d418946db830a1b6a32bc45108a60cd432b49238a3e14844374915815a0352353cb790981000600086a69217167c2cd49099656164a465c5a1097922b628f859090d3063403c486783de1432431c58708bd218619e833509d521760dd81ad09d91bee2bd845e8d8f14942c746bf82e602c409546a5813a112a348c91b0b2919a62d882a88cc719242c845c384fe170a32fc2010406091232ec5850b01034600a82a30b0100ce06880328cb303ac5e0460f8552183c18f464d863e2c942c844c38b42130a31bc2850489113622685948bd309fc12245d9841e049c00a45d782d601e22e9c51d115917460e984ee8b9f074c27845cd83a613b22e1c1d3048917060c186fa8b7f0dbc28645bb80021a922dcc1850279096601c8110836706cc12c82228b6f09742a94511891a312a0ccc46d033113160bb84c48353026c0d4416582ca14422b6c4851871154628a88668a9f16842ec408182ee020200fc177003d146e2498926897305c45ad44b5852a0bba253c52b15bd100e12c8a9a87df0fbc02e4401879e0cd422b43ff840615d21f7c06900d6087c00983ce87d72b9c15443d7884612a21c4c57d05dd0d860e18230866314642c843278c961642190c041007a070c161c2310bde2b9415341e1986a2c320eec0ab002206ae5a6835e83530c9c0d1418b8afe143a0b3c56717f216520b0c29505e1056e20d814782fa129209dc5210a36149446540d181a22b42019c0d1131600cc4c640d19212034208ac5130a42147c434410390c6218442e40f7811a016a06ec17717b903662c086450187135400a40a583662b6a041c16d011e040a040c41308ee129203fc4d7078614c203ec48d1775019605582c31701018e2c3850880c305e4189404f835607ca018c54f00ee1542017c213047900a628a8017978e1642000c02b0002005c014838b071a283a014c02b005224f41c4893e805b051c02d401d803a1942013c5410a19007e23b812a802f000400b838b071a245200ec627095d005e0008691002e007405c801f022a0de40388065169a111200fc0f7017200ac01481111826197c51784690cd1007600b8001017200ac0148061003a044400f8361009e198a00fc0610052005c05c802b003a04444aa802d12ce00041bc807100ca007c013898d06fe25f41f5802f130e2494198803102760f5c32e8b8708890076000869106f201c40328115088a112c00e804d8b462d6200ec37900e2019400b800100c2045422283d7089600b40148967014a01b40d1813300c6249400e807d0ba6175c2e08b07009a02044b7856d131e31b40fe81a912c101f6014802d12ce01bc0368b7d01ba1b1c4ba406380520de401785e880c300a400b80f312aa03c4036806500c2067c0d2832b16e501862448029002e03cc4aa80610b35012e2d684a68063007401e80a502b6030c03f85c30b7e17542d4806303ba0362017c07100ca0fb42228447003316845f040018032012c00b802f0106000452f83a114c100060b08019002e012c000802f06f201c4032803116ba0342000c18b014a03d404280b906f201c40368065005e00b400f80d103c20fac00083a114aa29f41248b150b6e16e42e885c116fa299c190807d02ce2a1a000c0f5010a01c40368065005e00b400f8a53000229ec1248b15064216dc2dc85c100fa059c54143eb979a2a8a0f0c9c7074227120b3c1670801062e017802b14120e845064161809600bc288414b84d60c7a08ac4b516c10006042802f005a00ac5048a5314ca09240004083805e02e41bc807100ca020c06884450972114a041c327010600bc1bc80d100e2019425d856f0895020e036806509261932018c0d107da144200cc019005e242a00cc6bf0062012c00b802b005e281c05280ff0106006432c40db890a0fd2054c15b0106062a018c0a902b600ac017815f1416012c00b8aaf005600bc07f808300320de40388065088a0f5c5068399140a00c41f685b91332170406140a98096005c00c837900e201b4032802f00121a14222844b07ae045406d814b092612141f5812b133a02a41cc81610b86030c4e3416181fe020c00c85ba815300bc01589c1140a285c05480c282970f5c07f8083003200bc00f859b0ade15a40a58399006216dc2dc85c1018626ec4e489c104920f8c20189c2829703fc00c89c714c2030c5948b1481b701c40328379089611141f683e507de03fc0418019005e007c2cd856f0ad2036c127814b073229a41ff80308297093c07f8083005e007c53e8a6108062d1a08ac07100ca0de4222804b005e005c0168115135a0fb4528839914a90456015802f005a27ec052807100ca11141eb80190186170c2ea81e081b729c41cc8a888097) (q (ReplayFast.packedGroup 6 0x26da4d3c9a704522912649cc73188d324608f847a84a7094c12b853297b7019c5ed4221835a08820b9c173016203ba647c4cb0a6614dc2a18c8d90c20f32645c2870489322612d8222990f098c2ab4ad7882e0dda563c4cb176614dc0d68c7c85270a4c623406f958e0054222806f15ad315e5b68c570ae9320e243811f190632165c0847e9907121c55e847b079e047c563411b823611ea632c57d18ca2baa63ac57918ea15ca640c58918e6160263fc06900ce0c4263ec5370a8a087263dc4ed0afe133426782b50192005263cc29705320052639c29d18e531de034806b0aad31d6207844498e70a7c00a4c6d881a1112634c41f095d310608f847e984730c415a82970029217642e82229833162c14f8580981f124400a80cb08a518b60ad84a502f618b25f7c057184521a605785808327064c4344bd989260fda55ec48708f11f3e26585cc8ba302cc232451180a2054a0c8c19100f20144288400d8996084c299800d0ba20484243847b05e6098c0be8b568ba32af42e847cd8f9e107c3e64abd8426015c0e98242801b132c10985330a6e10541dd800d0afa2af42e88213099614dc2998415077600342be8c2f078631045758c6515652af61dd8121090e11ec1798ba3157a31945a745d18426132c29b8533082a17441e64b55860a2d52192c48d1889003617a82ef023204841828079001a0f3454e8325185d0eee02882850481069e55d81a707762b0a5aec665114d2c062c3850a95a711945b2845e945f012c61e470596021c140aa848d106720cc22947e78a2a147c3f347058e0a1fb246fc15502422a3c009848d0b8a2f6423f486f80d2019c189485f8a2e237a382c65b02a91b3612a83128ccb125c2e244a18232217a21bc58317dd10a621b842900f11006248845282ab2b4c46988bf09420a8c1508a2f092205542298451019e1004382846d069a199457544018d9a1c9c00a846b069a21ba0aac4011602055460c8603054e070c3cd4155892204842e2847f082620cc0aa440189420a543f641558922115c0aa83e908012c5e2c385810187134c0614b0b86ae2c2a250c4a1117d2b5626a8b5c8ddb0d4422b44a18dda128445347d58866297a376c6ed0b162c5c60446ed8dda1f5424884510682303a376cb0115aa17fc37687d58b8a048463446ed8ef61bb423687d498d3128c5d74ad581a60ad458b8ad498b316240f784d306d2143a580ca2f11d1128609082f515aa2a3c052812105ea06ec00982f1060e121c2e284a108fe2c0456e83ce87570dbc1d54c4b89a629ea620c5a3153930e62bf80628fab282c3ea4c2980720ec2612c28d087e15d2610c2a3151d28be51788a6982f09ac5964c1186821392517c121090e28bc2e284a108fe0f3c19a8450945f04842c28b8b145e0f045758c0998122a3a2fac5f50c650d961b2833e981f27943cd4bf98922048423f4adf82422b7a5f0c46308ca105c2524bdb80ea11125e0c367067d0f4620483d0977730b42754baf85ea2f6c178456584d615925d5c25305dd2e0620983ce96fb13245a34b798b0e30925aec1e90a1d2d6e26484ee968f0dbc0314b318b123092596c189063d2cae0a88155011e0172594c35909d52c5e09088a6962b2c345554b0795d60bba580c00b037a085403c47cb884610943e54afd975612a256fcadf05e205bc0a84afb85e22bae15082a300292b7e0a88155011e069218dc26b06352b6e17784a70b012b4e24888a70b8a048423f841308a229f61ae8a6f866a0f3a502c2a1099e1602382c46d08d217fc38249738922033c22c493b8b1207bc264850a90db193c21085251821218e26784c918b1217e039817d15d520ce05c8c1a8b6316c415341678a4a059a1f5c3eb0285176602488f881b3005415080d88b73120c22843f987f2147c292885e87f3233c291886c8713229c24183890b4211ec5028a6e87130e242418bd28713120c5d187ed07f216e44af848312d6114419a83cf00ee2b1c10783888b7323a424185c508f6044c1fc896b127622fc4af8bcd08a202e41a085b910c617622dcc3eb0b72050441980490f1924ee49d833506b60f3c2dd801500d6016c53e893b06b623a445f884912e611a443849738ee6164c32485e111222a043d8493b90c20f3c0388ad28ebf10244b945d98ece00a43af43f99276013424185c508f6181c1de83c112d60fe445f848308f6044c42488e911a61dcc438852308d2165432485e114ca16e21fcc4830c0e16ec1ae85d9186e0fe402c806901222b5e2ab857495a7005426784ea95a3162426a85809537024402c4a8f85ea2b4c178464d830a1932546c57f05dd2a2614d8c46950f120c2288a85866a0d7a541c0b905512a060248b8c928b133c0e584ec8bb304942ec894494fb0734107824294f7161c2c04a7783d213540de4a71975e137a537ca6f079e004c006865694df16844774a6985360c241774a67882a15d2532c0b9179929862c480d894bf168c6104a5786260bba17bc29b05ed29562498b0094a7087c1774a5189162812526c43b0ae928de17c8afa942f2cb42bc4a13966215e2506c59d1581282e0e1891b9236164a504c0910ae9281e0228142940b10d425e4615851a18524fdc58706de117a4f2c1c318521392318c3df0c6213924f1c1c3054d27862ce8570938b161c60749c3887615c2181c29b0606) (ReplayFast.packedGroup 6 0x41c0778065188d34ee0e18be287cb09f41f24d39966614da5ddc5210a3e21da4fec57f053e0a745dd49f395c603521eac3c519fa115a1acc35909e104be20983d4825304a4097817708f108b6022899313e608b44fe4aa1911a2a841d64d37893a12fc205846099f7186464382ee98a733ec23f41d783ae308a46ac0ad02552326047805a90bf120c453413b8a6e090c20a8c528207040c09d885f0a461474464485f8276235426e813b10bd34d610982428ac7108c2b14a958b422a52630cce714b22234630463f973a18fa699c5410da5318e2d182870af12d462a28b5090cf0dbc433450989a60dcc2844c0386de318a1eac33507a926fe00880d4844f104c6014115822a26fc4d482271371260e1bd8393130533765d98cdd0a6134c61ab83b89a5f15ec5d44c6b842614da164c2c906460c4a52dc56d06a2292e00a84d90436291e1e285368aa316641f98b1307ed08ae0e9869e80db01b46354115822a296c1158a4a822b08b41148a468207040c2a8811510e534b60188555082a14da695c2950569141e2838c45089534a626584ee8a0f111c245844a81bf07cc15b80de8a03140428385809a4f30341114d258c8a00524fac25d082a14b42ab49d187c627421bdc37b12fa0e1c539437b86f60e044c449978506343a22dc45b0369264e4c9822b044e265a4c9c993045227d2076c0ed187d046e243811a9a47124c1f94d21937a0e22666c5411999288e17a817505dd11ce0bb847302590ae64f782b91445347e14181bf005d02d605a81289a3b026401d4d1b84a6183e2a2857288e302fc30743e787ce11c466f499d874a13aa4c8c59907e925a60df891a92bb108c257495b837e1a7a490c35b08a10f8602483e0923f26744c8491d923e256c48e82271241256e114822b12b9062e2be818a87530ea41ff491f923e256c116896896db2f545b683f484ab08dc12a82f502ea01e268ccd17041e2c1a68bc015024e2bea68ac4cb0022084c1518b970bce0bd420a81270799344e109802f1a23090c048805a9a1f074411e40bd817a0aa22fac2330bea1392686c2630a651f9e1df85308fc3145439147df8fce1f7c28c87e09a17066c2604be984262fa2592caf3164a259a684c531114d1dd628c871a8ddf1bbc0e1871c8ed71dac28987749a0f284c2b84d05887e15e2681c5490ae534062c482cc95b70bb456d4cff80a2091267ecb8b19f7037423c4cf983862a6267bc20f05e933d60df8a9899e7123c1ae84509427106c5094cf1840a00e417249bd82ee26f2042c085010e022c4a9400b8026002c583475d8a3e1d72677c4830b3533b65b38452803f084c17982ef0afe02d400f853699d72ac406a812705e1258620d896094b3134452c4ce98922115a673c541171127de2c38ad50a1e00524edc25d044527561a384de932326444ed813713a90c9e193856692c3098c2a94935926a04044fb493592c203ec49a4ce5801e0352671c86901a93386606821c99bf104c6284cdd866e0d7a66dc09f088d2d9e0558b6694df019c03a844693a31024537493780921ba2495c9d1126e24aa66cc01106bd335e0098011054a1912123c24704e12a9e0bd8aa699ab3354420870103061d3266accd50eb6060438a4cd58312061436f4b81866a2e02669c40707fa12a2160c023004a0b02477c3c5171500d624c88ef08f1008604280350041013e130804e9197122421d88ca8a1f134c1b9850e867b11ec23f833d170133462438bd2999f15f42314ccd89a2142a2bbc5770a8614c2665c27f005d33261e58478998f0a2c2d1869f0af215cc27684f1081e132c2ab8c7704c2081416f83a900752f5e14383e58b460cba058c3e517ad00ae0158afb0162005257fc219041605522dbc52d0b6d274607f80f913a12b9e265853295bf120c23d49f781f227da369c4d1172d04f6573813c8d93121c56f46c38a5a0f3a038c46d180901b636985870d920004038806d16c212942dc834106b600a436144ab88d212ac57f46d38b0a1b4a079c0f501e6255a662c48308f1330e2d182870ae5330602d8244997f2e5c1098a8c986f0d6c61b44c5881a13125ecc05717b12c2e2478b0a94cf12045334c91890e3242142c07d02a909d6142827500f118fe275894518590c9e193863e997b06fc2734c05817e306a509c257180918de50985708193014431b40098012075427682db05a215fc2bd84cd056a03244318ad280130024249894506ba2dfc22b80cb00020052350c1650d4132ee0758670997303ac65bc46515ae118a65ac1f7059932ce164858099630dd42a3806284f709ec2a48574995315f405b4ca786ba13aa2ddc27b0a8a15d2037c05307e900264a285bb03a60a0c34f84ed048a1334265805100fa01bc0048c0e96ff13341aa84ea957b121c55e493781fe03cc49b45bb928a124465385bb195213c427584570afe15ec0658b7e995f07e41664ca7899613ac27683550396329a656c58b01ce119255ecabd08fe2e140bb8078995716242874ca986aa329e0008c0e994b246c3ec4ca3899e07342764ca18a8215241114c9f9906005264ec4cf09d9326e00a811d15f5326607180b6992f047405b4c9588de1be2533c49708f529662a085328807100c5804a4998ee15d2522c4a5010226f60be82f0936f10ac53349a7934e29644de822b1491269e4d38227045a)))) (q (q (ReplayFast.packedGroup 6 0x2b7c4d2879510a2156410d852d12d6326c00a874f00be028c02488f5120e23fc480840504a214f40b18bf70c710d4e00083c5099614dc10d865d10ea0d4c68b401f816a21c442a8809003e296e43a898386a2292a00fc855150e202442a8983024221c452d8cc5003e1e5405a8ce710d61d3c089885109062e8c418886500322f4c42d8877150214542f1862914e1296e404885502421d3c05a848310e22e8c418886505f20bac00c8bd314b2216c43b8b2510d5260e42a8483150e11fa4b5cadf02fa120c23f8ba304320b9c2978903988e0c4a43ac00111de04941e28ad9087216f45a882190a69197600088ef024e0f141758d388c63084c5468c6a864701240e18630828314bc17a40b58002202442a8871016a0504191865d079611dc57d465d8002120c26585e5003e179c5d9847f0436086456d841b024e00542aa850306aa0cfa2f2c00102422fe41e58afa864721542418871016a20244b58cc90542086c17742ed800234620a0c855016a21c4404886506460f145d888ef17f2044c093801f0e9e160c022814116660bb22c1c00114b50c8e43a88510bca216c22184230b06197442880b510e20c8c404465d90aa20245438bf88bcb215424b8582828321d45dd885509062f3422880b9068205046bd84de8b0721542418a8708f10c8e00f874f0f2a012402f890285db23bc1e2853711e20864176841b0b06155205ac00110e221544048323016a120c4c185e5099611441aa8aeb0cb9260e6c382eb11dd179642a84831306216c43a8871101221442118a87179a11445fc847f01720d043a78113024e2ccc2f28d849b0f0f14523853509a22d3a6c2cc6b0f29242e240890a816b000443888551012120c2e28adf198a2ec44b580b505d60f245438b170bba2b9a191c98310aa33bc19185a69307215424b89829b070114103822e9307202442a887113062b7c6628bb105d62b9c54349838002202442a848112d621c41318adf198a049417583c90a52332403c8d2d188a260c4374cc98002332400a4a4b80020d7c4778127149536062c08b3380022cca028c0511ac9270e1a885b490db16844e146c790da1b1a342c51f19f101b62448c4480030004342806c9aff165432485fd182935f62d1857898df06fc48c400198de00020dbc0d702d206da119c049046535ee31485e29af3034c6744a278906115a48ec94b13d603f4513422d923a269c07e822c9aef06fc5ca4d75852a2eba6b9c1d1173135c60ea8b949adf0d6c2e74d6d868216e26b5c05704892ee61ad8b629693144c26f4a0589122ee2288c1970a21277610d82f4934b084c5da82f30afe0a6c0be8643172d0bb62c082ed19c1248e42c852111812396298853704ba3382468c25b169116f621585bc8b2f0d6c2cb859908a104e650280d0826f21a457a4135826a04e409b89dc826b23cc09a89a4905706cc11e48079056148440343f987f2234449188e494072d3434f835e93ff27bc501831913fd131e5368454897b131c0b884bc9ad328f44ca43f187e2016a6b3cc6b082a2e5a520c0fd1481288607e8a209acb084c12046c3882a1b0a6b1c127016d02d60ba82e90169342e03380750895298e26b84d914d929761c48cc4939b342c55c422994ba27341148a629ac3238c475851311b1357e1868aeb175d32ce6398cb28f4f1eb43d985130f4d357604f844a936b010401e89b49a9335246518c2c9ab7084c57340dd81ba11cc2294d5980b20fd24eac51713a9038614f80e09aaf02e42294d5588a232b46aa8bac8acf108c2b34d5586662b5a6a9c453195a29b419984509aa3103c2254d4f954614c26a6c4150799352e24f80ec9a932e742754d47841a14d26a2c0eb016d342e56b8670947b15345c44a2b8e9e148c3b24a2595562f7a353c6a71825277e05b80c28ac315fc580455d93be03cc4f7455b8ab628942ae8a3c8ab715842ad8a2a990710d42bc4743831206043a14b83970611e23abc273050201e2388c6db107a1d5c0c08710970711ec5c183628d4f299c24b86a6969315f46934ad18afe15f460681b313b6142a094c12908fd0e8e29283a294db031c00a4035890200d2535c00f1905220e2d28d0a8a13161c28446ed891e1bb2082c10511050a1e143823c8a1f161c28740b1881202c22dbc4150b6d00160498004948b104c522462d883618b242bc49110ad218e266886293070a745684981874a2d224bcc5ff198a04aa016c08f00590e2e0878d1c87070cd41f4835e86fb11dc561437b92f20dec1c5838306fa25ea4bcc98312f20e5c1c7898092f329ac1ce89789307260c5364d438196030a528c5a114a12c461998b108db71b6c0c181890e911b6e36d86fc889b11b42268b02987b18ac61e4d05892a1712488c37908862442147c5a3051e34126a0c5a319dd34fe1a6845097f72fec2c84aed891a2bb2685c48d1a1529fe2608bde80c7103c0314983930629fa4aac27f12a907ce0f98a9105dd341e2c3846496c32af41e480790237128c08d4b2983a61a7c5ca861913312c562658b290011265629b853104ba15524c9cd070af108b6116899313292986609849714ce2dec0568b61066a27441b184bf161a2e0c0f0829b14c22f52260c4bd162a13020d2c09b034934f623280ab15a5097e10d81bc83e7097c0f9406588a611441af8011066e0ccc22f846502f6) (q (ReplayFast.packedGroup 6 0x319453d4d25982619a41b98d3c9a332f3444e4d0183ee143a641c5a1190532e647a8d2a9957148c469450b8186142a1bac54706ea1432605c355120d26164c2820482af064c0ab4af9858a0812267c4e9183112f61aa84bc85270d6c5ef41cf988e133c57540a7814e18dc14981cf11cb146446e41cf839e029c47386378b16132c5b18af90b9a25145468b3f053623922e3c9450029073e05385c7039e153c31f8c0b0876168457c80eb187e127431b4c0b83fa1a7a0ebccb303ad2cc65368c12839f029c5bf85c7001212f40e74b0396fe13ac2bd8af4839f2dfc2448c131aaa19040e780d493fb032c67445c78b8e029c31f80eb0b8e029c5d4857b06b613c44fe8cb5150311442418a8108c52be62658c189493074c122800514912b8e2a18c5090cb0d6c4324a8182fa2f82524c05b012229222e3c5c7014e25145bf80150c83162c65c41cf839e1902435cbdb15f10cbe002857484fb09f4197486596fe13ac26784c68c832c1c27645db899a27322e9c06b00ea068a2e3c0a70527132414944bd91fe1324623429396fe2c92053c293014e01f4598429385aa029c59882d3097a304c5ef8a9519b20d7c06a8337052512f624485a10876281425e819d0c2a153a213c5230ba50db65718c18814f21ac05388b282872f3465585b8814f0db428e886b05a62cc42ac8865108a1b1436082d50e3e029c3b28c0b1041029e23685930ca6184432886270c9217840c48b03095e242418e83fb011605a41258641084e171c0248a810bb6050c05381169817162c6058a8899970a0c0174bff97fe2b5a1b6c86b06da2332435c36d0a2a332c1b6851505aa3404392886b117611b42c58a891816345e602876c99970b443f54c0b8922114c22880cb069a2ccc4838af502aa302c6068cca9a070d344834d018a2a0db4412486b86da1454291886a99970524121441395be104c629c48318a529462d1827d1a0601e2515ca6d0221219e1a6833e90b710bc21f80789063083c11e470786120c2c03c46c9891e114c228835114d9134e26a84d28c5b12445ce845289a7134c258ca6d08a506ae0d58454888311042bc436d85a607bc59882d106da162466687ec86db0db425888308ae716642b944b186da18b438381ef0a1a0dd459885a10b121b2424f86150aea320c25880648e0f2cc4316836d03de143c2a385a10e0e127c30a8c830cd11c1e528866986be2f7a316c1ef0c5a14341ba856105aa0db42c4885b0e0e0624364845d059a0be40be866914ca1292364c1ef1602162423180eb018518b6598854906da0b540f78ccb10ce13fc68c862d0d92340407589f68d93216c383818905f20c4433480b9017e1b245154ccb90ce07bc27f8cca90cf07bc28788fe86db2cc40f7836f10ce0db40c585491a2e346403c8037166210fc1d94d19893e128c3164d1783de0dbc665c65913ed327e141854e86db151c1b6850c90b722cc291885a8e0f1c7c2918706906320c4291884496632cc464f8cbb8a3e238628a88e096632cc464f8c598a46007a598c36f0b1631645988ad519760052659c0cd002932ae1a68a6c83e307c46554c9f91ae14644668525003e327c4694b3183de2cc264fc1ef09a22cc264dc3c30aa1324e0df8cca961302e467441b7836e2c22640c96b15f531ee2688a7a95072a0c6094c798a822efa53fc48914fe304a630c58718c131561e58530979711841b1837317a92e2602b849302a528b65e58a608a9716940cd832e8153152c2a680788037006c0544a018a9631542088b8892eb28044ba80f9145931ce35f82cc989f012447b419985f2066261dc18102952dde05b8014956b01a45bb4a1980d2098401d820493cf01a455a419d80d601d40ce4947823209d249ac935128e286407e89e6928f24d44a34539966614e20c3c187160930b614a8d729847335c1af413784ca35aa000c001026d175e00085d68b7b00042de49df8002277a263c001098d298e0008a628273000409c4c0f8002354a57ac00115e924f6000893c8eaf00043ab4a6d800229b25fbc0011a912fd60008cb2977700046af4b9d8002350a5b0c00116c1264e00089928c2b000430a4b55800234e20ebc00103ad27f600089fc844f000411340c38002030a58bc001162d0f9600083e496a300045a845fb800217ea59fc0011a4909560008254964b00046404b238002345a583c0011739034600080d093ef00044fb4afb80022c1a13ac00104e9284e0008a128c7f000431f4aeb8002327a56dc0011935064e0008192957b000455e4abf800231ea546c001189d29c60008c9292d700045aa49078002303a481c00118f110a600084289203000461148ff800231ca0c8c001032123d60008b3e90af0004575479580022bea06cc00101b1195e00086568e9f000442b4639800230b229ec001187510b60008bf484ef000413b435380022c8a13ec00104f90bbe0008abe839f00040e74079800201e20b1c001085900560008014816b06fc2f440a380ae090a00fc00110122154438801f0146049c0b183cb15d6005410d82ef000221c405a801f1012215405181270906132c0b183cb002a086c573854515d604945d1890282c7000409385e704362dfc00a40a3800220244388855090611fc1e58aeb05ea000442a8871101202d400f8353090611fc1e483cb09962bac2c08acb1746) (ReplayFast.packedGroup 6 0x2940b982b88b7f04fc1b988b502da163c32485bf03aa13b44a28b07190220122dfc62b02da210c26f834117be1b6a1b9c13f0e0a20a209fc8b503a21bf409f80190e221d241b982b5017216fc3b947498dfa22d431c89848dfb163446888b50c721b666bc8c2d068220740148822827f0a0c37e816d0b1e19242fe86d90e9230543f681d1048a01142f08019107a1c442268495027e044c56f88368db31634468884302da163c324862b116a1b6426f48d183a62afc172483b817216fa387c5871a491b661a08d7883af2dfc65181d68b831b6438785c11075176e26485da8d4f120435348a19a963522441c5a515d9219e0088a6a8fc30b9c468413b827614ca3aac58500c90f5624283d48e8f121467e43438686137a36cc7470db206243aa47699446295a31cc63903a220a414a8d848ebb0914121827304450dce157875c867f0dcc19f441398a60f3c03a8bdd08251d9e2c3836f15a5190e3218bde8e43304c32dc0cd162d18e639086390cb62f7c53088a68e430b6c390412f911604bc233472182da20a416c87208ec311a423787148ebb1bb4481474380220dcc569472182aa1b6a31ccb3505b20b4447b86388db70684388890e8c730b6c31c82d10c31190e1a687668c7305b40d0890f100a1d0c37b43d182da1654324862b09be20721d5c36f0b0e34f422a42798b4a220c576849f093a10f40b1896b04f2152a0cfc145097d05b60cf816d0db60eac47283d0875f238446b43ab8e422df41d783aa8c33122460845d18fc21c6a2dfc5931212192413285e1140e09121d5c4c90b0e0dbc1d58ad50c7217442c0453d8a7a14643ae454992b6246a2a3c0f717f914f63b485150ec1141645384a7890624821d7c261075d0f460b688e68697161c1b78c2915aa0d2c00a80e30c410ebe2078552833f05b4473851f11a505b636d84a7033e05b424880d308ae0d340e8890082db029c36d84a702da067c1418997130a10cc30c8b0a86d30d6c278419f82da129c36d80a70b1a0a0c0cf8c630af229442cc81c706d1067e36d84a7193e05b421f842f075e168c5b982df033d0ebe253828302da1b6c053858d075e294420080cb127a0d3462e43af8db610cc1d78569094e05b45248cef11410ebe25386db086610fc14180a70b1a15cc2a38369837a0b920d9c1750c8505b636d8607094e0a0c0b6857506d232840d981d1132e20ac5688d7301ed0da605386db18ca1b6c253816d050606cc0e8899718620914107801501ee0da41a683ae8367129c141816d0aea15e42cc86db18c6029c2c681b3038e30440dec1bd08a506ce678850515e20b920b6c6db014e31940b684a70db610fc02d81b2837b34fc53641b3887e0a0c65089a3036616fa0b6c6db085e10fc2538283037a168c5b9816d134506f625386db087e0a0c0de81d1052a09146b9805a837b129c36d842f087e0f443168b730a9215a429e820f038e07a415081bc8a7b241c1b4834d067e30e469043d1814e1b6c253843f0506151c4db842f13460f4429e820b16d6216c0be838910ce0a0c66085691a7133062b98c1090cf09640638a6d01860da443343d1990e24f40618369069a0cfc1e8814319d6289a4dbc283198118662ba89b70c31362628a882493ef0dbc4fb4d878a2a1f92528ccf1152208f22a4c283014e163403c854903da082c528856119e20da417a811d127926161418997152207444c24d63824a11fa415c82b0409328614182450482071c6504547838e33020b6ccc30a8e161c1b78ad513b625ac5eb817102da119a643c01115f61e54105812300f1067e0cf8cc2984b0a8c0748123016d228644e851511412ab6145854e93fb2ea41ad855793fa2c1a253c0a70db6155c1ad8865094e2ab445a44a7894e155a46dc8bb08da1c92463c8b308da1c7a2abc8c71ac5067e2ab8c8700e6067a253c6db16fe2ea44638c25177e0a2c2538d7d085e236a612cc77184932061518c809ac7237428a88d29903075454780ad1a5530860938c2084fb0a8c6b1419f8b46067c13e4c65892230de2ff8c118b0e0dbc69e84529807126c30a429985322b4a528c50d0aea07b442d454794a2151c5df4b0382fa05e423043e580d2019c0358197062a0f92463c8c70db6029c41488f7852a0b6c2c3836f15aa2a3c0b98d06918f1b6c61b88c691b7320441448c78fda234c3d881c313c6229c30085ad182216e245ac58d05c91eae3f681c311a51c862c38c028db7007c63286db0a4a147446d46db803e319439087ab0db6231c444c1d5157d1eae053899703a20a0c5488245040a0b6c62d46db8e421b6c4638b7f128a1d9e6598c128db72c0c28e872118ca0b6402f82db111206843b388b50db623dc02487aa96071c84463835d178613c40668b028e431c8400f4afd892e29fa390c7ed0a3a149463288db1b0e1c82524c2831492173a390cc65118e2bf46c48b7f0a3a11bc4a28b310e41362663288c715fa2dfc28e894516621d9c602872095fb14746328afd08d222d257ec8c718ca14746798889116a107c57e8823092a29744504d878012231e28e852318ca231a6c2cc31162d023e04782409af7314c5e64669982626fc3344c6598ca007a6afc4c90b0e2f7c6a9c35502710a5e1aa82971965352624f8a7e847708ec1974d4398b6081269cc85f0b3532ae0fb850c98cb32ac5bf84c91052))) (q (ReplayFast.packedGroup 6 0x79602583b300b30b6416d82950e4201646958a2704fa0d3447a405989060a5416c82b3019a2ccc228805904be086c0f2876887670b7416c804b05320b6c14a872111c234ac0e486430b4e2d64100845508a6224c47a8c25016e2f842bd839d06d6118426283b291c30a5406688e1137a288c10d898919651c860b98baf02f20bc229cccd5121d0a6616c8299136d122e66288e087ef0fdc08080fb12710fde4a680fd13d90abe2688b468533134402582db0b0e0dbc14c8a7a80b30d34659404b8096016211bc17302a1012e06982dd05b2012c49040ff97aa2cec298404b8096016660980fe80970b74390810301fe0b6c16c82b3055e0164085838b0076019c00f8bdf068230c425f849711c2012a02cc2af05660b7439080ff046e07e454883f71a1e007c02c805f162626142458831070614d21fbca910206090408a801f17be30c41fb80330a722d0c0f987868a730f8c5aa43f797aa2cec29a423785661c8410283f7153608dc139887909ae136465943f78e420acc10282af01fe0b6429c8243003e08441fb8c3119662ccc54683330a622654207803287ef0fdc00f4539803e0fdc2448c3112022d0c1af83330066283c04f8538920324045998b6d132e027c01943f787ee05941c7840b19b50fde24583f717aa0592507c09f16e22eac1484a078eae0812390c0ff0e42304a498c077124a294a390c2af0e4122260f4820490fb0a5463d4397890221f207fc2db05ba0b6407f839704022cd4498882f003e040c64a88889263169c14a8c310076019c67788e09113068440fccd5147d15861a0804a856b222436e40ff85b20b7416d8397040608040fd8931003e316c50382b50afa158441780a5103e153412280ff0f0d281e61882af162d24c614a8d2b0076019c5d780ad162d03fe670811481e703fc0798930903f1494291881e936f0b74490439785b20b7400f85a716b2110c1cb89b693a732cc65c49b788860e82025c82f0df2208426f846f0095265e1298290925f24bc1fb498d892e33224c5c121090e0f2c23f498986ce1182492c07712492616034806b0aa925fe28e8523119925f6688823c90fb125c5c148498a6e2124298484f90fa213a4bdc3af1ac120fe0c18181107d1cae289872a92b720846c4882e91131c4c0c286fe8e371c6c4444921814a23a238dc5250a461c6a484c0a5105d14e6537844700ee087429c42978afe0a5c27740978076316c04b8244880729642688541080524061a88c9b16b123de63e853091cb01cc033829091c304ac5d748dd82e62ce417845198a261eb21d7c519075d2346054850c916b0f0c29b489d87922e1240bc7b70ef2205c62788968c5317bc31484e511b1146628c851f1199224e1a6836707611aee1aa84ee8d6f2dbc23246a1967600ca2aecad706ee224c23143a1871e007a1cdc17302a50e561998aca872328ec1c38a3881ff157407f80f913a50e3e1c7839107420e541cd897a82cb1a840b286bb0d6d0e766288994872f2b34019438f87220e741cb838f13150e764bf839d14e9224e03a8b3690630fcc5ea837a872705c458f43919062224c1c883931319224e4c483991515213e439884f08462162079c0f3127d222639585210e3917ee22180328a73111c20785fb0a7121e669685329093097410e483d8066007a41dcb330a6520de51f898d01f2283a418ca7914e60e7c4be465589761952413c40b1ab91ade0b286b690470d7422148178e5e202e46281830ef1201620f8892900301dc58d479b960e29c22abc35d0aad067e6098bdf16f6299c24b8a6113a2067a3c5c2b9066a11fa3a8cbed01862c923a4c28303de350c1224705837e08c237bcbc3176e031c58340a5814a0b6c3f6816d0c2e02e46098705105205b43f686f70e92185c05c81550f162f0c3cd875110f2012402f89048f371fb40b68a650c2d1e2e5e6879a8e93029416d87488f0b33e43c246f7814a0b6c37b816d0fda185c3b7c0b916991ca66ab86168def1bdc382c2db01491bde37b816d0b2219242fe8a830fd91bde3a4872902da164432485fd0fda0aa405c87050ca2189c0528bbd0dee007c44c88790ea206142348c688e9305b42c886490bfa1fb415480b902da1644324862b179a11541a084df11391ca605282db0fda05b430b80b9179a20da382c5ff01491bf63038a2d17bd1bde5e685b9018e0d5465180148db709dc67f80788c73033c31c8a6c8db30d0451346398542083c2dfc2f51446235225ac013050624f441842b9990a2b7a052c729014a11b423788bf10e22f7c1a084890c32248415c41d78fda02e430b4161841e2bea09fc1830f15029640080a5109204fc0b0816d0b1e194c30888e70f621dcc61d872882c322d431c816117be0d040eb82b991ba00a44694161916a075c0528849027e22d40e885bf0e22068431c816d0b1e194431386490c56058440e881709be25741a085b5101505860b6858f0ca6184418e82f902c212d40b98a91057116fe38888270ede20ec695413f9092029409f85bf16ba20a22dfc16d0b1e194c3088155104e1e1437b8c17102d0dce2d38a9c827f04fc31c88890db104fe052816d0b1e19242fe858d0fda0aa405c8c130b4e2dca052c373116a02942d08c1315fa228446a8d7510510296414816d0b1e194c30885bf027e0dcc388831d05f2068445a84b502c2) (q (ReplayFast.packedGroup 6 0x1ed40e1804900be23e2392c2870b1e011445b846d0e4a00a41a085b90e1922de3ad87dd0e2a02fc30b46df8dd61b7c0e1804900be26a2396ccf90f45163e2c7816d0a3e145439c88b70eee301416f872c916f05b416f8c791a2e1c9239cc0450fe231e43f5458f8e72163c5e383410b72205445acd13114d1ce645a8a9703861ce460282df0dd522d602287d90b1e35b45e34867808a1f9242ec51f14161ed22d2c51f0fe10a1e16982df050e073c2d2858d0f2625ea2d2c5a5182602e457e861710b701143ec479389121e4a387c591178e153e1a085b90fb1151e13f85e90a8e08f21d4c2f110290a2e67c87d8850f073c145828702da153c42d8bbe850f0b7c143828b0a9e073c387428785160ea41438c8b193e0b7c5488d4290b7150413e425f89b2097a3c5c4830f150ae624182b88c83004432046d989ae22d22cbcd2f0b2d19a60228cf08cc7095c50c4255808a2cf2048c09104a90ea60e786d90cd20b7c022805f0cc60ea446346638e721df43d180710dd50ea61d486628cd30b7c1458045039e153c33446d9839e0b7c2c786490bfa011436c805f10b60ea61d4890490b71bac39c8c150ef920ae3e887eb13aa007a1d4cd3b07511b6638f8765182a1f92064c02f01921b644b58d670afe2ccc08e8bb48ee731ac6b383cc8db3084c31882f3197e10544a3465984262e5c51180a910f1141667c879689df168c5b944bd8c06278a20cc347003d0ea639e80490fa10cf604c8c74861713242778b5a84bb12f42dc41cf8d3e00d2073c58b01d62f8201ac773039e00d407385050b1a169c6338814839f039c3b981cf006a00342c685050db100d628280e7116e2e540e78bf710ce3274278803506160a0c4cc882b10ba09741d4430b89e22fdc19e830b06121b6c42d82830aea2c7c20c8658839f13c428280e7172a0554408803501ce22dc5ca81ce916f1634282877301ce00245ca86d98b4e319c4534505972a20a40738665172a229a073c6d9006a141402280e710be1ec2429c4891aaa214a44cc1e704bd0d3e265853715c62b9a0cec19d093a12fc2078d4e839f0d3c47f81ce8d770d5432085db86aa1e6a209cd7b179a16e419a841281cf2eb465680e715ae176c35d47b18f62114a429cc130f6326fc32080d48ee70b4c01a46d9899634a401a84ef86aa29c219ec34f15b500d65ca88a7006a2e54414848702420cf43c584ee87c3086c48343698b4a2bf214cc0450f85075e08d80c9090e22745b08275041a08f201ac299006a17a44aa822b04fe151a00ec183003900d614c8cc7008a0f841b4874b05322e5401a86d903ae2f3201ac8a7091216945e680350b7229f43c58c53024e0b7c06a46d9913211a442943e1972a239c45b8b95112201143a585950ee61924453861b0bfa1fb43d888bf0552108c05c86d907c122de14c85a5172a2bf44534893842604ea43ec17700f121b62c380d0907f33ec13b8574903f25f402d80690445205e63982f0839f311c26681ce8f5b16944b6479398221c3a3a5cb9502d91cd6240847a8e43150443646ff842204ea321c6450b7d00b607b802d022118a61df80788b7f06c45ba45898afe277a2b5ca1b13f203e44b14561813e111225cc4b9132514e65b1816c898b16f42ba442988522aea245c2130b7d112628b88b8871708444be42dd9686191426d42db8a6614d426b83cc85a300540558462855f0ed41b5844881eb24ac4ec894b01ea27aa14ccb9501490a562c481ef1999012e0c4804a851b106c4ca41d588da22da022c2d10089012e0c08734808b0b7416c804503aa2e54490404580960064022427386820f52022c2d905ba248459a804480df124c1e2806f16c1016656c8814808b0b7416c804500960b6c02c81a104e6256c29c427383ca08662a082ae83cb20540e8ca871af50166303804505ba01644174123907e0a640c4875880b3016402282dd003e0b6c41085230ac20f5202cc815008b011416c81d1136d011659a81e505b2048c02c8d710089016614a8cfb00ea24c420a841b001e122a022c12300960b6c2a2801900b2011414680f38ec2007a022c04b00320b6416d82dd008a0684139404585b20b7402581230a8a0a543b4805905b600640d0852d03ca2a441038721091e2d642b5856904320fcc1fa81bf056608041a0804511b203cc314823081e71eb437487930a2e03ca02cc2d9052a1da410d804b00b234ac10081fd08a6224c2cc89d30af2309442d428d85b2012c00c81e505b6068400f897f103d09f64bf801e84e7017c40b4219840a15e458e899082470b6416e89210096048c15981fd0ae6114a091c12300b234aa0e4cbaf16060bc202cc2d905b60a54390805911c1048e16e82d91242012c0e480190245072610083ff071634aa091c04b05b20b6c14a872104e60acc0e481fd0ae615d413e8457154614c429a8cdd09ae2ccc10c8b77024616f213ec27d11ea2ccc62a4273809607946958c3110762ccc548821b0a6208146598339078e0a3403f8445107906ee2df81bb04e50ece5ea8bff198909ce547827311a90a6637f883f0e9509ce039821f1445079616e82d910fa2482025c2d9136e35c416c82dd12420b74025882f00960a6416e82d9104a20840148341102a33bc5ef85a68097012c14a81e51af22e641a681c9120d074614a82d903a2084c01782730ed1) (ReplayFast.packedGroup 6 0x194431386470c0a193c18786490c36035c1128317022e061c0db83d712ba159c5c88563080e057c126808704da2c142fb8023004a1a5430482ff057506de13985950c9218ac06488be830f153406b81170b2a1944313864f061e192430d8225062e061c1eb895d0ace2e442b1840702be0934043869b1609061e2c1881a822f1654324862b04e620b447380c99856032206bc54d0b060c5c13981b705f20ebc2d585910c9e191c328830f0c0a189c2ff8117051633e415e86870f6a1a243cb86eb057e158c211856708da035c669824f030e12ba145c7d10de21fc4211846d0516341425441b784e617fc2a6858304e60c5c1d785910c9e194418786270b56045c0aa85e5051633e434387b50d121e5c37585630846159c236824d19a612a40db84ae85170a2c3be4117822e1f0a2d5c72d0fb916962d58ada8b070c9413943af875e1ef22a6c4ef04e50f961f28213077512b621984ac89f7123c2da84530d92298c0e386fe812701343038bb111de1eb42d28127156e024c2c14273808a09ca25cc9b109f6271a139c54d04e50f56109809107aa07d2256c357174d0f5636c83d487e71bb45258a2687ab0a8c49e427387aa12b405281e504e60fcc58c81bf022e0246109802f1a6a1b6442b8afb124a02421f9c7f10f920fcc25c877c87e71644327830f0c9218ac1458a93090a0f1420e8b9f07e509ce256827301490f561ea85d90fb2177c256863c8c9b06fc58c463d814a347c58c463190ae011a2efc8150bb312b405281e507aa17641e28485189a11fc5d881770bbe0fd402a807916a2351a2efc5691a8e16f22eccaef03c91726109876887ab12b405281e507aa045c3be43d58b22192431584dd05160f543038a5a8b5f292c43a45ab84362bea2d2c98315b112b6256854d8a4607942a3c607003d12b602281e5091e12b439487ec895b12b41398c93153109ce0f2801704e62052282c7c3097308643ec44ad822e12b43f643d5973e0f52256c1e5002e0d043ec845995b22c4c2b643af99f21e0217ecbe30f7e070c3c14219878a197431841e589ba07920fac2130da615343b441e5808a07d40f283af000e06fc54c8523062e029410c801f0b1e0a9c30085ad05fa139210cc317014a08646738a8718c10ebe00381bf16420a9c30085ad09ca0d042dc88a285f7150c2d088a10c2907960fa831703ca22e42d241f583ca0bec0038459075e148c28a851f02da07d4425884714b206b400f8841107201c40a1870083eb1454423816d0a3e212c2d081f4875f0794291851502da12b400f83af05be163a256c16d0b4631e467788a288b3079428f845911721f1a22cc1e50a2a147c39c816c83eb30742a084d103ea2c021edc45706932d0406a43459686076217dc1e50a3e14543a6816d0eda31e43bb41e599ea001e0f281cf000e221a12fc2a104bd07960228007039e07940b682fb0c2e02e468c42fb8fda07960f2834505f6344c00381cf10410bee17d8007039e1d943d48049116606141f580b9179a227a0f2cc1301720d140f280a70c2d079660980b9000e073c2c6861703ca20844bd889f18f61e4c5bd8a870542050a0f2cbdf03ca073c2d08afd14fe337c25c8ce7140a09f21a2c1cf000e1f9217ec3410b1a307c4bd42fb83ca073c00388448583207c3ae428783de136a023cb93146e00ba003c045000e011c053870f000e029c30b801701720d0451388b5022f005c1a086170172289c67c879c808f011c00380a7002e0d0430b80b9144e045c05f82d50de9045e30b80b9144e1d0205ec4d11649011e00380a7002e0d0414340078bb2001c3858505000f07942ec8045014a001c28f880e800f079422c85d9008a029400b8a9906820d241a287b90b22191c30282c10e7633e430b81c101721dec2a38007144e1ccc6898740800f164432986110ca2189c327830f0c9217f42f080bd0c9a06145c78af3000e16ac2d482fd05f616bc2ef8117171a011c31e83db0b92158c20384ac8a8f33e42a38a271a261e623bdca271006344c3c4473b83ca16443298611014a1f1414387d30e76061418f8265005e16e43eb814b0ef51cee2dc873a8fa716e43e947c58b721f123dcc01706821ee445b86168f7301142dc87b88bb307942ec80a5112a1454291888f0432214244ac5d90a0b011428287d08bb3225429181e5014a22e400f821903ca14542ec80a49173148c052801f0a2a011410c87ea912b225400b8617068222de05c8454912b01143874459803222dc22c870b8a3e225222cc4590e1514160f280a5101a344c28244598912185c05c801706821162385c70b116f0114392851f03ca0294407c5a51172344c4164725802e0d045ef470b808a1f422eccd891996017c2ec46df88d228ba2a3ca27101d0a1e2dc87be83cb0a1c0e781e511661d9436f846d0a8d1b7e0e780450fca30142a3c2df0e3d07960f2816d0a3e14542a3889518f2223a2a3c1e502da145428f87390a8e017c36f8c7911711b7e28a85d98eda17643d7454783ca148c00f80a702da0b7c2a3858f8c421d9c0598c7a83cb163c143870b0e4a0a1c36f81e505be0b4c60889fb09062b3c02d85e883cb1b7c143858f039e22dc13f88bf005e079236fc2870b1e0b7c36f48b788d2007a36fc045116e11b436f86f08e1721fc23682df0e151c9616f87248bb3070c2ec48b98eee))))) (q (q (q (ReplayFast.packedGroup 6 0x15d46248ba8875f073400a439b83fa0e6a1c8c39112ad0e6e1a984ed039e2e5462489e111d10e662bd857f195d08de1a985a10af215c450b8415189213ac6288399090211dc11b84c28733300c39a43538ebe2e540e5875f16c61024628835315be120c32b435389960e641cd85a11a360d4a1cdc40916c631445dc833508ee0f9c1b18b95099617342cd87950ad23004299439988122d8c2518c50860b0c141b2862d164a2594414437f837e098a1b2c02301490a2614485d6860b339c52c874f001e06e458b4263814e2a6210ec21d04c508d62a1857081fb03ec07e8956843b27f40048262835b06b410e82350c1e0882155c36506fe0e644a84263835a01140ec4195976a15fc635418d9ab6084c36c8afb10ae098c2e4412983861392067c0cf032a2e1a05ac607138633cc5a685b5116202e41a080450fb60e6c00a80b50eb204a40df81ad055618042d684e71246063452c88bc816b0e6c02287db0b6a0d045a680b919e622c44e186071886005402287db060a1e846388923031a02d445e4305927a028c10888bc82532d3405c8133025218cc301804505521f6a094c9c30736005402287db0b6a0d0467988b10c0e04a43d08c71124606342c381e9117a15042854129873622f40228b4d01aa16d459984fb060a04a21cdc0450fb616d41a08b4d19e622c430380c7019602bc3898759182a18042d683af03860e6c3d043af917a31ec0c684e287372d3405680af117a2ed440c438786de161c69e42e985d22fca1b9c3f712e90d96518838d129d08b61168786863327fc18c80f912e10d8e0348b5e826b245c09a8387123d0d6614f8ae8806b0d6401a433f978600d2196c6ef0dd10c265d28b2704810c1e2ad8a3b1486157c5144135826a285409a899f13ad023e04789a2860b086444942ff89122cc41aa845085fb0a7c6a24129890a0f14094425d8b72097435d42e78dee073a146c43b0b420a3450242818a0a1fb208ec92f0885014614d8b93176a0c2408e86590502014208ec11d16650afe28c87b2857b26fc37642bb878e0d341b2428d9326232a145c7ef0a261fa2136c4d71399075642788c1100a21ca0dbcc0d12f9064e25a8014831b112442c415797620f140db411f85362262064c56f07e902c620d8574812712240de406f9a06317202cc8a717d22052029c27300b2015c0298493004602942c68045050635ac6178d65037e083403784330856007c29185910c920b940ab80b9184e1f0a03fc52d0ae90166029806f086631640118093008a1634172827300a601bc02c8569153901661398023014a014c037843503aa10e4215843300fe0ddc02c80b101ae15fc52286fa80b3124c298853515fe064c02c8b32816302c40c680c88127008c052805300de10e41398093078a047c2a28abc823f0f144788b8b023e2cca11bc09b0bad07562688a590a82339c0588aff077e064a058c493016101be1398023014a08dc02985bb03aa01bc40a423786a20f0c69141d590ae0f843b440b594b20f842014053816a008c0528273046e02a402980b504e6124c25d8aaf17be2894562839a80a7181c00f85230046270c05a80a504e62d642c886490c56304c0298b0d029a12dc1b18aba80a72f7c4e18493097e241c029800f093a127c13683e902a604c40ea885718f5024e02280930b2109b65cf8d22846f270c11b84bb0a362fbc1e28907038e093e26c86fe846f270c5f380cb120e24f410880a283ab215c0ea811d175d014e1e2849909362aec02980791ad22ccc10bc11f11dd075659981170bba16920dbc28d0a61061e2c6815f808a0b92062c3c3002902d601182730b1a0dca058c059022d024e17e864880470114036802302da14541398093016a330c1f2854116a2063c0588bd6816b0b7c01182730922148c00f8c111975024e13984ef012502c618388248127008c0b685150a46147c26e801f0152024c2c781d50ba102a62ff82728127008c28f885d0fe1021e4e1890680b3047406281508047008c026806d04e6008c24980590b221924315808701260d041968cbd1ad5024e1398087004601645ec851b0812181c3524087804609cc02c85910c922f9c05c80cb010e0d4400a8b73012608441948c2e8127015c3f680b5184d021e139802300b22f9c06585910c922f6404383c3002a08440db40878a362f642048be70172015c2498153010e046413a8d6b037e309c3f640878a362f6420486071aba112c6178d6b00d22c3a02cc27300b2008c249832b0b350166139832504e6008c24984dd0bfe181c0af8ba3003e0164049808706a2215c2d28c7b042e0c1418380a901fe02c423040a98af62ccc11b8c96810f181c2ff84930772061c0658b33022e021c63d885707860cfa043c831130a354202cc5910c9218ac5cf802304e6124c0af860717460ee40658b3300b2342c0548149010d02a6249815315ba02a20c3c1870075057e139815502bd08de0658b3310f20b9c6c04217967208da0dbc27f185d061e04c8a5482bf1e143f6411780fe14cc10d801481af0f145fc40c98a6614c457f86288163129458f87e6815302c429b88490a62085c20780a90aa9021e2b68130804b0eec4b540238b06008c1398491004a0b7c6088c5d068200a446d4025803e17fc3b0402381ae09cc2ca86490c56008c40680c91121008e2a685830b2a) (ReplayFast.packedGroup 6 0x11400880bd001e0b4420b80ad053e02d40028c5b05ae271412a84ff19b2015411c8575021a1be41fc80fc816b162c008800f05a205f40758465082e190404a829f016a045412e8125028d045600781d919b2090427f825b098902d6008858b0c8202f400782d112c202d4008864112760d7a05ac58b0022003c168817d01d6119420b835d03b20b5c5ac8241040210b405084b30b4d025616a80ad01d60a7c008800f0b16011422784650f6207bc63d82cd05ae0b4c1858cd9164a13fc2558aa504060e4401d809507fe0914034821f098602d425d811500960c1c37340b5816a007a261ca67037631fa05ac0b5134e012c48640b588d611bc05a44ab853e01143d880eb0b16119400882d3001e0b4420b81ef059a05f463d80ad040a1d5c60484aa89771c6c00f44ab82fa2c9a07ec83701fa12aa046c08d075912e61b58464896b161c3a144af922a114a178c96b05e112ae49f810113dd12a62548d3c87b328744d083d9143d12a64df855c894702cc53d444b8896336224ac2731041121628b801e890306fc01a4477808a1f720a6c14d008a076c05f80b908ee100429e447788021dac3b1414d829a1c8c38b851f11c5101e20389e8827f256452089f08097012c36b86e1030a1b8a025c04b027e1cc2238cbb90149112e00786c888930cac0d0439181ee181c62d42858b460e441424441814e16421e1cae50c960a9c1e18590887306fc17d44138c0e104a219c2b301a908de2cb8c5d085208da1a7c9c102510aae155834e886312044c6442b8b3e206a136c4d104d9047e26c811e83e313540f840358d3e00d2174c17505d110a61ad86ba837715fc0dd42b197be2a0214bc2b1052d108e229841f8b322b0219fc1bf01721a7c19f440f83a60f3667981ce865f25140e985cf13320a0c3ae89db065d0ef665183bc8503074c14043bd899631ac546818d1a290eee6318cc3081e2ca21cdcbb900110e46265821d18ce0eea1a9c41f06a50e261a38523002d0e0625c89ce86fb147400f434f947228cc1c0895685f72edc0e742f786b614e2085cc5b0216054a11ac4890ea908662b68a27081223ba10ac2d3004504964b78124835f0a6c40b4125914e2a5409241ad8e1224dc36e4125835e049417d8bb2824b06bc0d682150902299c092889d0c2908562d08c8d086208d20d7c4cb0b4215dc0d7896f191906be2d08bb3035e22845a841af8b4211020d6c4cb09d6132c27685a10d4e1684265834f0b9a06b2064c0c9042a21d2064c045042a032457785a1079a06bc2a8421581920d441ae83570b5e0bdc42b8b1715de0d441ae83570b5e01140d7885714ba26f406485a305ee00542ce82190b7a08541c8421981922bbc2d083cd090a356423c8c7704310bde0078c20835f2bbc2d180c9035e0e2210cc069087228241cd41af89460f141e0837d10ae30242c58bae821b1c1c17b40e193860052064c4850b36043407084850192358c0d7821917a6168c02a8079072329a449042a38d920af213bc84d118a06143bc41af81c212145c2410d81c212140648d6300aa082c5c2807881c30a0c07083c1127a08f4107801481c306bc1c883c1077a11dc00782a3164626f417a842d04ee015421c824515de038410080a081c30a8c4de800f1646168c5dd85a1034203842d1810d034106be1c883c1077a11dc5e28b8902e209dc6b581af019600521c8c423090a11e2064c4851ac6036c06483910b79108e10c80450711107e2658c6b039a34541e5801486ff132c54441e5800e0dfc0f2441b86aa171a20ac60b06011026056814901a9076e3ef81da880f28844a443f7839e23a2175c2eb19110fae5e6888c87cb15e40ff84ec87af011406a41e183c212fa0a6c14d0eea1c720a6c5150e55020e0a6808305b222121e9c16d16310efe09083be879f310400a43cd81ae05521e3c1c714ed0f0e0df874a877f26942e243bb962a323a1c8c20b04810e3e4fe8008871b02fc0c183ea84c320bc0298820806300c41308a9110f10c66350838e85cb01d4222807d14dd06062bf80b68037006c0c080450fd61fc428987e48037283400d42818b3a2f4200dc01b0785076e14587e282ff11bc2a3401b808a1fac0c087e500360b541398029068225ca00dc0450fd6076c2c6839103021f940fb817f0b22193c31784fd0a76194c30886490c561f240fc81fb05ca1bc416282cb00360a0418c87f1190629344154319808a1f240a5877d0fda00bc3e142818de214ec0bf85910ca6184432886270f921f7423683190fe225740a587d105021df218cc6f10fba11b45cd8574830301140fb838c82ff1d2c6c3401b82fe0c640c481810ad627fc00d8976872307dc16983bf00460e441dd43c3808a1fca1dfc04505c21fca1ddc2e1008a1f8c02282d3073f008c3f24391808a0e365ca87ec870b0e441cf838d070a254a1cfca35073e25420cbc19700f1087610e84ec8737036c2148ace86a7132c00682131a52224c5238d12846f161462e840106aa157469e4229830211c2040c35310c202041e983cd172a10540fe857481030d4c1cd85790b3a15d462484eb06b6002443086c3082a0f3c2a0808115f635f411b85cd15be12541ad805f1012209440d87870e8a20bc28e84ab0452061420f8834810308dc1a9839b0af216641dd80090aea21843618afb01022e0a1ddc3530736)) (q (ReplayFast.packedGroup 6 0x118c2bc82891951025e55c84730301023e29b82db011e284c55c402d89b200b204ac021069a17fc30384b10422071c4be402d8422039a010c5ff01ba025c2ff8607012a00841a6879505da1afc31c802d0bd1025e010834d012e05842ff80dd8826204204bc34d16620d34258809500420d342ff8607089e25f400a80e301ba025c2e9825881bb1d74111806907e1025e07185ff0c0e1e54612802d0eae091204ac021069a025417688a6812b0d342ff8413012e06c4598801514da038c04a8463022205c45f040978bfe104c04b80e3018e32a406e812d08c205ac1d38110812f0d3449e4087802a215c67b40218bfe181c00d80211606025c06f8801010d037e1a680211606025c06f834d0bfe181c536820f12f9037e2ff8607003625f430e87e104b60c541078c99002902de0718014812f00841a68097016e1184071893c816f2f346098b03094a10345784097869a02d2010c34d074e008404b816f02f2044405ac0c71279025e01083a706d60d340e385ff0c0e2cc40a18a6d002a12940718ccf022202dc46481a905d60902010c01b0c0e17fc1b58021010e0d3442b809714da005407180b705d625f204bc36b0c0e0d3442b83a712be003c10782f512f2116c50340878b662f9402d842d047d008630383a712be0d3400d816f02fa05e466281110c720b7c186401b8036021408a815b00420b54043858b0362190c31080eb167d021e22a8c5d188e04140d686208037021c010815b0b160454042801b0c863172043c2d50b16021408a815b0042006c321836d0866115200dc115012e021c00d85b4810f0454623858b004206c404b8b5901be07bc07582cd091e2d1404382d7010a304c22b8589016a05d407681270b4e0c2418883ed04f503b60ba80eb0b1604bc0968a690b4e16f41fa805506ea1c1a06fc115162d025e08a8bed0b1600840ad835f012e115c57a811517da021405682b9114d025e042885e80430b5404b80df18ba0d3401080cb002a079c04b80df18ba064461a80ed06d60e9c5034191812e037c0428829010a181c62e8b8103d5037e04b802101be06dc22840df812e00840ad8115010a1224241844f188e037c082c04513e5037e310836f13f6196c553810507590086303815b022a02142c580df08aa311c2008021162e051a04bc1af012e0b5c67483b9000e064204bc097022a06bc5f68a0283d72fe445340b58b1603ac17e82eb0599025e00f80b50b1606bc376808502b6045462384db181a028c1b6809707660ddc03a812b05ea204204bc0b5035e162c376808502b6045462384db181a028c5ac8c13089202d40d783b90dda025c5f381eb022a304c0ad80850b16311c5ac84db181a08f4194871083d7056c08a80850b160e146238005038a136a05ac115035e304c0ad82d7010a162c0fd8ce9144e001c00f8c4706da051c0f5833b06c62f6c32a809712fa04ac6938303016a0aaa0fdc15b022a02142c582dd188d07ae0d7815b022a02142c58c4705ba33a40f58b6f028d07ae04b837a83b30dec43841af82b60454042858b188e07ac0d781b5050d06be0f58115188e06bc04b81d902b602140fd820309b61d245ef83a1104e0812101c1af022a311c0f584d5139907ee0d7858b08c907ae08a81af0b161ada0ecc1150b16119461f833315ae006e6238751173a006a0d7c15b022a162c07581af0c8a0d7c00a8c0d014606de0228158835f3174042858b035e16d40db82c0835f3174075858b05960b1c2dc81ae838b303412141ad81d60f5a0c8c085144e22920adcd6f022a271462384cd0c821e6a0acc01b01a9051e26d85bf036d0456042829b105102160228037053a0a7c04280c50b16005408a85db089e0d340324123892e064208ac2d5008a00dc14f8c5f010904362b48442818b031400a86c9137e0d445ec4085979a021401b40e78a66353429b40df869a1152042c29b102900de01b840108aa162c0108d80806f311c26c84d7002a0b4c0758c470196006c2c584cb006e0ac41cc403797be03ac14f858b08ca30fc2dc8417006e19042808147059900de14f8451188e16d42dc80eb0b1611944468c3f082e2f7c22a82d7001e004426381a10c420db424580df0ae614d4073817d085a00dc1da814f0df203f416280a7110202d4471808507b1039e075829f0b160b3465a81fb048a053c1da40df82b614ac65a823c804303ac00d82fd0b16118c0bb8020812b0e9c232402198262f34073401b812a03ac2c5801b17e202b4533800f0c420a7c022835705260d64010848b102900860ec80071155006e04a80eb0b16003c3108463015a0a7c008801b008a113c1ad81d9196a05f416b82d30b7e166c5da85a702b208ec184401b8036025416a8357000e0b4c16b80b480370254075858b08ca0e9c1d2846305aa02b41a0804506ae0d6c16980eb0b1612e431081a1003605f400382d715f2238c13287570c2a2d3c162802101fa02f6203808589ee04fa010c71d035a0cb42fa86e8803730642c580eb0c42003c1bc829f059a0e6416b81eb000e068446c800711c61cbc1b9893501fa2474125801b0a2602140e181c504de00842fc89431266175406f40b582460ad204ac09503fa0b4c2c58011001e0b4404a8641017a0b5414f80b5034212dc4e28b5919b102f6075829f0b1632d205ac2d5012a03ac2c584650c82) (q (ReplayFast.packedGroup 6 0x1dc00f888d02c901de01c800f00360294139826d00ed021e00d806b02be031c083810f001e0d7c2278acd150a0cdc0328d070afa021c2cd808d014a14c400f810d0631023600f8033021a3374474408788c200e400d8b7b093e04ac043407798d62082035c00f08aa336400d8039179a01ac03b812b159a117c2be8087975e025a03bc07500ee03940af407788c20e54231406b80d6006c03b817b02e2057c32f811080ef003c6098bcd08a611541f38cd90072006c09584a5163e105c03b8be10ce215f429880b680ef2f3460984a5082e006c58f8acf0072068c007845519b204ac636845307ce01ac5b2835f066e14c4052810910ee029409a877080d701dc00d803900b621bc033815f020e01ac5ef85b911aa2b3c66783a880d7006c0af8039020e016c035800f06be0e0c19b83331a0e11840438019092e2654046408788c200e4007801b159e0744635892080ef00e407b800f0036057c22a844b1686001405080148073100405180770bfe124400d80cb0166166c599815f0656054c01c81c704721d3c29b403980ee1244059801b001e17fc0518c5d01962ccc0af80870a22075c01c813a810f006c04385ff0146034c62e80b301962ccc0af8587018a335c00081d6818b006c2c38c7b00420a92059c0870146006c48480b318ba003c24885ff00ee042c065801b0a2203144e18333003e00cc1728507088603bc0cd8d36818b124462280770196006c00a8c5d001e028c06e8b0d0189037603b80cb002a317400780a301ba063c062cb890189037603b80cb002a037415c8c4d00ae09d406f40dd8196005462e800f014603a45558bcb01b903a6059807701960054248851118ba003c0518ac3156e03765f780c5968607341fb408798ba032c03b85ff0922003c00d80c50a22021c62e84910bfe042c065833315a615f446e82f108c2103441e40c5810e0ccc569857d039102f600d8920814731742ff849108a6006c2c28d3d0666032c59a8077001e00540438af5181a028c611869f046d01de2ff801b02e61004065814900ee161462e84650666005457a81c480ef02f40598401028a052406585ff003605cc007815f04fe170c03b819f1106152c1748d1d162e040c07e871900461c9a03bc5ff0036057c200814904fe01dc12040a1866620f203bc5ff0036057c2008149001e09fc05e80b301a6051406585e901be24f40fb82010a1e01dc08c820b014210042ff801b02be052400785e9019624f410080b306e203141a885fb003d0316007801b0bfe1004065815f029217a449e837100d602f40598201092204740ec40a1819601e405080e1088501de007801b054a088c00f806900e601dc2838131076600ca05ec0b30802034c0a2814901961244007859b166602f42d3832901be09041228d65127a031410681f70402007c22180a10a1e2d840988075132a0e7419c837a817b10040658b330166034c0a285ff003605cc5ef8d37017a084c10882a5002a03142188c4b073902f62ff801b02e610040a28d3700da032c5998149001e090429b883b04a61d3c5e581b30016127c09140b389de17fc00d8b730b3a057a01cca91125900860d8824e801f003c010801b1822166456087670c4202cc63d80e902e600e405bc0a5016d00e6303801b001e31944fd80210c320e1c5e68acf00b61d9c31080e9163e0dbc65585e8801f0114010801b001e02f401680230072037422980d5015e02b40768bb5105d03b600d800f017a00b401188e881bb003c00d80bd005a008c24188aa8073003c00d80bd005a008c4558401017a01bc08a827f01d900b605e8039069a181c08280dd00de00b408ac1c703ad0376082803906b6011401080dd09062f3406a84af015e2ed441040dd81ba00e2082c03906b6234a076c04500720d3401086070f162bac20480df965e091206ec35b113d02f600780210036057a05bcbaf105d003e0228039069a008400d8585158216642298d3d06d60e9c05b800f19ca071c60681b50486281c0a4811b010e205205bc02100720d3402282e100362fc4560859908a6161469e83a706b6181c483801505a206845b380af015a21a40a389a5102a11fc294852f12fa07dc37c80fd104a206c3a281830179025627b84068073008404a801b08a2166401c4097892a20ba04ac0450b9e0b8422a809518ba008455881bf0172006c5ef8c5f015a025c631842f087e0bc441780230fca249c37c846d1035025e5ef84550042025462f80ab18ba26fc00d83ab0b72181c1008aa1012e2b3c4c28ab91a11025e15783b0812b114462e8607000e166400d80210b7200e417080951a26204a04ac00705c223a201ccac102bd008616f802108a2166456085b90072006c046c0a5114900e601c82830042115430385b9011e298c2638bc106ce11442ff80950a5a09044d1814f0119025601080390ae61142047c013005900e601085b90c0e00e401684c6807300e40108bdf0c0e0d9c22a8a63057611442dc83ad029e301c6b28814804317fc303834d00420b7c04a84890906113c01680b7011e09642e98ac8811f27ec0478095090600841a6860715721184073888d06d608342aa8530811f181c1a68021012a120c016844f002a038c12c834d0c0e008404a8483005a0054071844f0912166416f85ff0ba6279c628808f0426025c29883931556) (ReplayFast.packedGroup 6 0x214c622815e8023002439e400d811a00343248441002200bc046800d0c92164428f86c4805f02340068649005e1b2c4b386c500230234008800d0c92164434e86cf062e14e41de80a30d12023400686490b221d2c0df8086805f1b4436784d1011a004434e8d3314b21a2405183210d8a049410e83c30d7219cc2f18b8e801b011401e86cf0d3a003414d8036801b1b3c00681bf007a1a74017808d0082001c3678011062e0efc0478213007e095c3b4857f0e9e31aa020c6cf00220c5c048400d808217f4021800d0d9e00f404682a7008e09cc34684cb06a62dfc3b94047807200f2006c00d0082010c01e85fd0d9e004418b808d031a09cc069400d8082010c367803d0bfa004418b808d0b1a003402b8077019e057a021c043016501062fe805a807b01140418047008617b4046804f007a1a0c456867e807b004401e8041045e1a3c0e186bc809f17b402740838bda1b3c04684cb05f606fc022804f817a17f4027405b854e1a2a023c6cf0bc2020c0228019011a016c00b808509960bec0df85fd054e011a042c0110d662e3c33740838106010c362808d12ce0c14365408387361b3a03bc08d0052034a02dc0110cfa2e3c3354043808a010c34940478cea004404687dd002e01dc1c7868c808717b4367808d007a010402380430cee0d8434c84cb01a20bea021c043008e1b3c48c81bf00b61a641ae8d2880b7010c367808d010a014a021c5fd054e011c34b808d0c36010c01e81bf000e2f2462e40478bfa261c050805b008e02342f6803d0082073c00380830d9e289c090898b0196215c4ee80148143016c023808d0c3617b4021803d00820d0463781cf01420d841ef86788143186c021803d07be1aa2041c6ad06c219ea02dc5fd0ede0aa2023c0110ca618442fe86cf0426011c36c89870c61011e36785fd0022023418b8047077e261c00340478022023432986110bfa1b3c48c81bf008e001c2bf82a911262c22027c2a70ce900fe3678011062e084c65f83bf0141004600886a3011a02dc01186c48023023400881bf07990046022805b00221a3c0468b19008a1a3c046874b037e074c043868280230044351808d14be2efc20780c5007e05b4053853918f22a8c5548ac50d96013c04140c5811a010c01e874b039e13c41f18ac51395021e01e80410585004604686a3016e008c008869d00b61af404386cb0d3e13240e584eb06aa21b2043c08d016e004402d86a300461af406287ad0d6a2a7c2c8866710ca0df202dc08d018a016c19886ca80b7023434e86a3016e008c2c386c50d3e13246808138807f031401f4011811a1a8c00880c5003e00fc0b6851d18f21b2a008c6a30faa1a8c16980c50d4602340118011155a1acc16f8a9f0cc100fe2c8808c8023168c046828f024a073c633805b081e297c5df81cb0c7e004406b816d0a72132c63c803f130223dc027808681af010c01e804113961b0c4dc40d3854e1a3201fc4cb050a168c2cd803f007a010402f80d310c2035c07384751335035e069852d177d034e046828500be073c2658ce70a621b2c0278b630106297c4ce8b3a81a319dc2f6803d00821c12062c6a3016e023401186c5008a1a4c06286490bfa023421c82a6818b132c36740bd807a010411840b785a61a8a059c4410119028649282da811b1ac405180a1011a1a8c05b80b30d7102de5c785e315ca299415440b392161b52050c0a10ce5028e022869281431b540468bf10d621a74051815501ae1a8c35c80a10d1102be090898b0bca046c5dd40a1808600f40208cd10da208bc2f9861f07ba1aaa012c2130049023617086d4810f1b2c01e8041011a021c4d589ad13ea13d44d9408d8d96020c01e8041137227d41c04087807a13dc27c89c90a5a26d2041c043007a2d2c4d7402989ba1634011805300d6020c00b8029010e0e243c840878106021c29186de810f007c014c273002e00e462e8c65068200a43d7408380460d940298273002e1e5c40683bf10f5005e0438053014e020c1678cf90a9e014c05380168107020c2ff808700a6029c67c8083008a1f7437887c902fe06242ca86530c22052c3f883050fd6153c0144083810e014c053808319f2011439e408783ca0894043808d104a05544518097931604841f0885705e90236182808d0b2212440538523186e007a046c0450c9217f4046851f13c61fc2046c64f061e01140468cf90fa21fc42b3826b042a1f22046c08711760c14461851f19f211da043c02906823172041c13304e6029c67c8045026609cc053870e80f3098c1394077971e19b202ac35f14960f143a34021801e00e45ef8c13004233cc1aa8125017a132c02a8d15015e031c53d8397033a0e7202ac3af07160052010c019007201ac37e8c1317be003c02a838307c600840d3888b03c1008603589c300721bf46098bdf003601dc2c384d118f6008443480d112060a9203bcbdf00d601541f1800f00721bf4609801b17aa078424f88d5134a098202ac06b182600e4007801b00ee0154041849d093e01e405e8d69147a15ec53180450951020e0358bdf07da304c007801b097e078404184631572161c07f892080ef006c0358bdf001e12241fa8aaf144a021c0ee80770149021e244806b07ea2f7c0078a2503ba23a403bcb330a6e0844070406b80d6003c00d815f021e041c04385b91156)))) (q (q (ReplayFast.packedGroup 6 0xfac2f38d691aa60144600404f9596140c2088bb2809b008c0278010808f16e4020401d804600745b189451815007602287ed011200460118b95004601143a5808f0fd90026011840f0046004405284cb172a329c0308023002202942c680090b762e545b18037099603fc4a28b7f0b8e049442b858102be29b425880e3179a32a42308599159e021a004c4cb194e2dfc2e38945001204944358bdb06c60c4c0408bb3021a020c0af80e3145500460118cf30046049400482df01e6297c66381bf083a0114023891b0de2004400e8a9e808f331c52f8b13024a16343ee875b0e2a21fc3d180bf009200b447940378396074c2658ce7080621844364023804600a400f85230e49008e01187ff0006029441080af0081008e011889f00460b7c02383690e06306c16c82df0906013405c803701162cac0908023104100de05c8023006e0fcc4694037808e008c05c8a2706820b7c1b4870305b201c46a0803707a1022e2418007068a0f6a026c0470046007c0368039009a001c0df808b08d22c64292816d084e31e445740718eca301438f404d804601b4023801f091e01c402688af0a4a1ca2038c48f003e11a4419804785b20e7a021c04704e5000e15b8273108a028c15b82730b1a1d940218887000e06fc03887a900be012402287e516320a9c28e86010be208cc118826704d2057c0fb820101e223ec47681df0412000a038c58d00d5010e05184f30b1a01c44bd85910c9201140214071856e09cc3b280a309e601143f280430c92164413e8a95116601c4256871e80870adc13987e5008602942fe82a7037e0244410404380860adc13980a5014613cc3d480a901922082054c58d11ae25ec1358591064e2fec324841d0a7617b402183c50a6a360c06d40a3856e09cc05280a301521d9405980b70f5202ec46b852504d6011400f87e504520d2c38f40bb99ce0f1444f40b781660adc13980a501520f5441040b3856e09cc05280a909a202cc4108c6b03ea227c1e588568167001c0df82b704e61d9444380a501521ea405985ef15ca0a9c43340b3809208cc118826b040e296446b40b183fa23f2054c2b704e62332051c0a3056e029458c81bf000e185c05c82731a6220841f9889e81470adc02282730fc90286643819280a7014c3ee408f96320cfc30b405780ae1fb2046c2a113b9022e4b48006811306fc1e94061861a0204563402b865e018401589bd0456173c4cc828303a6082c1228089016220fa044c40d0db60012030c57f0b9900ae015829b188e13340c980eb187d00ae65183bb04560a044cc82830b9a074c548857b099a19a411e8c570416119c030802a810f00fc0bb82ee801b022c1fd800c810b0004276408389da04940ff833d07c901de053864d039d016e0ae83fd01120c04305800c80b3304c0ac8bde80af029c58c400d801a172a025c04b002e1702029c7cb0f9901060208855008622ac506800f11521e7402188ab05c220e4029889b008221542cb889f008a1f6413589e30bfa18340a58b2d030a1c342ff875280a7010c455804110aa165c44f80450fb210dc4518c1301722f7c15483410c0216b45a481291152327c3ce404780860b5c455404390b6010442a8043113e011c17b8b18808f010424088548087010c3ce801719f2010442a816d0a3e145445487211145010e020800f10a901060238057008a1f6402080430a3a148c4518549113d010e02382d5008501460e982e6808701143ec80510b1a011c0528043163235dc44f4051808e010404182d300a2014c0df802300b6227a029c045194901462ca86490bfa01143ec82a7008a1f640df82e7000e227c02981c300b21e72023c0450fb201043868047115601dc3a98d7f00a220e402388ab010714940b6851d115231e4451407780a220e402388ab008a1f640208077037e016c44f852319f216543ce864904fe35ac61e887a80ef011c45580450fb2010448d4051808e22ac022870d0fb20104028889b00ee25a4020805b113e148c67c85950f3a19243298c3d0c2221ec09b8b2c80ef30143a94051808a1f6402388ab0e1a01042c986490bfa014460a875280a3011c455804500821f64028889f071e016c45481bf0a4a1a42028c00d008a1f6438680770176030402388ab0082164c324862b0d5e148c028887b153227541a383430382228c2d483050c7622a421086c702ce0e8c12684050a7d01462c98649008a1f6469d879d00a6229c00c8051102901de02388ab008a010460d87d880b7073c2ab82fa808f2fc43868585008a1f64020889b05c220e457b88a9008e10945a680b9186618945d04047913622a421289110083011c386846f08d601044554047808e015e17188aa808f011c44f846911360f34027c1cb05fd011e1bc84dd008e1c34237846b1156226c2cf8489086e16146098bdf046a0b5c69e84c106a22b5a023c2d505c6010e05488aa80832fc444d403f881a21f201bc493078a086410b83511666055c58b83cf0372291a016c2b3137e2da401784eb0b7200dc5b184c909ba00b40dd8810807b04fc07d8101128100de26489cc805f0acc22784e9005e03540568ab1137e21a41ad820106ba161c320815f168a24a40e98795006e02045df85a318ea2b1c63b403786b613a41ae8443003e00cc07f83b3114d00be149802f15622712017c2b30912) (q (ReplayFast.packedGroup 6 0x1a7c0178c128087000401b835d06b6001426484470816018a01bc02b0002001401b833507c627441af8b1100a210f4244805b0316143446880890086195c2db83c680b712240f681e902c6195c044804280a300dc1f183b700060d040288045000e00a40088323009d014601b833507c601441af4037800600dc053800500561224028805b0126134c0f48b7880b71224229804501aa02b40514051874a0d340158005120e17fc0f8832502bd00de00080488057000401580af0006029c024402b800a0d341d285871a0e012c22980ab018600540da8b78804f020c03540018056009c022800500b6161c03b80010992308a000c0270056016c03b80050b0e011461180051962009c015805b00ee161c2ac84f309ba04941aa869f045601445ed83630c6a11142b085c7006e0884309831500f602642fc8001094607dc088807902be03d418b8271048e09241258a4e80ef00142c3807706aa132409c4077800a0d7c28485690096166a02dc00507c6339c004402b8056009c022800500b60d741a882d502b206aa02dc1ef0a1e0d7c34f84cf0b8d00ae002838f004e00e4015835f07c610d4673803f82aa008a015c5090ad22dca013c005074a10fc02584530056274463c8295004e07a40de815e8057028c00b80ad007e07b44fb40058152016c1a08005015e000c02281db0056279403e402b801e01c2002c083008a02a40038341000a12441c780030072013c6ab801c800b02a4022805b000e0d04002807100060d34217843f13ca013c0118019014100160088077000a0d6c1ae802b10d600a4627804e80571f3c01540af86b6208a054caa905ae0b8c21185851a7901860258452807b00f409f8a1101f2263a02dc341015210ec1ad8bf10006011402d80af13ca008403040af85be0114001805b029a0074007806081532fc40368071015210a40af40a9928a0bfa038c071090a000a00fc425003d029e290801e808311ec02040a588fa0102051c47f0081025e1e2804081230f24020408f87820102045c4990081022624d8040810f125c020405782420102025c4830081006604389bb008a006417c8009010606fc02b8007009616c41df8076810f084c00440839a820102009c013054500ae1c7802a8007000c46c40818006202a03ec0030f4d01e6001872e80ef000c13b40718006238a030c003057d016e001828a80b3000c0ea4057800622aa02ac003100d01460018526809f000c3db404b80062132024c00311d500a600188968047000c417401b80062312008c0030ef1003660a80bf0279002600188e8800f1fcc001c0230006001c67980090046000c00382d5009500260118003000e006c00481a1001a170402580a7121d00260118003000e016402540038006013c0928071009e0a34004400380fa008c00d8045001a00a4001805500961cfc3bf87fb0ff21eec024838d00a2004202ac071005306fc02a805716c600a202bc4e900aa2dfc538404f809e0154030837f009e33cc02780550046015a02ac01b08e20022027c077009e018400d800d0082015403c884300c2013c03b8055001a016c467407980c2013c03b800d0082015403e87a480ab012c2478023008a015408f8c0e80b7013c025800d0d82016a03bc04f00e2012a027c023000e013c038c4410c9217f40df8045001a0a9c3f2404f8046001c03e805f00360034001804f0e7e1ff43bf87f904d6012405840618046006c0068061001202945dc80030fe901860308cf300e101860068821008a018202bc007037e00a2026cc91008100d61e58040804701340388035004618dc004404d810e00d603b83cd008a06fc01180570011008e0078081010e006c30380a500460a6c46f8040804700d4011401b80360b4c004401b803600d65dc8035037e0114026401b810601e400d808385a60034041889f0096001c0228bcd00a20d22041c08305a6002413c808302aa021e04b804081070b4c0414059808a0162041c009010301c45dc84a7102101f600d8079801e002203bc00d11a5016e15b80a70882193c329830f0c221594549814b0636094402d4071801a2082030c0770f8501360b68b190fd9012e303800880472074006c00d0072008c1394029808a015a011c01b0019005e23c8040801b08540148017001a008c342882c80872b7c0204029801a1e1a00bc01700fa00340264023801a0a6200bc00d002e01e40e18786802f09cc22086490c56029c26f81e5001a01141a087c108b20102006c00d004600a422080a7002e01845e38a99068206fc020804303c61bac3d181990f1d010e0208459000d003601180290882194c30886510c4e029c15b84dd002e01840aa804b0e6e1b943c686810f3e0c7418f846d089a2e8412581690019008e011804300c21bf426e8007008a0d246094055857a181c10c805507e501862ff82d504e5014e243804080a309cc3ff82df0005013e13980030fed003620a800c809b005c3c34033969a01aa011c665008100760e1834e8023000c3794009801208040084009801212246228033030d002601980f3003a00242218011037e011400f891b0fe2014c2928912803b00cc00e8011008a008c0268bc319ca2ac406a80ad03a62a3c414404d86ba2d8a019c02319e60b7c01180a5001201342218011008e0d54274801f006603fc02780011402) (ReplayFast.packedGroup 5 0x44040800d000d009e002801d0016244c0188443004e000c03080b9005d00660028018806301b4002801d00d6304c05c800b005e000a016c21114c6090c1f485368057005442b811704be2c5c0184025800e070c027401d80c20014015801d004a2f7c5b1803e804b0074065841a803b0014012802d003900ae0e9801c804b012c063841b08a100765ca80050011003e0028022801700140058bb90011002e002800f008a013c0038005001602e4030400b800600741a08046800b108c0128585002a00141718d3d0056002c566402b883e1142005c9c30b6a00542c282e31a7a011457b8005004a0b84005846303ba2cdc06a807300ce01d401c8907052200ec2f582551111002e4e180150b0a0b8c69e8af7000a009420b8ad7001600e44838b9d04aa07a46068b010cc62d4c04b8552801716144e1848f002a0b8c69e800508ba0114170802b095e09b4005817d1775002e3ca8828800b0b8c506800f008a00942c282e1002a2b0469e8bf1070e16641b58b3d08a20e9c00280cb00de30340da820511ca1b3455981a5166e002c41d87870df21eac49a400585c2005402285851a7a2b042cc8451074e00940078b3d06d60e1c5f88607141a00ac06a8ced00be33940d0857f015a001447281f915662ebc37c80fd007a10ac412874503060252002c205152207cc00240258846009417185970b0a00540668d3d10c60a5c2c04025804a0b8c2cb8585002a108c2548d3d18ba17ac1aa8075166e32da012c2e30b0a005426484b5010a108a00ac04500960b5c011801508a6114416a81588033008c00ac05700a6166c00a8325006a014c01b8025011a006402080a3096e025c0a9805d15b62fd443740378afe05040514035802a00d40438036806b005401a832500a6166c00c8041094212dc0a9804d05ea010c42b8069011e0172026c3ef15c2023c2168794806b014c0458040802b014c2cd801902aa00d400a8091014500d657f82f505e615fc686401580a600640aa8025011a00d40a88adb10ae005417a804d02fa028c29782c910d100d602980350b4e014401b81710c45014601a805300a2026c04e80670032055402d807f16ad016e03f82f280a3089c0204035831e065a012c0350145006602b8019091a010400c8325134a002200cc00900a6015c10981950b360bcc0488019004a169a021c2f505e605f45f5403780ae014c0524017812e005a017c007009e00a420c82ac8057338c2114005845a1be2000c037000a13241aa8b25006e0d74000800506b62ad453783550056010c04f809900a22cc40178d5f062900be015815f000a027c017405183962222017c54b05be))) (q (ReplayFast.packedGroup 3 0x2c024801f0035004e002801d000600640058011001200940098c13091202e40178087002d004e002801d003217fc006800b00b216d40098b4d0896298c070802b0045009600e800500d600842d38b588033001400e8003001600641a084190b6a00a200cc04500320094002801d0006139c3198bcf000d006600280270106007403580330b6a00643644025800a00740128002804f020c008c005002a057a006c0451226009c0088015001a00140af400d804e244c00680118b6a0f8c0084019805a0022008c48f0d920014229800914c614dc10d8022801b009c2da806d1226009c1f1800500f2006424780a30226) (q (ReplayFast.packedGroup 2 0x2d3400e800b000a001c0388587002a057c06380d9001d0036005801d000a001c038858700960192003c005002e001c041800c800f004400280070026007416f806b006616d41a880b4802f001c002806d0041001e00981bf000a00740018045000e138431984bd009d004e022801300da001400c800d801a) (ReplayFast.packedGroup 1 0x14005800f003a001c00685b50002270c038800314be002463d885700a9003e00689c30b6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20447 : (runProg 6 (evenMask 217) (s20447,get4 s20447 0) p20447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h66 h69 h84 h92 h94 h106 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s20447 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5505 u53 53) u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z7261 u108 108),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u7 Z1992 7),Z3568⟩,⟨⟨(R u7 Z337 7),Z5738,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R Z7825 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u126 Z2377 126),(R Z4237 u53 53)⟩,⟨⟨Z564,(R u61 Z6075 61),Z564,Z564⟩,(R (R Z1579 u29 29) u63 63),Z2655,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z770,Z6864,Z770,Z770⟩,Z1822,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u69 69),(R Z7419 u108 108),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2042,Z3689⟩,⟨⟨Z386,(R (R Z5828 u45 45) u53 53),Z386,Z386⟩,(R u121 Z1279 121),(R u107 Z2438 107),Z4462⟩,⟨⟨Z635,Z6720,Z635,Z635⟩,(R u92 Z1638 92),Z2678,(R Z4894 u53 53)⟩,⟨⟨Z807,Z6933,Z807,Z807⟩,Z1838,(R u126 Z3304 126),Z5296⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5637 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7485 u108 108),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2076,Z3829⟩,⟨⟨Z454,Z5850,Z454,Z454⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2503 u108 108),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6763,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1712,Z2852,(R (R Z4971 u29 29) u45 45)⟩,⟨⟨Z873,Z7009,Z873,Z873⟩,Z1902,Z3373,(R (R Z5336 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5695,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z7716 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u107 (R Z2237 u105 105) 107) u108 108),Z4027⟩,⟨⟨Z522,(R (R Z5867 u63 63) u127 127),Z522,Z522⟩,(R u92 (R u84 Z1438 84) 92),(R (R (R Z2582 u49 49) u54 54) u58 58),Z4771⟩,⟨⟨(R u7 Z716 7),(R Z6802 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1771,Z2897,Z5044⟩,⟨⟨(R Z938 u20 20),(R Z7154 u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z1950 u46 46) u54 54),Z3452,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z7274 u108 108),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u71 Z2007 71),Z3606⟩,⟨⟨(R u7 Z343 7),(R Z5743 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,(R Z7832 u116 116),Z1224,Z1224⟩,(R u126 (R u106 Z2386 106) 126),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u92 Z580 92),(R u61 Z6143 61),(R u92 Z580 92),(R u92 Z580 92)⟩,Z1590,(R Z2660 u116 116),Z4857⟩,⟨⟨Z777,(R Z6874 u108 108),Z777,Z777⟩,Z1826,(R u121 Z3059 121),(R Z5239 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z7442 u116 116),Z1079,Z1079⟩,Z2058,Z3763⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z2475 u46 46) u64 64),Z4531⟩,⟨⟨(R Z646 u69 69),Z6733,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u92 Z1650 92),Z2757,(R (R (R Z4900 u53 53) u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6957 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1857,Z3321,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5649 u53 53) u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z7518 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2080,Z3859⟩,⟨⟨Z472,Z5854,Z472,Z472⟩,(R u92 Z1374 92),(R u121 Z2535 121),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z683,Z6780,Z683,Z683⟩,Z1731,Z2858,(R Z4987 u53 53)⟩,⟨⟨(R u84 Z892 84),Z7021,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1911,Z3385,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5700,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z7797,Z1196,Z1196⟩,Z2259,Z4042⟩,⟨⟨(R u107 Z532 107),(R (R (R Z5871 u53 53) u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,Z1485,Z2596,Z4782⟩,⟨⟨(R u7 Z725 7),Z6818,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1794,Z2912,Z5048⟩,⟨⟨(R u84 Z947 84),Z7189,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1957,Z3505,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R Z7289 u108 108),Z1056,Z1056⟩,(R u71 Z2016 71),Z3619⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5749 u53 53) u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1232,(R u126 (R u106 Z2393 106) 126),Z4306⟩,⟨⟨(R Z594 u108 108),(R (R u61 Z6675 61) u108 108),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1603 u127 127),(R Z2664 u116 116),(R Z4885 u53 53)⟩,⟨⟨Z788,Z6894,Z788,Z788⟩,Z1830,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5251⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5597 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7461,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2064,Z3782⟩,⟨⟨(R u65 Z424 65),Z5841,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1322,Z2482,(R (R (R Z4647 u45 45) u63 63) u127 127)⟩,⟨⟨(R Z651 u69 69),(R Z6746 u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u1 Z1672 1),(R (R Z2766 u118 118) u125 125),Z4924⟩,⟨⟨(R u65 Z847 65),(R Z6969 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1868 u108 108) u116 116),Z3333,(R (R (R Z5309 u53 53) u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5662 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1149 7),Z7605,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),Z3863⟩,⟨⟨(R u106 Z482 106),(R Z5858 u53 53),(R u106 Z482 106),(R u106 Z482 106)⟩,(R u92 (R u84 Z1422 84) 92),(R u121 Z2544 121),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),Z6786,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u106 Z1743 106),(R Z2873 u127 127),(R (R Z5032 u45 45) u53 53)⟩,⟨⟨(R u84 Z901 84),Z7042,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1921 u69 69),Z3422,(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),Z7802,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2323,Z4114⟩,⟨⟨Z546,(R u61 Z6003 61),Z546,Z546⟩,(R (R Z1496 u94 94) u125 125),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z6837 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u107 Z1802 107),(R (R Z2925 u116 116) u118 118),(R Z5052 u53 53)⟩,⟨⟨Z958,Z7201,Z958,Z958⟩,Z1968,Z3531,(R (R Z5416 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5570 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z7407 u108 108),Z1064,Z1064⟩,(R u71 Z2022 71),Z3663⟩,⟨⟨(R u71 Z367 71),(R (R Z5819 u45 45) u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1271 121),Z2429,(R Z4399 u29 29)⟩,⟨⟨Z628,Z6715,Z628,Z628⟩,Z1614,Z2671,(R Z4890 u53 53)⟩,⟨⟨Z799,Z6910,Z799,Z799⟩,Z1834,(R u126 Z3202 126),(R Z5285 u45 45)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1108,(R Z7472 u116 116),Z1108,Z1108⟩,Z2072,Z3820⟩,⟨⟨Z440,Z5845,Z440,Z440⟩,Z1358,Z2495,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z657,Z6755,Z657,Z657⟩,(R u65 Z1698 65),(R Z2771 u125 125),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z6980 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1893 u45 45),Z3352,(R Z5319 u45 45)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5691,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u71 Z1167 71),(R Z7639 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R u106 Z2188 106) u108 108) u122 122),Z3875⟩,⟨⟨Z514,(R (R Z5862 u63 63) u127 127),Z514,Z514⟩,(R u92 (R u84 Z1431 84) 92),(R u121 Z2551 121),Z4745⟩,⟨⟨(R u7 Z707 7),Z6792,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1750,Z2878,Z5040⟩,⟨⟨(R Z915 u66 66),Z7071,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1931,Z3441,(R (R (R Z5396 u45 45) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5728 u45 45) u53 53),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1213 84),(R (R Z7813 u108 108) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2342 u105 105) u125 125),Z4211⟩,⟨⟨Z551,(R u61 Z6047 61),Z551,Z551⟩,Z1553,Z2623,(R (R (R Z4825 u29 29) u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),Z6856,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1818,(R (R Z2930 u116 116) u118 118),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z7213 u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R Z1976 u118 118),Z3547,Z5458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5513 u29 29) u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z7263 u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u7 Z1993 7),Z3570⟩,⟨⟨(R u7 Z339 7),Z5740,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R Z7827 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 (R u106 Z2380 106) 126),Z4243⟩,⟨⟨Z573,(R u61 Z6083 61),Z573,Z573⟩,Z1580,Z2656,Z4843⟩,⟨⟨Z771,(R Z6865 u108 108),Z771,Z771⟩,Z1823,(R u121 Z3046 121),(R (R Z5227 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5577 u29 29) u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u69 69),(R Z7421 u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2044,Z3756⟩,⟨⟨Z387,(R (R (R Z5831 u45 45) u63 63) u127 127),Z387,Z387⟩,(R u121 Z1280 121),(R u107 Z2440 107),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z637,Z6724,Z637,Z637⟩,(R u92 Z1639 92),Z2680,Z4895⟩,⟨⟨Z808,Z6939,Z808,Z808⟩,Z1839,(R u126 Z3305 126),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5639 u53 53),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7488 u116 116),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2077,Z3830⟩,⟨⟨(R Z462 u42 42),(R (R Z5851 u63 63) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u92 Z1370 92),Z2504,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6764,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1715,Z2854,(R Z4972 u29 29)⟩,⟨⟨Z882,Z7016,Z882,Z882⟩,Z1903,Z3375,(R (R (R Z5339 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5696,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z7725 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u107 (R Z2238 u105 105) 107) u108 108),Z4030⟩,⟨⟨(R u107 Z523 107),(R (R Z5868 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u92 (R u84 Z1440 84) 92),(R (R Z2584 u49 49) u58 58),Z4777⟩,⟨⟨(R u7 Z719 7),(R Z6804 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1791 u43 43),(R (R Z2899 u54 54) u64 64),Z5045⟩,⟨⟨(R Z940 u20 20),(R Z7156 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1951,Z3454,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5538 u29 29) u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,Z7275,Z1051,Z1051⟩,(R u71 Z2010 71),Z3611⟩,⟨⟨(R u7 Z344 7),Z5744,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),(R (R Z7844 u108 108) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 Z2388 126),(R Z4259 u29 29)⟩,⟨⟨Z583,(R u61 Z6323 61),Z583,Z583⟩,Z1591,(R Z2661 u116 116),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z780,(R Z6876 u116 116),Z780,Z780⟩,Z1827,(R u121 (R u107 Z3060 107) 121),Z5240⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5584 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z7443,Z1082,Z1082⟩,Z2059,Z3776⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2477 u46 46) u64 64),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R Z647 u69 69),Z6737,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1651 92),Z2758,Z4901⟩,⟨⟨(R u65 Z840 65),Z6959,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1865 u108 108) u116 116),Z3323,(R Z5303 u53 53)⟩⟩,⟨⟨⟨Z268,(R (R Z5651 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z7520 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2081,Z3860⟩,⟨⟨(R u106 Z473 106),Z5855,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u92 Z1375 92),(R u121 Z2538 121),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z687,Z6782,Z687,Z687⟩,Z1739,Z2863,Z4989⟩,⟨⟨(R u84 Z894 84),(R Z7025 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1914,Z3388,Z5352⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5701 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z7798,Z1197,Z1197⟩,Z2260,Z4055⟩,⟨⟨(R u107 Z535 107),(R (R Z5872 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1487,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),Z6822,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u107 Z1796 107),Z2913,Z5049⟩,⟨⟨(R u84 Z948 84),Z7191,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1961,Z3517,(R (R Z5411 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5564 u29 29) u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z7300,Z1058,Z1058⟩,(R u71 Z2018 71),Z3620⟩,⟨⟨(R u71 Z364 71),Z5750,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1265 121),(R u126 Z2394 126),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z599,(R (R u61 Z6683 61) u116 116),Z599,Z599⟩,(R Z1604 u127 127),Z2667,Z4887⟩,⟨⟨Z795,Z6903,Z795,Z795⟩,Z1831,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5256⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5604 u53 53),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7466 u116 116),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2068,Z3783⟩,⟨⟨(R u65 Z427 65),(R (R Z5842 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 Z1328 92),Z2488,Z4651⟩,⟨⟨Z652,Z6749,Z652,Z652⟩,(R u65 Z1689 65),(R (R Z2767 u118 118) u125 125),(R Z4929 u45 45)⟩,⟨⟨(R u65 Z849 65),Z6970,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1869 u108 108) u116 116),Z3335,Z5310⟩⟩,⟨⟨⟨Z288,(R (R Z5683 u45 45) u53 53),Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z7614 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),Z3864⟩,⟨⟨(R u106 Z485 106),(R (R (R Z5859 u53 53) u63 63) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,(R u92 (R u84 Z1425 84) 92),(R u121 Z2547 121),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R Z702 u94 94),Z6788,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1744,(R Z2875 u127 127),(R (R (R Z5035 u45 45) u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z7051 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1922 u69 69),Z3424,(R Z5390 u45 45)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5705,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R Z7808 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2325,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z547,(R u61 Z6031 61),Z547,Z547⟩,(R (R Z1497 u94 94) u125 125),Z2613,Z4807⟩,⟨⟨(R u71 Z742 71),Z6849,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u107 Z1805 107),(R (R Z2926 u116 116) u118 118),(R (R (R Z5053 u53 53) u63 63) u127 127)⟩,⟨⟨Z969,Z7203,Z969,Z969⟩,(R Z1971 u118 118),Z3533,(R (R Z5417 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R Z7409 u116 116),Z1067,Z1067⟩,(R u71 Z2023 71),Z3672⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),Z2431,(R (R (R Z4417 u29 29) u63 63) u127 127)⟩,⟨⟨Z629,Z6716,Z629,Z629⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2672,Z4891⟩,⟨⟨Z800,Z6920,Z800,Z800⟩,Z1835,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z5288 u45 45) u53 53)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5632,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1114,(R Z7481 u116 116),Z1114,Z1114⟩,Z2073,Z3821⟩,⟨⟨Z443,(R (R Z5846 u63 63) u127 127),Z443,Z443⟩,(R (R Z1362 u25 25) u28 28),Z2500,Z4674⟩,⟨⟨Z663,Z6757,Z663,Z663⟩,(R u65 Z1701 65),Z2825,(R Z4944 u45 45)⟩,⟨⟨(R u65 Z856 65),Z6985,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1898,Z3353,Z5321⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5692 u63 63) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z1169 71),(R Z7641 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2232 107),Z3881⟩,⟨⟨(R Z515 u43 43),(R Z5863 u53 53),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u92 (R u84 Z1434 84) 92),Z2556,(R Z4747 u53 53)⟩,⟨⟨(R u7 Z710 7),Z6794,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u106 Z1752 106),Z2884,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z917,Z7075,Z917,Z917⟩,Z1937,Z3443,Z5401⟩⟩,⟨⟨⟨Z334,(R (R (R Z5731 u45 45) u63 63) u127 127),Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z7819 u108 108),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2344 u105 105) u125 125),(R Z4223 u45 45)⟩,⟨⟨Z553,(R u61 Z6051 61),Z553,Z553⟩,Z1558,Z2632,Z4832⟩,⟨⟨(R u71 Z749 71),Z6858,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1819,(R u121 Z2955 121),(R Z5200 u45 45)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z7220,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u7 Z1986 7),Z3550,Z5488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5517 u29 29) u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7265,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u7 Z1996 7),Z3572⟩,⟨⟨(R u7 Z340 7),Z5741,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R Z7828 u108 108) u116 116),Z1222,Z1222⟩,(R u126 Z2382 126),Z4246⟩,⟨⟨Z574,(R (R u61 Z6095 61) u116 116),Z574,Z574⟩,Z1581,Z2658,(R Z4845 u53 53)⟩,⟨⟨Z774,(R Z6867 u116 116),Z774,Z774⟩,Z1824,(R u121 (R u107 Z3047 107) 121),(R (R Z5231 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z7439,Z1076,Z1076⟩,Z2047,Z3760⟩,⟨⟨(R u1 Z389 1),(R (R Z5833 u45 45) u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1282,(R Z2451 u127 127),(R Z4498 u53 53)⟩,⟨⟨Z641,(R Z6727 u108 108),Z641,Z641⟩,Z1641,Z2683,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z809,Z6941,Z809,Z809⟩,Z1845,(R u126 Z3306 126),(R Z5299 u53 53)⟩⟩,⟨⟨⟨Z247,(R (R Z5642 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7508 u108 108),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2078,Z3854⟩,⟨⟨Z467,(R (R Z5852 u63 63) u127 127),Z467,Z467⟩,(R u92 Z1372 92),(R Z2505 u108 108),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z679,Z6772,Z679,Z679⟩,Z1718,Z2855,(R (R (R Z4978 u29 29) u63 63) u127 127)⟩,⟨⟨Z884,(R Z7018 u108 108),Z884,Z884⟩,Z1905,Z3382,(R Z5344 u45 45)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5697 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z7778 u108 108),Z1182,Z1182⟩,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z4034 u53 53)⟩,⟨⟨(R u107 Z526 107),(R Z5869 u53 53),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u92 Z1443 92),(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4780 u53 53)⟩,⟨⟨(R u7 Z722 7),Z6811,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1792,(R (R Z2900 u54 54) u64 64),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u84 Z944 84),(R (R Z7168 u108 108) u116 116),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1954,Z3455,(R (R Z5407 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R Z7276 u116 116),Z1053,Z1053⟩,(R u71 Z2012 71),Z3615⟩,⟨⟨(R u71 Z361 71),Z5745,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),(R (R Z7849 u108 108) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u126 Z2390 126),Z4291⟩,⟨⟨(R u92 Z584 92),(R (R u61 Z6335 61) u108 108),(R u92 Z584 92),(R u92 Z584 92)⟩,(R Z1601 u127 127),(R Z2662 u116 116),(R (R (R Z4882 u45 45) u63 63) u127 127)⟩,⟨⟨Z785,(R (R Z6879 u108 108) u116 116),Z785,Z785⟩,Z1828,Z3071,(R Z5243 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z7457 u108 108),Z1088,Z1088⟩,Z2061,Z3778⟩,⟨⟨(R u65 Z418 65),Z5838,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2478 u46 46) u64 64),(R Z4627 u45 45)⟩,⟨⟨(R Z649 u69 69),Z6741,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1652,Z2761,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6964,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1866 u108 108),Z3325,Z5305⟩⟩,⟨⟨⟨Z269,(R (R Z5652 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z7548 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2082,Z3861⟩,⟨⟨(R u106 Z476 106),(R (R Z5856 u63 63) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,Z1393,(R u121 Z2541 121),(R Z4714 u53 53)⟩,⟨⟨Z689,Z6784,Z689,Z689⟩,(R u106 Z1740 106),Z2864,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z897,(R Z7029 u116 116),Z897,Z897⟩,(R Z1919 u69 69),Z3412,Z5360⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5702 u53 53),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z7799 u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2261,Z4059⟩,⟨⟨(R u107 Z538 107),(R u61 Z5955 61),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1490,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4791 u45 45)⟩,⟨⟨(R u71 Z736 71),Z6832,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1797,Z2914,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u84 Z950 84),Z7193,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1963,Z3528,(R (R (R Z5414 u53 53) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1060,Z7302,Z1060,Z1060⟩,(R u71 Z2019 71),Z3644⟩,⟨⟨(R u71 Z365 71),(R (R Z5751 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1268 121),Z2401,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R Z621 u45 45),(R (R (R u61 Z6695 61) u108 108) u116 116),(R Z621 u45 45),(R Z621 u45 45)⟩,(R Z1605 u127 127),Z2668,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z797,Z6905,Z797,Z797⟩,Z1832,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5607 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,Z7469,Z1103,Z1103⟩,Z2070,Z3789⟩,⟨⟨(R u65 Z430 65),(R Z5843 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1339 u94 94) u122 122),Z2489,Z4663⟩,⟨⟨Z653,Z6750,Z653,Z653⟩,(R u65 Z1692 65),(R (R Z2769 u118 118) u125 125),Z4930⟩,⟨⟨(R u65 Z851 65),Z6975,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1870 u108 108) u116 116),Z3339,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5686 u45 45) u63 63) u127 127),Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z7616 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),Z3866⟩,⟨⟨(R Z487 u66 66),Z5860,(R Z487 u66 66),(R Z487 u66 66)⟩,(R u92 (R u84 Z1428 84) 92),(R u121 Z2548 121),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z6789 u108 108),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u106 Z1746 106),(R Z2876 u127 127),Z5036⟩,⟨⟨(R u84 Z905 84),Z7061,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1923 u69 69),Z3425,(R (R Z5393 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5706 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z7810 u116 116),Z1210,Z1210⟩,Z2330,Z4191⟩,⟨⟨Z548,(R u61 Z6039 61),Z548,Z548⟩,(R (R Z1498 u94 94) u125 125),Z2619,(R (R Z4818 u29 29) u45 45)⟩,⟨⟨(R u71 Z745 71),(R Z6852 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u107 Z1808 107),(R (R Z2927 u116 116) u118 118),Z5054⟩,⟨⟨(R u84 Z997 84),Z7204,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1974 u118 118),Z3534,(R Z5425 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5573 u29 29) u53 53),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u69 69),Z7415,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2030,Z3675⟩,⟨⟨(R u71 Z369 71),(R (R Z5824 u45 45) u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1276 121),(R u107 Z2432 107),(R (R (R Z4419 u29 29) u63 63) u127 127)⟩,⟨⟨Z631,Z6717,Z631,Z631⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2674,Z4892⟩,⟨⟨Z805,Z6925,Z805,Z805⟩,Z1836,(R u126 Z3301 126),(R (R (R Z5291 u45 45) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5634 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7482,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2074,Z3823⟩,⟨⟨Z446,(R Z5848 u53 53),Z446,Z446⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2501 u108 108),Z4683⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6760 u108 108),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u65 Z1704 65),(R (R Z2849 u53 53) u63 63),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z859,(R Z6988 u108 108),Z859,Z859⟩,Z1899,Z3357,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5693,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1171 71),(R Z7680 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2233 107),Z3974⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5865 u53 53) u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,(R u92 (R u84 Z1435 84) 92),Z2560,Z4749⟩,⟨⟨(R u7 Z713 7),Z6795,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u106 Z1755 106),Z2885,Z5042⟩,⟨⟨Z928,Z7077,Z928,Z928⟩,(R (R Z1948 u46 46) u54 54),Z3445,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5736,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R Z7821 u116 116),Z1217,Z1217⟩,(R Z2345 u125 125),Z4227⟩,⟨⟨Z555,(R u61 Z6059 61),Z555,Z555⟩,Z1559,(R (R Z2635 u49 49) u59 59),(R Z4834 u53 53)⟩,⟨⟨(R u71 Z751 71),(R Z6859 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1820,(R u121 Z2957 121),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z7227,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u7 Z1987 7),Z3564,Z5496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5530 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z7273,Z1023,Z1023⟩,(R u7 Z1997 7),Z3579⟩,⟨⟨(R u7 Z342 7),(R (R Z5742 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z7830 u116 116),Z1223,Z1223⟩,(R u126 Z2384 126),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u92 Z575 92),(R u61 Z6099 61),(R u92 Z575 92),(R u92 Z575 92)⟩,Z1582,Z2659,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z776,(R Z6870 u108 108),Z776,Z776⟩,Z1825,(R u121 (R u107 Z3058 107) 121),(R (R (R Z5234 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5581 u29 29) u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z7440 u108 108),Z1077,Z1077⟩,Z2053,Z3762⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2454,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z644,Z6732,Z644,Z644⟩,(R u92 Z1649 92),(R Z2688 u20 20),(R Z4899 u53 53)⟩,⟨⟨Z810,(R Z6955 u108 108),Z810,Z810⟩,Z1848,(R Z3315 u127 127),Z5301⟩⟩,⟨⟨⟨Z262,(R (R Z5646 u63 63) u127 127),Z262,Z262⟩,⟨(R u7 Z1132 7),(R Z7510 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2079,Z3858⟩,⟨⟨(R u106 Z470 106),(R Z5853 u53 53),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u92 Z1373 92),(R Z2506 u108 108),Z4702⟩,⟨⟨Z680,Z6779,Z680,Z680⟩,Z1724,Z2857,Z4985⟩,⟨⟨(R u84 Z891 84),(R Z7020 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1909,Z3384,Z5349⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5699,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,(R Z7780 u116 116),Z1184,Z1184⟩,(R u107 (R Z2241 u105 105) 107),Z4039⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5870 u53 53) u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1484,(R (R Z2586 u54 54) u58 58),Z4781⟩,⟨⟨(R u7 Z723 7),(R Z6814 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u107 Z1793 107),(R (R Z2904 u54 54) u64 64),(R Z5047 u53 53)⟩,⟨⟨(R u84 Z945 84),Z7188,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1955,Z3471,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5559 u29 29) u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z7288 u108 108) u116 116),Z1054,Z1054⟩,(R u71 Z2013 71),Z3616⟩,⟨⟨(R u71 Z362 71),(R (R Z5746 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R (R Z7851 u108 108) u116 116),Z1228,Z1228⟩,(R u126 (R u106 Z2391 106) 126),Z4303⟩,⟨⟨(R u92 Z586 92),(R (R u61 Z6343 61) u116 116),(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1602 u127 127),(R Z2663 u116 116),Z4883⟩,⟨⟨Z787,(R Z6880 u108 108),Z787,Z787⟩,Z1829,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7459 u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2062,Z3780⟩,⟨⟨(R u65 Z421 65),Z5840,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 Z1317 92),(R (R Z2480 u46 46) u64 64),(R (R (R Z4645 u45 45) u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z6744 u108 108),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1656 u94 94),Z2764,(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6965,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1867 u116 116),Z3326,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5661,Z270,Z270⟩,⟨(R u7 Z1148 7),Z7569,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u106 Z2180 106),Z3862⟩,⟨⟨(R u106 Z479 106),(R Z5857 u53 53),(R u106 Z479 106),(R u106 Z479 106)⟩,(R u92 Z1421 92),(R u121 Z2542 121),(R (R (R Z4719 u53 53) u63 63) u127 127)⟩,⟨⟨Z696,Z6785,Z696,Z696⟩,Z1741,(R Z2872 u127 127),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z899,(R Z7036 u116 116),Z899,Z899⟩,(R Z1920 u69 69),Z3415,Z5370⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5703 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),(R Z7801 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2262,Z4099⟩,⟨⟨Z540,(R u61 Z5959 61),Z540,Z540⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2611 u118 118) u122 122),Z4797⟩,⟨⟨(R u71 Z739 71),(R Z6835 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u107 Z1799 107),Z2924,(R Z5051 u53 53)⟩,⟨⟨(R u84 Z952 84),(R Z7200 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1965,Z3530,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5568 u29 29) u53 53),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1062,Z7370,Z1062,Z1062⟩,(R u71 Z2021 71),Z3656⟩,⟨⟨(R u71 Z366 71),(R (R Z5752 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1270 121),(R u107 Z2428 107),(R Z4379 u29 29)⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z6713,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1606,Z2669,Z4889⟩,⟨⟨Z798,Z6906,Z798,Z798⟩,Z1833,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5628 u45 45) u53 53),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,(R Z7470 u108 108),Z1105,Z1105⟩,Z2071,Z3795⟩,⟨⟨(R Z436 u105 105),Z5844,(R Z436 u105 105),(R Z436 u105 105)⟩,Z1341,Z2490,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z654,Z6753,Z654,Z654⟩,(R u65 Z1695 65),(R (R Z2770 u118 118) u125 125),(R Z4933 u53 53)⟩,⟨⟨(R u65 Z853 65),(R Z6978 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1871,Z3351,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5687,Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z7628 u108 108) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3868⟩,⟨⟨Z499,(R (R Z5861 u63 63) u127 127),Z499,Z499⟩,(R u92 (R u84 Z1429 84) 92),(R u121 Z2550 121),Z4734⟩,⟨⟨(R Z704 u94 94),(R Z6791 u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u106 Z1749 106),(R Z2877 u127 127),(R Z5038 u53 53)⟩,⟨⟨Z908,Z7063,Z908,Z908⟩,Z1924,Z3428,(R Z5394 u45 45)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5707 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R Z7812 u108 108),Z1212,Z1212⟩,Z2336,(R Z4199 u29 29)⟩,⟨⟨Z550,(R u61 Z6043 61),Z550,Z550⟩,(R Z1499 u125 125),Z2620,(R (R Z4822 u29 29) u53 53)⟩,⟨⟨(R u71 Z746 71),(R Z6854 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1814,(R Z2928 u118 118),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z7211 u108 108),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R Z1975 u118 118),Z3545,Z5437⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5574 u29 29),Z88,Z88⟩,⟨(R Z1072 u69 69),Z7417,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2041,Z3677⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1277 121),(R u107 Z2434 107),Z4450⟩,⟨⟨Z632,Z6719,Z632,Z632⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2677,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z806,Z6927,Z806,Z806⟩,Z1837,(R u126 Z3302 126),(R Z5294 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5636,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z7484 u108 108) u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2075,Z3828⟩,⟨⟨Z452,(R (R (R Z5849 u53 53) u63 63) u127 127),Z452,Z452⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2502 u108 108),Z4686⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6762 u116 116),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z1706 u105 105),(R (R Z2851 u53 53) u63 63),Z4960⟩,⟨⟨Z864,(R Z6990 u116 116),Z864,Z864⟩,Z1900,Z3372,(R (R Z5332 u29 29) u45 45)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5694 u53 53),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u71 Z1172 71),(R Z7714 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u107 (R Z2236 u105 105) 107) u108 108),Z4022⟩,⟨⟨(R Z519 u43 43),Z5866,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u92 (R u84 Z1437 84) 92),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6799,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1761 u66 66),Z2888,(R Z5043 u53 53)⟩,⟨⟨Z932,(R Z7080 u116 116),Z932,Z932⟩,(R (R Z1949 u46 46) u54 54),Z3446,Z5403⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5737 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),(R Z7823 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2346 u105 105) u125 125),Z4231⟩,⟨⟨Z557,(R u61 Z6067 61),Z557,Z557⟩,(R (R Z1577 u29 29) u63 63),Z2651,Z4836⟩,⟨⟨Z758,(R Z6861 u116 116),Z758,Z758⟩,Z1821,(R u121 Z2962 121),Z5216⟩,⟨⟨(R u84 Z1008 84),(R Z7246 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1990 7),Z3566,(R (R Z5498 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20447 ok20447)
