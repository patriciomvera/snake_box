import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s19384 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918828887084433452) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 1130525562193559572) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832803997) (lf 8191120063133374562326) (lf 14832803997) (lf 14832803997)) (lf 3424633)) (node (node (lf 1663115) (lf 981883681927544884) (lf 1663115) (lf 1663115)) (node (lf 9002857884217955877012) (lf 134703329247300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1630361895557480490) (lf 98965106786356)) (node (node (lf 117110136283283) (lf 119855223881786) (lf 117110136283283) (lf 117110136283283)) (node (lf 1613893) (lf 7453178234893030866952) (lf 1613893) (lf 1613893)) (lf 1810621) (lf 116556688949259)) (node (node (lf 6375612447) (lf 1117010363788755030) (lf 6375612447) (lf 6375612447)) (node (lf 14430150867) (lf 828755799320117260) (lf 14430150867) (lf 14430150867)) (lf 3424565) (lf 810733701947621404))) (node (node (node (lf 1335431) (lf 8265096202707324796972) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1130491477735243802) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034212566) (lf 720660609754202138) (lf 15034212566) (lf 15034212566)) (lf 810733704162213916)) (node (node (lf 7527046286980775231620) (lf 100062672142390) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 134703328591940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056437) (lf 1116991671687872523)) (node (node (lf 117659959222406) (lf 116556688949320) (lf 117659959222406) (lf 117659959222406)) (node (lf 56630687899719) (lf 765686706665242632) (lf 56630687899719) (lf 56630687899719)) (lf 3326217) (lf 1026940568519524363)) (node (node (lf 2617548835) (lf 1117018060370149476) (lf 2617548835) (lf 2617548835)) (node (lf 14295916741) (lf 7305586274501646270484) (lf 14295916741) (lf 14295916741)) (lf 3162439) (lf 1116978477548503068))) (node (node (node (lf 9463472261) (lf 1116987273641803820) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 1103489671583268896) (lf 11745452199) (lf 11745452199)) (node (lf 15369789603) (lf 891800694129475616) (lf 15369789603) (lf 15369789603)) (lf 1035913683047514123)) (node (node (lf 3288473613) (lf 981884782781349942) (lf 3288473613) (lf 3288473613)) (node (lf 1548461) (lf 7453115184498247565320) (lf 1548461) (lf 1548461)) (lf 2007269) (lf 116553870163979)) (node (node (lf 120407060603027) (lf 8265096220299510841420) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829174317131) (lf 891787499989942280) (lf 58829174317131) (lf 58829174317131)) (lf 3195163) (lf 1117015861950873696)) (node (node (lf 125905692565667) (lf 1130507969201946632) (lf 125905692565667) (lf 125905692565667)) (node (lf 9076798001593970114710) (lf 828750302298767380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3539285) (lf 1026906485403975708))) (node (node (node (lf 1237127) (lf 1116991671688036404) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 138000118186026) (lf 12282405043) (lf 12282405043)) (node (lf 15504007367) (lf 891806191687614506) (lf 15504007367) (lf 15504007367)) (lf 954857688331354156)) (node (node (lf 12013707411) (lf 7114129466) (lf 12013707411) (lf 12013707411)) (node (lf 12752224440) (lf 5903633718300100444168) (lf 12752224440) (lf 12752224440)) (lf 16712130743) (lf 119856096297032)) (node (node (lf 86322065875085) (lf 1117004866230616140) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980237) (lf 8191020978444014092300) (lf 13758980237) (lf 13758980237)) (lf 3227943) (lf 9060728938)) (node (node (lf 15503646887) (lf 1130514566540247052) (lf 15503646887) (lf 15503646887)) (node (lf 1558295504352788506) (lf 7305793440084505690132) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440993) (lf 819749695013699628)))) (node (node (node (node (lf 548875) (lf 1035922479140896812) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 1130494776001740822) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 69825498701915) (lf 101165136936982) (lf 69825498701915) (lf 69825498701915)) (lf 3539321)) (node (node (lf 81000833945388945089052676) (lf 1008905279691817012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 1103489673596534846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 827469) (lf 954862082686615563)) (node (node (lf 810733704834072708) (lf 1117015860944044090) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 55531042086981) (lf 6272613635771236352008) (lf 55531042086981) (lf 55531042086981)) (lf 1720444884563509310) (lf 981902375839809622)) (node (node (lf 4228112407) (lf 1026940570264436826) (lf 4228112407) (lf 4228112407)) (node (lf 14698602707) (lf 765688909446594572) (lf 14698602707) (lf 14698602707)) (lf 3408183) (lf 8412535038512355262492))) (node (node (node (lf 1597579) (lf 9150548925446248644652) (lf 1597579) (lf 1597579)) (node (lf 103365704237220) (lf 137999044444186) (lf 103365704237220) (lf 103365704237220)) (node (lf 193520556818464) (lf 765696602269892634) (lf 193520556818464) (lf 193520556818464)) (lf 85771235573788)) (node (node (lf 647199) (lf 1026920777310076982) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 1130525565549002822) (lf 16711622839) (lf 16711622839)) (lf 2056439) (lf 100064886734902)) (node (node (lf 2214764553) (lf 1117010363385823304) (lf 2214764553) (lf 2214764553)) (node (lf 98531217821735768159698950) (lf 882780298319101960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3293453) (lf 119856096428122)) (node (node (lf 11476967587) (lf 1103463281693196296) (lf 11476967587) (lf 11476967587)) (node (lf 14295802005) (lf 6125012668180596998164) (lf 14295802005) (lf 14295802005)) (lf 3293511) (lf 8412670146501176623132))) (node (node (node (lf 10000375941) (lf 819754095341912116) (lf 10000375941) (lf 10000375941)) (node (lf 1433767) (lf 134700912672800) (lf 1433767) (lf 1433767)) (node (lf 1876069) (lf 828755800930730020) (lf 1876069) (lf 1876069)) (lf 1116978478823964700)) (node (node (lf 9731940489) (lf 1026920777712959542) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 5903624711100845686792) (lf 12684992669) (lf 12684992669)) (lf 8523817079) (lf 119852807700491)) (node (node (lf 119857170497674) (lf 9150548943038434689100) (lf 119857170497674) (lf 119857170497674)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3391773) (lf 1035953265466703883)) (node (node (lf 12148056197) (lf 1130514566271811592) (lf 12148056197) (lf 12148056197)) (node (lf 16711950549) (lf 720657311219318804) (lf 16711950549) (lf 16711950549)) (lf 3359067) (lf 6715425585324827770924))) (node (node (node (lf 4899020805) (lf 918833288486420532) (lf 4899020805) (lf 4899020805)) (node (lf 819754100241744018) (lf 1130514568553513002) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15503777959) (lf 999903583229689918) (lf 15503777959) (lf 15503777959)) (lf 981879286095626284)) (node (node (lf 14161207443) (lf 1008918473160097850) (lf 14161207443) (lf 14161207443)) (node (lf 12617973920) (lf 828744803935240200) (lf 12617973920) (lf 12617973920)) (lf 1117028512710705334) (lf 136348770959432)) (node (node (lf 121506840682645) (lf 8486529211176512684116) (lf 121506840682645) (lf 121506840682645)) (node (lf 990904631520952460) (lf 6272568601973985820684) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162411) (lf 136348771008632)) (node (node (lf 11208532105) (lf 1130491477332590612) (lf 11208532105) (lf 11208532105)) (node (lf 9224371956933029675162) (lf 8191246162823429537812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391845) (lf 8412535047308448284716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822338316140471222316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 138001058545686) (lf 95668988559498) (lf 95668988559498)) (node (lf 69825364451407) (lf 7453376400973216923670) (lf 69825364451407) (lf 69825364451407)) (lf 3359103)) (node (node (lf 95118293049477) (lf 9150611980239078457396) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 1130525565012131902) (lf 105015777091735) (lf 105015777091735)) (lf 1892527) (lf 981883680853491723)) (node (node (lf 7822230220957683957892) (lf 136347495776314) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 117111747289221) (lf 7305631303900850290696) (lf 117111747289221) (lf 117111747289221)) (lf 3227907) (lf 1035945571099918422)) (node (node (lf 2214846493) (lf 1026943868799320160) (lf 2214846493) (lf 2214846493)) (node (lf 14698569875) (lf 855760901994168332) (lf 14698569875) (lf 14698569875)) (lf 3440955) (lf 1008892084880883740))) (node (node (node (lf 7158066364012550996100) (lf 8412724198492798189612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365704188044) (lf 1130512368456482842) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101321377) (lf 891813892027105312) (lf 15101321377) (lf 15101321377)) (lf 954848888546885643)) (node (node (lf 1187975) (lf 8412634131997808754742) (lf 1187975) (lf 1187975)) (node (lf 2039993) (lf 138002266128458) (lf 2039993) (lf 2039993)) (lf 2056419) (lf 1026920777309929483)) (node (node (lf 1269787) (lf 125351439925320) (lf 1269787) (lf 1269787)) (node (lf 126458200121478) (lf 909828288926007304) (lf 126458200121478) (lf 126458200121478)) (lf 3244303) (lf 1026943869403299936)) (node (node (lf 12013887651) (lf 1130488177992351752) (lf 12013887651) (lf 12013887651)) (node (lf 12618104422856248672326) (lf 7305604288900155785236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195211) (lf 9150548916650155622428))) (node (node (node (lf 13221666949) (lf 1008905279020417076) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227842879504) (lf 1130507971080994852) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 13134550210374361710628) (lf 855777391849898026) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 819749693805658123)) (node (node (lf 1187977) (lf 1035927978309894198) (lf 1187977) (lf 1187977)) (node (lf 69823216705583) (lf 828743704423596040) (lf 69823216705583) (lf 69823216705583)) (lf 8523800679) (lf 125353654517818)) (node (node (lf 15944730714125) (lf 1008918473831350348) (lf 15944730714125) (lf 15944730714125)) (node (lf 119860459298954) (lf 6124985642184786214924) (lf 119860459298954) (lf 119860459298954)) (lf 3178785) (lf 125352782102539)) (node (node (lf 1368103) (lf 1103463281961631756) (lf 1368103) (lf 1368103)) (node (lf 16644751572) (lf 765693303735009300) (lf 16644751572) (lf 16644751572)) (lf 3490139) (lf 8043591158634331406380))) (node (node (node (lf 79174032212100) (lf 8412670159695316156468) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387137825643986964) (lf 138001460478000) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66527500755017) (lf 111063023288394) (lf 66527500755017) (lf 66527500755017)) (lf 94567328989228)) (node (node (lf 1220629) (lf 116555346772026) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 7453160220494521352200) (lf 13356277955) (lf 13356277955)) (lf 25233924214) (lf 112159515033676)) (node (node (lf 8117288054694580748428) (lf 116556689129556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1843405) (lf 693631311650439180) (lf 1843405) (lf 1843405)) (lf 3309867) (lf 7527046286976412385308)) (node (node (lf 11141415048) (lf 1130496974890811412) (lf 11141415048) (lf 11141415048)) (node (lf 15101305051) (lf 6272586621870053474326) (lf 15101305051) (lf 15101305051)) (lf 3457387) (lf 94562832302124)))) (node (node (node (node (lf 1335429) (lf 8486421102795223040044) (lf 1335429) (lf 1335429)) (node (lf 3288703019) (lf 1130514567211335702) (lf 3288703019) (lf 3288703019)) (node (lf 123710025195735) (lf 6272613645666841002010) (lf 123710025195735) (lf 123710025195735)) (lf 3506559)) (node (node (lf 6346382602072256233604) (lf 98964503085108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642742935) (lf 1103492972534120516) (lf 105015642742935) (lf 105015642742935)) (lf 811059) (lf 1035926879402246196)) (node (node (lf 118209782145171) (lf 1026937269984591944) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026932878448541828) (lf 738665112659066888) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3514795) (lf 117656200593419)) (node (node (lf 10805813393) (lf 1035953265735155812) (lf 10805813393) (lf 10805813393)) (node (lf 186922681647124) (lf 6124994653782087483412) (lf 186922681647124) (lf 186922681647124)) (lf 3211583) (lf 981870486714122268))) (node (node (node (lf 4630585349) (lf 9150611975841031946284) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 1130493677161185312) (lf 4228259887) (lf 4228259887)) (node (lf 1843361) (lf 8191237162221244547104) (lf 1843361) (lf 1843361)) (lf 981870490002604060)) (node (node (lf 95667176423558) (lf 8486457137089800208438) (lf 95667176423558) (lf 95667176423558)) (node (lf 1414164371814629402) (lf 5682227753418909384712) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859763) (lf 100064887128118)) (node (node (lf 85231410240267290920763402) (lf 126452293746760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57729259986953) (lf 8191237149027105013768) (lf 57729259986953) (lf 57729259986953)) (lf 3277079) (lf 1035951066443415563)) (node (node (lf 10773348923200854310916) (lf 1130496974085505032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14967038103) (lf 6051252713483388846100) (lf 14967038103) (lf 14967038103)) (lf 3375445) (lf 8412724189696705167388))) (node (node (node (lf 188423) (lf 963869282075738164) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 1130507971215212582) (lf 3959857203) (lf 3959857203)) (node (lf 1099004218327990436) (lf 855785095679164458) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 94567328596012)) (node (node (lf 1812111379) (lf 112155286896698) (lf 1812111379) (lf 1812111379)) (node (lf 12819341497) (lf 7453151213295266594824) (lf 12819341497) (lf 12819341497)) (lf 7986798647) (lf 9329000506)) (node (node (lf 1279038238836817932) (lf 1026932873683042380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (lf 3195173) (lf 1117019160754192486)) (node (node (lf 12282290339) (lf 1130496974353940492) (lf 12282290339) (lf 12282290339)) (node (lf 52232909840411) (lf 891813891221798932) (lf 52232909840411) (lf 52232909840411)) (lf 3277151) (lf 810742498040643628))) (node (node (node (lf 614411) (lf 954862085505450036) (lf 614411) (lf 614411)) (node (lf 103916265447573) (lf 138002265882672) (lf 103916265447573) (lf 103916265447573)) (lf 1621361843598295112) (lf 819754091852234763)) (node (node (lf 5704687637) (lf 1008926169741606970) (lf 5704687637) (lf 5704687637)) (node (lf 13624729795) (lf 6272586614173472079880) (lf 13624729795) (lf 13624729795)) (lf 2056411) (lf 1035944469373550603)) (node (node (lf 8117414157133615890572) (lf 9150593984532266614870) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728595) (lf 7453205258689818394636) (lf 1728595) (lf 1728595)) (lf 3260721) (lf 7822230220953321111580)) (node (node (lf 25841543503907) (lf 1103489670777962516) (lf 25841543503907) (lf 25841543503907)) (node (lf 15101305045) (lf 7305631311597431685142) (lf 15101305045) (lf 15101305045)) (lf 3391859) (lf 1008900880973905964))))) (node (node (node (node (node (lf 286725) (lf 954857684640268332) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 1130488178931875862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738461) (lf 882806692101259286) (lf 14832738461) (lf 14832738461)) (lf 3449251)) (node (node (lf 1155085) (lf 9150566944242804670516) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 138002266783818) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 876645) (lf 98960878764043)) (node (node (lf 117108525670533) (lf 1026943867054456890) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412161093) (lf 8191047997842755108872) (lf 46734412161093) (lf 46734412161093)) (lf 137455329837244) (lf 116557561708628)) (node (node (lf 2080595991) (lf 9150593986731289870426) (lf 2080595991) (lf 2080595991)) (node (lf 14698586323) (lf 7010528436916257636364) (lf 14698586323) (lf 14698586323)) (lf 3506485) (lf 9150395794262824747036))) (node (node (node (lf 1597575) (lf 954857686116761644) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 1130493676758532122) (lf 3020201997) (lf 3020201997)) (node (lf 14967062742) (lf 6272631660065350516762) (lf 14967062742) (lf 14967062742)) (lf 819740903148535836)) (node (node (lf 253969) (lf 918834384642572342) (lf 253969) (lf 253969)) (node (lf 12416639157) (lf 138001863475268) (lf 12416639157) (lf 12416639157)) (lf 2007267) (lf 1116991672963498036)) (node (node (lf 2214780949) (lf 1026938369496236104) (lf 2214780949) (lf 2214780949)) (node (lf 98530627489893313900199942) (lf 7453250292487068925960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3178765) (lf 1026940571136852058)) (node (node (lf 2885984291) (lf 1117019159479009382) (lf 2885984291) (lf 2885984291)) (node (lf 14295916693) (lf 7453160227091591118868) (lf 14295916693) (lf 14295916693)) (lf 3211591) (lf 918820093004709916))) (node (node (node (lf 10000343173) (lf 94566456573996) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 1130514567882424352) (lf 12819226795) (lf 12819226795)) (node (lf 15504007363) (lf 8191264183819008819232) (lf 15504007363) (lf 15504007363)) (lf 85769020735499)) (node (node (lf 2214731785) (lf 8412724203990356328502) (lf 2214731785) (lf 2214731785)) (node (lf 1548445) (lf 630578721601978376) (lf 1548445) (lf 1548445)) (lf 2007253) (lf 116557561364538)) (node (node (lf 85772310036618) (lf 954875278302806092) (lf 85772310036618) (lf 85772310036618)) (node (lf 58829040083011) (lf 8191264170624869285896) (lf 58829040083011) (lf 58829040083011)) (lf 3277083) (lf 1117015860944044043)) (node (node (lf 12148121765) (lf 1103489669972656136) (lf 12148121765) (lf 12148121765)) (node (lf 15101255893) (lf 7305631310497920057364) (lf 15101255893) (lf 15101255893)) (lf 3359063) (lf 1116978477548781596))) (node (node (node (lf 1368199) (lf 98964502806580) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 138001058709546) (lf 12148170915) (lf 12148170915)) (node (lf 15504007335) (lf 909820590197129258) (lf 15504007335) (lf 15504007335)) (lf 963864887317676076)) (node (node (lf 14161191059) (lf 136347495497786) (lf 14161191059) (lf 14161191059)) (node (lf 104466222612640) (lf 6124994647185017716744) (lf 104466222612640) (lf 104466222612640)) (lf 16577781975) (lf 123154631229512)) (node (node (lf 103914386186389) (lf 9150566961834990714964) (lf 103914386186389) (lf 103914386186389)) (node (lf 14832738501) (lf 666609717644263436) (lf 14832738501) (lf 14832738501)) (lf 3260711) (lf 8456585227)) (node (node (lf 127005875298467) (lf 1130525561656688652) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610379350219) (lf 8191237155624174780436) (lf 122610379350219) (lf 122610379350219)) (lf 3490145) (lf 7527091331768779194412)))) (node (node (node (node (lf 286739) (lf 94565114118188) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 1130496975025029142) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 69825498701911) (lf 7305793441184017317910) (lf 69825498701911) (lf 69825498701911)) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 9150593965840568942644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 1130511271360757822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 827437) (lf 954862086377865268)) (node (node (lf 954848892909928580) (lf 125351439925306) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311491) (lf 828750301493461000) (lf 125907840311491) (lf 125907840311491)) (lf 3187075) (lf 1008923970718318603)) (node (node (lf 6375596055) (lf 1117012562409242714) (lf 6375596055) (lf 6375596055)) (node (lf 14430134467) (lf 855760899175481356) (lf 14430134467) (lf 14430134467)) (lf 3424567) (lf 8486322014807327686684))) (node (node (node (lf 1335443) (lf 8412697176895033917484) (lf 1335443) (lf 1335443)) (node (lf 95119165653132) (lf 138001058578458) (lf 95119165653132) (lf 95119165653132)) (node (lf 23623114784) (lf 7010528444612839030810) (lf 23623114784) (lf 23623114784)) (lf 85771235688476)) (node (node (lf 647215) (lf 1035927976699035702) (lf 647215) (lf 647215)) (node (lf 1515701) (lf 134703462809670) (lf 1515701) (lf 1515701)) (lf 2023651) (lf 100064618414134)) (node (node (lf 153933775552532) (lf 117656200593480) (lf 153933775552532) (lf 153933775552532)) (node (lf 127008023044291) (lf 74773770403848) (lf 127008023044291) (lf 127008023044291)) (lf 3326221) (lf 1117012562409111563)) (node (node (lf 12013838499) (lf 1130484879457419272) (lf 12013838499) (lf 12013838499)) (node (lf 9003002017000365523092) (lf 6272586620770541846548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3342663) (lf 8486457122796149047324))) (node (node (node (lf 11074117765) (lf 819754096684089396) (lf 11074117765) (lf 11074117765)) (node (lf 1564847) (lf 1130496975964553252) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 101166076461092) (lf 7047258149) (lf 7047258149)) (lf 85771236130844)) (node (node (lf 10805715085) (lf 9150611981338590085174) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 6124985639985762959368) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 119856096297018)) (node (node (lf 1286173) (lf 8412697194487219961932) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 5682263784414951669772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3440925) (lf 125353654567012)) (node (node (lf 15369412773) (lf 1130525561388253192) (lf 15369412773) (lf 15369412773)) (node (lf 136354475983060) (lf 6272631656766815633428) (lf 136354475983060) (lf 136354475983060)) (lf 3391835) (lf 810742494819418156))) (node (node (node (lf 4899086345) (lf 7896161325630509187124) (lf 4899086345) (lf 4899086345)) (node (lf 1482805) (lf 1130525563669954602) (lf 1482805) (lf 1482805)) (node (lf 1108012517094375590) (lf 891820490707484740) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1008900883859898412)) (node (node (lf 12013756563) (lf 112157300195386) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 7010438362724686807048) (lf 1597507) (lf 1597507)) (lf 2039929) (lf 963882476215304203)) (node (node (lf 121506840682637) (lf 9150611997831264501844) (lf 121506840682637) (lf 121506840682637)) (node (lf 5302214727) (lf 5903651734897633214476) (lf 5302214727) (lf 5302214727)) (lf 3195179) (lf 6641602571436743295004)) (node (node (lf 12416508041) (lf 1130493676355878932) (lf 12416508041) (lf 12416508041)) (node (lf 9224371956933029609626) (lf 891794097059708948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178857) (lf 8486322023603420708908)))) (node (node (node (node (lf 1106053) (lf 7896125292435443646508) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1130507970141470742) (lf 1417261) (lf 1417261)) (node (lf 69825364418639) (lf 8191246163922941165590) (lf 69825364418639) (lf 69825364418639)) (lf 3383707)) (node (node (lf 112710479093893) (lf 1026919679543509044) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 138001460822078) (lf 135802505339063) (lf 135802505339063)) (lf 1884334) (lf 981883684142137396)) (node (node (lf 954862087519248516) (lf 963882476215304264) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125908377182341) (lf 7453205256490795139080) (lf 125908377182341) (lf 125908377182341)) (lf 3252619) (lf 1035945568885194763)) (node (node (lf 2214830097) (lf 9150621011627589025888) (lf 2214830097) (lf 2214830097)) (node (lf 1744981) (lf 909804097522712588) (lf 1744981) (lf 1744981)) (lf 3473723) (lf 1026906483658801180))) (node (node (node (lf 1089541) (lf 1008900881645305900) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1130514567479771162) (lf 1433647) (lf 1433647)) (node (lf 1843421) (lf 999900283084193824) (lf 1843421) (lf 1843421)) (lf 954848892238331932)) (node (node (lf 1433745) (lf 918834386655871030) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 138003608305758) (lf 34638576115755) (lf 34638576115755)) (lf 2056403) (lf 1035927976698888203)) (node (node (lf 50031738724379) (lf 1117018059967332424) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035945575395639430) (lf 999900281473581064) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3260687) (lf 1026943867054456843)) (node (node (lf 15235113123) (lf 1130491476527284232) (lf 15235113123) (lf 15235113123)) (node (lf 12618104422856248672278) (lf 7453178241490100633620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260747) (lf 8412697168098940895260))) (node (node (node (lf 13221798021) (lf 1026919677798334516) (lf 13221798021) (lf 13221798021)) (node (lf 167129056133136) (lf 1130514568150859812) (lf 167129056133136) (lf 167129056133136)) (node (lf 125909316706469) (lf 891806189405732906) (lf 125909316706469) (lf 125909316706469)) (lf 819749699509993516)) (node (node (lf 1319057) (lf 1116992771199942710) (lf 1319057) (lf 1319057)) (node (lf 11732412989545260630046) (lf 7010429355525432049672) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8523800663) (lf 126450682773515)) (node (node (lf 18143888187405) (lf 8486529206778466173004) (lf 18143888187405) (lf 18143888187405)) (node (lf 981896882577490058) (lf 6272559594774731063308) (lf 981896882577490058) (lf 981896882577490058)) (lf 3211553) (lf 126450951569419)) (node (node (lf 10846928735012479320070) (lf 1130484879725854732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16644833494) (lf 7010528441314304147476) (lf 16644833494) (lf 16644833494)) (lf 3539291) (lf 8264952087519248678956))) (node (node (node (lf 106507) (lf 8486457135990288580660) (lf 106507) (lf 106507)) (node (lf 169328347742228) (lf 134703328297008) (lf 169328347742228) (lf 169328347742228)) (node (lf 66527500738633) (lf 7453376426261984362564) (lf 66527500738633) (lf 66527500738633)) (lf 1116987273641295879)) (node (node (lf 3556941843) (lf 981902372551442490) (lf 3556941843) (lf 3556941843)) (node (lf 13624713411) (lf 8191029983444245594120) (lf 13624713411) (lf 13624713411)) (lf 25233924200) (lf 1117004867103031372)) (node (node (lf 8117414157133615939732) (lf 8486484176279750525014) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1679505) (lf 828747003226963980) (lf 1679505) (lf 1679505)) (lf 3178801) (lf 8412490002516081475612)) (node (node (lf 12349390984) (lf 137998641790996) (lf 12349390984) (lf 12349390984)) (node (lf 14832853205) (lf 828747003898052630) (lf 14832853205) (lf 14832853205)) (lf 3342701) (lf 918828887084318764)))) (node (node (node (node (lf 1597573) (lf 918828889097732140) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1103503964563554326) (lf 24741897609229) (lf 24741897609229)) (node (lf 123160269373654) (lf 720660605996105754) (lf 123160269373654) (lf 123160269373654)) (lf 774704900767711243)) (node (node (lf 7526974222789667537028) (lf 981884780365168694) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 1130514570298343492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 679987) (lf 1035926877187244043)) (node (node (lf 100065692762246) (lf 1035944469373550664) (lf 100065692762246) (lf 100065692762246)) (node (lf 1026937276495052932) (lf 828753600028393480) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3383707) (lf 117657073336406)) (node (node (lf 15100813469) (lf 9150621013826612281444) (lf 15100813469) (lf 15100813469)) (node (lf 1531270608053633044) (lf 6272568606372032331796) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244351) (lf 1026906483658915868))) (node (node (node (lf 1409392645) (lf 1026915281496997932) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 1130496975696117792) (lf 3154468903) (lf 3154468903)) (node (lf 7181492323) (lf 882793494874718240) (lf 7181492323) (lf 7181492323)) (lf 1008892084880637963)) (node (node (lf 1187857) (lf 954863183674900534) (lf 1187857) (lf 1187857)) (node (lf 1414164371814563866) (lf 5903588682303826657288) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1728691) (lf 1116992772475125814)) (node (node (lf 85232590831888008332066826) (lf 136347495776328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57729259970569) (lf 882780300735184904) (lf 57729259970569) (lf 57729259970569)) (lf 3326231) (lf 1035951068926492768)) (node (node (lf 11611185315) (lf 137997836484616) (lf 11611185315) (lf 11611185315)) (node (lf 14430036119) (lf 6125039689778361270292) (lf 14430036119) (lf 14430036119)) (lf 3391829) (lf 8486529180390187106332))) (node (node (node (lf 319495) (lf 1026919677798449204) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 1130512369261789222) (lf 3557187619) (lf 3557187619)) (node (lf 134155788124324) (lf 909828291207708714) (lf 134155788124324) (lf 134155788124324)) (lf 94567328710700)) (node (node (lf 1812127763) (lf 117653516124218) (lf 1812127763) (lf 1812127763)) (node (lf 12819341473) (lf 8191020976244990836744) (lf 12819341473) (lf 12819341473)) (lf 7986667575) (lf 136347495383051)) (node (node (lf 1279039888305586188) (lf 1035940071595622476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5167996941) (lf 7231790286609372577804) (lf 5167996941) (lf 5167996941)) (lf 3227941) (lf 126452293746699)) (node (node (lf 15503515811) (lf 137998104920076) (lf 15503515811) (lf 15503515811)) (node (lf 1558297154224275530) (lf 101165002719252) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163) (lf 9150395803058917769260))) (node (node (node (lf 1155211) (lf 963869283418030132) (lf 1155211) (lf 1155211)) (node (lf 101716973625493) (lf 138003608223792) (lf 101716973625493) (lf 101716973625493)) (lf 7181459531) (lf 819754097556504628)) (node (node (lf 46732801187861) (lf 1026940568519524410) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161600707) (lf 828747002958528520) (lf 14161600707) (lf 14161600707)) (lf 2056413) (lf 116557561544788)) (node (node (lf 2214846491) (lf 9150611998930776129622) (lf 2214846491) (lf 2214846491)) (node (lf 5839167571) (lf 720652913172807692) (lf 5839167571) (lf 5839167571)) (lf 3309873) (lf 8043591149838238384156)) (node (node (lf 32438747504683) (lf 1103490770289606676) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101305037) (lf 720658410730946582) (lf 15101305037) (lf 15101305037)) (lf 3252619) (lf 1026915279751823404))))) (node (node (node (node (node (lf 548869) (lf 963864884029227052) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1130491477466808342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 3473785)) (node (node (lf 42334217805837) (lf 981883683269722164) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 138003608961118) (lf 1499191) (lf 1499191)) (lf 876621) (lf 98965375221812)) (node (node (lf 117110136348821) (lf 1035951066443415610) (lf 117110136348821) (lf 117110136348821)) (node (lf 55530505183301) (lf 693629116385280008) (lf 55530505183301) (lf 55530505183301)) (lf 210015244697694) (lf 981902375571374166)) (node (node (lf 4228112411) (lf 1026940568922259546) (lf 4228112411) (lf 4228112411)) (node (lf 14295916739) (lf 7305676342096147333132) (lf 14295916739) (lf 14295916739)) (lf 3522869) (lf 810733703289798684))) (node (node (node (lf 1204363) (lf 9150539918246993887276) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 1130494776270176282) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843297) (lf 738675004505620506) (lf 1843297) (lf 1843297)) (lf 819740903416971292)) (node (node (lf 647185) (lf 954863182198407222) (lf 647185) (lf 647185)) (node (lf 1515703) (lf 1130514570432561222) (lf 1515703) (lf 1515703)) (lf 2007251) (lf 98964502642699)) (node (node (lf 1543675913) (lf 1035945568885194824) (lf 1543675913) (lf 1543675913)) (node (lf 98531217785703672605851654) (lf 8191120055436793167880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3195149) (lf 1035947767908483083)) (node (node (lf 2886000675) (lf 136347898544234) (lf 2886000675) (lf 2886000675)) (node (lf 14832804037) (lf 8191029990041315360788) (lf 14832804037) (lf 14832804037)) (lf 3227975) (lf 9150503880653881835548))) (node (node (node (lf 11074084997) (lf 1116987274044571692) (lf 11074084997) (lf 11074084997)) (node (lf 1433771) (lf 1103503965234642976) (lf 1433771) (lf 1433771)) (node (lf 15504007331) (lf 909815092638990368) (lf 15504007331) (lf 15504007331)) (lf 85771235967004)) (node (node (lf 3288473609) (lf 1008906380545622070) (lf 3288473609) (lf 3288473609)) (node (lf 12685058221) (lf 5534689829625983565832) (lf 12685058221) (lf 12685058221)) (lf 2007221) (lf 117653516009483)) (node (node (lf 119857237680266) (lf 9150539935839179931724) (lf 119857237680266) (lf 119857237680266)) (node (lf 58829979623499) (lf 909801898499457032) (lf 58829979623499) (lf 58829979623499)) (lf 3293467) (lf 123154631475296)) (node (node (lf 11611185285) (lf 1103490769484300296) (lf 11611185285) (lf 11611185285)) (node (lf 16711868629) (lf 7453205263087864905748) (lf 16711868629) (lf 16711868629)) (lf 3408215) (lf 85770363551772))) (node (node (node (lf 1630343) (lf 918833287144243252) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 1130507971483648042) (lf 12282388643) (lf 12282388643)) (node (lf 16577781959) (lf 12348882992) (lf 16577781959) (lf 16577781959)) (lf 963864884028997643)) (node (node (lf 10403111059) (lf 8456306746) (lf 10403111059) (lf 10403111059)) (node (lf 12752224416) (lf 6272568599774962565128) (lf 12752224416) (lf 12752224416)) (lf 16577781943) (lf 126452897726536)) (node (node (lf 103914386186381) (lf 8412724220483030745172) (lf 103914386186381) (lf 103914386186381)) (node (lf 13758931085) (lf 5682272791614206427148) (lf 13758931085) (lf 13758931085)) (lf 3309863) (lf 9329164394)) (node (node (lf 8486322024707295297670) (lf 1130485979774369812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122610245001371) (lf 882786897804951572) (lf 122610245001371) (lf 122610245001371)) (lf 3514795) (lf 7822239236948668891180)))) (node (node (node (node (lf 548883) (lf 1116987273641525292) (lf 548883) (lf 548883)) (node (lf 95669055742090) (lf 137998776008726) (lf 95669055742090) (lf 95669055742090)) (node (lf 69825498701903) (lf 8191237156723686408214) (lf 69825498701903) (lf 69825498701903)) (lf 3219847)) (node (node (lf 95118293082253) (lf 8486529193584326639668) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957911) (lf 1130512370872401982) (lf 101717107957911) (lf 101717107957911)) (lf 630829) (lf 963869285364187188)) (node (node (lf 954862087519248530) (lf 1117018059967332410) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 125908377182403) (lf 7010483398720960593928) (lf 125908377182403) (lf 125908377182403)) (lf 3195139) (lf 1008923973604081750)) (node (node (lf 6375858207) (lf 1117012562812010586) (lf 6375858207) (lf 6375858207)) (node (lf 14430134419) (lf 76972793659404) (lf 14430134419) (lf 14430134419)) (lf 3359035) (lf 819740901202378780))) (node (node (node (lf 1597587) (lf 9150566939844758159404) (lf 1597587) (lf 1597587)) (node (lf 103365704237196) (lf 1130507970409906202) (lf 103365704237196) (lf 103365704237196)) (node (lf 1843423) (lf 999900282681540634) (lf 1843423) (lf 1843423)) (lf 918820090991050763)) (node (node (lf 81605370723245044590002182) (lf 100062672257078) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622837) (lf 138001997692998) (lf 16711622837) (lf 16711622837)) (lf 2023635) (lf 963870384875814966)) (node (node (lf 153933104447496) (lf 1117012562409111624) (lf 153933104447496) (lf 153933104447496)) (node (lf 117661100425350) (lf 882806691161735176) (lf 117661100425350) (lf 117661100425350)) (lf 3162383) (lf 1117012563684425818)) (node (node (lf 15235063971) (lf 1103464381204840456) (lf 15235063971) (lf 15235063971)) (node (lf 1761367) (lf 693635709696950292) (lf 1761367) (lf 1761367)) (lf 3457353) (lf 9150539909450900865052))) (node (node (node (lf 13221601413) (lf 954862082686664756) (lf 13221601413) (lf 13221601413)) (node (lf 1369121227842879504) (lf 137999715532836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 57731139018789) (lf 765703199339659302) (lf 57731139018789) (lf 57731139018789)) (lf 810742494416699403)) (node (node (lf 1187981) (lf 1026920779055136822) (lf 1187981) (lf 1187981)) (node (lf 34638576148527) (lf 6272559592575707807752) (lf 34638576148527) (lf 34638576148527)) (lf 8121147479) (lf 123154631229498)) (node (node (lf 18143888236565) (lf 9150566957436944203852) (lf 18143888236565) (lf 18143888236565)) (node (lf 981896882577490058) (lf 5903624713299868942348) (lf 981896882577490058) (lf 981896882577490058)) (lf 3490077) (lf 1117018059967332363)) (node (node (lf 15369281669) (lf 134699302060040) (lf 15369281669) (lf 15369281669)) (node (lf 15034138836) (lf 6272640663966070390804) (lf 15034138836) (lf 15034138836)) (lf 3440987) (lf 810742495758942252))) (node (node (node (lf 9740205138888510980100) (lf 8043735278220454035508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 169328347856932) (lf 138000118644778) (lf 169328347856932) (lf 169328347856932)) (node (lf 66527500755045) (lf 107764488405060) (lf 66527500755045) (lf 66527500755045)) (lf 1026915282100977708)) (node (node (lf 14161240211) (lf 1117004865827602490) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 7231799291609604079624) (lf 4765294659) (lf 4765294659)) (lf 206716307161192) (lf 981896874993221643)) (node (node (lf 103914386137229) (lf 1026937271729553492) (lf 103914386137229) (lf 103914386137229)) (node (lf 6375989323) (lf 6051225687487578062860) (lf 6375989323) (lf 6375989323)) (lf 3244331) (lf 6715389547731715719196)) (node (node (lf 12416491657) (lf 1130494775867523092) (lf 12416491657) (lf 12416491657)) (node (lf 9224362949183415074970) (lf 909808495569223700) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309929) (lf 819749697295401004)))) (node (node (node (node (lf 1138821) (lf 8265060173910305767468) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1103489670912180246) (lf 26941055131685) (lf 26941055131685)) (node (lf 105784551419033653416149022) (lf 891795196571336726) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408255)) (node (node (lf 112711552835717) (lf 1035926877456089140) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 1103490773510832196) (lf 101717107859607) (lf 101717107859607)) (lf 974931) (lf 1026919677798285323)) (node (node (lf 5838921751) (lf 112157300195400) (lf 5838921751) (lf 5838921751)) (node (lf 1026937276964839618) (lf 8191075019440519381000) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 3318163) (lf 117657073172566)) (node (node (lf 6509830173) (lf 1117015860944126048) (lf 6509830173) (lf 6509830173)) (node (lf 46734814781461) (lf 5682272796012252938260) (lf 46734814781461) (lf 46734814781461)) (lf 3506491) (lf 85769020981276))) (node (node (node (lf 872488965) (lf 8486529189186280128556) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 1130525562596212762) (lf 3288719403) (lf 3288719403)) (node (lf 15101304993) (lf 101165808025632) (lf 15101304993) (lf 15101304993)) (lf 963856091493089308)) (node (node (lf 1433739) (lf 918834387998048310) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 5460866824533992112136) (lf 34638576050203) (lf 34638576050203)) (lf 2056371) (lf 100064618692662)) (node (node (lf 50031738740763) (lf 125352782102600) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 101164197412872) (lf 57729259987013) (lf 57729259987013)) (lf 3293455) (lf 1026943869671735392)) (node (node (lf 1351717) (lf 1130493675550572552) (lf 1351717) (lf 1351717)) (node (lf 12618104419007622332438) (lf 8191048004439824875540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391821) (lf 9150566931048665137180))) (node (node (node (lf 1105927) (lf 98963160514612) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1130496976098770982) (lf 1466419) (lf 1466419)) (node (lf 134155788370116) (lf 909820588183650346) (lf 134155788370116) (lf 134155788370116)) (lf 94561892663303)) (node (node (lf 1204243) (lf 100064014712886) (lf 1204243) (lf 1204243)) (node (lf 12819292335) (lf 7231790284410349322248) (lf 12819292335) (lf 12819292335)) (lf 8523800631) (lf 9060565050)) (node (node (lf 1279039888305635348) (lf 1026932872340865100) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 119860392116362) (lf 666609713886167052) (lf 119860392116362) (lf 119860392116362)) (lf 3244321) (lf 1117019160485757030)) (node (node (lf 10847144907794593103878) (lf 1130488178260787212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16644833492) (lf 765693307493105684) (lf 16644833492) (lf 16644833492)) (lf 3162463) (lf 8412526040109193527340))) (node (node (node (lf 221195) (lf 954862084163272756) (lf 221195) (lf 221195)) (node (lf 99517816152213) (lf 138001863180336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1621361843598311524) (lf 999910174930747466) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1116987273641295883)) (node (node (lf 3557007381) (lf 1008923970718318650) (lf 3557007381) (lf 3557007381)) (node (lf 14161584323) (lf 675614717875765256) (lf 14161584323) (lf 14161584323)) (lf 16712130745) (lf 981901273039798283)) (node (node (lf 8117414157133615939724) (lf 9150566962934502342742) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1843345) (lf 7453178237092054122508) (lf 1843345) (lf 1843345)) (lf 3211569) (lf 774704904928591900)) (node (node (lf 12349374600) (lf 138001058529300) (lf 12349374600) (lf 12349374600)) (node (lf 14832853197) (lf 6272613643467817746454) (lf 14832853197) (lf 14832853197)) (lf 3285391) (lf 963864884029112364)))) (node (node (node (node (lf 1138823) (lf 9150503889449974857772) (lf 1138823) (lf 1138823)) (node (lf 3020251173) (lf 1130525562327777302) (lf 3020251173) (lf 3020251173)) (node (lf 123160269373654) (lf 828750302701420570) (lf 123160269373654) (lf 123160269373654)) (lf 774704907143184412)) (node (node (lf 7527046280383705464964) (lf 1008906378532044854) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 1103503967650562116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1666396739890462770) (lf 98965107064884)) (node (node (lf 117657878806662) (lf 116555346772040) (lf 117657878806662) (lf 117657878806662)) (node (lf 1026937276964839556) (lf 7231871349203642138632) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3178761) (lf 1008926169741606923)) (node (node (lf 123156108116112) (lf 1117018059967381604) (lf 123156108116112) (lf 123156108116112)) (node (lf 1531270608053633044) (lf 828744804740546580) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935) (lf 1035913683047874588))) (node (node (node (lf 2483134469) (lf 1035922479409578028) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 137999447097376) (lf 4228243499) (lf 4228243499)) (node (lf 15504023779) (lf 7453376406470775062560) (lf 15504023779) (lf 15504023779)) (lf 1026906486276390940)) (node (node (lf 1140957193) (lf 8412697182392592056374) (lf 1140957193) (lf 1140957193)) (node (lf 1414162721943142426) (lf 6272523563778688778248) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9224480056518695862450) (lf 4832313355)) (node (node (lf 85232590957989897477251082) (lf 8456585288) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1477237857281671176) (lf 7453376393276635529224) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3408153) (lf 123152416636939)) (node (node (lf 12148056227) (lf 134702523547656) (lf 12148056227) (lf 12148056227)) (node (lf 118211661586583) (lf 6272613642368306118676) (lf 118211661586583) (lf 118211661586583)) (lf 3424597) (lf 1026906484061798428))) (node (node (node (lf 581639) (lf 1035926877187407924) (lf 581639) (lf 581639)) (node (lf 3557187603) (lf 1130514568285077542) (lf 3557187603) (lf 3557187603)) (node (lf 1892455) (lf 101166479114282) (lf 1892455) (lf 1892455)) (lf 918828891312324652)) (node (node (lf 10134659219) (lf 123151745351738) (lf 10134659219) (lf 10134659219)) (node (lf 12819308705) (lf 666607518621007880) (lf 12819308705) (lf 12819308705)) (lf 16712130791) (lf 136348770959418)) (node (node (lf 88521223397525) (lf 1117004865827848268) (lf 88521223397525) (lf 88521223397525)) (node (lf 1495237412451287052) (lf 7305577262904345001996) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162407) (lf 136347495776267)) (node (node (lf 12282355879) (lf 1130507969470382092) (lf 12282355879) (lf 12282355879)) (node (lf 1558297154224275482) (lf 7305766418486741418004) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375457) (lf 810742499382820908))) (node (node (node (lf 1269899) (lf 963869284760207412) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759972) (lf 16845176880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7181459499) (lf 98959939239947)) (node (node (lf 99516339626131) (lf 119853881704506) (lf 99516339626131) (lf 99516339626131)) (node (lf 15235342531) (lf 7010456377123196321800) (lf 15235342531) (lf 15235342531)) (lf 2056381) (lf 1117009263874179083)) (node (node (lf 2214846487) (lf 1035945569153761366) (lf 2214846487) (lf 2214846487)) (node (lf 6107603027) (lf 6272640659568023879692) (lf 6107603027) (lf 6107603027)) (lf 3375413) (lf 8412526031313100505116)) (node (node (lf 58827831877675) (lf 1130512368053829652) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101304989) (lf 765694403246637078) (lf 15101304989) (lf 15101304989)) (lf 3375481) (lf 94565114003500))))) (node (node (node (node (node (lf 286731) (lf 1026915279751938092) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 1130493676490096662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332690034775) (lf 999900282413105174) (lf 53332690034775) (lf 53332690034775)) (lf 3506553)) (node (node (lf 80999653353768227677749252) (lf 8412724202890844700724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 16443179112) (lf 34638307581975) (lf 34638307581975)) (lf 876589) (lf 918833289358835764)) (node (node (lf 117110136283269) (lf 123152416636986) (lf 117110136283269) (lf 117110136283269)) (node (lf 55531042054213) (lf 6125039683181291503624) (lf 55531042054213) (lf 55531042054213)) (lf 210015244697662) (lf 981902372551442443)) (node (node (lf 6375596059) (lf 9150612001129799385178) (lf 6375596059) (lf 6375596059)) (node (lf 14295916691) (lf 7453250294686092181516) (lf 14295916691) (lf 14295916691)) (lf 3359031) (lf 819740898920677404))) (node (node (node (lf 1335435) (lf 8412679162496524402732) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1130496975293464602) (lf 103915460010125) (lf 103915460010125)) (node (lf 23623114846) (lf 6272640667264605274138) (lf 23623114846) (lf 23623114846)) (lf 85765799510027)) (node (node (lf 385055) (lf 963870381587365942) (lf 385055) (lf 385055)) (node (lf 16711622839) (lf 1103503967784779846) (lf 16711622839) (lf 16711622839)) (lf 2007219) (lf 100059450884107)) (node (node (lf 2214780937) (lf 117654858416200) (lf 2214780937) (lf 2214780937)) (node (lf 98531217821732469624815622) (lf 765686710423339016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3244301) (lf 119853881704459)) (node (node (lf 11208532131) (lf 1130480481410842632) (lf 11208532131) (lf 11208532131)) (node (lf 14832803989) (lf 675621314945531924) (lf 14832803989) (lf 14832803989)) (lf 3260743) (lf 8043735265026314502172))) (node (node (node (lf 13221568645) (lf 8412535051706494795828) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1130525562998865952) (lf 12819226791) (lf 12819226791)) (node (lf 1035953273856082082) (lf 999887085186564128) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116978477548142603)) (node (node (lf 3288604689) (lf 8486529194683838267446) (lf 3288604689) (lf 3288604689)) (node (lf 12685058205) (lf 5682263782215928414216) (lf 12685058205) (lf 12685058205)) (lf 2023543) (lf 119855827861562)) (node (node (lf 981870491076804746) (lf 8486466156383682871372) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 58829979639883) (lf 999873891047030792) (lf 58829979639883) (lf 58829979639883)) (lf 3375389) (lf 1035953267681312868)) (node (node (lf 15369347237) (lf 1130512367248523272) (lf 15369347237) (lf 15369347237)) (node (lf 16711950551) (lf 8191075026037589147668) (lf 16711950551) (lf 16711950551)) (lf 3424599) (lf 1116978477951549468))) (node (node (node (lf 1122313) (lf 9150503893848021368884) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1130512369530224682) (lf 12282388627) (lf 12282388627)) (node (lf 16577781927) (lf 104460584468528) (lf 16577781927) (lf 16577781927)) (lf 963864887586111532)) (node (node (lf 12013723795) (lf 981896874993221690) (lf 12013723795) (lf 12013723795)) (node (lf 12752191648) (lf 675614714117668872) (lf 12752191648) (lf 12752191648)) (lf 16577650871) (lf 136348502523976)) (node (node (lf 88521223348365) (lf 1008922871877861460) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832738445) (lf 5903633720499123699724) (lf 14832738445) (lf 14832738445)) (lf 3326247) (lf 136347898544139)) (node (node (lf 12416508069) (lf 1130488178797658132) (lf 12416508069) (lf 12416508069)) (node (lf 9224371956933029675210) (lf 7453376399873705295892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539297) (lf 8043600165833586163756)))) (node (node (node (node (lf 548899) (lf 94566456295468) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 134702523662358) (lf 94569476931722) (lf 94569476931722)) (node (lf 69825364451415) (lf 882787997316579350) (lf 69825364451415) (lf 69825364451415)) (lf 3416479)) (node (node (lf 112710479126669) (lf 1026919678201331764) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015777091751) (lf 1130514569895690302) (lf 105015777091751) (lf 105015777091751)) (lf 1639368545190641708) (lf 963869282075574283)) (node (node (lf 954862087049461892) (lf 126450951569466) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377247941) (lf 7231844327605877866504) (lf 125908377247941) (lf 125908377247941)) (lf 3219847) (lf 1026938371845161046)) (node (node (lf 1318945) (lf 9150612004428334268512) (lf 1318945) (lf 1318945)) (node (lf 14698569923) (lf 101164465848332) (lf 14698569923) (lf 14698569923)) (lf 3391803) (lf 981870486714007580))) (node (node (node (lf 1597603) (lf 981879285223211052) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 1130511268944838682) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101321377) (lf 882806692772347936) (lf 15101321377) (lf 15101321377)) (lf 918820095219302428)) (node (node (lf 1187979) (lf 100064014434358) (lf 1187979) (lf 1187979)) (node (lf 16711622837) (lf 1130525565817438282) (lf 16711622837) (lf 16711622837)) (lf 2023603) (lf 981884783653765174)) (node (node (lf 153933775536136) (lf 123152416637000) (lf 153933775536136) (lf 153933775536136)) (node (lf 126457193447558) (lf 891813890416492552) (lf 126457193447558) (lf 126457193447558)) (lf 3211535) (lf 119856096591962)) (node (node (lf 11476983971) (lf 1130485978969063432) (lf 11476983971) (lf 11476983971)) (node (lf 52232641372183) (lf 828747003763834900) (lf 52232641372183) (lf 52232641372183)) (lf 3162443) (lf 8043744272225569259548))) (node (node (node (lf 11074183301) (lf 981883680853540916) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227842879504) (lf 138001058660388) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6778560549) (lf 101166478655530) (lf 6778560549) (lf 6778560549)) (lf 810742500255236140)) (node (node (lf 10805715081) (lf 1035927976967716918) (lf 10805715081) (lf 10805715081)) (node (lf 69823216705591) (lf 666607514862911496) (lf 69823216705591) (lf 69823216705591)) (lf 8121147447) (lf 125351036928011)) (node (node (lf 18143888236557) (lf 981896877409255500) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163810721930) (lf 6051198665889813790732) (lf 112163810721930) (lf 112163810721930)) (lf 3522845) (lf 1117018061242564708)) (node (node (lf 8412526040113556504708) (lf 137997836943368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 136354475983060) (lf 747678908983590932) (lf 136354475983060) (lf 136354475983060)) (lf 3473755) (lf 7527082324569524437036))) (node (node (node (lf 9731907717) (lf 8265096207105371308084) (lf 9731907717) (lf 9731907717)) (node (lf 169328347856916) (lf 16845832240) (lf 169328347856916) (lf 169328347856916)) (node (lf 57731273498697) (lf 108864000032838) (lf 57731273498697) (lf 57731273498697)) (lf 1035922479140667403)) (node (node (lf 7748434236364146507923) (lf 1026937269984591930) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (lf 206716307161192) (lf 1035940071326973963)) (node (node (lf 6936696433977169445004) (lf 1117009263874359380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6375989319) (lf 6272586616372495335436) (lf 6375989319) (lf 6375989319)) (lf 3260715) (lf 774704902646890524)) (node (node (lf 12349391012) (lf 1103475377126588436) (lf 12349391012) (lf 12349391012)) (node (lf 9224371956382669815962) (lf 999880488116797460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342697) (lf 819749698637578284)))) (node (node (node (node (lf 1204357) (lf 8412634126500250615852) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1130512368188047382) (lf 26941055131661) (lf 26941055131661)) (node (lf 105785658228184424395685918) (lf 8191264178321450680342) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3441023)) (node (node (lf 112711552966797) (lf 1116991671688314932) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669463) (lf 1130512371275055172) (lf 135802102669463) (lf 135802102669463)) (lf 974899) (lf 1026919680415924276)) (node (node (lf 84023517546408279781031942) (lf 1117004865827602504) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 954875284410613892) (lf 720650714149552136) (lf 954875284410613892) (lf 954875284410613892)) (lf 3449251) (lf 1117010364661170262)) (node (node (lf 10625756950164884652048) (lf 1117015861346893920) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 186922681647172) (lf 5903633724897170210836) (lf 186922681647172) (lf 186922681647172)) (lf 3522875) (lf 963856087936204828))) (node (node (node (lf 1409359877) (lf 1026915280154820652) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 137999044902938) (lf 3288719399) (lf 3288719399)) (node (lf 15101304993) (lf 7305793446681575456800) (lf 15101304993) (lf 15101304993)) (lf 981870486713761803)) (node (node (lf 1433735) (lf 8412670160794827784246) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629418) (lf 5534653800828964536328) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1859795) (lf 100062672109579)) (node (node (lf 50031738707987) (lf 126450951569480) (lf 50031738707987) (lf 50031738707987)) (node (lf 40136939708425) (lf 7453367386077380771848) (lf 40136939708425) (lf 40136939708425)) (lf 3227927) (lf 1035951068658057312)) (node (node (lf 55528894341157) (lf 1130494775062216712) (lf 55528894341157) (lf 55528894341157)) (node (lf 14967038151) (lf 693635713455046676) (lf 14967038151) (lf 14967038151)) (lf 3457357) (lf 981870489130188828))) (node (node (node (lf 73735) (lf 918833285130944564) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 137999849750566) (lf 3691421747) (lf 3691421747)) (node (lf 134155788370084) (lf 93465468076074) (lf 134155788370084) (lf 134155788370084)) (lf 94561892663307)) (node (node (lf 1543675923) (lf 1116992771602710582) (lf 1543675923) (lf 1543675923)) (node (lf 12819284142) (lf 7305577260705321746440) (lf 12819284142) (lf 12819284142)) (lf 7986798679) (lf 7114014731)) (node (node (lf 1279039888305635340) (lf 9150611993433217990732) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (lf 3277089) (lf 1117019159478976523)) (node (node (lf 10847144912193109417990) (lf 1130493675819008012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1794139) (lf 855765297221992468) (lf 1794139) (lf 1794139)) (lf 3244383) (lf 8486313016404165951532))) (node (node (node (lf 352267) (lf 9150539922645040398388) (lf 352267) (lf 352267)) (node (lf 103916265447589) (lf 138001997414448) (lf 103916265447589) (lf 103916265447589)) (lf 1621353597059760200) (lf 1116987274916986924)) (node (node (lf 5704491029) (lf 1026938369496236090) (lf 5704491029) (lf 5704491029)) (node (lf 15235326147) (lf 5903651732698609958920) (lf 15235326147) (lf 15235326147)) (lf 136905708437688) (lf 1035944471588290644)) (node (node (lf 8117414155484147122316) (lf 8412724221582542372950) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15034056848) (lf 6272613637970259607564) (lf 15034056848) (lf 15034056848)) (lf 3244337) (lf 810733698726395932)) (node (node (lf 1400875) (lf 1130507970007253012) (lf 1400875) (lf 1400875)) (node (lf 14832853149) (lf 828750302432985110) (lf 14832853149) (lf 14832853149)) (lf 3482023) (lf 981879282807029804)))) (node (node (node (node (lf 1204359) (lf 918828890439909420) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 134700241584150) (lf 3020251149) (lf 3020251149)) (node (lf 15034212570) (lf 7453205266386399789082) (lf 15034212570) (lf 15034212570)) (lf 810733698323546123)) (node (node (lf 7527046286980976582794) (lf 1026920777309962294) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076626847213796245654) (lf 1130525565414785092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023669) (lf 98965375500340)) (node (node (lf 963870385950048390) (lf 1117009263874179144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 747672311913824264) (lf 1630279) (lf 1630279)) (lf 3227913) (lf 1008926172627337306)) (node (node (lf 1335331) (lf 125352782151780) (lf 1335331) (lf 1335331)) (node (lf 186922681532436) (lf 7010438369321756573716) (lf 186922681532436) (lf 186922681532436)) (lf 3547567) (lf 85769021095964))) (node (node (node (lf 4630618117) (lf 9150620983040286703660) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1130507970812559392) (lf 4228243495) (lf 4228243495)) (node (lf 15369789635) (lf 8191246169420499304480) (lf 15369789635) (lf 15369789635)) (lf 1035913685262712860)) (node (node (lf 2214731789) (lf 981884781439172662) (lf 2214731789) (lf 2214731789)) (node (lf 1548469) (lf 7305541231908302716936) (lf 1548469) (lf 1548469)) (lf 2040053) (lf 9328721978)) (node (node (lf 85232590957989897410068490) (lf 136347898544200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 50033081294923) (lf 8191246156226359771144) (lf 50033081294923) (lf 50033081294923)) (lf 3490073) (lf 123154631311456)) (node (node (lf 15369281699) (lf 138001058430984) (lf 15369281699) (lf 15369281699)) (node (lf 122609976533143) (lf 720657307461222420) (lf 122609976533143) (lf 122609976533143)) (lf 3490133) (lf 9150611967044938924060))) (node (node (node (lf 1122439) (lf 98963160629300) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 1130525563401519142) (lf 3959873587) (lf 3959873587)) (node (lf 57731273252903) (lf 855777394668585002) (lf 57731273252903) (lf 57731273252903)) (lf 954857688062918700)) (node (node (lf 10403094675) (lf 125351037042746) (lf 10403094675) (lf 10403094675)) (node (lf 12685090977) (lf 5682272789415183171592) (lf 12685090977) (lf 12685090977)) (lf 16712130775) (lf 8456192011)) (node (node (lf 88521223397517) (lf 112158642618444) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758980293) (lf 7453151215494289850380) (lf 13758980293) (lf 13758980293)) (lf 3211559) (lf 136348770959466)) (node (node (lf 15503581351) (lf 1130512367516958732) (lf 15503581351) (lf 15503581351)) (node (lf 1558297154224209946) (lf 855765300040679444) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408225) (lf 819749694074175532))) (node (node (node (lf 1400971) (lf 8412697181293080428596) (lf 1400971) (lf 1400971)) (node (lf 9002857885867424759956) (lf 138001461477438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7181262891) (lf 98965375107124)) (node (node (lf 117108525670547) (lf 1117012562409111610) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 7305604282303086018568) (lf 15235375299) (lf 15235375299)) (lf 2007229) (lf 1117009265149542484)) (node (node (lf 4228128799) (lf 1117010363385987158) (lf 4228128799) (lf 4228128799)) (node (lf 6107619411) (lf 765688905688498188) (lf 6107619411) (lf 6107619411)) (lf 3391797) (lf 8486313007608072929308)) (node (node (lf 32438747488291) (lf 1130514567077117972) (lf 32438747488291) (lf 32438747488291)) (node (lf 14832804045) (lf 828755799991205910) (lf 14832804045) (lf 14832804045)) (lf 3408249) (lf 94566456180780))))))
set_option maxRecDepth 524288 in
private def p19384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142c2ae49eb867600e403649e7944628ac25084b108ae0a9446481b71ae525c615982cb042613f425084b1050a0b3c3b2876113d628ac0f382ab144a28a41728899050e085c50189d50236032c0258cef005602744f381cf01f21154187897093d7128425a84b11446329444c88d3836e115c4cf42b385660b2c46982cf1afa12d4652889919e601f425084f90962052406f8d8308ae267c0db89eb1471360e0fb8d1513ae276c10d8a4c9afb13f417081b505620aac4d288991aeb09b4304c5850b3e18241c348d399e60acc16584b5095235d46be81b51b02079c1508d730562234c13684c91af5360627e82e09afb13f417084b5194a33cc6ba84a109620a9442482b111a613246be8d7f836e115c4644d7d84da35ee2c2859f0c1213c26bac4a1096a12c425488d5053a0a840f384570916267a15dc2b90576097c12c815f9aea057c6b889b1145635060f68a29042a288a0afc213145a27046798a131af627740648d4102c2057c4fb8123147d35ee10b8a709aeb13e46ba8a2d00fa33cc5098d798292037c6bbc12513ed058603e84f901be05840a34d759ae228ac6b9c2a5055621226a9cd5305d135c667984b50952092c6a98d2d85ae34b414f4d6f84be0b3c15c4cef819633ba4f4c127024a27a468a89d29adb033c6824d6b992a26c2414c82d081e20a26b1cd611ac633b427e82e903e607bc067804500e135a625884a91acf11ac2494d65846a08dc52a4d6384960b5c696c1e1198d347602c8a6b14ce34b40c58d1c94b70dbc1b68a5a85230a4416b4a0781be339a4f5c9eb0246281a6acc0611ab135861258d529ab30a4408d4d0b815a342c2b549d79ab2275c4ec4d5f89f229a46538a669a2f01fc121820d0426345a6aec5fb0ac1356e06280c1134d356611082171495147e2fd851e94b729746538a5a8a6f01640568537022d355e056852d0a17142c2b982529aab184c2c64d53854a0b5a4efc4f90102329c1a8836113bd35461368d4f99b613ba6a6c2051a6315ac694824e93af08544eb4d218086326a675c4b509520b7414f82d68a271834292450f850a33d2005c0790a1e016c6988a6b030e002c678450f80c202ec06280c1137234044ec400b9a6229ac1ec818700f2016c6798213001602b405d80c5018226e44ec8d211a81002e109807900b614bc298850f0a2615042d8856103ae0754142800b001e33ac16b813b069202d40a58357010a027c4ec4d4b80ee016c0d28d37040a157c306856a9a4b34942b04d4983360ba26a3c05b1a6d35160bd814f015a02246a1c52d0c16148a6a0c07b00820262690c06100e213f427d8041008605da28ac55d0aca142c28a851d0b52348269fc531015934f6056852d0a62142c289851d0b4a3486690806c9a7717ec2d24d39833e084269bc1a503a933fe03d84f919fd34d617783af065134c627c8d309a67345451e4d31877e108a697ca79194e29da679c07d19e534b606a80db19ce289a695ca31194e28ca694c60d0ae9349e04080b88a6f14dc692c5fb0a61348e0c18a350316280a0c1c183030e2872690c0050649347e03a8077144d33be03d816719dd34761d781169a3717d42a14d19835e0842650c2851941345e11b805b19e134560af8d089943093465081d29a27182c2ae4d118c1a1502687c22d046201fc12181a90421168630585a09a1b02b42a08d0b8c1a14ba2d9c5430bea16ca684c4f91a0f01f40a24d0589fa0ba2676c4b509520184031829f19d9340e0208c9a99ef01fc67b4d01808201c267fc36106a133f6040835499f714542b24cf98aca02b428a853499e713e46794cf78486083267ac1a503a533ce072814899e3093405685730c1614b2677c049013133b605b82d699d702cc16b4c7b98f613b2674c1cb1949339e27c8ce580fa052263fc4c918fd331e16a84928c23331c2c6408f8586100c0474519873216fc27885190c0d146e28d861099c706542144ce18572126c1ee4cdf8266055266ec5bf04b214642c1826e99b717fc2bfc60f0afd33662628cd88a37146c2fe84f089af0dec1cc43b189ae0c841d84cd984c209fa27bc4bf09ed335e24d826e99ab13242784cd3835a00c2668c5bd0731333e26a85088b0f184c2c34ccd884e16ec30785de99970dfc1ee4cc98c22331e309857c998b095c1374cc387ea140a660c115051532fe2a585bd8c0616f229fc5190a7d17262dc858b8c26172228bc5170b160a2a65ec5b90b87184c2e14cbb8a9616063018580997300ac0168446811f06640478174996f136c65ac1150765321e25884a3190d32ce16185028413090c1044cb18482082a657c4270c02180c2f04cad89821152655c37b072d32a600b802d062d09d613a80e10211329e04082f906a9329626282ab057e09f2651c24f194315743058572993f0b0428145a78b4e14e62fa8538835b06ac0d684bc865b01941964c9d819e067264dc0cf1933017c0384c9787ae323c64a45d58c16175221bc4370a0532564e483d91395324e26281cb08b50d3604082f30699324603282f1065d323e218841e991b017c0688070869b0d7c1a64c8b880632261648502894b12cc2528c878586321620185029907091410645e98c1e17a2640c34507c131fe2778c7d8a0e31ee2fe8c798c2618421c3c4cf09e10e161c28387006131de0d7824103c90f6e203837f07b5) (ReplayFast.packedGroup 6 0x94c2bb857b0bf6176c2b085351a6e02b452e836f1a722a92106c4f904192396472840911b90836040835500460832285c1ff0a16277405c806300ca35a24eeca7909fa27720ffc07f042200840ff49dd80f6278411682170cb1142e16584fd01a60b92106c4f9010235dc1a841ff89fa01fc1064137875a047209ac137026a142c05b824b03fe2a42285ca1d0a162a440938a4705ba2a12285c2b503fe29ac010801d042104d6099813500ea015c2858a430466092c12289dd14ca33e453880bd006a085c68c8086948713e4521808106a20d541b980230171290e249845d0a160f6409b813500ea35fc5478a79156203140938a4319d6320c69c8a69154a08d41b78d3c8a170f6427c82b51ace008400e8023016e08446b9413780c204dc0ff8a9104960a4454241ff89fa0ad46c38a6a826f018402b84f907b2359c09b8d7d04960b5c14282991b1a124c653845d14ba29e406282370a1504de0308d6707b204dc099813500ea015c27c831f06de36246c689dd151e02f401a808106a20d541ab82eb0112149c29285fb0c1a1444297801103fe02b26c6c4b10952092c16b84931b170a642354d8980c213e41208a6914ca02041a8824b1aef0dcc05c4d6789fa0ad46b38d771b0f01fc122820d841a08440d480b9019a08c26c2c07f048a084401784f906a9360e22e85f89acf0ad41ec8133026a01d402b84f9063e0dbc6b380d3048229a46c1808106a202f401a80b906ae02241198d189acf0dbc18f83d900ea015c27c824114d228ec6c1808106a2030c01a83571a8a08e45304241896212a403f8241048a359a6a1cd3914ed277654889dd07b2350a6c1ca6b13b20f6467f8a689aff28741ec8a189afb13e45468a91194e0f645474d779abe0f645354d7587520f526b9c35514d134f619c80571a7935c629680ac9a8733fc5474d2b89f20db41b78d2a99f313e41b6836f151e329c54645f999f20752285c50b03ad127630785f909390b4e15a82d29a8308f411a8a709a7311a42494a5b89f2296a692cd2503ad34c627c836d06de28646538a169a5b29c41438a0c9a3f14d410185718bb615c22d5c59d0b5515162ed85449a33350c0564cef80fa03540a34ca594c20ad45384c8380fe09024fac12513e9284e15a820294230dfc20383dc93ef01dc10149e999ce037c0bc46d58c2a163e307858e828b13f403e84f9028a13ec67380df02f2020c67989e913ca04a45024241835e0904108451986fa146235ac4c909dd172e30785ca8c03180c30045bb8a6a02b22c6ca2d19e6284a127ca1119e628aa102c60f0b75058612c826e82bf057c6b1858d02c2081451f86b509fa13ec27c8149028a00ac00f80df02f2320c12780cd0171093e5388a65046a01dc063824914b206946a642058d6a058453884f90292051468a802b01be052c4ee89f700e6030401d80870a4a148c306860b0aea15a410282110466093a102c9dd00e629c45328235040a06940d18a5914a2079c53f416199e61ad427e84f90daa058417281491a2a00ac1168c83848a084236ac4b509520a9414e458d82be358c5168c8302c228a411c84fd05c216345138d1f0daa08a451281ed034a26c410280c51a611636122858c990716346b18a03896a12a40ee89e7854a0a6a2c6cd6302be279c2c68a2493cf1ad427e8d190daa0a9417046d5945a13f40b0822903ce28aa0b0c1610ff916360af86b51ac613f417082a50562163235ac4fd00fe01ec11686708b1b28a46b18a2d0472057c36a86b50b1a15743058573049a1d8605d80b88dab1b545148d63145a08e40af84fd059e0a1c4218761134a280c08d802b0422289c1148d4b038e28dc236899e8dab28a46b18a2d0472057c27e87fd0daa228448882871406046c0158211144e08a46a581c7146e11b4485458d80b633d40e98d39144d058642182cf0fd9057e0af81610b1a279c1098a4b14c233cc5068a711b0213f415282e51142360c14381e714ad279e6c08213149613f415282b105560b94450891110aa095c68a89d7036a35d2309ccdb04d916365158a2902c228b4309858d14460854469c245144d16360af816114521b6410981e703da26c406289e7144a28b451482390dae163451346138472057c36b86d90426083451382151a82288c4d881e7018a28942c6c1a50577081c2b5860d0aea094a0b0c21319ee092c6b88a2714560b741488d411442280c09389b082bf12d4254815f0496058415d8cf31a590aee0b08a2a8567134c205850882c335840afc2b314e205841598a2d0426292c53282bb0b1a184c2be821502be1d9612c826c82c30acc46982850eca084c5258a6502c208545384a4b80fa292a0b0ca7f00fa084c52881ed138229c40b089dd042e29944f3c1a9041d05866798a1302c235da469c285056628b43b2c24b05ad0ace10982b313ce0a1412f82cf0eca1d844698a27041e00ac0d78a25050e046c50148d38eca0b2c10984b51afa329444c88d31497083c0158ce691a7128425888d31495279e16582bb0b1a184c2be84fd13ce0b8415284a1096235cc13681b51afd279e15982cb13cd0aee15d82cb05660af412f89e784b2279c6b98cf300fa13f425084f9096a12a414e884904fe037c0a449e78426289c4b8c07f19050ace0fd82b312e2279c5158d4103ce26c45128a2900ae031451cccf50a17)) (q (ReplayFast.packedGroup 6 0x4d627c8ca70016015c6c28aa3005a0bcc6738a2f145228c45128a2700720cdc062806d0a3a182c2ae820d1a6d036e0328d3c8157002c27c80db0156018c1248a47146201f468481490172037c21140ab857633cc2098a43057601f467984f90292037c20680db057601f46798d09068213e40a4801f01be142c122802d11ca02ac09e832f026a069403b8a3b06da0c8a285c423017104f609e8a16884713f427d84228577002c519800b0af6289c23f815e81b713f427d84f9057601f46848149003e037c06d82490172108e06980cd02f1036e15d8cf308260d0427c807d0292037c676824501b604d2209c00b09f206240bf800d191e28121a0c0c3018a34cc2b440db85de0dac03c88e509f201f40a480df19e6015c056852f0a6218342fd850d0ac2036c1a0840d941204944f6434189f201f40a480df01aa33cc02b81a5002200dc4f2828719e90aee00584f9145228cc11c807905760924249845d146e14d40bf800d191e288215dc00b145213e415d800b144a01e411c800d146a15dc51b4135826a2862191ca1d024a2802055c0ab1415083622f8a3683ff163451684f900fa35e209ec12513f904d609289fe81b733cc50584f900fa052406f80ab824a27c2052c5a10a3900360c4818d143a33cc51a400b801602ec06180c5001a15a451e807b00d7092c16e8a9e801b002c06280bb026a13e4006856914e201ec15a86c70172092452b806b14ee02ac44d84131a5901ae00580c5017615a403d84f9026a003453882b50d8e02e41248a5719fe29e405280a300ea015c17780ab113634b4090811b075a01ac06a8323027e34442d140ab801603140068a71056a04d427c80bb0ad201ec3638a030171002e06d800b04960b5c249828503fe08340f080ab1a320d0409e8a5b14bd0d0653c836d14f507fe125857b041a29a41b68d1914d5036e0ff800b01b6018c5238249041a0d04546836b151d0d06106813509f20ad428588fd0d960d0405c837311cd036e00584f90b4a036c67c8a9108462a3206dc4fd09f2277406d84f9026a07fc15a86c70b4a297c554840d11360a1c50e841387760482206c4b50952279a06dc13503fe036c2d282b5081a07dc27e84f913be33fc10b822d0fed10360ff82b5026a13e4480800b081a23e420988f306da296c36384fd154a27ac44d828705c20b940cd82ab1a621e3c427811b01ea03744ff49eb896a12a41dd82a08b4b036c0ff800b09f20dbc2d282bb15211696005836f06d604d415a856d03ee13f427c8aaf19fe08b44f1853b842e1fda06dc00b09fa13e429d80db06da277453d453b80160dac1b78a79152e29ea0ffc00b0af629940ff8d5f06da15b453541ff86de27ac535400d8af62982005c1ff04960b5c24981e103fe003400582350a7601d402b8d1914be061c6ab453b801a002c11a81ff0483092c16b8285027b015c51c400b83fe092c16b828500ae083409e8a6d001634e414c856d14ce0ce429d400b801a07fc125813d092611741068a6905ae0a1403a813100ae12c42548a551a3211ac6b28d250016348a0ffc24103fe16942bd8a648b4b0904006807500ae08e46ab4241830a05ec5598d7283ff350468e800c827b090c0ff400d801a01d402b824b03fe0b5c2498a61050a117409e8d4314ae346411d8a7b030e349209ec24b09260b5c25884a9063e11ac1478a6e801b29c40c2813d190609246a18a61001a0ce453e413d94e2061409a807500ae13e447280ad0a5e18342a0813d01b615ec5308ca51ad104f65388185026a01d418f824114c23294006813f027a0cdc06a80d9029629d44f980510752042a09bc2b5050e226a06dc4f91a5d003603a80571a8202b429885fb0b4a14bc306854103ee04d427c8ca50d8e04fc06a800d01b60c8c09b8a0c9a3b01d402b8d568a770c7c5358a6914160bbc68e83af0a7616ac1914d779aca08ec52b4d73830a061c5484d259a4a02b26b4c47f11f9359e2d185b18c1a16c21a8c08106a134f61dd811c9a33092c27c84fd191e354a559c4f9156533b618f8d689567323c51f4aad85320b5a551c4f919f92a7e67680b8953709241064a97810213e420f837106a1291e1248d38948713f427c89dc9477015c6c149eb89f20b2c27e89dd991e0b9209ac56d0269108e1db842291cb08e411f8a568af709140ff456d89f20aee216841e85230a1416b42199416049c51d4183806a022a09ac07500ae13e409a8219030602046538d8506aa2aa453582f3153e00e419b8cff13c602f41068233049229ec52f8217034a080c036851f0ad9060e10c813500ea015c557818304660924125824514f6297c5488a6b018a06940c28291155215ec1a382ba8af7015c05685f90a5a11743058c910a3a2a7c4f58ab285230dac2fc845f1565060e10c8aaf026a01d40338a7b03fe2acc535857b030a060c548829105ae0a640f9457b846a0314249845d00ae14d45548d3914be069469b85f90ac20d1c2fd856d040d14d6062836b1a79086629a80b507b2061c09a807509f20864653835106be0dc4472857b152e0cec556457b86720cdc5514569818a02f44ed4219848a0924119805714d229e452e80c5034a12445588577154a324454d8039067601b428e860b0ad208641014577818a0dbc22f8d3c8a6b0f640c3807500ae124c22e81ff041a29a453c80c5046a) (q (ReplayFast.packedGroup 6 0x123404445b5895613da13ec26104f916be1ff85028b5b014c18b45a584b20ada2cfc2f1062d16761dc81208b3706b40e745998a3e01b22cbc0cd06ca02722bbc077042a068c2bb458d81a6067217bc2f705ea12f22c2c52d084d15ee069837680e3016c0384577846a35322b7c05b0bf115b602d8d248ad702fc6a245698086326229ac0790a69159611b85768a2b017428a456180ee284a2aec23904a5156e1b68d34830701cc0c145598476352a2abc00b1ad5153e0058c9480db015c036408b80e6022a09dc075027504fe03a813e864f0174193432580ba0c92043c073010d0ca602e832883af016c0eb411780b2045a1a4c079069102260398088869701e41a5454d8c06171a2a4c60f0b6915163078548802317ec00845438bf6156a2a0c60b1ae114ee30585ae8a67167c2cb45318b3e1612297c59f0a9d14b62f285e28a5317942e845258bca16fa288c5e50a99143e2fb85f08a1b17dc2db450b8bee16b2211c59d0845123e2ce85ee88b7176c2f644598bea176222bc5f50aad11563068558884717cc24740118a22004209cc17b0271104e03f8cb0841301fc1044275809e09d2050c07b0141027603d809c8823130422b4281898a0a021a7c081069d0d4e040835283cb018c0f2421180fe0842105c07f0415083e03f820e87d313e41f443eb89f20faa1f6c4f907d90f9e27c83e6865f0194197412180c2048204dc07b0135026603d8098813f01ec04f411f80c2047a08ec06102391036260845a87df130422c43ab89860eaa13fc4c504fd0a0e262828284fb131413e414380fa050a0a3c07d028d0d5627c83ee866301941984341808e326a199c06318ed0c8e00589ca85a7002c4e442bb8016271a147c00b1371093e00589b28483002c4d74219801626aa106c00b1361081e00589ce8407092c05c413980ea03640a6813883ab037408d4171858208a20b7c1710a0205ba0e9c1d3029e05345af41d396f205445e2411b80c2046a0d0cd290ad5010602080c919310576218841a829310bc0ce413d80ca0cca056c23f00b6061416980ad19e904d62a28564815b15842fd859a80e333d40fe8ca2801b36040068cf3001601c44e48a8f14f228640f581ed11ca016452e8a53050e06840e985650bb614a409a8d151a1227840a580730182088401e808680e301f427c80ad00be04d40678149002e01c2056c00b09fa270417280791a1205740a58d1519e6002c27c89bb135e356c4d389ab047201640c4803b027a021c292860d0a5e02b41b68c8f139504f60058213042e292c4dc40ab801626fa006c00b001a02ac4d881eb145502ae006800b027a04d40068c8309fa13e40ea80ab03d607a41148a83191e0ad427c8a6f150a0f643fb8215149d02ae0ea82b5026a0034641800b040602ac0f389be8157002c4dd84fd09f226d411480aa8407002c64b41d5801a320c00589b903d6298a09ec9c103d629fa051cd0b040d003627c8135191e04d40518a3300f228b45158a25145228d4695800d001626c447281ed144604f40608d0313a904f60d0805b0bf233c422e821511a6124a051c0a3151e04f427c8c8f15220f6453f800b1382033c02f84a1096207b40ff8a8b08b207545288a7109fa13e45328229042a20ac2268a9283ff011c646413d81462a3c52c856d147e05ec03a8a9106da04f20eac07f048a084400c8070827b29c4063805b046e355a055c2150fed029e02d81d4814715ec472818500ea028c52e8a6900b6069415a8135014e002c4e480410016326c4e440a794d229e427e84f9045a278410b80c10fee080c3ff856b0c1a14bc0568411191e2aba051c4f9026a323c09e81ff0156340c06984f9191e239403a800b136e029c6b581a51b02028c306859900c201ec15a818500ea002c25084b105a60a1408d802b002e035409f85430bea15bc1018213042a02744da8365055611540e740ab856a23940c2807509fa13e4116820d0156085c06087f70caa1ff41ec834714be02b40d28d1e841b002c27c8d6b0a76269a0ffc2b509f2323c00584fd137629ec1ec8d8103da08a452687f70436340c4ed413d81a613e464788e5030a002c4dc8a6114aa29ac02f805b06da0f646c08d01001626e4069807513b20304056852d0a5e182c30685230a8204f40a2c439033904f60608075029604ec0f6800113ae021a09bc533015904d627e82e4815713f411684f913b6278c1ec87f713ae07b46c040a7896a12a4150800b09f226dc4d789c11ad604da051c56b001626dc4e081a5056a11fc103400b801602ac051807d048e018c68484fd05ae0a3c17481990171028e05581ff0017002c0a280aa801704d405180a70156002c02b8a25145204f403f8cf70486084410982d7033e328209ec00b026a028c05380ab0482289a09ac13d153604f404084f9026a05240168354826b04f40058a25145208dc09a413d827a083450380ab048e0b5c14789f50156091c16b828f0016093a106c0ab027a07fe12382d7051e002c515413d827a0d04062800b145104f605584f9027a08cc0ff807d19e60524675802b042235dc10c41ff8016289411b8a28827b02ac09e8145849633cc0558ceb028904f6055800b145228cc512813d06da346451a413d801628cc03c80ab00ae02b468b8531144e17ec12585610a1e0b5a055c00b03fe02ac54d80ab11ca) (ReplayFast.packedGroup 6 0x189615582b1057a1b2c39c862513b207f432249d98c422764304816093b302bc00a807f13b22fd40928c9916112766091812919322b9239cc025002a0aac08486cb00f601f43fb89df05562764012801502121fdc0fe8739010201f436983ed07d61cb438a8379080a1bec1d986b88e73009400a81090fee07f439c49d9804a005408487f703fa1b2c4ec8025002a04243fb807b00fa277e4ee89df16ca048c5b549df842e054c60d49dd80f601f45a582171759276e1678c7e93b31ce41fa86f1891a1bc24ebc07b00fe2dfc0a88bd08437086c10a8b8a93ab17fc2bf8764939701ec03e821b042a2dc231cc6390e5207f43fbc07f0fee272c0a781511779272e3fb807b00fe2d4c0a68b76937f02d404082d700191ce639c8644936f0ff40cd8174935f121c378476986fa0e62396c08100fa0fcc4df46bb8d761bfc16e8b9e8d171cb407b80f50d151cb631080f90c651bfe5ca8b49029e2e5a35dcb9b056a2e52351c4db19810af636e86bb057a1a8c32481330e5a272c1f986ff136e097c040807d01f609bc2be858318f2149426b871707121da41aa82cf135d272e36e82bd0d461924099872d0d76020403e86d307d60fb438b840506f20e0c37f83b389b6045407b83b3197a0e62351c6bb04be0b0c040807b004a005403e82ab0d4616fc16e800d139605dc08789cf8986140a4e5c40107ee1bfc39689c986fa03e44e0c399137709bc4dcc5310b8116fe03d8025002a01f42df42bd9372192415e89bb138219da2dfc5bf02dd270603d807f00fa27043af81fd16de088461449c180f601fc03e8b6d1846085c61242bd85561a8c35d825f036a1d942be8d55057a270433b89c783fa1d7a4e0c2c30ead26fe1c183ec93770b0c03d807f045d26e64dc814b00f6009400a807f00fa0aac08486a301ea2d2c5d68217175526e64738676936f0aac3514617858a185a4d7c405199d239e16087568fef01ec03f807d16de30640a98baa8f1f1cbc16786ae8bdb0dac2f6475b890e19123abc07b00fe08b23a4c6ef0ca51ce609987288e4b193c243869e8c2f070c11745178a2e185a389c07b00fa30745b98153175d1be626289ae8ddf121c35c46d3810201f41c483ec8d97009408d46c785820ba2111c57f044609ca0d8c1b1036612f2359c09d0592026a34dc34f19fa0fd4089465580f20db42a04641869a0fa41d2843307a9183e0228c988c17013c087460388d20792300c44309ca12f20d0c235049a06844fb45e184c20b1c13f45df884e177c2f082050c020e7c1cc8335092a13b22a4c403012e05e2294cc790a0914261fc850282b3138427b411387120fa2086c113002e04320abc1570df2142432085490eae01d403985290e720f1c38980f706f6056465f83988a531424320807500e614a42f3c0f702b114a62848641032a14bc2f3842a82af142432085490eae1d6c03a807307920f1439c87130816065467181570a8a177a284c6030e4a15243ab875b00ea01e416185090e7210241ef85cd0a52172c2a686190bbe10a40c7860b0df20f14389837f056632dc16586b3054e0b8a305c75b081201e403a83df0b96177c21485cd0a9a15243ab837d134e182c38984df01f21a6c15684f68c171d6c2698123076514262a487570c061c94161875b00ea01e40cd83c707921c4c37c84d3081e17d44d3852901f2186434d8509055a0b2c17146038c060fdc27c85490eae17ee25f85028bf30be4197431d812e08c218ac31500360c7204ec0cd0139152630586d311ce17fc2e585490e721d2436386ef0bf613042fc85028bf701d403c84f90c1e1c9418786548bf3239c2ff858f0bf217ea337c3830755183e03a8079096613e41d5866e8a931b2c2fd807911ce17fc2e580750da615243c786f90bea1c941fa86070a5a08142c7854500ee17e43078641012e1fdc427478f8eb601d403c80730f1e0f7c39283f307560c04187835d0ddd26d618783aa9367139c1e049b1857e072c14142f5896e1044656805305ea0c5a4d7c2bf0a0526ae18783ee91e716442c081608da703c436988f30df11b4e078807500e61b4c32081590a96180447346d381e21d6c26481050d3613c42ff857f02c21b4a1efc40907bd1e3e03a807906f20e0c3c749a780ea01e42fa837d19a21732479c07500ee239c2ff858f040a0e643fbc49b0fed239e66a875a91cb177c2f082050c020e6424a84f091a7040c1d5489b888210fc018484f873203c40bc87ff831e10aa3fec4c10a0517e603a8077058a17e23fbc2bd0da51e3e1f087248ea703ec0ac474980ea01e41f883f90cdd1b2e37786c7890a1d4a337c7250cab17d437c460f80ea01cc306c19502ad182e3a484830ea5180e16485fb8cde121c3a945f98da61a6c2fbc259057917d61be83e08487090c16b400780b616a469d8cfb1a7e001c053408f8806023c16180b900f605d22f9c3f507d917c6178832c8bdf013404d45ed85de0ce4052c325014a01b22d3c0d30171016602c83af0ab6169c08b40398072031419d806c8bcb0ff40bc40c381862c4c05e8b788187030c05f8ac08bc703940a145db87120fc420c83e681db050c68380ed07cd0bf61dd811f05fa0cb2232c46108ca12f22ecc44709791746200850285fb0a3414b82fb85fa0bec25e40a380ee08f415a80a28b8f0bdc18b45bf821e10040ba45b7810e)))) (q (q (ReplayFast.packedGroup 6 0x9ca379c2ef06d61174210841f075a0f5c37983288e7311a4058806500c22e844fd8beb06ee0cec5f083630e5f140c3338729824e2f0a38fc0230026130c260831b13f11c56032871517b20ce45ed471b9806049c6174715879a01941ea83a90e2a0cec19b8c6e8e2b31ac19c8c6c82db05b404c4713879a0f4a386c127186d194e03280610ca51c261c083ff13691c0e27186388dff132428246f39ace0d22378c01f19c905960b2814288d3017c27c841f0645054623484f2814b029455d815115ed02960a9814d1571000e007800301491bbe0938c408d87018402f86c28db3138415384f68cd703e41cf43cd80c2017c1e68421078a19ac33382b10d5e1b0e33886c315a2018402f86cb82462ba2361c0610ce2017c58546af803e004c08582c7021d19c6338812702522e72338cbc1024a2fda056c06100be2b140318acb016e007c01082c105860b64105814315a62b345638287015918fe34c864b0c7d19ae20f84bf09f202c46618376879b0ac41e6466984f219761618108879b0f3402f8323097e02c4030837707fe140c333865d180e049c619466781620b0c0ce43cd879a198626f85248cbb017c59945dd80c2017c5798b1502462b6a294c5290bb916162c286188a930b242a4465980ca018c030812702522e645d0845f174d194e5fc81251785192e1638c848c930fdc281463980ca018c31ac43d08d518a607c84d68c4b08dc2b745158a2a029a123c247155918761ec813e822f062408b46098c1203d407c87a88c131df407b8870892f0e0427384bc892b125424b89c08bdb0e241f385f90781149615884f688f710f465643b38592025c1164379811e086e03d807f0c2d044662e8b8f042e3192047c08f0c121962047c6cb0e920444312808f078e086c333861d010201ec012801500fa0f24085866106f603dc08a83b3172a2e8c37f840507b210d41f586688437086c1e386250d960de431a864503fa01fc08a8bfe86f3086c31283790266009400a83c9021610e438943798436149423d81fd078e020403e87290e2a1cb41f883eb07da0de437d4525859e0f243c783f1078e020403e83eb07da1c6c3818379880a0de41d9447b816a01fc16b8c58872703dc26b408f82221894047821b0cee19241b886f3010a271c03d807f17010d5624386768223023c0888677090e1d7a171c2211701044610d8111057b137c27b411185c6044416184bf137e199c642822282230af4171821b02221cb41e283550c690446088875b0c390446171821b015e009400a8111033a042c389813308f50d5603e870908360d52088c21b02210af610d83930223044415e447b815e009400a86690e120f140ce810b0c710e4e10d82e309ee137c384870d08121c6a171c2e308f610141c9808100fa0fdc1f5447b8e920eb410d86cb016a0b5c210847a895b137427b447b80fe01f46168c69056a045460042e3875a1d2410d80b500fa0b8c20d82d7072630b463482cf0f1e04cc325439387261c7c205872e8727101c207874486ab04cc61642e3875a086c15ec4f7010201f4256842106a9044610d80b5015e1b4c28083f705ae0674171408f857a121c047873f057a0dc4378408f857a04443ad808f031e11ec296842a811f02d400e807d011e088e24689ae8223044415e848b010201ec2468487135e1d2c37d83ff061e0da2088c2bd043626fc088848709161d2a088c47b0a4a0e4c0a5807b004a00542f6826b01f604441cc849509e22d5c11185fe8bdb13042468725135e0afc649849d86c6140a23dc607070e1bba15ec21b0ca60af423d447d8396104223dc66104be133c040807f09e217fc33d865d0bda1274338847b08fa316a2f6c08100fa0de41be85f30cd10af6329821b0d960af4396866900fa17b430e813317e6045433383c30c3a02bc03e866b033a065460e45ed80f601f4161817701e204141c3864f08d317fc2bf8160857b0ffc33d865c843726fc15882bd043618a4473865305561abc23484010bd911a6327825f0cc203e423446af8556193c12f84cf0d5e198435cc0f90d511abe2618cb30bdb0aac327825f0bda1872354cd7b04dd19ee24286708c53086c4738658859b095c07a826e84370ac415e821b059a1aa2312c2c300f601f44db4609890e1b62166c2ab0cfe095c16686290bdb03d4234c60904dd0b3633f825700f601f416183870bfe15fc13780f101f205dc20086c284370ac415e86cb00f601fc03e82ab0c4a0b0c2df82dd04361bbc39c82ab058616fc16e821b016a020403d807f004e19ec23482cd0bda08845b4828716f917b65fe828718990b360f281eb059911a603d807f18a208845c142cd88ba061416685ed170e2dfc5c48abd0a6a11a45c245ed88ba088401e8b2118ae315405e85ed08d2314a33dc2ab090e19ea10dc07b03fa1ae415a821b0d5d1ae60fe89cb0d5f1ae433dc69f0c121d92312c2ab137e1b2c0578025002a042431282dd05be06743ad867b0d5e277434586bb89861422357c025002a042403d8133056a27645ac821717ad19ee057819d05be0b740128015021201fc03e86bb0cf603d44f78bab02661abc4ebc3f10a051aee0128015021201ec03f807d0e7204cc4eb89d916a6088435d49d98d161cb407a86928d771aec5e98bcb050e079c5e6473996de2fc46148c2b050e088461381e71845) (ReplayFast.packedGroup 6 0xcd458b42278796089a1d3c03f01e21b0c02f80ab015a01842348ae9141e0cdc1d38c0288d300fc09285df00be00fc09280ab01e21b0c4de83a7816210e424e8376844f02c4009836506ee1acc1138502815b11a4056806500be0aec0a2806507960e9a2d1c33b152911a601f80ad08d203c43294165803e0592234c0ad025200fa1d3ca9506762aaa13dc4330a0509de0918aee815b017c032806115de00fc13b80ac84f3054c05f808884ef019402f89c505760516058814504ee199c642837684ef066c0a2c0b10289089e011801307f219a20b6ccad02c712dc1d540ad82462c4201fc0b100ca017c13b80ad04f6089c1bb86590b4600fc56b805f00ca0aec32e8714807f168c031806100be0dbc32f803f15aa2c745768b3b08d2062c1d78b0f1652117c11b80c7000e0ca4004800f0c4900fe32f836f0b4602c41bb835700c6017c02a801f00260cd456e8469162e2c7c5958715046e0e9c281827902da0424561816300e600fc2b58b048d1b0f541e9866d87fe0e041d5465984f602b42efc06500be177a113c27b015a019402f82270bbf1964597422784f6019402f85a30866089c2ef8ad682db1d040b645df80be019415d85de844f10cc113466380ca018c271846a844f02b413d85a304ee197c11385028cbf1014032806100be008c00f84b3095213e41208aa319ce0f041d785570e09168e02f801f00261314261810f1351089e030805f0b46089c57a45a380be0cd456a827905861ea2113c3af016e017c01085a3044e2b7456186af0e820f0c595820b0cc6085c593422780be089c0b68adc8b470ebc202805f15ba2cec58c840d04f21abc3a083c30b461a340db870e8b47198c39783c307de197c183866c84f7168c19d827b0e2610e438687488f53007c00981088e93019462047138b460cec13d800b00ca1c4c5558beb08d23102389c5a3067609ec386c06500c2049c60a408b8442022a2d1c065015a09ec5f0806118162a5400585a3024e11a461b45a380ca02b413d8061181610e4386427b8b460dc413d45a386720cdc00580ad00c22f942d18699824e303a2d1c713187611a63d4873884f70ce419b80ad01620184607837708721d22056c0b100c2008c00989af0d3209ec18b83a9015a0ce45d383770872049c5e440ad80be008c0098317075208641d283cb015a140a13dc9af0046007c009846907520c6c087827b0b46104238fc06100be06040c58ae0873708141cd45a389621c7a234c37100be1a6413b806108d20ebc5628339174d11a613b8699136a0ce44da805f04320d5c1b783cb00c22e9c1b1835f06ca062c5f68b6305de168c23483288b4702f403c8063179e02dc02a80210b4634ec2898d3f030608ec109820b17a926d602f835706de018c0308055158a2b2c1af8ad905de2b7422f855b0b4616c41a483d707b21bc4563472f80ca018425b84ab07811a66032805f05761cbc4da83a90d3126d6032805f08720184394cad70e522e82397c05f00ca0aec05883770e3e2b5c0308ba106c60f2c39749af80c6017c0f945318b8214c413947a9816205a40ce477d80462a8c16e800c8e83007c00982c50592042239bc1a50add1cc611d8d468cd30fec18b416d8162004c0b6464b899e353c66243cb8046004c26184c1063509de13b83cb00ca017c01180130c9610b41918b3f168e0cd43348b388e3f0ea438a4713803e004c26284c3021d192e13b864b066e0194030842d0872304c0938c3e8c970f2c32582768e0735ec0b04669875219a234cc023002619a638a83168c97002c011801f002619a41d4831b062e043c08584c10c9519a6030842d087230340938c3884ef0f2c13b8699079a017c6ba86690cb32cd419a8b2c84ef0f2c34c8277079a1d04032805f07a62d042388712884317fc2bf8cc4879709dc1e5806517d22fac21683cd0e8211c423987370e621c0c21043cb80be086413b80b107960cdc19c871f17ca2fbc216837706ae0d7c1b18bed0de61cdc234c6590a050f2e1e58469078e0f32234c05f08d22b6a389c4730e6e1c0c3984469885a11a21e5c05f15b610b4389427780be109413b83cd07962b6c234c0b106ee0d5c02f83d507a60ffc384838107560d7c56c805f00c62b2c0328ad715ba1bcc22f87470ea90f2e2128469079a09dc032805f079627141ea865d874e007c00985030df219721e5c3cb079a19a61ea83a708d2130c2efc01f002619a428143cb84ee017c59a805f04ee018c58d83cd0046004c19a845f165a0ea41e5831b0e061d542ef86f68eb710f4208474788e211cc3a34715803e004c087810b098a192a377c5850a091a6638a8469079a01846ba83d509860e9c37783370eb61a62377c3cd07aa130c032846900c21bbc60a471580ca0f34030833b06721ea44da427784ee1c543be833b135e26d224ec667093926d623483cd00ca35d454a8c3707aa0e9c39c49af86760f3403280610f5335d43c7c12718151df60328aab00c2305423483cd07aa0e9c377c7390ddd1c5613b8469079a02c4030833706721a6438a8aa106ee0f541ff875b8e721d260938c3a8e73199c281471584ee0f346ba46999aea303a13bc71501621ce419b83390e3e2fbc5f2837706be0d8c1ab8bed0de611a41e6850304ee196632c8667179109de031805f0eaa07c427981b504ee17fc34c87458afe)) (q (ReplayFast.packedGroup 6 0x5ca214c529085127862bf853c937703e44dd49df98fa13c24a5c94b07b5272e4e5895c93bb1f34243885e93b3162c1ee49cb8606333405249c785620ba24e0c04d02ed26fe1bf8407196d25e626889249287100c2fd41db83b611aa411ccaf09e11c36386848d090a208a386c943090e2042379c70d0de520ce4bc8832937b073420647738ee6262a468c4c9099e132c46849b7912e219c1a28882936b01f403d8176936333f41b449ad85e60d3a421c843090a121c40f4843908612344af471183ce13da382c7110e09161620585850dfd26a60cc82e492f3121c242881492cb0cb42354955881602b24a8c2f306a5252e2a685cc91cb132426788d491a7232424488b291630b343f64155832a0552419c951091a20ca427c40f081225e20dfc441037e10422b0c4f1036a158241bc4e30979097612e80109037121445847d587e60e0c3dec053009e0eaa3d4c2b103dd1e6e17f83528efb13442824773890e20b23b7c48512951d56243883a8e9326ec1cf445b88b616a23a3c40b0a091d1624587d88e831dbc243879e8e73139414f46cf887a1394367472f8e5e120c39c472f8e5e1ef20dbc1b70cc7198c1c3473989161dd2397c4870ee51c5638a87d90e3f122c44747158906121c3ea40a180960282389c25704d91c46242848710391c3e0da875a8e1b121c24287ce8def1bdc386848b0912206a386c837091a2552382c841091a257237bc4850906121c40b46f38fb2123443246e78096026a357c2570d5d1b5607d85b28d9f078423545b3892a16ca33dc67b13391b0e242848312ad1ace066809a8ca703ec24a86528d5f06d413646ad85fe0d3a340c8e508550e7666b839c8cf712244ae46698912219217cc2f9069d199e0e382288cc7095c309465f8c4e1d4c360465d993207c232cc2c10461194e2b084f08c7f03fc018431187fe0c444694639858217ea312c0df0211188e00986e68c3b04cc0af4611805a33f2301c1310bed17762ee84f28a3303e428c45df899e13ba2eec4030bfe181c102852d109d17260b08cdb0d690bfe17f82f3195906ce0d981a90821051e07281468b6713c42b5c5ff0ad315fc102818a8ac31d142ff439786fa17d42e483968abb2654204898a893f127c28144818bee18443b2443b88761202210c421070d156e00986808a87071c206453b838e1042298c1c70461149e65f81548a4714c41cf45158906249a283c9650906259a24bc88709062222234c2cf1ade115e36a85068317335c1cc40a3830a028a02cc18b00b1104e0688568811700f404543cd830e18721e5c4c3092d0e9e11e8560874b031c2ae406b81a601aa1b1c05d0ab50d26124860286370aac4d84183817a060a13cc07500f228cc03b8d85144d08ee246867a844f1b3c112c07500ee17da0d7c4dd0a49069e066809e8007000c28a416590b6246407d879a828b0fc405bc38307d102c62228030815b132463d8504807f06bc209402387fa3222010c1a703c9004e0108013004602b401f833706720e94058814500c2017c05b414580c20d8c60740b181620dda01fc01301620ddc011806100be0084056814506c600fa0a2c05f00c226b405bc2410a0501562018178807f00fc5764021804602b4030805f00420cdc01fc33515e90086009866700c2017c0118241015a00fc05b80b100c60154010814515c62b841128aed06ee089c1ab835f156e2bc401d836b05de09e4291853b06920f5c3788adf0ad608ec1088ae4828b0ce427f806100be09040a281648027008c056803f0636004a1d2c0610796285218dc339087201840b2c12917f5004e216843900c2017c0118241015a00fc4d68ae115e61c7c13d80130bbe0c6c55b401386de018402f82410162004c11386b302ca2bb41ab836115be0bb457880d9029a0f641a485b302750c6e030805f004610e42168af30e3e2b84212803f017e054c02f802300c2018c57180ad06de01545738237026e115c0cb42a98a4e150c0dc4225816e018402f802100ee01cc5728225156d093e21c8143898612fc1ea4023807e049401140d787fe0eaa011c023007e0e9c056812301ae10e423440d78286035c1e94143849e017c25f81450ca60cd458740d781e202c406b83d507020eac1ff837681af093c05884bf078a0f3420283770e5e198c31f40a586fa0e5a011c3cb074e02b401f80f10162018c02f8625024a093c329831b0552008c0528b0708be1d543a3830f06ee0f0c2168711075e1772052c3cb0289008e092831b074a093c1e580b100c6017c011801f0026140c06b83190c72139416c82df05862c1c586809b02860a1c052862281af0f2c092831b074a093c28182a90742035c078806500c2017c1ab86590cba0f0c1e0866706be1bcc589465d824a0c6c154837107a5196622e84e307a60b6416f806300be2c1c586835f085a06241438b1300b2177218dc24f0796008c009831b062e18fc21e86390cc613d41e8424f80be1df4127463f80c6017c329863f08be0514583463f8dee03e407b863e85530f2c031805f074a0f241e283cd0cbe0ebc39c82a90a062c1c35682d9050e2c32329c05f028a2c5a312c123007d146e28d8504844b089410545df80ea01cc03b80b700be007c01085df15722af410582c90285177e03a80790162017c00981650d660d84580449d8982327a234c05f161e) (q (ReplayFast.packedGroup 6 0xf0c2f883a1027602fc0ff8137007610940a283c900e6130c0218641002205ec0cb85530aa2344428980d90272022404380f302fa01742a0808316620f64599417d967e0f6459e40f3867e2d0c1b78b3c8107084c2a7823303f6020c59283d91645020e105802b03620a5c08f4011817e07fc1e180430276051401d80830bca04dc039842516062bfc57d8b010302017417781970aaa154c2a885130caa021c119821301e600440cf81f904162be2079c04301aa03cc08f8d5905462bf43bb82d10f090516094813b878610b409d817b030205f40218bb4827702fc0ff81370106179409d8145006a10940cb85990aa9051621683c315b60f241d085f10f2e2b5c1d78ac500862b1c0a286410ade1e6209dc0bf03fe020c2f283c3026e0c04212813b00860f24216820d02fa065c12885550aa22b1456d8d3b0baa0dbc1d784170f62105426483d709e20d343028ad90a160d8c238833c84a3083419c80430a6d083602185f104a104ee1e185f1017e07fc09b8425041a05ec0cb85530a2604ec22c8ad6827702fc09b842503fe0f0c106817b032e154c28985b11a221334216814515b60d341b78ad905de0f641a5813b0002121c04344cd817e04dc21281ff07861334106456f87b22b62266c17b032e154c2898459806a16da106c5f10aed05f60c0817d1749068e1af89ac826f0ea41e181ff026e052c0a7820d02a6130c0d182d904f5093610b8235049908260d88208826f063c21683c3084a07fc26683a90be2165c021814b02a60b941608459026e09462b78ad6826f05fc05f807300ba16d45628adb159e0dbc11c8541026e15cc01f8acd042e09422dac3390a6f049c5d3445995a62f7419c8bde826f01740bf813708b2049c56d8acb075e0a1c20a853707ae33ba2cbc14f02a615de5638bb106722eda106cd09041913361d4815303fe0fe426183c304320f2464f86f906e2054c2cb85770b6a236426688568b6b02143f884cd0f99165e4898085100915de4068085122d15be0938ba08573097c15c41a38346010c5d741a3831e19c20d0c1a3042a0682263cb55169e15dc5a94443805e00b413482f68087039408e400f8086043a004c009001e15ba1cdc0dd023d0abe15787cf073620744008473102e165c3b8881f099228143f9439b85620abc3e7881f09ee138426f87e31026095c1cd88110792205408a82b3059e1fca1cdc4f709be204c26e881909c21f8c26384ab055e1f3c1bd8801022a03e42378321102e0ed465685c506020e6a157c443103a16d440b82af09ee137440c846f100116d615781cb0b6a1042221c443146a2062221c47d0ded0cae221832b08d528d623888008bc304142f0427d857e09f2519c1b5008f1d6c206849313fa09240f88047193128c61518cd884fb0a8c13e46c385820b9233dc6c30cf5036606c817b027528be068842d06ed02de1f980b68e070b0c26185d08a2f031403644cd899a1c0a159c4d30a2e0aca1e7c4eb079d28b607d8cc49457095c2fd4a2984b20ae2513c0fb073d28960928123162d27ce1f98502938f06c410849bb812e27ca20cc2bf138d022e060808a84030fc420c4071840201c2314c62904b226ea511c0511952042a1eec13307b928861628502943b014418b4a1999be32ec0b0439981ee0e62502c2590bf703d4354447d887a11f2163c409199d0a06026805102dd01ae260806b058e324c0e58411096212e42fd8d75050114c616480970a6101ae035859693eb01ec040836893d7046414f429d853a079c15043ef861e32b2035c40309820b0c6438503195a0d941af830f07de00344f5806a8b2f165c164866793ea199a4f8c4e503c225924f4c43f061a32b24c1c2c31a911bc62068411087e0c5a2cbc597137a260c23d830d13d212441ba8a0507420ea4216843913e205bc03e86f1017127a62cb84c1080227a250bc12902462b9a4c1c4c10b2e10044c149bd862626f24c1c2c313d2066c50182e48b2f165c23d84c1195a12c416185fb13c91b4e1fb86d28b2f0f542cb8ca91306179250ac46709791796161819b0bc9284e2bf82730de528363ad843d03c227dc0e6859e93d30b0c1bb8199019a27a24fbc4e508d5070622081c10821260e028810e909f213c4fb89828da71b4c0a080308d97091410840fd858e05e40ba80fd1419106620c81128ce319c458586cb15a1283e1a8800c91d7123424388ea941b01f401842e3989e0b8c62449e987de140a4f2c9fd06ed25fe0298cac835306a4107497592ea27944bf43ef93d205d21a9c353087e0bcc1f74a0b95460032504c11d053d28161b8809c9407092c24947f588161fd20a0c3f707220504500c34f07d927c61a789f093ff139425e89fb84ca27ea2cbc04d0b2d27f6059849293f7099c01849f995ea0ebc5a049df8992277a28dc4c90a3527de205897493eb09140d9c1b3042117ee1fe850289d313a425e40e387fa17ea070c0e101c612f24f9c40306d127c61fb83e693df096412b889c93db275435a408d811a05d24f5c0251369279e0f9860f03dd27961a289488613103c18449c785560ba2184c37f1969076e18481da936b005408789b4888b066c4e341db860e245a058c4e3097a110c05841c9888a076a0dec1bd039200c24f1c839090e26724ecc48b09062102049c9d90af9015604980548eab1d544cf45298262) (ReplayFast.packedGroup 6 0x7c124824504962d445a98b5903062d3c26381a100e20a141438238800f086c00380090651009616e8b58803f005c00f8c8d1569007e00f8b4913a627440938b57169a034c21c8377033a0b7c642401f83d6035401680e5169601d4051801f049609141248b5516b22d4c5a88033056a016c01280a716ba08ec5b082d116be0f341b68d0c814f028c1248b51018a09145a981a503d6086c05340c5814609245a8805b01ca2d2c1258b59048a2d4c15a8b550066007c03a81eb01aa00b42af8d5d1a2204fc69f4025814609245a8824516a606945aa803304962d640728b4b01d2039c0f589d313a211742328b5d052a04d4053401f814602cc0728b4b003e00940c2820316b1028e012801f0172028c5ac80e901ce00b44e989d1140611742328b5d018a094c5af40c5804a007c05c80bb01462d640628b5101ca2d2c0f5836b030e2d840dc817b0467034c5a641b980ea15b4142859c830f01d40c382910ad9028e0dc8d1b046a03945a580c516a203a4073802b13a62744051845d08ca2d741198295830a07ac06a802d056a062409fc13f06d60f5c67e8b5e814700b411a80e5169601d40f58185018a2d4402d8025003e02e414a85bb0ae200ac1088b53034a0e9c24380a2852b0a545b0836f06da2d745af82d18d3604f214ac23b16ba094c1b58b5e84a70dcc1a7423b877e04f20dcc1eb046a15e40dc4235803e00943b040c583ae27444e980e901ce00ac06281e4846708445a9422381a6034410acb4d024e2ad20f5c233005608445a9823516a903162318a148067031c0628b4d00662ad20dcc25316a900ce01981eb16ad00ce5b180cf16a20d0410a8b5d0476326c3078b53003600cc5a782ef034a06e210acb5116c6117c1a08b5b066a0bb41118b6106de0c942d48cfb0e6208ec5a941b9865e1174398855f08aa08540dc423b80be02fa11cc11b169105fe0bf82390a81088e4e980cf068210bc0a482c3145e250c346421b88be2d8a0e9c1d30649075e14a8b5683a7116c23b418980ee1cda0c1c1ed16ad05be0328b63003a067a021c18916920efc021414f87722d82097c8f31451042e1c388cc81fb1eac07c877e816b0ce41da408f89a625e2040c6f90586043203dc381106d00f60f081f280770df41cc401d8076086c01e8015011e01ec013801d005200ec07e8403044500ee047803d00760d2c392403d811e00ec01e8355010218843fb88e70c9e19fc0fe869e8103023c01e8355057e28c41bc403d807a020403d807f0c2e088a040c03d0076023c012801502121a4c31086870d3e0d14085403d80760b442758371007a020405a8696810300ec16884730d0901f627583d4807b0b44275803d0dc211cc0978722807b0dc401e808f00f601fc03e80810c561afc0ca813318322dac10f86170cb502061688371007a023c275808100fe01f4239812f0c7a1b4409981950e96307c23f8c18825f0dc405ac0af07a900f616886e308e211cc39d847d0e6900ee01d837111ce088a01dc0b501ea0054012826b02960424047810b0fee01ec0b7873f032a2f045a6821f06b600f4211852b030604bc564853d03da15fc0a7803a807b1fdc03d8b4d043e0b4403e846d089615645dc81e7007905be07a823a8217020403d807d03a6042c60f815316e902d605a808f00f601f41f280af082e05bc0eb8644882f02d41f280af04d6023c012801502120d2c11143e5816a09ac047807b00fa0f940b7840106960ea44fa822287cb18f42418644816b0b44135808f00f601f400a8025021e05bc34580b500fa09ac03d8015004a043c0b7868b07ca16cc37d43e584d60054012810f00f601f40b7868b0477042c23f87f68217020403d807d03a62eca05ac5b30c6502be1ff830f13e9023e057808f033a0b0c473810b010200941118403136a05a44e7408f91ce023c00a810b016a009c47381cf015e326415281f4816b239c0478371016a00a400a8493087a11ec18b83c313e1088e111823b055d042e15f83791462042c37c808102d3358c006410b815e009400a8169033a0fe408543558e5a007403d8029004a0054013810b021e0fdc07e42d191ce0f94168835487cb1d7c168c2d1005206bc19743b5806a11e40438365891e14821a6c2c1011d0b46168829686970b242df42d1847e1b3c168433d887a137423587110eb5085610a8b5485df2d3c2268b5a85a308fc16886d911ce122c33b42d18db21d3a154c3ad02390a8e16082e0852f02d4249402f805e00b41344293803232620b1c3ff061e058c4d5428b858a070c1144251819e183a11fc8e7011d088625f84c307a108361ec888284170f9420d4209899e353c38941fb88a2126413641f986ca17ba0ebc4850c5d07263d680f90f0506c60ee81f2833f12442d3419785560b820bec4c3059217420a7c25b04dd051626184f913e504ee20486fe82731404116409d8096027209bca0b05e60032079c2cf04be0ada06cc401075502fe03f82450b4d02f611f81d68113138c0e4832b0061021e05e806c81070a940f081ee80bb0a2c24d83b4807b2d445d4814f177500ee5df8bb9007a0884154808a80230ea421683a1027602fc0ff8137007610940918145031e0f0c03984c30be200445798aef0ce2060402e836f032e154c2a885130a82021c1098241142e08e410b8aeb15ca090c14982088023))))) (q (q (q (ReplayFast.packedGroup 6 0x8be164822e82cb059442d401380260a420afc01302bd0576009815c8227004c089416f802605ba058c01301610d5600989fe8697004c44d4089802602220cfc013033d02fe00980be8657004c3694329802627ea0dec0130379080e00982028173004c05c4031802600c2193c01307090bb624482ec864b1b64454431d890e24ea184c2d1027f122c09f416582ca16ca17dc8df09062382117c097045d0bb6241891483b7120c49d41b7915e06dc4074063923e076c499401380260ac44d7405f87fa1be2009c9af0c46018c02f81f100260a9435582ab05da156a177c3f30cdd0bb60da866285bf0b2418e408d83320232028c05113810b464988487100d0ade474848d0ff105b618783ff02d90ad627f82e88447289c07d822285671f1c3da840f0f610aa603b807300f22e1a14ac29518220db4609429586de0dac60b429189f212f41c8838f006105264458149121101b61d4810c806f27e45a3403580da00d401b8000850f130c2d7427193b2278a12fc98b090a2532129c1610b0614440ca8cde849b03e411d424b838e05ee20681c1034205ea077c11901dd024e099809302c1091607d823b99ba1da20e4c1c901ee03d443b4239979228945fd42378906257a11ac9930efa265a119c37107a908ae64181f0844726e4138421b92da1b543e0420b895e129c25a84bb138d07e6427898c83af134c3a3407b898601ea060c0c1049902ee16189a8810f128c05d4035806a021a0d3c4e30655068606681f8831b134c184415f809e334a05dc4ab097212c405d4113861e27a465684b708820364188863e814b0b0c0cc82e880e301c40d3889680e302944448899041606343c080a5111222640eb81a102be212426a819500e2220437983f50225075e0af8849014a222444c838713be181c165852d0ffe1b0a089c89902be212426a811310aa04c4234415f83ae223c0af82158582199a0afc6f30db2225c0af8881014a222444c81eb827618642968409084d057e44c81d7111e1b6444b81a1014a22240c6815f0d3a1a7c1fa81eb0417161443d41eb8712139c260811307ce178c17f89b30bda118423d875b00a627fa0ebc0a5111206343c08195034e225c44c84c9085210244408745014a22240c68781032a039443a80f70d01069e29284df034e21ea0c6c0a5111206340eb887b081622620ebc18d0586029444486611132102444084f907ee075c3ec80e507a9075e3fe871e837313ac035418d9132063444b80a511121bbc36c84d51091069e052885511121b644248899030f04540c341a589ba1d6c0f38634834310140c6c8990992029444486ef113106261618144830f0b3c12f82b2830b097c351413581e214a2052c899030a029444b885507921e04052889706e2219442f8875021a03dc181839f0b72162c09a83c710f504d63c0837b030e0fc409a8880830f0dc4432815f0f02029444b84bf193e1f6404281a7000106160528897058611120c1ca0d08f502960c183f907f60fc443a88650912223c3cd80a4830706140af818306ae1bcc2448c9f0982223a0c2c4eb00d6223c1b88668814b22640c286b50bfe0814052818386e22192052c1831956029443d85db1101061634e869f10be0dd423880b9092222520afc78109f2057c42a81331101060e181885e83030c3c23d40ed81da0faa073c0e704d105ee365822a82df0b0417082e902bb034c101414f89f21922087c051075232a4087414984b209c209fc483101504d620783dc80c30b2c030412b93aa335208dc24b0586354a00cc01b088e32e400c8108822f11b42658d5081fb18542c785cb19c103a607e80f701ea21ca072c2c10289036e5bd83591875031602486b2817b03d409589e1198902ee17d813c8153181c053c52d014706542154071881210a2032c84f132d01860fb82b6803700b400d810880b7016c3d380f510d9016e07b80f90ef5010e1b083508073131451040338906241a012c1fd01e5007e06680988013071c3ad400785860b92002c2bf1461000e1b0809e8003000c5a482230001000e002800316aa00245a88005075a053c11b800106de001c0c08232800f000405d80068013007c0eb811a800b007c08e400387762d72000c00300022d740328b5500b62d4411b8009156a00cc02b8b63003a02e41228b5300ee001469f81890a3e117401c8c9116b500160008b5d00ca2d8c00e80b904962d640c6818516c2010c5a5400380022d74032800316c20db45af8d27092217e2001c003169200045ae8009076e08540b78330800700045ae801f01b5000600f800301520002001c05b16a2086c0048ab516aa08dc019800316c5000600082a900020184012836b06de2d7c0028b60804b2d5402d8b51046e00cc003400580122ad46938005066e10b4051400596aa016c5a88009156a2d8c122845f16a61cc42b38d130b56147419380050a2d00065aa805b16a208dc0048ab500662d245ab807108ba2d8c19c80030a6a0dbc5af8b61042a029c0128287017a158c68985390a3a045c0008516814f10c41d6815d04160f8c16f8177029101c65a48b5500b62d4411b8009156a2d8c22f833902ae14d42b28b5f16c20854218807116a61cc4689851d0072028e5ad835f06ed01c637280be80b709240318b63003a02e2001c339000500265aa8b63003a017c06880b90066) (ReplayFast.packedGroup 6 0x14162828b03860ccc03d8230808b059402c804504450596009816508e20aba0b2c37100f901660dc801300b22174236885b03be059412541df8372277402cc1b9000a13ac0f88059049606e41d340598372068412a81df0996016212ac1b90611077e0dc801306f506e600984eb08e611c40dc888d00d611cc238888d049611c40ef41b988e211cc00984eb04aa06e4035899908e211cc00284eb00d6231c26784f10bfe15fc1c5847108e6001446386af05bd09560dc8013049611c42398005118e06cc3dd41b98446004c23881b9099e0abc02cc059061e05b40788398837311c40dc422388e211cc009838481770b2412a405980b2088c05d416589d62174236806b10b502ee05d80590026059448d846d04962462114c2750451059605d805900260c2c236824b02c9084607d874880b302ec2388473002601641648211111a071c12ac2df04620244378421189d601ac2388473002600144638999099e13c42ff857f0e2612140da82df12a5016605d8013049601620dcc005042102ee0dc89dd037202ec111c00509d607c603582b8837722b424387e0817706e40dd84210e8203ec05d41bb800a229436a87868373004c0dd81b903e1084646784870fd507c62388473070906ee23880130376077e03884870fad06ee0098471000a06ec0748420837722e436a878a80b311c423982c68027004c00480588347032c11640eb915a1214451405980b20e9a009c0eb00b2004c0c081a183422004242880a8343121c246891481d701641844045803a324c18d8ce9061a098c022405986fa016204ac4c3052101ee02081f080b3016403d805909220b040dd8211045a033414d407b82e219640668377012a320c32e405986fa01640d081a280b3068c009843d07de1d6c00281b7039613243ad81b5087a0fbc02c843d07de1d6c0da89e909220b5c505807b04aa03aa0d0c75b036a004c0e5843d07de06820dbc8b5091a1fba0d1c1df034506ce2678a2a834706dc38a84cf08e6198c27885ff0b1e068c243821d133e03cc48541a390760dac3fd40fd821a0002075ccd50c261bca069c48700e102ee48e84871005004e05d8009017600143ad80d3039606fc0da801301d60dc438640eb81d6198c435886f0b0a21e2009c0bb08f6068c275806b0eb606d4029843d000a138c111801301d6198c43788790ef2213407e886c81d71f9424388ba81a702ec00480bb0eb606d423d830109d601ac00281cb01d60dc406981a18cc61bca075c3cf017611ec275806b01d60b0424881a1036608b2075c4e301761d6c0da847b00a60c04275806b087a00140df81cb0346004c11180d301d6198c03840eb890e198c3ee87d30fa21f2c07e876a81a703ac069422389c61d6c23d805309820dc418b838f0885034e450807101a61e32075c4870fbe1f243b680d384b2088a009c4c1003a13e41c48013088609a414e80eb0be502ee06980bb0582070c14582310457010411540d381a609f41b983b9000a0edc46643b9800a11cc45783b7899e095c35c40d38176078c36180d305350e9e00282b8817702ec0efc0050556065c16b80b303be279a0dbc473000a0e9a05dc0bb06e61d540028473036d02ee1db813f01750ede23980bb8e2a00141d382570992007435480bb0c110e9e3f4848711910e7e16487fc85e310f431a82f112c90e662b0840c87230ff46594327854a260a189c1bf039a00c20dec2d90a05005e00b8313064e06f2157c2af12b6123441e437b926e121c404432793d2130400e8cad096e12c4255837a800b0c9c002428d851a171a157c485090e0aba1bec49106f90d561a58cac86531bcc07c870c80b31bcc41988430256208c47587f4800b016400289e486171e7448d86d510b90a7665685ad08210a6606e8109009e06f213ac6e70459078e16589de837b0074206841106260d2a0b7c30b1959001602c84eb000a01ac00e83d507a60c3c0b6840d195a013c13a834b0232139c14e89fd040503560ae82a280b313ac002847b0eb6014c21e84e508ba0a1400e835507220e644f489650652078c0f481bd02de00c420e8951026e0b4c06a8323065a0a6415d805904810e660c1839188f610f418589f086ab11ec3ad8053087a130400e83d513d20e041aa838f9ac604da1c5c48512a50e1641a8487133100160028327864e0b541bec01d06f10c9e00e82a505ce034c05c824913cd00160028cc7054a0b8417382c30b190a7e1c083c0817712444ef80b9059602ea14dc01d04c3124405c41bd898613e41c184bc82df130c1938354808b041c0de400589ca00740f08261034e0a94002816f03de00f4022832905360a7c16a837d017209446b682b50b350df625b83bd13ed0dee0af83aa86f30dd405c426183c2139400e82a502de020c01e804504c2094420c81ce86e7218c239889284fb2484239896c84c300ac1328a08837b0404018400584c200140de80dd053d06f60de827c858f25a444686d50f7502c61c580b081fb0b3c1638409026603f217dc2fb12750d7e15c81da85f7121c40642b985720d7c1b582fa86df0b2c0c786c286d70b3c4ef4197857e065a1adc35b13bd0d7e1af893486b70b2c1ad43618592025c201817486bf120c49e42b99152120c45640b7859e31e46aa8ccf080a0ae409880b686b7066c00341db83b624ca148c3810161)) (q (ReplayFast.packedGroup 6 0x27f414b815a826f04dc1e18182853725fc208427f85660a6c042829c84eb1ad450985fe84cf10340ff81f484cb30546208127168103f60e480fc845f2e9c22f8b98801f010400741dd896e114c1d541a588060b2404b81dd045d014e26e847b0eb613dc0d280530b3d095e5198208832b095c41089670a0e12140ca894084af121c4b341cd89960732129c3bb065909061dd85f0818f0e940638572846f279c06881f281c303840af42299a1e0b820eec17703ee180a0cac531049504e60ca8139049607720cac06b03b904d607a82cd032a04d20f7c2a50d8d077613f899a83ab182400381c8839b136426888d68357258c4a6830312590446207801e811f10f426e827480c308142bf837a803f007c0ea402581ea094a00fc061124624ac0d58047036a007c45387130afa355440288db004a249a00fc0611246023c0d58047039a007c40282a50db225c44948005022106ae04780610496248a047c061124601ac0ec8805090e249a030c8db04b206ac224892b011e24940ee892906be11b427789ed091617fc0da8805054a163c16082e100c205c20eec48b100a076615880d483ab00e442c41ab8356145449141ab826e10f429d88a712561354493880511b60094167845682eb13bc35a84cb1271039e1a587dc81bf06ac07340cb81961b9a007c17902ea037c00741b183620cd419d8b1083970c8c1d78240836330dc19c8b0e833b1c6c0938337180904f60d481ee805700ac09e819d03470ab4023419d854a07cc09e81dd06f100ae152819d03461b1c015419d833a0b544fe80b88347067416d813d086a0884281419d854a0b9c21c813d8db20f4a03fc029027a007403f87590e2e1ba40e5819d0ebd066616081a30451059e27c83f50c71040e273810281df099c077415b836202e2037c2d7105900ae0f084e5010600f44f3802b00de073a09bc4e508f6078417841359976056a081c26713d50146200810300a2036208bc26701ba078439c40ef871a03ba015c02b04ca076450440d78afe163c09a40078072004c0034055817e0eca003c2370372045c20182c309d6001c0cd8199050e062412b84a50622015464c80ab05ba04da02ac40301ae059c0ea836907a6323c653829e800f08dc08b81b90586015400382af050d0156081805484af12a424f423780fa0dc408b413582c204d45144117857208dc22481b905861d5c63f82cb09061b0c03888d3017e067c4ed825702e2045c48742b988921bda0dcc1b908e6112415c41b98072120c0dc80710f8a235412b88e50bf506e62418039070a01c41be830b03721ad42fe8c790bfe163c2bf8389145a08240da817103ee03cc47880e5120e04ec47e438985821b5445d80e5050e228430e88be870b0dc4185437d8f1a06e403886b50bfe163c10481b502e207dc0798794837300e435a85ff0afe120c038848b03710c2e01c830a816300b4058430b80260c2a11bc489046d0dee07d8273089e0e721b9c373110d0c2e27985ff0afe122418541b38f8206cc46643738f720b34461430b89060c2a1b5c871198a22da14cc36b045705c4115865884c70fcc13140818a02020202ec4db00b902c601480b082970a64086405b8296016a1b5c0470ded0d2e3c2808510d10cce161814e824b04945fc4223896e088c06c431b801a05f2186c0fb092a15ac276430b80e21e8c16688b2860f0e841e184e885ef25140428824835b0bdc0d6430591da0d1447f41ad835a1762179c945068a25ba16bc08512990b1e65f839283e331bc0f88c6c80c707e403142ab85562672162c3a908190afe1a28c10857b000455d812516cd01264d88049003d0abe64c8206847324ec48b83451259041e11c810715b90ab61ba860e855724340fe8838827304e441f427f8906268a121c483131507e60fc896b06060c1c4ab41f9860a0c1c4a2419d8cee07f436e419798be319c10b8b9082d713e44eb4139890e268a082c1d5083e0f02067cb35186a049c6044065909e01940fc8407130100e61558197130600e40cb82ab0bc2017e36c83d48073065c1558039033634140cb805f0073033c1558197007212d415f827f020a0af41ea4039832e0aac0ce80390d8e0a8c0b58243027106760cb82ab019e067415e806a833b033c33083d5057e0a1c37b4197832e0afc15582e9098a06720cbcd63032d0a2e1d48a22847308e40948536850730ec34c8b3a819f0aac0674107944a2bd2067c283057e0a2c08380cf0831035606a86c685170a2c14182bf032e358c35d429d92922584207894c853720a4422428b85160f4a148c3f9193d0a0e15f829b052210641558d2105050a6e15f829103da0944174429187a20ab4145c4ad04fb1b6403d419d886e163206ac8e701a902ce059819c84eb079c4b2426992f6261c20789a0820f183c64c81070505098e1c1826305e60fb2131c38314010956241881a8447040c07f834a822f06d408b41f188260cdc59a41df810a07f45c441cb864231820bfc4f919850236160808c810313f40404141805a05020b7c43f02dd031e063817e822702bc08941c38e1e198a0dcc8b10ee9059607a878880bb045402e407b83ea07cc010c249004101662608cb2806700cc48140078166066416b8006808b01143f484830fd90116243848b1191004e02c80130396104425c8ce880270e9c0098059008a) (q (ReplayFast.packedGroup 6 0x4540908b9c806f2aac19b8aa0806b252c4df402f86ae0a6200bc38307d20bbc3ea8624801710f426e841108f60bc40f384ac800300041f88371002e002c21683e6804307fc307840c80170bfc005401787060bd2005c371069d0006005804d0792002c36c800b0002104400b8371004200bc4a8829b006a0c5c175803b006e0f1c27581a3085a10e42248039021e014c02d84750bd61684034833915b22b6c1b18ac480d30c7c0e988ab022a0a5202dc45f045e2eec0938aca80a7007c19c8ad91596117c03640218db20082017c00b002e10e421681a3078e0dc44a88ca9006a014c01780f109f613f4673855702e600e402d87ae806b32a401a4053806e068c21681cb005f002c00b8001053603c41b88317034610e4260802f0ce100ee000829b06e2005c00581a308721304103803b0792041c65483c7023e0564270828c809b0dc4026403780160dc401b804d8792014a01bc00b0db2000414d83710982002c0d183c706620aec01d83c9006e005c02684f50072110c18b404d834610e46188129165d00ee00b83710072043a01bc1a300160f1c19882bb00020a6c1b8801709820f245ec8317005f00e436c84f5088500061b8801700160f1c1e48ca900021b6408f4001805e005c00583c906e2130425884b90956171c026843f143a10f41e38087088213ac0d1842d0872041c01b80010e5201a456d8ac5075e01b422f803b159501b64be8973068a251a034c449016900de21c81a300160f1c21e8087006e01a413b8b1080d304a40924037889210e41b881a3001613ac00b83c9087e287426084b1097212ac2e3804d020e00dc0948339076a0af201bc43906e2068c0058441087a005c1e4843f143a041c01b845f00d2048c01d8b0680d32b8c01dc2490db2079201bc00b095600e400b83c906e2130425884b90b8e32a421e843901d23394140402f80160f1c255801707920dc426084b10972171c0268ca9087e287421e808712a213ac0d18439089200d40178106806b0f1c08e402f818600bc01b8339006a0d9423c4037987a049c608402f96262b640918af0802f002c65684ab0a49004626b866b0606007a005c06b005e00e41b880930142002c07a89b680170dc4017809304720dd403f803b07f2005c04d8439078627a419680390346002c0088ac900da06c2008c07f012600ec1e189e9065a0dd41b883f9002e026c0058011051600da008c371005e024c11c842d00760f0c4ba837500fe0fe400b809b13d20cb40d184c108f632b409c84b106420a4455f827f167d002e1b8802f047210e401c81a30016052c087833b06721e3c0d8400b88720dc401784c10892000400580b51785002e005808500220cec19c8be080770f4421c842d005e024c1b88039021a072405881a30432028403f8375098210941d6803b0322049c037892d035601a419c8be3174a09045f4406f85e601bc1a2886704760c12037c07104762442034c36d00ae01e44a6898b110624b40d58963082a0d0c03482110bae096c12e403b839204345e3827b0582027c07e82f700de0f64293803a816300bc01c81c9021a0dc404980a100f2068c216843915922b6c0c8819306da04340e48ad104320dd41b884c1086612740de809f12e22b4c56780fd159a08f410b867319e1024e1b886ad005e00e40d1809301620f0c08681c915b102c61e881a306e21ab42168093168610e458982d300fe0dd401784c107f227a400b832d01362cf45608085066a2cdc1458ad902a60aca042c7a1122e0214148880c812701fc1b886ad005e00e421684390126310c05889e907860cb461e8339125a044449f40b1821a07245e2409386e200e4017807f0d5a04a409380b1125a218449f80930786247c11d88e2812721843d0801f081e0dfc04988e281630cec19c80b107a227a41968c7305162f9a058c3c3021a2f9c1dd8ba280ff10e41b886ad00fe31140d18b4500d610b463a8375005e00e4125809f172609fc0948bed0786043203fc06b034610b403f8b4708720dc401782070072130405080b115ba0434062829115860f0c13f40b1962e03c40a68107028e2c1203fc371005e00e40d1842d087201fc0788129020e311c03581470142308407a820c80ff01ac21c807f179200bc01c8371021a031403683c308f6036c61d8331122e0cdc620407f86e200bc03f81a3040e0dd403584330ffa0b6416080a100ae01e404f8971016220744ae894d11da07f40cb8347018e315a058c05700f202c44c58841067e02140cb80c7171902c6182834503be20b2050c7c30f6a0d143d2407f8346081c1b886ad005e00e421c8b35186a31c4067812917b610cc08780a101ba103423d8cad073e182c11183c300fd028600d810d018a2e3c1e1810f065a31b40f88359122d00be02381c7005d00de0088000805f068c0098371008e06d401c842d087201ac09b802f11a20284078801b009e0434084832f07860374087827509da09942ff857f050606841398337006e21f2050c137005e23440d18013040e0dc402380390872041c06f806b008e02840da801309da17fc2bf83290161037e26083f903ba32b406f8306805f04dc0d18013040e00bc1ba86bb069a0982058c01304ea000413980e6805f10f414d847b026e0dc40d18013040e00e42608317005e02c41e8413786e204dc0d182a502b7) (ReplayFast.packedGroup 6 0x1d403980f9134e004431b85c10a5e1d4a01ec3fb0c7100d603a80730c5a1bac017c2c70ea500a6005801b079200e40178688804f00e41e480270d1200a4017c63101ea00fc360402980720f24109802e804f084c01c83c7079212fc01380350c3e0e44161819b07fa003c0144035878e00e40138213079203e401f8627005f0b0c0cd83fd001e038c014c07704f2292c1474027804e152c2c085bd005203ec0c5402987261a3a013c07500e6179a00dc00b003600043a6400b805e002c014872b00ea01e401c86a10ece0f7c2e98533004d00a601c803d005200d403c807500820f6c1ef8719078a1c02020c5cd0ba615342998225035e055c02086c5078a1b02020c37f080e0ec435e403580ea01e434483c50d1e1a0c1bf8407142200d42e686790a9a0a9c1d884ad02ad00a603a807900ee17d41cb85cf0602143c014807109061a5421d847b02ad00f6348803d0e0e0f1437a80f90d9200fe4798224807b1a4403a8077007a1bd43648225090216442c98595036a1604286851102c201a40788637007e058c39384830e4100fe200807900e61bb41ae83010e0612cc1d5403d8c521b22017c00b0e861c74017870b06fe01d403c803907c200c42e98533044a0022017c039078a00c40ca802981f2269a005c029005e00e403a807900e601dc01e803100121cf431d82250b26165428785110876120c3a981570e6606541e2800a807b01cc01e86270cfa1b6409a86a6807b00f403a803f02ce1c5439782250b2a1444034403f83b21bda01ec4f9007a059c0e086ad02f61b2c02582a8807b00f430d84870c8500f636c8073007a121c03881350d6d00f636c80730c9a04d4328402f858612fc0a7402989f200a432383f70eba120c02c874c805300a401c86a0805300a433a84870eb900a601480e50df900a603a80730ea6151c6aa8027844a1b6a00dc4830eb9005606a8029003600f40178027002a08fc0e78082807b07fc23d402f8052006c24880d10171006e01481f503e600f411f846708c6006c0cf82e6803702ac123815d056a0ba433882c3003602041d180e0805300a40ad807a8053035401f805300820154014804101aa00fc0298267005e004c03f82e3055611bc47181fd127500be6328b8f18ba03042ba8513005d015609c801318ca2e3c62e80c10aea144c11b81e9005f312c017808a80a71b64256807b046e27f41248052807f00fc09e405180aa1004160808902ee025c1c080d902e6098c4a8805105ba0c6a028c40101120e0402a82c100a2036404380ab02f902260be8055080200641c083c3075213e4254808d020a13e465389bb06ed015602a80ff0111015602a802d01130394672408786823264064817880ab0e0406c83c500aa021c0358318810f0e0420082c101221ef4118405580aa152200cc22b003205f415281ef04a202aa014c0d10c1d006601480390786006415281ef193a02aa00cc22b042a024c273838109860f2c0d6801904560b043368088805308ac0e281e10126130c01484e7010e0ffc04a8119020606f4150409580520b0404987570129021e1c08093098600a430084e70456085418c80990756021c473815e81330b041158401011307bc15280cb045100a6115838109f61ef404c809b005200b404480ab03ce02640d3809a811307a4044409b878613e425884e71416107c6c5829e813313e46538168812707bc25a82c10986142425a82c1050e05f4059820b0331023e1368030810f0a9408b4085860619aa025c0cd00961b9c04c83670c7101fe406846f107101be16f81b503f501b600284f280070334001406981ea055202fc0010065017602680330db2085402e847b081a06d4034805f101901a600981750bfe15fc3b288e1090e1fc202fc6d90639017610a800103420c3c02f404d8066013412581ba809b01740dd81c70099017608980ea806700cc46f403b800a1ad2019c03b00660c9449a82cf00d215f43b281b500ba16242c785a503ee05c4168405d80d215f43b281b5126a0b3c26a803304b20172034c935059e161c0348185003d01a6330803280bb0a240e887a880a70a4c0f24033926a24cc264835f000a13bc2ff858f13da06d4184817103ee16941658032807700e442d4033854a0a8a018c031042a125a010c0d1004100c606987d2801300cc0188009032a00e442880f90a460c042a18052806300c40da803b00a71fe42438906807700cc00480ba806300ec00481950f2203ec0da8031121200240ca8033081a0c043a486d913dd00c600481950072004c1868850801300c4484803311ba00e44288009113a133c029890508e213b42ff857f00b71abc02340538072070c42840098066014c0c0803300120ada029c03107a600cc48280311212001426584ed0bfe15fc02381b50072214413980f102da23a4136849b0d9a27a418981bf137a172c07789070262320407a88f906561e42018c033078a00c201dc03910a100c647a88dd0d9a1b644f4889d022a014c4828331064200e44de81bf10a200c401d857d059a1e4408986af11d21b64483814111f20d4c09082be807700e442888f5113a161c2e1805d05960ac401d4053895a023c3ad404d8176092a01dc8f5113a045413588dd009a1e4416680f5017a160c01d818f0a7e0e6c1d4801b025a0cb40ce404d85860b8201dc89d11ea)))) (q (q (ReplayFast.packedGroup 6 0x403e8007042a001c27580010072011c0da800903020ffc0b6801311a2003c07884ed080a17fc30380ad0afe14b401382730146002a004c007000213ac035857b008e06d401c8009003e0074005884b01520e1a00fc1e30a3607ac17286ad080a001428080ec803b198c0db4009808e06d400080310012198c462400982560022003c039003e00740038023119a0edc4b640238992001c01485ff0afe00b42fe8c790046001428c88b7084203c4017813b032900be00388b7058600a42ff858f07fa066c0b981311ade012a016c6090b660daa011c003000e00a42ff84eb005e22dc210833303a90076003801d004620ec0038034804700b40118005000e007400f8cd50bfe17f42bf858f0b86011438983c3031a209c01e88f6805b00740228007003e00740118005005217f463c85ff005a04ec3aa4035890e267a016c57f0e26163c4c88831007a0022011c007003e00a42ff857f00460584210889e8047001c01480230bfd00a666a810a8047007c003857f031206cc01185fd19a9008e0248165016e06ca00ec01f004600740148299036a001c0168299036a001c66a85ff0afe00d43298713118622dc07281eb000900d614c81b50cc61e22014c01d000e008c00f80390366335401485ff0afe0dca014c1eb000a0b0407280070c12086c66a85ff0afe08141b58769000a000c0bf401d803e008c01482df036a00d4095800919aa17f463c801c806b001c016c663119900a600f802309d6001c01688cd099e13c42ff820512b20064042802912d900b6001801f0046001c2648333000a13c42fe8c790b8600744618519031a06540288976805301441e9402380520d6c01140178006066c00b8c8b140e0d82011c0290026001c001899f058205ac011800506e20d444ac8345156100a600f8007002600a446680350f8100a6009801f005200b401ac0f50c9500b6001801f00520b04016816b000a0fec64f8d09000e004c44f8133146d00b600380408053004c003878913b61e4a00fc0390026001c449884713b6214a00ec003058604ec0a78005807200d40028039006e007c43f88fb005a00a400e8013130a1ad42e489ed0bfe03c40da858f034a1dba016c037003e20ac01b802d003f007c014403d843a03ca01bc06b003900a612f801d0486261c2988772803b0044014801d006e06e400288bd0f6613245154037805200ec4c3803b048500a6014803b042a1dca014c01d042a004c12b803d0fcd007601c803b110606e443f821501a61f42001c143003a000c0f68371053100760a184c1097e130c1b88019150e0c54540801303f1000e00184bf098610b41ea40038986130400184bf04660c52001c059049e013400c805300060cec524801906760cdc2508aab0052049c50f4003897e130c11984bf09860f5401b800306da0be454c4003849e29041ba8a7300ae2a8400e800304062a2201bc0370031013600c8053098212fc261805b143601341ea8055154d016e12781271489016602984c1098600640a18371062a2a0419d8a8680ab0cdc1b883151539014e26084bf0986050c1b883151386018c00989cc809b12fc26183bb07a100de0338037009a168c4e2404d866a0ce44e1403389a60b3c66040198066076400c403380320084184401980a6006402f801f8022001a00cc01f003200cc1428039009a121c02e87cc809b0174038403380a600cc0098039009a133c27785ff0afe0154243825700e1015602d87cc803f006410a80328033014c003803900da17fc2fe8c7905da04fc241892f127a01c402a879f00c2247400c81d7003d0156003803900e201b42ff857f0bd2004c04b82c900b224742d980550bb9016649e8007002600644aa801e80ab0e54037405385f608540ed404b913e214c47d88ef099e1462024c89f059a1e4a020c013053206d41048255119100860108041037e1b641a482b103e5010619e82b104f9000e00180c6807f00041e9403d890e22fa016c4871309001601c88850076263400287b701ea00f401d80131319001600281b5008e2624245882f05be00b2002c03b131a00e444286631182001427985ff0afe1d94480403d82a2240201dc039006b0ac400a402f81f215a2016c489129d00a61dd8253005a088417e4027806227bc047401b800219ea00bc0970bc9003e187840d022605bc00b8048801701ac3c240038016003c0018013004e006c2ef86b0804f002c0078007090600ec3b1401b8016003c01d87510007002c0098215008e01cc03b8003013a06a45c44003837e0854001807900ee05bc67e820f18c5000e001801180720a9400a400380221304199807900e601dc10a81bf0036083c5c4800318c5006e009800a8023002c003800f070e1ac2007c00f0bfe163c01c801b0b1e120c008401b844e1a52007c4c10bfe172c2a2807500f201cc00d8001001200e433e800f05821b7c1ef86c90666051432f401b8072130400085ff0b1e089401885cb0a8a01d403c80730d4a0f7c34883330c1a187a007c00f0cad004603882250dad003e24386d68017002c00d83c900720044161819b07fa003c03c80e309f209e4169861119cd0046005801b004e00e4014803f0022187c326863901ee0fc44d38690802300fc01383c7005e0b0401e8011006900be03a80730c3600bc332403f9a1209e2008c4bf02d6) (ReplayFast.packedGroup 4 0x265401c8071004a2442003c009002a00e403889110036001400387c301ea04cc50c836f025d006e00484f9002a0b0410a801d07ea19ea00ac00904e201ac00a401780121c1200ac009122200e400480710f86096407a826f0b0614b400080a31329002601c8015054a0022006c00d05be005c06a84f905ba283a00bc2c30d8e3584172400d858600343ab81ed05c20294101400d815613e400b800d00860b0c17280bf0459005e16e811a800f08544c182b1033607bc00b80070035002e48689a10016007c19388cb059e066c1fe82c30046096406b8589004e25ac01983c312f5009e00f8027000a008c126890c803f002c00f8022801724340118259131e002c3df80f504de029c2c1400b84e2008c4c7890d04b226843a78027000a27244b5805112f6061c00588ca804f13e41fb82c30039007e3df801f004e243400280f502c204cc2be858b078625ec1348cca804f007c3df80f504d61d3c27c89a1121a05842be80b711960f0c015401f8f7e03d44b5802709f20fc448681610c5215f42c1897b1aaa144410081310bee1d4c00f821f1071009e002890d12d609143df402380722242001c0031915007e0018c9e803b000c28140138afa160c63c852d0a0a338c3e3400f846a33240a4400b80720a9401584f9083a01945424009800e)) (q (ReplayFast.packedGroup 2 0x32b406e8101065e12ac10a829f00061014139800f0019002e10a8016800b008401f4003800a121c00140098006120c004800a801f0024009400d8012003a003c0090271001600487da80070024001801d0f85000e00489a50036001c2ae89950032001400a800d02fa000c4e5896e803b002400d8005000e) (q (ReplayFast.packedGroup 1 0xf52001c003078a0022001c3c500061c24005400380060ea4000847b13c9000e1e280110302001c0e68001061e02bc03582c5009e06d4078835502de) (ReplayFast.packedGroup 0 0xec004800100060012000c0090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19384 : (runProg 6 (evenMask 217) (s19384,get4 s19384 0) p19384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h96 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120) u128 128)
  have u104 := (R (R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120) u128 128)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u40 := (R u104 Z2030 104)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s19384 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5247 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z6160,Z1038,Z1038⟩,⟨(R u126 Z2393 126),Z7235,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3860⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5393 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1339,(R Z6538 u28 28),Z1339,Z1339⟩,(R (R Z2745 u55 55) u61 61),(R Z4266 u100 100)⟩,⟨⟨Z476,(R (R Z5565 u93 93) u127 127),Z476,Z476⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,(R u126 Z3209 126),(R Z4587 u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5816 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2112 121),(R Z6972 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3566,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5270,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z6236,Z1088,Z1088⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7305 u116 116),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z4060⟩,⟨⟨Z298,(R (R Z5427 u93 93) u117 117),Z298,Z298⟩,⟨Z1393,(R Z6622 u116 116),Z1393,Z1393⟩,(R u121 Z2950 121),Z4307⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5671 u100 100) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1773,(R Z6818 u88 88),Z1773,Z1773⟩,Z3359,Z4627⟩,⟨⟨(R u1 Z814 1),(R Z5862 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z2164 108),Z7046,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3642,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5308 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z6318,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2542 121),(R Z7472 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4103⟩,⟨⟨(R u7 Z337 7),(R Z5487 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6725,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4383 u93 93)⟩,⟨⟨Z632,Z5710,Z632,Z632⟩,⟨Z1874,(R Z6867 u116 116),Z1874,Z1874⟩,Z3443,Z4666⟩,⟨⟨Z897,Z5996,Z897,Z897⟩,⟨Z2241,(R Z7072 u28 28),Z2241,Z2241⟩,Z3715,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5361 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1265 121),(R Z6452 u88 88),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u119 Z2651 119),(R Z7671 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z4216⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6749,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R u121 Z3048 121),(R Z4484 u100 100)⟩,⟨⟨Z683,(R Z5752 u127 127),Z683,Z683⟩,⟨(R u104 Z1954 104),Z6898,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3501,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R u84 Z952 84),Z6080,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7145,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3760,(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5253 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),Z6184,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2404,(R (R Z7255 u28 28) u116 116),Z2404,Z2404⟩,Z3864⟩,⟨⟨Z269,(R Z5399 u117 117),Z269,Z269⟩,⟨(R Z1363 u28 28),Z6570,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 (R u54 Z2789 54) 62),Z4275⟩,⟨⟨(R Z487 u76 76),(R Z5570 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1729,Z6781,Z1729,Z1729⟩,(R (R Z3234 u61 61) u64 64),Z4592⟩,⟨⟨(R u7 Z722 7),(R Z5827 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z2121 121),(R Z6980 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3574,Z4960⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6252 u88 88),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7332 u88 88),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u7 Z315 7),(R Z5448 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1429 84),Z6644,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2954 121),(R Z4316 u93 93)⟩,⟨⟨(R u12 Z557 12),(R Z5678 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1791,(R Z6831 u88 88),Z1791,Z1791⟩,Z3378,(R Z4636 u117 117)⟩,⟨⟨(R u65 Z843 65),Z5958,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z2177 108),Z7055,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3649,Z5015⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5323 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z6342 u116 116),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2560,(R Z7502 u28 28),Z2560,Z2560⟩,Z4116⟩,⟨⟨(R u71 Z361 71),(R Z5495 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z6733,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z3019 57),(R Z4391 u93 93)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5723,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,Z3452,Z4675⟩,⟨⟨(R u84 Z904 84),Z6008,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z2280 108),(R Z7080 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3733,Z5193⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5372 u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1282 u93 93),Z6472,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u119 Z2658 119),(R Z7738 u28 28),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4224⟩,⟨⟨(R u65 Z428 65),(R Z5535 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z6754 u28 28),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,(R Z3069 u127 127),(R Z4508 u100 100)⟩,⟨⟨Z691,Z5774,Z691,Z691⟩,⟨(R Z1975 u118 118),Z6905,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3517,(R Z4732 u127 127)⟩,⟨⟨(R u84 Z999 84),Z6112,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2344,Z7155,Z2344,Z2344⟩,Z3776,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6196 u28 28),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2415,Z7272,Z2415,Z2415⟩,Z3880⟩,⟨⟨Z290,Z5406,Z290,Z290⟩,⟨Z1373,Z6592,Z1373,Z1373⟩,(R u120 (R u119 Z2858 119) 120),Z4283⟩,⟨⟨Z491,(R (R Z5582 u93 93) u117 117),Z491,Z491⟩,⟨Z1756,Z6786,Z1756,Z1756⟩,Z3321,Z4602⟩,⟨⟨(R u12 Z759 12),(R Z5842 u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u121 Z2128 121),(R Z7007 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3593,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5292,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z6268,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u104 Z2489 104),(R Z7446 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4083⟩,⟨⟨(R u71 Z319 71),Z5458,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z6668 u116 116),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R u121 Z2958 121),Z4347⟩,⟨⟨Z599,(R (R Z5694 u100 100) u117 117),Z599,Z599⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6842 u28 28),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,Z3385,Z4650⟩,⟨⟨(R u65 Z854 65),Z5968,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2210 u44 44),Z7061,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3663,Z5027⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5333 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6368,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2584 u58 58),(R Z7634 u88 88),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4195⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5502 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1568,(R Z6738 u28 28),Z1568,Z1568⟩,(R u57 Z3029 57),(R Z4400 u93 93)⟩,⟨⟨Z657,(R Z5734 u117 117),Z657,Z657⟩,⟨(R (R Z1921 u103 103) u117 117),Z6888,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z3469,(R Z4691 u127 127)⟩,⟨⟨Z917,Z6030,Z917,Z917⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7107 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3739,Z5200⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5376,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6500 u88 88),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2674,(R (R Z7757 u28 28) u116 116),Z2674,Z2674⟩,(R Z4240 u117 117)⟩,⟨⟨Z440,(R (R Z5547 u93 93) u117 117),Z440,Z440⟩,⟨(R u65 Z1689 65),Z6758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4540 u117 117)⟩,⟨⟨Z700,(R (R Z5785 u117 117) u127 127),Z700,Z700⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6921 u88 88),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3524,Z4926⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z6124,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u126 Z2377 126),Z7176,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3806,(R (R Z5223 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5263,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1080 54),Z6212,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2428,Z7295,Z2428,Z2428⟩,Z3885⟩,⟨⟨Z294,(R (R Z5414 u117 117) u127 127),Z294,Z294⟩,⟨Z1384,Z6606,Z1384,Z1384⟩,(R u57 Z2946 57),Z4294⟩,⟨⟨Z535,(R Z5666 u100 100),Z535,Z535⟩,⟨(R Z1761 u100 100),(R Z6804 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3337,(R Z4619 u127 127)⟩,⟨⟨(R u96 Z798 96),(R Z5853 u117 117),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7040,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3608,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5301,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z6296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7465,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z4092⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z5468,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6715,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2962 121),(R Z4356 u117 117)⟩,⟨⟨Z620,(R (R Z5701 u100 100) u127 127),Z620,Z620⟩,⟨Z1828,Z6860,Z1828,Z1828⟩,Z3427,Z4655⟩,⟨⟨(R Z887 u20 20),Z5984,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z2222 108),Z7068,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3707,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5354 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),Z6416,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2611 u118 118),(R Z7643 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u1 Z392 1),(R (R Z5521 u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1633 96),Z6742,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u57 Z3033 57),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5742 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,Z3489,Z4704⟩,⟨⟨(R u84 Z945 84),Z6056,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2310,(R Z7130 u28 28),Z2310,Z2310⟩,Z3754,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5381 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1326,(R Z6512 u88 88),Z1326,Z1326⟩,(R (R Z2692 u20 20) u56 56),Z4255⟩,⟨⟨(R u12 Z456 12),(R Z5559 u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u65 Z1698 65),Z6767,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z3156 121) 126),Z4571⟩,⟨⟨Z704,Z5800,Z704,Z704⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,Z3548,Z4942⟩,⟨⟨Z1024,Z6138,Z1024,Z1024⟩,⟨(R u126 Z2386 126),Z7195,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3835,(R Z5228 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5248 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,Z6172,Z1044,Z1044⟩,⟨(R u126 Z2394 126),(R Z7249 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3861⟩,⟨⟨Z247,Z5395,Z247,Z247⟩,⟨Z1340,(R Z6548 u28 28),Z1340,Z1340⟩,(R u62 (R u54 Z2777 54) 62),(R Z4267 u100 100)⟩,⟨⟨Z484,(R Z5566 u93 93),Z484,Z484⟩,⟨Z1723,Z6776,Z1723,Z1723⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4588 u127 127)⟩,⟨⟨(R u7 Z716 7),Z5821,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2115 121),Z6973,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3569,Z4950⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5273 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1095 54),Z6240,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z7308,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z4062⟩,⟨⟨(R u7 Z304 7),(R Z5443 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1421 96),(R Z6624 u116 116),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u121 Z2951 121),Z4308⟩,⟨⟨(R u12 Z547 12),(R Z5674 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1787,Z6823,Z1787,Z1787⟩,Z3372,Z4628⟩,⟨⟨(R u1 Z817 1),(R Z5864 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z2166 108),Z7047,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3644,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5309 u117 117) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),Z6328,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2547 121),Z7476,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u7 Z339 7),Z5488,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6729 u116 116),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4384 u93 93)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5713 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1877,Z6871,Z1877,Z1877⟩,Z3446,Z4667⟩,⟨⟨(R u84 Z901 84),Z5998,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z2269 108),Z7075,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3716,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5362 u100 100) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),(R Z6456 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u119 Z2652 119),(R Z7676 u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z4218⟩,⟨⟨(R u65 Z422 65),(R (R Z5530 u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6751,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u121 Z3058 121),(R Z4488 u100 100)⟩,⟨⟨Z684,Z5766,Z684,Z684⟩,⟨(R u104 Z1961 104),(R Z6899 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3503,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z958,Z6092,Z958,Z958⟩,⟨Z2323,Z7149,Z2323,Z2323⟩,Z3762,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5254 u100 100) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),Z6188,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2407,Z7265,Z2407,Z2407⟩,Z3866⟩,⟨⟨Z270,Z5401,Z270,Z270⟩,⟨(R Z1364 u28 28),Z6572,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 (R u54 Z2790 54) 62),Z4276⟩,⟨⟨(R Z488 u76 76),(R (R Z5573 u93 93) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1744,(R Z6783 u28 28),Z1744,Z1744⟩,Z3318,Z4595⟩,⟨⟨(R u7 Z723 7),(R Z5833 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2123 121),(R Z6983 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3575,Z4961⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6256 u28 28),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7334,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u7 Z316 7),(R Z5449 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6646 u116 116),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u121 Z2955 121),(R Z4322 u100 100)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5679 u100 100) u127 127),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1805,(R (R Z6837 u88 88) u116 116),Z1805,Z1805⟩,Z3380,Z4643⟩,⟨⟨(R u65 Z845 65),Z5960,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2187,Z7056,Z2187,Z2187⟩,Z3651,Z5016⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5326 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6356,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u54 Z2573 54),(R (R Z7529 u28 28) u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u71 Z362 71),Z5497,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,Z6735,Z1553,Z1553⟩,(R u57 Z3020 57),(R Z4392 u93 93)⟩,⟨⟨Z652,Z5726,Z652,Z652⟩,⟨Z1897,Z6885,Z1897,Z1897⟩,Z3454,(R Z4680 u117 117)⟩,⟨⟨(R u84 Z905 84),Z6020,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7083,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3735,(R Z5194 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5373,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1288,Z6484,Z1288,Z1288⟩,⟨(R Z2663 u116 116),(R Z7741 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4228⟩,⟨⟨(R u65 Z430 65),(R (R Z5538 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6755,Z1659,Z1659⟩,Z3071,Z4519⟩,⟨⟨Z693,Z5777,Z693,Z693⟩,⟨(R u7 Z1990 7),Z6917,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3519,Z4921⟩,⟨⟨(R u84 Z1004 84),Z6116,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2345,(R Z7156 u116 116),Z2345,Z2345⟩,Z3793,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5259,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,Z6200,Z1076,Z1076⟩,⟨Z2418,Z7275,Z2418,Z2418⟩,Z3881⟩,⟨⟨Z291,(R Z5407 u127 127),Z291,Z291⟩,⟨Z1374,(R Z6596 u116 116),Z1374,Z1374⟩,(R (R u119 (R (R Z2877 u103 103) u117 117) 119) u127 127),Z4284⟩,⟨⟨(R Z492 u76 76),(R Z5654 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1758,Z6787,Z1758,Z1758⟩,Z3322,Z4603⟩,⟨⟨(R u12 Z769 12),Z5845,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z2136,(R Z7025 u116 116),Z2136,Z2136⟩,Z3594,(R Z4973 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5294 u117 117),Z35,Z35⟩,⟨Z1129,Z6272,Z1129,Z1129⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7450 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z4084⟩,⟨⟨(R u71 Z321 71),(R Z5460 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1458,(R Z6704 u116 116),Z1458,Z1458⟩,(R u121 Z2959 121),Z4351⟩,⟨⟨Z609,(R Z5696 u100 100),Z609,Z609⟩,⟨(R Z1817 u103 103),(R Z6845 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3386,Z4651⟩,⟨⟨(R u65 Z856 65),Z5972,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2212 u44 44),Z7062,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3666,Z5030⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5334 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6380,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2596,(R Z7636 u88 88),Z2596,Z2596⟩,Z4196⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5504 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1574 u32 32),Z6739,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u57 Z3030 57),(R Z4403 u93 93)⟩,⟨⟨Z663,Z5738,Z663,Z663⟩,⟨(R Z1922 u117 117),Z6889,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3470,(R Z4695 u117 117)⟩,⟨⟨(R Z938 u20 20),Z6032,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7109,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3741,Z5201⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5377,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6502 u88 88),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2680,Z7797,Z2680,Z2680⟩,Z4245⟩,⟨⟨(R u12 Z443 12),(R Z5551 u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u65 Z1692 65),Z6761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4548⟩,⟨⟨Z701,Z5791,Z701,Z701⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6922 u28 28),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3545,Z4931⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z6128 u88 88),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u126 Z2380 126),(R Z7178 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3817,(R Z5224 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5264 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6222,Z1082,Z1082⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7296 u88 88),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z4055⟩,⟨⟨Z295,(R Z5423 u93 93),Z295,Z295⟩,⟨Z1389,Z6608,Z1389,Z1389⟩,(R u57 Z2947 57),Z4295⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5667 u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1762 u100 100),(R Z6808 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3341,(R Z4620 u127 127)⟩,⟨⟨(R u96 Z800 96),Z5855,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7041,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3609,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5302 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),Z6304,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2518 57),(R Z7466 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4095⟩,⟨⟨Z334,(R Z5469 u117 117),Z334,Z334⟩,⟨(R (R Z1471 u30 30) u61 61),Z6716,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2963 121),Z4364⟩,⟨⟨Z621,(R (R Z5703 u100 100) u117 117),Z621,Z621⟩,⟨Z1834,(R Z6861 u116 116),Z1834,Z1834⟩,Z3430,Z4656⟩,⟨⟨(R u84 Z891 84),(R Z5988 u88 88),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z2224 108),Z7069,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3708,Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5357 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),Z6424,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7646 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5523 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1635 96),Z6745,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u57 Z3034 57),(R Z4415 u93 93)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5743 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u54 Z1934 54),Z6893,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3491,(R Z4707 u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z6060 u88 88),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7135 u28 28) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3756,Z5206⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5386 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1328,(R Z6524 u88 88),Z1328,Z1328⟩,(R u54 Z2725 54),Z4256⟩,⟨⟨Z459,(R Z5560 u93 93),Z459,Z459⟩,⟨(R u65 Z1700 65),(R Z6769 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z3198 126),(R Z4576 u117 117)⟩,⟨⟨(R u7 Z707 7),Z5805,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2086 57),(R Z6944 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3550,Z4944⟩,⟨⟨Z1025,Z6142,Z1025,Z1025⟩,⟨(R u126 Z2388 126),(R Z7200 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3854,(R Z5229 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5249 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,Z6176,Z1046,Z1046⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,Z3862⟩,⟨⟨Z267,(R Z5396 u127 127),Z267,Z267⟩,⟨Z1341,(R Z6560 u28 28),Z1341,Z1341⟩,(R u62 (R u54 Z2780 54) 62),(R Z4268 u100 100)⟩,⟨⟨Z485,(R Z5567 u93 93),Z485,Z485⟩,⟨Z1724,(R Z6777 u116 116),Z1724,Z1724⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),Z4590⟩,⟨⟨(R u7 Z719 7),(R Z5824 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2117 121),Z6975,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3570,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5275,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,Z6244,Z1110,Z1110⟩,⟨Z2454,(R Z7309 u88 88),Z2454,Z2454⟩,Z4064⟩,⟨⟨(R u7 Z306 7),(R Z5444 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6632,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u121 Z2952 121),(R Z4311 u127 127)⟩,⟨⟨(R u12 Z548 12),(R Z5675 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1788,Z6826,Z1788,Z1788⟩,Z3373,Z4631⟩,⟨⟨(R u1 Z823 1),(R (R Z5871 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z2173 108),Z7050,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3645,Z5010⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5312 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6338,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2548 121),(R Z7477 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z340 7),(R Z5493 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1544 126),Z6731,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4387 u93 93)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5715,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1879,(R Z6872 u116 116),Z1879,Z1879⟩,Z3447,(R Z4672 u127 127)⟩,⟨⟨(R u84 Z902 84),Z6002,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z2271 108),Z7076,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3718,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5369 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z6460,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u119 Z2656 119),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z4219⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z6752,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,(R u121 Z3059 121),(R Z4494 u100 100)⟩,⟨⟨Z686,Z5768,Z686,Z686⟩,⟨(R u104 Z1963 104),Z6901,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3505,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z969,Z6104,Z969,Z969⟩,⟨Z2336,(R Z7150 u116 116),Z2336,Z2336⟩,Z3763,Z5212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5256 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z6192 u88 88),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2409,Z7269,Z2409,Z2409⟩,Z3868⟩,⟨⟨Z287,Z5403,Z287,Z287⟩,⟨Z1370,Z6576,Z1370,Z1370⟩,(R u62 (R u54 Z2792 54) 62),Z4278⟩,⟨⟨(R Z489 u76 76),(R Z5575 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1746,Z6784,Z1746,Z1746⟩,Z3319,Z4596⟩,⟨⟨(R u7 Z725 7),(R Z5837 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2125 121),(R (R Z6990 u88 88) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3589,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6260,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z7359 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z4079⟩,⟨⟨(R u7 Z317 7),(R (R Z5450 u100 100) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1433 96),(R Z6648 u116 116),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u121 Z2956 121),Z4334⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5685 u100 100),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6840 u28 28),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3382,Z4644⟩,⟨⟨(R u65 Z847 65),Z5962,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2189,(R Z7057 u88 88),Z2189,Z2189⟩,Z3656,Z5019⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5330 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6360 u88 88),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2576,(R Z7567 u88 88),Z2576,Z2576⟩,Z4191⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5498 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1564,Z6736,Z1564,Z1564⟩,(R u57 Z3021 57),(R Z4396 u93 93)⟩,⟨⟨Z653,Z5730,Z653,Z653⟩,⟨(R Z1919 u103 103),Z6886,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3456,Z4687⟩,⟨⟨(R u84 Z906 84),(R Z6022 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7095,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3737,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5374,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6488 u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2668,(R (R Z7746 u28 28) u116 116),Z2668,Z2668⟩,Z4230⟩,⟨⟨(R u65 Z431 65),(R Z5540 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z6756,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4523⟩,⟨⟨Z695,(R Z5778 u127 127),Z695,Z695⟩,⟨(R u7 Z1992 7),Z6918,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3521,Z4922⟩,⟨⟨(R u84 Z1010 84),Z6120,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2346,(R Z7161 u116 116),Z2346,Z2346⟩,Z3799,(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5261,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z6202,Z1077,Z1077⟩,⟨Z2423,(R Z7276 u116 116),Z2423,Z2423⟩,Z3882⟩,⟨⟨Z292,(R Z5408 u117 117),Z292,Z292⟩,⟨Z1375,Z6602,Z1375,Z1375⟩,(R u57 Z2940 57),Z4291⟩,⟨⟨(R u12 Z503 12),(R (R Z5659 u100 100) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1759 u100 100),Z6790,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3326,(R Z4608 u117 117)⟩,⟨⟨(R u12 Z771 12),(R Z5848 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z2145,Z7037,Z2145,Z2145⟩,Z3595,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5298,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z6284,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2493 108),(R (R Z7451 u28 28) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4088⟩,⟨⟨(R u71 Z325 71),(R Z5463 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,Z6713,Z1461,Z1461⟩,(R u121 Z2960 121),(R Z4354 u117 117)⟩,⟨⟨Z615,(R (R Z5697 u100 100) u127 127),Z615,Z615⟩,⟨Z1821,(R (R Z6846 u28 28) u116 116),Z1821,Z1821⟩,Z3388,Z4652⟩,⟨⟨Z864,Z5976,Z864,Z864⟩,⟨(R Z2213 u44 44),Z7065,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3672,Z5034⟩⟩,⟨⟨⟨Z88,(R (R Z5336 u93 93) u117 117),Z88,Z88⟩,⟨Z1235,Z6404,Z1235,Z1235⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7637 u88 88),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R Z4197 u93 93)⟩,⟨⟨Z387,(R (R Z5505 u117 117) u127 127),Z387,Z387⟩,⟨(R u96 Z1584 96),Z6740,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z3031 57),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5739 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6890 u88 88),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3471,Z4702⟩,⟨⟨(R Z940 u20 20),Z6040,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7116 u116 116),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3750,Z5202⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5378 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1322,(R Z6504 u88 88),Z1322,Z1322⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z7840 u116 116),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z4247⟩,⟨⟨(R u12 Z452 12),(R Z5552 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u65 Z1694 65),(R Z6762 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u108 Z3107 108),Z4559⟩,⟨⟨Z702,Z5794,Z702,Z702⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6926,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3546,(R Z4933 u117 117)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z6132 u28 28),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u126 Z2382 126),Z7190,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3823,(R Z5226 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u54 Z1083 54),Z6224,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7297 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z4056⟩,⟨⟨Z296,(R Z5424 u93 93),Z296,Z296⟩,⟨Z1390,Z6618,Z1390,Z1390⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4298 u117 117)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5668 u100 100) u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1764 u100 100),Z6810,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3351,Z4623⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5858 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7043 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3613,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5303 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R Z6308 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2535 121),Z7468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4100⟩,⟨⟨(R u7 Z335 7),Z5482,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6719,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2964 121),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z623,(R (R (R Z5704 u100 100) u117 117) u127 127),Z623,Z623⟩,⟨(R (R Z1844 u40 40) u44 44),Z6863,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3433,(R Z4659 u117 117)⟩,⟨⟨(R u84 Z892 84),(R Z5990 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2230,Z7070,Z2230,Z2230⟩,Z3710,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5358 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1245 57),Z6428,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2613,(R (R Z7650 u28 28) u116 116),Z2613,Z2613⟩,Z4212⟩,⟨⟨(R u65 Z415 65),(R (R Z5525 u93 93) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1638 96),(R Z6746 u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 Z3046 121),(R Z4416 u93 93)⟩,⟨⟨Z679,(R Z5748 u117 117),Z679,Z679⟩,⟨(R (R Z1946 u40 40) u46 46),Z6894,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3498,(R Z4715 u117 117)⟩,⟨⟨(R u84 Z948 84),Z6068,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7138,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3758,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5389 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1336,(R (R Z6528 u88 88) u116 116),Z1336,Z1336⟩,(R u54 Z2726 54),(R Z4259 u93 93)⟩,⟨⟨Z472,(R (R Z5562 u93 93) u117 117),Z472,Z472⟩,⟨(R u65 Z1701 65),Z6770,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z3199 126),Z4583⟩,⟨⟨(R u7 Z710 7),(R Z5807 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2089 57),Z6959,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3563,Z4946⟩,⟨⟨Z1032,Z6144,Z1032,Z1032⟩,⟨(R u126 Z2390 126),(R Z7227 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3858,(R (R Z5231 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5252 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,Z6180,Z1049,Z1049⟩,⟨Z2402,(R Z7254 u28 28),Z2402,Z2402⟩,Z3863⟩,⟨⟨Z268,Z5397,Z268,Z268⟩,⟨Z1358,(R (R Z6562 u28 28) u116 116),Z1358,Z1358⟩,(R u62 (R u54 Z2781 54) 62),Z4272⟩,⟨⟨Z486,(R (R Z5568 u93 93) u117 117),Z486,Z486⟩,⟨Z1726,Z6780,Z1726,Z1726⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),Z4591⟩,⟨⟨(R u7 Z720 7),Z5826,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2119 121),Z6976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3572,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5279,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z6248,Z1119,Z1119⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z7320,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u7 Z314 7),(R Z5445 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1427 96),Z6642,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u121 Z2953 121),(R Z4315 u93 93)⟩,⟨⟨(R u12 Z551 12),(R (R Z5676 u100 100) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1789,(R Z6827 u116 116),Z1789,Z1789⟩,Z3375,(R Z4635 u117 117)⟩,⟨⟨(R u65 Z840 65),Z5956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z2175 108),(R Z7051 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3647,Z5013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6340,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2556 u117 117),(R Z7486 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4115⟩,⟨⟨(R u7 Z342 7),Z5494,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1545 126),Z6732,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z3018,(R Z4390 u93 93)⟩,⟨⟨(R Z650 u93 93),Z5720,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1885,(R Z6881 u116 116),Z1885,Z1885⟩,Z3451,Z4674⟩,⟨⟨(R u84 Z903 84),Z6004,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z2274 108),Z7079,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3719,(R Z5056 u127 127)⟩⟩,⟨⟨⟨Z141,Z5371,Z141,Z141⟩,⟨(R u121 Z1277 121),Z6468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u119 Z2657 119),(R (R Z7703 u88 88) u116 116),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z4220⟩,⟨⟨(R u65 Z427 65),(R Z5534 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z6753 u88 88),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,(R u121 Z3060 121),(R Z4506 u100 100)⟩,⟨⟨Z689,(R Z5770 u117 117),Z689,Z689⟩,⟨(R u104 Z1965 104),Z6902,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3506,(R Z4731 u127 127)⟩,⟨⟨(R u84 Z998 84),Z6108,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2342,Z7152,Z2342,Z2342⟩,Z3764,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5257 u100 100) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6194 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2413,(R Z7270 u116 116),Z2413,Z2413⟩,Z3875⟩,⟨⟨Z288,(R Z5404 u117 117),Z288,Z288⟩,⟨Z1372,Z6580,Z1372,Z1372⟩,(R (R u54 Z2795 54) u56 56),Z4279⟩,⟨⟨(R Z490 u76 76),(R (R Z5577 u93 93) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1755,Z6785,Z1755,Z1755⟩,Z3320,Z4598⟩,⟨⟨Z758,Z5841,Z758,Z758⟩,⟨(R u121 Z2126 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3591,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5291 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u118 118),Z6264,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2487 108),(R Z7445 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4080⟩,⟨⟨(R u71 Z318 71),(R (R Z5453 u100 100) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1435 84),Z6664,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2957 121),Z4340⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z5689 u100 100) u117 117),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6841 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3384,(R Z4648 u127 127)⟩,⟨⟨(R u65 Z849 65),Z5964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2207,(R Z7058 u28 28),Z2207,Z2207⟩,Z3661,Z5021⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5332 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6364 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u54 Z2579 54),(R (R Z7633 u28 28) u88 88),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4192⟩,⟨⟨(R u71 Z365 71),(R Z5499 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1566,(R Z6737 u88 88),Z1566,Z1566⟩,(R u57 Z3022 57),(R Z4399 u93 93)⟩,⟨⟨Z654,(R Z5731 u127 127),Z654,Z654⟩,⟨(R (R Z1920 u103 103) u117 117),Z6887,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z3458,Z4688⟩,⟨⟨Z915,(R Z6024 u116 116),Z915,Z915⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7105 u116 116),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3738,Z5197⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5375,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6496 u28 28) u88 88),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2669,(R (R Z7752 u28 28) u116 116),Z2669,Z2669⟩,Z4235⟩,⟨⟨Z436,(R Z5545 u93 93),Z436,Z436⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4535⟩,⟨⟨Z699,(R Z5784 u117 117),Z699,Z699⟩,⟨(R u7 Z1995 7),Z6920,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3522,(R Z4925 u100 100)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z6122,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2347,(R Z7170 u116 116),Z2347,Z2347⟩,Z3800,(R Z5221 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z6208,Z1079,Z1079⟩,⟨Z2426,Z7280,Z2426,Z2426⟩,Z3883⟩,⟨⟨Z293,(R Z5413 u117 117),Z293,Z293⟩,⟨Z1377,Z6604,Z1377,Z1377⟩,(R u57 Z2941 57),Z4292⟩,⟨⟨Z519,(R Z5661 u100 100),Z519,Z519⟩,⟨(R Z1760 u100 100),(R Z6791 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3333,Z4616⟩,⟨⟨(R Z782 u32 32),(R Z5852 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7038,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3596,(R Z4993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5299 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z6288 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2495 104),Z7461,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4091⟩,⟨⟨(R u71 Z328 71),Z5467,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6714,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2961 121),(R Z4355 u117 117)⟩,⟨⟨Z618,(R (R Z5698 u100 100) u117 117),Z618,Z618⟩,⟨Z1822,Z6857,Z1822,Z1822⟩,Z3425,Z4654⟩,⟨⟨Z882,Z5980,Z882,Z882⟩,⟨(R u108 Z2220 108),(R Z7066 u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3675,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5352 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6408 u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7641 u88 88) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u1 Z389 1),(R Z5508 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6741,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u57 Z3032 57),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5741,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,Z3472,Z4703⟩,⟨⟨(R Z942 u20 20),Z6048,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2295,(R Z7119 u88 88),Z2295,Z2295⟩,Z3753,Z5203⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5380,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1325,(R Z6508 u88 88),Z1325,Z1325⟩,(R (R Z2689 u20 20) u56 56),Z4248⟩,⟨⟨(R u12 Z453 12),(R Z5553 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1695 65),Z6764,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3119 u116 116) u128 128),Z4570⟩,⟨⟨Z703,Z5796,Z703,Z703⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6934,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,Z3547,(R Z4938 u93 93)⟩,⟨⟨Z1023,Z6136,Z1023,Z1023⟩,⟨(R u126 Z2384 126),(R Z7192 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3830,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5267 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1086 54),(R Z6226 u116 116),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7301,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z4059⟩,⟨⟨Z297,(R Z5425 u93 93),Z297,Z297⟩,⟨Z1391,Z6620,Z1391,Z1391⟩,(R u121 Z2949 121),(R Z4300 u117 117)⟩,⟨⟨(R Z543 u76 76),(R Z5670 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1765,(R Z6816 u116 116),Z1765,Z1765⟩,Z3353,Z4624⟩,⟨⟨Z811,(R (R Z5859 u117 117) u127 127),Z811,Z811⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7044,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3620,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5305,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),Z6316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2541 121),Z7471,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4102⟩,⟨⟨(R u7 Z336 7),(R Z5484 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6724,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z625,(R (R Z5707 u100 100) u127 127),Z625,Z625⟩,⟨Z1873,Z6866,Z1873,Z1873⟩,Z3437,(R Z4660 u117 117)⟩,⟨⟨(R u84 Z894 84),(R Z5992 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2233,(R Z7071 u88 88),Z2233,Z2233⟩,Z3713,Z5045⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5359 u100 100) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),Z6440,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2623,(R Z7658 u116 116),Z2623,Z2623⟩,Z4214⟩,⟨⟨(R u65 Z418 65),(R (R Z5526 u93 93) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1644 96),Z6748,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 Z3047 121),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z680,(R (R Z5749 u117 117) u127 127),Z680,Z680⟩,⟨(R u104 Z1951 104),Z6895,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3500,(R Z4716 u117 117)⟩,⟨⟨(R u84 Z950 84),Z6076,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7143 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3759,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5391,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1337,(R Z6536 u28 28),Z1337,Z1337⟩,(R u54 Z2729 54),(R Z4260 u93 93)⟩,⟨⟨Z473,(R Z5564 u93 93),Z473,Z473⟩,⟨(R u65 Z1704 65),Z6772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3206 126),Z4584⟩,⟨⟨(R u7 Z713 7),(R Z5812 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z2095 57),(R Z6971 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3564,Z4947⟩,⟨⟨Z1034,Z6148,Z1034,Z1034⟩,⟨(R u126 Z2391 126),(R Z7228 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3859,(R (R Z5234 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19384 ok19384)
